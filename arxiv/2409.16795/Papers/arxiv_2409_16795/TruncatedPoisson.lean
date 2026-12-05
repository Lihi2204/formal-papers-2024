module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Jörg Brüdern and Simon L. Rydin Myerson, "Expander estimates for cubes",
arXiv:2409.16795v2, https://arxiv.org/abs/2409.16795v2.
Original paper copyright (c) 2024-2025 Jörg Brüdern and Simon L. Rydin Myerson,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv-2409.16795/README.md.
-/

public import Papers.arxiv_2409_16795.Oscillatory

import PaperLib.Analysis.Asymptotics.EulerMaclaurin
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Truncated Poisson Summation Formula

This module formalizes van der Corput's finite (truncated) Poisson summation formula for $C^2$
phases with monotonic derivative, used in Sections 2–4 of Jörg Brüdern and Simon L. Rydin
Myerson, *"Expander estimates for cubes"* (`arXiv:2409.16795`).

## Main declarations

- `Papers.«arxiv-2409.16795».norm_sum_Ioc_stdExp_sub_sum_integral_le_log`: general logarithmic
  truncated Poisson summation bound over $(\lfloor A \rfloor, \lfloor B \rfloor] \cap \mathbb{N}$
  with frequency cutoff $K = \lfloor M \rfloor + 1$ and error $10 + 4 \log(M + 2)$.
- `Papers.«arxiv-2409.16795».norm_sum_Ioc_stdExp_sub_sum_integral_le`: bounded-derivative
  truncated Poisson summation bound for $M \le 20$, giving uniform error at most $30$.

## Source correspondence

- `expander-accepted-arxiv.tex` (`\cite[Lemma 2.3]{gen}`,
  `\cite[Lemma 4.2]{hlm}`, `\eqref{317}`, lines 396–398, 479–486, 622–624):
  `norm_sum_Ioc_stdExp_sub_sum_integral_le_log`, `norm_sum_Ioc_stdExp_sub_sum_integral_le`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16795

open CircleMethod MeasureTheory intervalIntegral
open scoped ENNReal

/-! ### Truncated Poisson summation formula -/

private lemma intervalIntegral_star (f : ℝ → ℂ) (a b : ℝ) :
    ∫ t in a..b, star (f t) = star (∫ t in a..b, f t) := by
  simp only [Complex.star_def, intervalIntegral_conj]

private lemma norm_twoPiI : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
  simp

private lemma norm_twoPiI_inv : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ :=
  (norm_inv _).trans (congrArg Inv.inv norm_twoPiI)

private lemma twoPi_inv_mul_two_le {C : ℝ} (hC : 0 ≤ C) :
    (2 * Real.pi)⁻¹ * (2 * C) ≤ C / 2 := by
  have hinv4 : (2 * Real.pi)⁻¹ ≤ 1 / 4 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith [Real.two_le_pi])
  nlinarith

private lemma sum_range_succ_mul_sub {α : Type*} [Ring α] (a b : ℕ → α) (M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), a k * (b (k + 1) - b k) =
      a M * b (M + 1) - a 0 * b 0 + ∑ k ∈ Finset.range M, (a k - a (k + 1)) * b (k + 1) := by
  induction M with
  | zero => simp only [zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
      Finset.sum_empty, add_zero]; noncomm_ring
  | succ M ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; noncomm_ring

private lemma abs_sin_nat_mul_le (n : ℕ) (α : ℝ) :
    |Real.sin ((n : ℝ) * α)| ≤ (n : ℝ) * |Real.sin α| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.sin_add ((n : ℝ) * α) α]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one α) (abs_nonneg _))) ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)))).trans ?_)
    simp only [mul_one, one_mul]
    linarith [ih,
      show (n : ℝ) * |Real.sin α| + |Real.sin α| = ((n : ℝ) + 1) * |Real.sin α| by ring]

private lemma abs_sum_sin_Icc_le (θ : ℝ) (m : ℕ) :
    |2 * Real.sin (θ / 2) * ∑ k ∈ Finset.Icc 1 m, Real.sin ((k : ℝ) * θ)| ≤ 2 := by
  have htel : 2 * Real.sin (θ / 2) * ∑ k ∈ Finset.Icc 1 m, Real.sin ((k : ℝ) * θ) =
      Real.cos (θ / 2) - Real.cos (((m : ℝ) + 1 / 2) * θ) := by
    induction m with
    | zero => simp [div_eq_inv_mul, mul_comm]
    | succ m ih =>
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), mul_add, ih]
      have hprod := Real.two_mul_sin_mul_sin (θ / 2) (((m + 1 : ℕ) : ℝ) * θ)
      rw [show θ / 2 - ((m + 1 : ℕ) : ℝ) * θ = -(((m : ℝ) + 1 / 2) * θ) by push_cast; ring,
        show θ / 2 + ((m + 1 : ℕ) : ℝ) * θ = (((m + 1 : ℕ) : ℝ) + 1 / 2) * θ by ring,
        Real.cos_neg] at hprod; linarith
  rw [htel]; exact (abs_sub _ _).trans
    (by linarith [Real.abs_cos_le_one (θ / 2), Real.abs_cos_le_one (((m : ℝ) + 1 / 2) * θ)])

private lemma abs_sum_sin_div_le (K : ℕ) (θ : ℝ) :
    |∑ k ∈ Finset.Icc 1 K, Real.sin ((k : ℝ) * θ) / k| ≤ 4 := by
  rcases eq_or_ne K 0 with rfl | hK0; · simp
  let s : ℝ := Real.sin (θ / 2)
  rcases eq_or_ne s 0 with hs0 | hs_ne
  · have hsin0 : ∀ k : ℕ, Real.sin ((k : ℝ) * θ) = 0 := fun k ↦ by
      have hle := abs_sin_nat_mul_le (2 * k) (θ / 2)
      rw [show ((2 * k : ℕ) : ℝ) * (θ / 2) = (k : ℝ) * θ by push_cast; ring,
        show Real.sin (θ / 2) = 0 from hs0, abs_zero, mul_zero] at hle
      exact abs_nonpos_iff.mp hle
    simp [hsin0]
  have habs_pos : 0 < |s| := abs_pos.mpr hs_ne
  let N₀ : ℕ := min K ⌊|s|⁻¹⌋₊
  rw [show Finset.Icc 1 K = Finset.Icc 1 N₀ ∪ Finset.Ioc N₀ K by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
      rw [Finset.mem_Icc] at hk₁; rw [Finset.mem_Ioc] at hk₂; omega)]
  have hhead : |∑ k ∈ Finset.Icc 1 N₀, Real.sin ((k : ℝ) * θ) / k| ≤ 2 := by
    calc |∑ k ∈ Finset.Icc 1 N₀, Real.sin ((k : ℝ) * θ) / k|
        ≤ ∑ _k ∈ Finset.Icc 1 N₀, 2 * |s| := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k hk ↦ by
            rw [Finset.mem_Icc] at hk; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
            rw [abs_div, abs_of_pos hk_pos, div_le_iff₀ hk_pos,
              show (k : ℝ) * θ = ((2 * k : ℕ) : ℝ) * (θ / 2) by push_cast; ring]
            exact (abs_sin_nat_mul_le (2 * k) (θ / 2)).trans_eq (by push_cast; ring))
      _ = 2 * ((N₀ : ℝ) * |s|) := by simp [Nat.card_Icc]; ring
      _ ≤ 2 * (|s|⁻¹ * |s|) := by
          gcongr
          exact (Nat.cast_le.mpr (min_le_right K ⌊|s|⁻¹⌋₊)).trans (Nat.floor_le (by positivity))
      _ = 2 := by rw [inv_mul_cancel₀ habs_pos.ne', mul_one]
  have htail : |∑ k ∈ Finset.Ioc N₀ K, Real.sin ((k : ℝ) * θ) / k| ≤ 2 := by
    rcases eq_or_lt_of_le (min_le_left K ⌊|s|⁻¹⌋₊ : N₀ ≤ K) with h_eq | hN₀_lt
    · have h_eq' : N₀ = K := h_eq
      rw [h_eq', Finset.Ioc_self, Finset.sum_empty, abs_zero]; norm_num
    have hinv_lt : |s|⁻¹ < (N₀ : ℝ) + 1 := by
      dsimp only [N₀]; rw [min_eq_right (Nat.not_le.mp (by omega)).le]
      exact Nat.lt_floor_add_one _
    let D : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.Icc 1 m, Real.sin ((k : ℝ) * θ)
    have hD_le : ∀ m : ℕ, |D m| ≤ |s|⁻¹ := fun m ↦ by
      have h2s := abs_sum_sin_Icc_le θ m; rw [abs_mul, abs_mul, abs_of_pos two_pos] at h2s
      linarith [mul_le_mul_of_nonneg_left h2s (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * |s|)),
        show (2 * |s|)⁻¹ * (2 * |s| * |D m|) = |D m| by field_simp [habs_pos.ne'],
        show (2 * |s|)⁻¹ * 2 = |s|⁻¹ by ring]
    let L : ℕ := K - N₀ - 1; have hK_eq : K = N₀ + L + 1 := by dsimp only [L]; omega
    have hsum_Ioc : ∑ k ∈ Finset.Ioc N₀ K, Real.sin ((k : ℝ) * θ) / k =
        ∑ j ∈ Finset.range (L + 1),
          (((N₀ + j + 1 : ℕ) : ℝ)⁻¹) * (D (N₀ + (j + 1)) - D (N₀ + j)) := by
      rw [show Finset.Ioc N₀ K = (Finset.range (L + 1)).image (fun j ↦ N₀ + j + 1) by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
          exact ⟨fun h ↦ ⟨k - N₀ - 1, by omega, by omega⟩, fun ⟨j, hj, hjk⟩ ↦ by omega⟩,
        Finset.sum_image (fun a _ b _ h ↦ by omega)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [D]
      rw [show N₀ + j + 1 = N₀ + (j + 1) by omega,
        show Finset.Icc 1 (N₀ + (j + 1)) = insert (N₀ + (j + 1)) (Finset.Icc 1 (N₀ + j)) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), add_sub_cancel_right, div_eq_inv_mul]
    rw [hsum_Ioc, sum_range_succ_mul_sub (fun j ↦ (((N₀ + j + 1 : ℕ) : ℝ)⁻¹))
      (fun j ↦ D (N₀ + j)) L]
    have hN₀1_pos : (0 : ℝ) < (N₀ : ℝ) + 1 := by positivity
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
    have hbd1 : |(((N₀ + L + 1 : ℕ) : ℝ)⁻¹) * D (N₀ + L + 1) -
        (((N₀ + 0 + 1 : ℕ) : ℝ)⁻¹) * D (N₀ + 0)| ≤ |s|⁻¹ * ((K : ℝ)⁻¹ + ((N₀ : ℝ) + 1)⁻¹) := by
      rw [← hK_eq, show (((N₀ + 0 + 1 : ℕ) : ℝ)⁻¹) * D (N₀ + 0) = ((N₀ : ℝ) + 1)⁻¹ * D N₀ by
        simp [Nat.cast_add]]; refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hK_pos), abs_of_pos (inv_pos.mpr hN₀1_pos)]
      linarith [mul_le_mul_of_nonneg_left (hD_le K) (inv_nonneg.mpr hK_pos.le),
        mul_le_mul_of_nonneg_left (hD_le N₀) (inv_nonneg.mpr hN₀1_pos.le)]
    have hmid_s : |∑ j ∈ Finset.range L,
        ((((N₀ + j + 1 : ℕ) : ℝ)⁻¹) - (((N₀ + (j + 1) + 1 : ℕ) : ℝ)⁻¹)) * D (N₀ + j + 1)| ≤
        |s|⁻¹ * (((N₀ : ℝ) + 1)⁻¹ - (K : ℝ)⁻¹) := by
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
        (g := fun j ↦ |s|⁻¹ * ((((N₀ + j + 1 : ℕ) : ℝ)⁻¹) - (((N₀ + (j + 1) + 1 : ℕ) : ℝ)⁻¹)))
        fun j _ ↦ ?_)).trans_eq ?_
      · have hnn : 0 ≤ (((N₀ + j + 1 : ℕ) : ℝ)⁻¹) - (((N₀ + (j + 1) + 1 : ℕ) : ℝ)⁻¹) :=
          sub_nonneg.mpr (inv_anti₀ (by positivity)
            (by exact_mod_cast (by omega : N₀ + j + 1 ≤ N₀ + (j + 1) + 1)))
        rw [abs_mul, abs_of_nonneg hnn]
        exact (mul_le_mul_of_nonneg_left (hD_le _) hnn).trans_eq (mul_comm _ _)
      · rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j ↦ (((N₀ + j + 1 : ℕ) : ℝ)⁻¹)) L,
          ← hK_eq]; push_cast; ring
    simp_rw [← add_assoc N₀ _ 1] at hbd1 hmid_s ⊢
    linarith [(abs_add_le _ _).trans (add_le_add hbd1 hmid_s),
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv_lt.le (by norm_num : (0 : ℝ) ≤ 2))
        (inv_nonneg.mpr hN₀1_pos.le),
      show 2 * ((N₀ : ℝ) + 1) * ((N₀ : ℝ) + 1)⁻¹ = 2 by field_simp [hN₀1_pos.ne']]
  exact (abs_add_le _ _).trans (by linarith)

private lemma norm_sum_stdExp_bdry_le (K : ℕ) (x : ℝ) :
    ‖∑ k ∈ Finset.Icc 1 K,
      (stdExp (-(k : ℝ) * x) - stdExp ((k : ℝ) * x)) / (-2 * Real.pi * Complex.I * k)‖ ≤ 2 := by
  have hterm : ∀ k ∈ Finset.Icc 1 K,
      (stdExp (-(k : ℝ) * x) - stdExp ((k : ℝ) * x)) / (-2 * Real.pi * Complex.I * k) =
        (((Real.pi)⁻¹ * (Real.sin ((k : ℝ) * (2 * Real.pi * x)) / k) : ℝ) : ℂ) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [stdExp_def, stdExp_def,
      show 2 * (Real.pi : ℂ) * Complex.I * ((-(k : ℝ) * x : ℝ) : ℂ) =
        ((-(2 * Real.pi * k * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show 2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) * x : ℝ) : ℂ) =
        ((2 * Real.pi * k * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    rw [show (k : ℝ) * (2 * Real.pi * x) = 2 * Real.pi * k * x by ring]
    push_cast; field_simp [hk_ne, hpi_ne, Complex.I_ne_zero]; ring
  rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
    ← Finset.mul_sum, abs_mul, abs_inv, abs_of_pos Real.pi_pos, inv_mul_le_iff₀ Real.pi_pos]
  exact (abs_sum_sin_div_le K (2 * Real.pi * x)).trans (by linarith [Real.two_le_pi])

private lemma continuousOn_deriv_mul_stdExp {A B : ℝ} {g g' g'' : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc A B, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc A B, HasDerivAt g' (g'' t) t) :
    ContinuousOn (fun t ↦ (g' t : ℂ) * stdExp (g t)) (Set.Icc A B) :=
  (Complex.continuous_ofReal.comp_continuousOn fun t ht ↦
    (hg' t ht).continuousAt.continuousWithinAt).mul
    (continuous_stdExp.comp_continuousOn fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)

private lemma intervalIntegrable_exp_mul_rhs {A B : ℝ} (hAB : A ≤ B) {g g' g'' : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc A B, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc A B, HasDerivAt g' (g'' t) t) (c : ℂ) (r : ℝ) :
    IntervalIntegrable
      (fun t ↦ (c * stdExp (r * t)) * ((g' t : ℂ) * stdExp (g t))) volume A B :=
  (Set.uIcc_of_le hAB ▸ ((continuousOn_const.mul (continuous_stdExp.comp_continuousOn
    (continuous_const.mul continuous_id).continuousOn)).mul
    (continuousOn_deriv_mul_stdExp hg hg'))).intervalIntegrable

private lemma continuousOn_twoPiI_mul_deriv_stdExp {A B : ℝ} {g g' g'' : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc A B, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc A B, HasDerivAt g' (g'' t) t) :
    ContinuousOn
      (fun t ↦ 2 * Real.pi * Complex.I * (g' t : ℂ) * stdExp (g t)) (Set.Icc A B) :=
  ((continuousOn_const (c := 2 * (Real.pi : ℂ) * Complex.I)).mul
    (continuousOn_deriv_mul_stdExp hg hg')).congr fun t _ ↦ by simp only [Pi.mul_apply]; ring

private lemma sum_Ioc_stdExp_sub_integral_eq {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B)
    {g g' g'' : ℝ → ℝ} (hg : ∀ t ∈ Set.Icc A B, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc A B, HasDerivAt g' (g'' t) t) :
    (∑ x ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, stdExp (g x)) - ∫ t in A..B, stdExp (g t) =
      -(Asymptotics.periodicBernoulli 1 B : ℂ) * stdExp (g B) +
        (Asymptotics.periodicBernoulli 1 A : ℂ) * stdExp (g A) +
        ∫ t in A..B, (Asymptotics.periodicBernoulli 1 t : ℂ) *
          (2 * Real.pi * Complex.I * (g' t : ℂ) * stdExp (g t)) := by
  let f' : ℝ → ℂ := fun t ↦ 2 * Real.pi * Complex.I * (g' t : ℂ) * stdExp (g t)
  have hf'_cont : ContinuousOn f' (Set.Icc A B) := continuousOn_twoPiI_mul_deriv_stdExp hg hg'
  have hf'_int : IntervalIntegrable f' volume A B :=
    (Set.uIcc_of_le hAB ▸ hf'_cont).intervalIntegrable
  have hsum_int : ∑ x ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, stdExp (g x) =
      ∑ n ∈ Finset.Ioc ⌊A⌋ ⌊B⌋, stdExp (g n) := by
    have hflA := Int.natCast_floor_eq_floor hA
    have hflB := Int.natCast_floor_eq_floor (hA.trans hAB)
    refine Finset.sum_nbij (fun x : ℕ ↦ (x : ℤ))
      (fun x hx ↦ by simp only [Finset.mem_Ioc, ← hflA, ← hflB] at hx ⊢; omega)
      (fun _ _ _ _ h ↦ Int.ofNat.inj h)
      (fun n hn ↦ by
        simp only [Finset.mem_coe, Finset.mem_Ioc, ← hflA, ← hflB] at hn
        obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
        exact ⟨x, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩), rfl⟩)
      (fun _ _ ↦ rfl)
  have habel := Asymptotics.sum_Ioc_mul_eq_partialSumIoc_mul_sub_integral_of_hasDerivAt
    (fun _ : ℤ ↦ (1 : ℂ)) hAB (fun t ht ↦ hasDerivAt_stdExp_comp (hg t ht)) hf'_int
  simp only [one_mul] at habel
  have hps : ∀ t : ℝ, A ≤ t →
      Asymptotics.partialSumIoc (fun _ : ℤ ↦ (1 : ℂ)) A t =
        (((⌊t⌋ : ℝ) - ⌊A⌋ : ℝ) : ℂ) := by
    intro t hat
    rw [Asymptotics.partialSumIoc_apply, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul,
      mul_one, ← Complex.ofReal_natCast]
    congr 1; exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (Int.floor_mono hat))
  have hu_int : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) * f' t) volume A B :=
    ((Complex.continuous_ofReal.comp continuous_id).intervalIntegrable A B).mul_continuousOn
      (Set.uIcc_of_le hAB ▸ hf'_cont)
  let cA : ℂ := ((A - Asymptotics.periodicBernoulli 1 A : ℝ) : ℂ)
  have hbern_int : ∫ t in A..B, (Asymptotics.periodicBernoulli 1 t : ℂ) * f' t =
      (∫ t in A..B, (t : ℂ) * f' t) - (∫ t in A..B, cA * f' t) -
        ∫ t in A..B, Asymptotics.partialSumIoc (fun _ : ℤ ↦ (1 : ℂ)) A t * f' t := by
    rw [← intervalIntegral.integral_sub hu_int (IntervalIntegrable.const_mul hf'_int cA),
      ← intervalIntegral.integral_sub
        (IntervalIntegrable.sub hu_int (IntervalIntegrable.const_mul hf'_int cA))
        (Asymptotics.intervalIntegrable_partialSumIoc_mul (fun _ : ℤ ↦ (1 : ℂ)) hAB hf'_int)]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le hAB] at ht; dsimp only [cA]
    rw [hps t ht.1.le, Asymptotics.periodicBernoulli_one_eq,
      Asymptotics.periodicBernoulli_one_eq, Int.fract, Int.fract]; push_cast; ring
  have htf'_int : ∫ t in A..B, (t : ℂ) * f' t =
      (B : ℂ) * stdExp (g B) - (A : ℂ) * stdExp (g A) - ∫ t in A..B, stdExp (g t) := by
    simpa only [one_mul] using intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t : ℝ ↦ (t : ℂ)) (u' := fun _ : ℝ ↦ (1 : ℂ))
      (fun t _ ↦ by simpa using (hasDerivAt_id t).ofReal_comp)
      (fun t ht ↦ hasDerivAt_stdExp_comp (hg t (Set.uIcc_of_le hAB ▸ ht)))
      intervalIntegrable_const hf'_int
  have hftc_f' : ∫ t in A..B, f' t = stdExp (g B) - stdExp (g A) :=
    integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hasDerivAt_stdExp_comp (hg t (Set.uIcc_of_le hAB ▸ ht))) hf'_int
  rw [intervalIntegral.integral_const_mul, hftc_f'] at hbern_int
  rw [hsum_int, habel, hbern_int, htf'_int, hps B hAB]
  dsimp only [cA]; rw [Asymptotics.periodicBernoulli_one_eq, Asymptotics.periodicBernoulli_one_eq,
    Int.fract, Int.fract]; push_cast; ring

private lemma integral_stdExp_sub_mul_eq {A B : ℝ} (hAB : A ≤ B) {g g' g'' : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc A B, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc A B, HasDerivAt g' (g'' t) t) {m : ℤ} (hm : m ≠ 0) :
    ∫ t in A..B, stdExp (g t - (m : ℝ) * t) =
      (stdExp (g B - (m : ℝ) * B) - stdExp (g A - (m : ℝ) * A)) /
        (-2 * Real.pi * Complex.I * (m : ℂ)) +
      ∫ t in A..B, ((m : ℂ)⁻¹ * stdExp (-(m : ℝ) * t)) * ((g' t : ℂ) * stdExp (g t)) := by
  have hm_ne : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
  let c : ℂ := -2 * Real.pi * Complex.I * (m : ℂ)
  have hc_ne : c ≠ 0 := by dsimp only [c]; simp [Real.pi_ne_zero, Complex.I_ne_zero, hm_ne]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht ↦ hasDerivAt_stdExp_comp (hg t (Set.uIcc_of_le hAB ▸ ht)))
    (fun t _ ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ -(m : ℝ) * x) (-(m : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(m : ℝ))
      convert (hasDerivAt_stdExp_comp hd).const_mul c⁻¹ using 1
      dsimp only [c]; push_cast; field_simp [hc_ne])
    (Set.uIcc_of_le hAB ▸ continuousOn_twoPiI_mul_deriv_stdExp hg hg').intervalIntegrable
    ((by fun_prop : Continuous fun t : ℝ ↦ stdExp (-(m : ℝ) * t)).intervalIntegrable A B)
  have hexp_sub : ∀ x : ℝ, stdExp (g x - (m : ℝ) * x) = stdExp (g x) * stdExp (-(m : ℝ) * x) :=
    fun x ↦ by rw [← stdExp_add]; congr 1; ring
  rw [intervalIntegral.integral_congr fun t _ ↦ (hexp_sub t).symm] at hibp
  rw [hibp, sub_eq_add_neg,
    show -∫ t in A..B, (2 * Real.pi * Complex.I * (g' t : ℂ) * stdExp (g t)) *
        (c⁻¹ * stdExp (-(m : ℝ) * t)) =
      ∫ t in A..B, ((m : ℂ)⁻¹ * stdExp (-(m : ℝ) * t)) * ((g' t : ℂ) * stdExp (g t)) by
      rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [c]; have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      field_simp [hpi, hm_ne], div_eq_inv_mul, hexp_sub B, hexp_sub A]
  dsimp only [c]; ring

private lemma norm_integral_stdExp_mul_deriv_le {A B M : ℝ} (hAB : A ≤ B) {g g' : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc A B, HasDerivAt g (g' t) t)
    (hmono : MonotoneOn g' (Set.Icc A B) ∨ AntitoneOn g' (Set.Icc A B))
    (hM0 : 0 ≤ M) (hM : ∀ t ∈ Set.Icc A B, |g' t| ≤ M)
    {k : ℕ} (hk : M < (k : ℝ)) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ‖∫ t in A..B, stdExp (s * (k : ℝ) * t) * ((g' t : ℂ) * stdExp (g t))‖ ≤
      2 * M / ((k : ℝ) - M) := by
  rcases eq_or_lt_of_le hAB with rfl | hlt; · simp only [integral_same, norm_zero]; positivity
  have hk_pos : (0 : ℝ) < k := lt_of_le_of_lt hM0 hk
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  let Θ : ℝ → ℝ := fun t ↦ g t + s * (k : ℝ) * t
  let Θ' : ℝ → ℝ := fun t ↦ g' t + s * (k : ℝ)
  have hΘ : ∀ t ∈ Set.Icc A B, HasDerivAt Θ (Θ' t) t := fun t ht ↦
    (hg t ht).add (by simpa using (hasDerivAt_id t).const_mul (s * (k : ℝ)))
  have hΘ'_mono : MonotoneOn Θ' (Set.Icc A B) ∨ AntitoneOn Θ' (Set.Icc A B) :=
    hmono.elim (fun hm ↦ Or.inl fun x hx y hy hxy ↦ by dsimp only [Θ']; linarith [hm hx hy hxy])
      (fun ha ↦ Or.inr fun x hx y hy hxy ↦ by dsimp only [Θ']; linarith [ha hx hy hxy])
  have hΘ'_low : ∀ t ∈ Set.Icc A B, (k : ℝ) - M ≤ |Θ' t| := fun t ht ↦ by
    have hsk : |s * (k : ℝ)| = k := by rw [abs_mul, hs_abs, one_mul, abs_of_pos hk_pos]
    have htri : |s * (k : ℝ)| ≤ |Θ' t| + |g' t| := by
      rw [show s * (k : ℝ) = Θ' t - g' t by dsimp only [Θ']; ring]; exact abs_sub _ _
    linarith [hM t ht]
  have hΘ'_ne : ∀ t ∈ Set.Icc A B, Θ' t ≠ 0 := fun t ht ↦
    abs_pos.mp (lt_of_lt_of_le (sub_pos.mpr hk) (hΘ'_low t ht))
  let φ : ℝ → ℝ := fun t ↦ g' t / Θ' t
  have hφ_le : ∀ t ∈ Set.Icc A B, |φ t| ≤ M / ((k : ℝ) - M) := fun t ht ↦ by
    dsimp only [φ]; rw [abs_div]; exact div_le_div₀ hM0 (hM t ht) (sub_pos.mpr hk) (hΘ'_low t ht)
  have hφ_mono : MonotoneOn φ (Set.Icc A B) ∨ AntitoneOn φ (Set.Icc A B) := by
    have hφ_id : ∀ t ∈ Set.Icc A B, φ t = 1 - s * (k : ℝ) * (Θ' t)⁻¹ := fun t ht ↦ by
      dsimp only [φ, Θ']; have hne := hΘ'_ne t ht; dsimp only [Θ'] at hne; field_simp [hne]; ring
    have hinv_le : ∀ x ∈ Set.Icc A B, ∀ y ∈ Set.Icc A B, Θ' x ≤ Θ' y → (Θ' y)⁻¹ ≤ (Θ' x)⁻¹ :=
      fun x hx y hy hxy ↦ by
        rcases hs with rfl | rfl
        · exact inv_anti₀ (by dsimp only [Θ']; linarith [(abs_le.mp (hM x hx)).1]) hxy
        · rw [← neg_le_neg_iff, ← inv_neg, ← inv_neg]
          exact inv_anti₀
            (by dsimp only [Θ']; linarith [(abs_le.mp (hM y hy)).2]) (neg_le_neg hxy)
    have hinv_mono : AntitoneOn (fun t ↦ (Θ' t)⁻¹) (Set.Icc A B) ∨
        MonotoneOn (fun t ↦ (Θ' t)⁻¹) (Set.Icc A B) :=
      hΘ'_mono.elim (fun hm ↦ Or.inl fun x hx y hy hxy ↦ hinv_le x hx y hy (hm hx hy hxy))
        (fun ha ↦ Or.inr fun x hx y hy hxy ↦ hinv_le y hy x hx (ha hx hy hxy))
    rcases hs with rfl | rfl
    · refine hinv_mono.imp (fun ha x hx y hy hxy ↦ ?_) (fun hm x hx y hy hxy ↦ ?_) <;>
        (rw [hφ_id x hx, hφ_id y hy]; simp only [one_mul]; first
          | linarith [mul_le_mul_of_nonneg_left (ha hx hy hxy) hk_pos.le]
          | linarith [mul_le_mul_of_nonneg_left (hm hx hy hxy) hk_pos.le])
    · refine hinv_mono.symm.imp (fun hm x hx y hy hxy ↦ ?_) (fun ha x hx y hy hxy ↦ ?_) <;>
        (rw [hφ_id x hx, hφ_id y hy]; simp only [neg_one_mul]; first
          | linarith [mul_le_mul_of_nonneg_left (hm hx hy hxy) hk_pos.le]
          | linarith [mul_le_mul_of_nonneg_left (ha hx hy hxy) hk_pos.le])
  have hrew : ∫ t in A..B, stdExp (s * (k : ℝ) * t) * ((g' t : ℂ) * stdExp (g t)) =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t in A..B, (φ t : ℂ) * (2 * Real.pi * Complex.I * (Θ' t : ℂ) * stdExp (Θ t)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hlt.le] at ht
    have hne : (Θ' t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΘ'_ne t ht)
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [mul_left_comm (stdExp (s * (k : ℝ) * t)), ← stdExp_add,
      show s * (k : ℝ) * t + g t = Θ t by dsimp only [Θ]; ring]
    dsimp only [φ]; push_cast; field_simp [hne, hpi]
  have hanti_step : ∀ (φ₁ : ℝ → ℝ) (Θ₁ Θ₁' : ℝ → ℝ),
      (∀ t ∈ Set.Icc A B, HasDerivAt Θ₁ (Θ₁' t) t) → MonotoneOn Θ₁' (Set.Icc A B) →
      (∀ t ∈ Set.Icc A B, |Θ₁' t| ≤ M + k) → AntitoneOn φ₁ (Set.Icc A B) →
      (∀ t ∈ Set.Icc A B, |φ₁ t| ≤ M / ((k : ℝ) - M)) →
      ‖∫ t in A..B, (φ₁ t : ℂ) * (2 * Real.pi * Complex.I * (Θ₁' t : ℂ) * stdExp (Θ₁ t))‖ ≤
        2 * (2 * M / ((k : ℝ) - M)) := fun φ₁ Θ₁ Θ₁' h1 h2 h3 h4 h5 ↦
    norm_integral_antitone_mul_deriv_stdExp_le hlt h1 h2 h3 h4 (by
      linarith [h5 A ⟨le_rfl, hlt.le⟩, h5 B ⟨hlt.le, le_rfl⟩, le_abs_self (φ₁ A),
        neg_le_abs (φ₁ B), sub_eq_add_neg (φ₁ A) (φ₁ B),
        show 2 * (2 * M / ((k : ℝ) - M)) = 4 * (M / ((k : ℝ) - M)) by ring])
  have hmono_case : ∀ (Θ₁ Θ₁' : ℝ → ℝ),
      (∀ t ∈ Set.Icc A B, HasDerivAt Θ₁ (Θ₁' t) t) → MonotoneOn Θ₁' (Set.Icc A B) →
      (∀ t ∈ Set.Icc A B, |Θ₁' t| ≤ M + k) →
      ‖∫ t in A..B, (φ t : ℂ) * (2 * Real.pi * Complex.I * (Θ₁' t : ℂ) * stdExp (Θ₁ t))‖ ≤
        2 * (2 * M / ((k : ℝ) - M)) := fun Θ₁ Θ₁' h1 h2 h3 ↦ hφ_mono.elim
    (fun hφm ↦ by
      rw [← norm_neg, ← intervalIntegral.integral_neg]
      convert hanti_step (fun t ↦ -φ t) Θ₁ Θ₁' h1 h2 h3
        (fun _ hx _ hy hxy ↦ neg_le_neg (hφm hx hy hxy))
        (fun t ht ↦ by simpa only [abs_neg] using hφ_le t ht) using 2
      refine intervalIntegral.integral_congr fun t _ ↦ ?_; push_cast; ring)
    (fun hφa ↦ hanti_step φ Θ₁ Θ₁' h1 h2 h3 hφa hφ_le)
  have hΘ'_bdd : ∀ t ∈ Set.Icc A B, |Θ' t| ≤ M + k := fun t ht ↦ (abs_add_le _ _).trans
    (by rw [abs_mul, hs_abs, one_mul, abs_of_pos hk_pos]; linarith [hM t ht])
  rw [hrew, norm_mul, norm_twoPiI_inv]
  refine (mul_le_mul_of_nonneg_left (hΘ'_mono.elim (fun hΘm ↦ hmono_case Θ Θ' hΘ hΘm hΘ'_bdd)
    (fun hΘa ↦ ?_)) (by positivity)).trans ?_
  · rw [← norm_star, ← intervalIntegral_star, show ∫ t in A..B,
        star ((φ t : ℂ) * (2 * Real.pi * Complex.I * (Θ' t : ℂ) * stdExp (Θ t))) =
        ∫ t in A..B, (φ t : ℂ) * (2 * Real.pi * Complex.I * ((-Θ' t : ℝ) : ℂ) * stdExp (-Θ t))
      from intervalIntegral.integral_congr fun t _ ↦ by
        simp only [star_mul, star_ofNat, Complex.star_def, Complex.ofReal_neg,
          Complex.conj_ofReal, Complex.conj_I, ← star_stdExp]; ring]
    exact hmono_case (fun x ↦ -Θ x) (fun x ↦ -Θ' x) (fun t ht ↦ (hΘ t ht).neg)
      (fun _ hx _ hy hxy ↦ neg_le_neg (hΘa hx hy hxy))
      (fun t ht ↦ by simpa only [abs_neg] using hΘ'_bdd t ht)
  · have hpos : 0 ≤ M / ((k : ℝ) - M) := by positivity
    linarith [twoPi_inv_mul_two_le (show 0 ≤ 2 * M / ((k : ℝ) - M) by positivity),
      show (2 * M / ((k : ℝ) - M)) / 2 = M / ((k : ℝ) - M) by ring,
      show 2 * M / ((k : ℝ) - M) = 2 * (M / ((k : ℝ) - M)) by ring]

private noncomputable def bernoulliFourierSum (N : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc (-N : ℤ) N, bernoulliFourierCoeff 1 m * stdExp ((m : ℝ) * t)

private lemma norm_bernoulli_sub_fourier_le (N : ℕ) (t : ℝ) :
    ‖(Asymptotics.periodicBernoulli 1 t : ℂ) - bernoulliFourierSum N t‖ ≤
      1 + ∑ m ∈ Finset.Icc (-N : ℤ) N, ‖bernoulliFourierCoeff 1 m‖ := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans_eq
    (Finset.sum_congr rfl fun m _ ↦ by rw [norm_mul, norm_stdExp, mul_one])))
  rw [Complex.norm_real, Real.norm_eq_abs]; linarith [Asymptotics.abs_periodicBernoulli_one_le t]

private lemma intervalIntegrable_bernoulli_sub_fourier (a b : ℝ) (N : ℕ) :
    IntervalIntegrable (fun t ↦ (Asymptotics.periodicBernoulli 1 t : ℂ) -
      bernoulliFourierSum N t) volume a b :=
  (intervalIntegrable_const (c := 1 + ∑ m ∈ Finset.Icc (-N : ℤ) N,
    ‖bernoulliFourierCoeff 1 m‖)).mono_fun'
    (((Complex.continuous_ofReal.measurable.comp
      (Asymptotics.measurable_periodicBernoulli 1)).aestronglyMeasurable).sub
      (Finset.aestronglyMeasurable_fun_sum _ fun m _ ↦
        (by fun_prop : Continuous fun t : ℝ ↦
          bernoulliFourierCoeff 1 m * stdExp ((m : ℝ) * t)).aestronglyMeasurable))
    (Filter.Eventually.of_forall (norm_bernoulli_sub_fourier_le N))

private lemma tendsto_integral_norm_periodicBernoulli_sub_fourier (A B : ℝ) (hA : 0 ≤ A)
    (hAB : A ≤ B) : Filter.Tendsto
      (fun N : ℕ ↦ ∫ t in A..B, ‖(Asymptotics.periodicBernoulli 1 t : ℂ) -
        bernoulliFourierSum N t‖) Filter.atTop (nhds 0) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let b₁ : UnitAddCircle → ℂ := AddCircle.liftIco 1 0 (fun x : ℝ ↦ (bernoulliFun 1 x : ℂ))
  have hb₁_memLp : MemLp b₁ 2 AddCircle.haarAddCircle :=
    MemLp.of_bound (((Complex.continuous_ofReal.comp (continuous_bernoulliFun 1)).measurable.comp
      measurable_subtype_coe).comp
      (AddCircle.measurableEquivIco 1 0).measurable).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun z ↦ by
        have hy := (AddCircle.equivIco 1 0 z).2
        dsimp only [b₁, AddCircle.liftIco, Set.domRestrict_apply, Function.comp_apply]
        rw [Complex.norm_real, Real.norm_eq_abs, bernoulliFun_one, abs_le]
        exact ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩)
  let fLp : Lp ℂ 2 AddCircle.haarAddCircle := hb₁_memLp.toLp b₁
  have htend_Lp : Filter.Tendsto (fun N : ℕ ↦
      ∑ m ∈ Finset.Icc (-N : ℤ) N, bernoulliFourierCoeff 1 m • fourierLp (T := (1 : ℝ)) 2 m)
      Filter.atTop (nhds fLp) := by
    have hcoeff : ∀ m : ℤ, fourierCoeff fLp m = bernoulliFourierCoeff 1 m := fun m ↦ by
      rw [fourierCoeff_congr_ae hb₁_memLp.coeFn_toLp, fourierCoeff_liftIco_eq]
      simp [bernoulliFourierCoeff]
    simpa only [Function.comp_def, hcoeff] using (hasSum_fourier_series_L2 fLp).comp
      (Filter.tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun N hN m hm ↦ by
        rw [Finset.mem_Icc]
        have := abs_le.mp (Int.abs_eq_natAbs m ▸ Int.ofNat_le.mpr ((Finset.le_sup hm).trans hN))
        omega⟩)
  have htend_unit : Filter.Tendsto
      (fun N : ℕ ↦ ∫ t in (0 : ℝ)..1, ‖(Asymptotics.periodicBernoulli 1 t : ℂ) -
        bernoulliFourierSum N t‖) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _)
      (fun N ↦ ?_) (tendsto_zero_iff_norm_tendsto_zero.mp (sub_self fLp ▸ htend_Lp.sub_const fLp))
    let S_N : Lp ℂ 2 AddCircle.haarAddCircle :=
      ∑ m ∈ Finset.Icc (-N : ℤ) N, bernoulliFourierCoeff 1 m • fourierLp (T := (1 : ℝ)) 2 m
    let gN : UnitAddCircle → ℂ := fun z ↦
      ∑ m ∈ Finset.Icc (-N : ℤ) N, bernoulliFourierCoeff 1 m * fourier m z
    have hcongr_unit : ∫ t in (0 : ℝ)..1, ‖(Asymptotics.periodicBernoulli 1 t : ℂ) -
        bernoulliFourierSum N t‖ =
        ∫ z : UnitAddCircle, ‖gN z - b₁ z‖ ∂AddCircle.haarAddCircle := by
      rw [AddCircle.integral_haarAddCircle (T := (1 : ℝ)), inv_one, one_smul,
        ← AddCircle.intervalIntegral_preimage 1 0 (fun z ↦ ‖gN z - b₁ z‖), zero_add]
      refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht ↦ ?_
      dsimp only [b₁, gN, bernoulliFourierSum]
      rw [AddCircle.liftIco_coe_apply (Set.Ioo_subset_Ico_self (by simpa using ht)),
        bernoulliFun_one, Asymptotics.periodicBernoulli_one_eq,
        Int.fract_eq_self.mpr ⟨ht.1.le, ht.2⟩, norm_sub_rev]
      congr 2; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [fourier_coe_apply, stdExp_def]; congr 1; push_cast; simp only [div_one]; ring_nf
    have hae_eq : (⇑S_N - ⇑fLp) =ᵐ[AddCircle.haarAddCircle] gN - b₁ := by
      have hsum_coe : ∀ s : Finset ℤ,
          (⇑(∑ m ∈ s, bernoulliFourierCoeff 1 m • fourierLp (T := (1 : ℝ)) 2 m) :
            UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle]
            fun z ↦ ∑ m ∈ s, bernoulliFourierCoeff 1 m * fourier m z := by
        intro s; induction s using Finset.induction_on with
        | empty => filter_upwards [Lp.coeFn_zero ℂ 2 AddCircle.haarAddCircle] with z _; simp
        | @insert m s hm ih =>
          rw [Finset.sum_insert hm]
          filter_upwards [Lp.coeFn_add (bernoulliFourierCoeff 1 m • fourierLp (T := (1 : ℝ)) 2 m)
            (∑ i ∈ s, bernoulliFourierCoeff 1 i • fourierLp (T := (1 : ℝ)) 2 i),
            Lp.coeFn_smul (bernoulliFourierCoeff 1 m) (fourierLp (T := (1 : ℝ)) 2 m),
            coeFn_fourierLp (T := (1 : ℝ)) 2 m, ih] with z hz1 hz2 hz3 hz4
          rw [hz1, Pi.add_apply, hz2, Pi.smul_apply, smul_eq_mul, hz3, hz4, Finset.sum_insert hm]
      exact (hsum_coe _).sub hb₁_memLp.coeFn_toLp
    have hdiff_memLp : MemLp (gN - b₁) 2 AddCircle.haarAddCircle :=
      (Lp.memLp (S_N - fLp)).ae_eq ((Lp.coeFn_sub S_N fLp).trans hae_eq)
    simp only [← Pi.sub_apply] at hcongr_unit
    rw [hcongr_unit, Lp.norm_def, eLpNorm_congr_ae ((Lp.coeFn_sub S_N fLp).trans hae_eq),
      integral_norm_eq_lintegral_eNorm (MemLp.aestronglyMeasurable hdiff_memLp),
      ← eLpNorm_one_eq_lintegral_eNorm (MemLp.aestronglyMeasurable hdiff_memLp)]
    exact ENNReal.toReal_mono hdiff_memLp.ne
      (MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  refine squeeze_zero (fun _ ↦ integral_nonneg hAB fun _ _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (by simpa only [mul_zero] using htend_unit.const_mul ((⌈B⌉₊ : ℕ) : ℝ))
  let H : ℝ → ℝ := fun t ↦ ‖(Asymptotics.periodicBernoulli 1 t : ℂ) - bernoulliFourierSum N t‖
  have hH_int : ∀ a b : ℝ, IntervalIntegrable H volume a b :=
    fun a b ↦ IntervalIntegrable.norm (intervalIntegrable_bernoulli_sub_fourier a b N)
  have hshift : ∀ j : ℕ, ∫ t in (j : ℝ)..((j + 1 : ℕ) : ℝ), H t = ∫ t in (0 : ℝ)..1, H t :=
    fun j ↦ by
      rw [show (j : ℝ) = 0 + (j : ℝ) by ring,
        show ((j + 1 : ℕ) : ℝ) = 1 + (j : ℝ) by push_cast; ring,
        ← intervalIntegral.integral_comp_add_right H (j : ℝ)]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [H, bernoulliFourierSum]
      congr 2
      · rw [← Int.cast_natCast j, Asymptotics.periodicBernoulli_add_intCast]
      · exact Finset.sum_congr rfl fun m _ ↦ by
          rw [show (m : ℝ) * (t + (j : ℝ)) = (m : ℝ) * t + ((m * (j : ℤ) : ℤ) : ℝ) by
            push_cast; ring, stdExp_add_intCast]
  exact (intervalIntegral.integral_mono_interval hA hAB (Nat.le_ceil B)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (hH_int 0 ((⌈B⌉₊ : ℕ) : ℝ))).trans_eq
    (by rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) from Nat.cast_zero.symm,
          ← sum_integral_adjacent_intervals fun j _ ↦ hH_int _ _,
          Finset.sum_congr rfl fun j _ ↦ hshift j, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, Nat.cast_zero])

private noncomputable def fourierPairKernel (k : ℕ) (t : ℝ) : ℂ :=
  (k : ℂ)⁻¹ * stdExp (-(k : ℝ) * t) + (-(k : ℂ))⁻¹ * stdExp ((k : ℝ) * t)

private lemma intervalIntegrable_fourierPairKernel_mul {A B : ℝ} (hAB : A ≤ B) {g g' g'' : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc A B, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc A B, HasDerivAt g' (g'' t) t) (k : ℕ) :
    IntervalIntegrable
      (fun t ↦ fourierPairKernel k t * ((g' t : ℂ) * stdExp (g t))) volume A B :=
  (IntervalIntegrable.add (intervalIntegrable_exp_mul_rhs hAB hg hg' (k : ℂ)⁻¹ (-(k : ℝ)))
    (intervalIntegrable_exp_mul_rhs hAB hg hg' (-(k : ℂ))⁻¹ (k : ℝ))).congr_ae
    (Filter.Eventually.of_forall fun t ↦ by dsimp only [fourierPairKernel]; ring)

private lemma norm_sum_tail_stdExp_mul_deriv_le {A B M : ℝ} (hAB : A ≤ B) {g g' g'' : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc A B, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc A B, HasDerivAt g' (g'' t) t)
    (hmono : MonotoneOn g' (Set.Icc A B) ∨ AntitoneOn g' (Set.Icc A B))
    (hM0 : 0 ≤ M) (hM : ∀ t ∈ Set.Icc A B, |g' t| ≤ M)
    {K N : ℕ} (hMK : M < (K : ℝ)) (hK_le : (K : ℝ) ≤ M + 1) :
    ‖∑ k ∈ Finset.Ioc K N, ∫ t in A..B, fourierPairKernel k t * ((g' t : ℂ) * stdExp (g t))‖ ≤
      4 + 4 * Real.log (M + 2) := by
  have hterm_le : ∀ k ∈ Finset.Ioc K N,
      ‖∫ t in A..B, fourierPairKernel k t * ((g' t : ℂ) * stdExp (g t))‖ ≤
        4 * (((k - K : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) := fun k hk ↦ by
    rw [Finset.mem_Ioc] at hk
    have hKk : (K : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hk.1
    have hk_gt : M < (k : ℝ) := lt_trans hMK hKk
    have hk_pos : (0 : ℝ) < k := lt_of_le_of_lt hM0 hk_gt
    have hint_split : ∫ t in A..B, fourierPairKernel k t * ((g' t : ℂ) * stdExp (g t)) =
        (k : ℂ)⁻¹ * (∫ t in A..B, stdExp ((-1 : ℝ) * (k : ℝ) * t) *
          ((g' t : ℂ) * stdExp (g t))) +
        (-(k : ℂ))⁻¹ * (∫ t in A..B, stdExp ((1 : ℝ) * (k : ℝ) * t) *
          ((g' t : ℂ) * stdExp (g t))) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add
          ((intervalIntegrable_exp_mul_rhs hAB hg hg' (k : ℂ)⁻¹ (-(k : ℝ))).congr_ae
            (Filter.Eventually.of_forall fun t ↦ by simp only [neg_mul, one_mul]; ring))
          ((intervalIntegrable_exp_mul_rhs hAB hg hg' (-(k : ℂ))⁻¹ (k : ℝ)).congr_ae
            (Filter.Eventually.of_forall fun t ↦ by simp only [one_mul]; ring))]
      exact intervalIntegral.integral_congr fun t _ ↦ by
        dsimp only [fourierPairKernel]; simp only [neg_mul, one_mul]; ring
    rw [hint_split]
    have hb_neg := norm_integral_stdExp_mul_deriv_le hAB hg hmono hM0 hM hk_gt (Or.inr rfl)
    have hb_pos := norm_integral_stdExp_mul_deriv_le hAB hg hmono hM0 hM hk_gt (Or.inl rfl)
    have hdiv : M / ((k : ℝ) * ((k : ℝ) - M)) ≤ (((k - K : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) :=
      (div_le_div₀ (by positivity) hMK.le (mul_pos hk_pos (sub_pos.mpr hKk))
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hMK.le _) hk_pos.le)).trans_eq (by
        rw [Nat.cast_sub hk.1.le]; field_simp [hk_pos.ne', (sub_pos.mpr hKk).ne']; ring)
    refine ((norm_add_le _ _).trans ?_).trans
      (mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 4))
    rw [norm_mul, norm_inv, Complex.norm_natCast, norm_mul, norm_inv, norm_neg,
      Complex.norm_natCast]
    linarith [mul_le_mul_of_nonneg_left hb_neg (inv_nonneg.mpr hk_pos.le),
      mul_le_mul_of_nonneg_left hb_pos (inv_nonneg.mpr hk_pos.le),
      show (k : ℝ)⁻¹ * (2 * M / ((k : ℝ) - M)) + (k : ℝ)⁻¹ * (2 * M / ((k : ℝ) - M)) =
        4 * (M / ((k : ℝ) * ((k : ℝ) - M))) by
        field_simp [hk_pos.ne', (show (k : ℝ) - M ≠ 0 by linarith)]; ring]
  let L : ℕ := N - K; let f : ℕ → ℝ := fun j ↦ ((j + 1 : ℕ) : ℝ)⁻¹
  have hsum_tel :
      ∑ k ∈ Finset.Ioc K N, (((k - K : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) ≤ (harmonic K : ℝ) := by
    rw [show Finset.Ioc K N = (Finset.range L).image (fun j ↦ K + j + 1) by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]; dsimp only [L]
          exact ⟨fun h ↦ ⟨k - K - 1, by omega, by omega⟩, fun ⟨j, hj, hjk⟩ ↦ by omega⟩,
      Finset.sum_image (fun a _ b _ h ↦ by omega), Finset.sum_congr rfl fun j _ ↦ by
        rw [(by omega : K + j + 1 - K = j + 1), (by omega : K + j + 1 = K + j + 1)],
      Finset.sum_sub_distrib, harmonic_eq_sum_Icc, Rat.cast_sum,
      show Finset.Icc 1 K = (Finset.range K).image (fun j ↦ j + 1) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun h ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, hjk⟩ ↦ by omega⟩,
      Finset.sum_image (fun a _ b _ h ↦ by omega)]
    simp only [Rat.cast_inv, Rat.cast_natCast]
    change (∑ j ∈ Finset.range L, f j) - ∑ j ∈ Finset.range L, f (K + j) ≤
      ∑ j ∈ Finset.range K, f j
    have hsplit1 : (∑ j ∈ Finset.range (L + K), f j) =
        (∑ j ∈ Finset.range K, f j) + ∑ j ∈ Finset.range L, f (K + j) :=
      (show L + K = K + L by omega) ▸ Finset.sum_range_add f K L
    linarith [Finset.sum_range_add f L K,
      Finset.sum_nonneg (s := Finset.range K) (fun j _ ↦ by dsimp only [f]; positivity :
        ∀ j ∈ Finset.range K, 0 ≤ f (L + j))]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm_le)).trans ?_
  rw [← Finset.mul_sum]
  have hlogK : (harmonic K : ℝ) ≤ 1 + Real.log (M + 2) := (harmonic_le_one_add_log K).trans
    (by have := Real.log_le_log (by linarith : (0 : ℝ) < K) (by linarith : (K : ℝ) ≤ M + 2)
        linarith)
  linarith [mul_le_mul_of_nonneg_left hlogK (by norm_num : (0 : ℝ) ≤ 4)]

private lemma sum_Icc_neg_self_eq {K N : ℕ} (hKN : K ≤ N) (F : ℤ → ℂ) :
    ∑ m ∈ Finset.Icc (-N : ℤ) N, F m =
      F 0 + (∑ k ∈ Finset.Icc 1 K, (F k + F (-k))) +
        ∑ k ∈ Finset.Ioc K N, (F k + F (-k)) := by
  have hpair : ∀ (S : Finset ℕ), (∀ k ∈ S, k ≠ 0) →
      ∑ m ∈ S.biUnion (fun k ↦ {(k : ℤ), -(k : ℤ)}), F m =
        ∑ k ∈ S, (F k + F (-k)) := fun S hS0 ↦ by
    rw [Finset.sum_biUnion fun k₁ hk₁ k₂ hk₂ hne ↦ by
      simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
      have := hS0 k₁ hk₁; have := hS0 k₂ hk₂; omega]
    exact Finset.sum_congr rfl fun k hk ↦ Finset.sum_pair (by have := hS0 k hk; omega)
  rw [show Finset.Icc (-N : ℤ) N =
        insert 0 ((Finset.Icc 1 K).biUnion (fun k ↦ {(k : ℤ), -(k : ℤ)})
          ∪ (Finset.Ioc K N).biUnion (fun k ↦ {(k : ℤ), -(k : ℤ)})) by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_singleton, Finset.mem_Ioc]
      rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
        refine ⟨fun h ↦ Or.inr (if hnK : n ≤ K then
            Or.inl ⟨n, ⟨by omega, hnK⟩, Or.inr (by omega)⟩
          else Or.inr ⟨n, ⟨by omega, by omega⟩, Or.inr (by omega)⟩), fun h ↦ by omega⟩
      · simp
      · lift m to ℕ using hm_pos.le
        refine ⟨fun h ↦ Or.inr (if hmK : m ≤ K then
            Or.inl ⟨m, ⟨by omega, hmK⟩, Or.inl rfl⟩
          else Or.inr ⟨m, ⟨by omega, by omega⟩, Or.inl rfl⟩), fun h ↦ by omega⟩,
    Finset.sum_insert (by simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_union (Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ by
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_insert,
        Finset.mem_singleton] at hm₁ hm₂
      rcases hm₁ with ⟨k₁, hk₁, rfl | rfl⟩ <;> rcases hm₂ with ⟨k₂, hk₂, h | h⟩ <;> omega),
    hpair _ (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega),
    hpair _ (fun k hk ↦ by rw [Finset.mem_Ioc] at hk; omega), add_assoc]

private lemma integral_stdExp_sub_nat_add_neg_eq {A B : ℝ} (hAB : A ≤ B) {g g' g'' : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc A B, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc A B, HasDerivAt g' (g'' t) t) {k : ℕ} (hk : k ≠ 0) :
    (∫ t in A..B, stdExp (g t - (k : ℝ) * t)) + ∫ t in A..B, stdExp (g t - -(k : ℝ) * t) =
      stdExp (g B) * ((stdExp (-(k : ℝ) * B) - stdExp ((k : ℝ) * B)) /
        (-2 * Real.pi * Complex.I * k)) -
      stdExp (g A) * ((stdExp (-(k : ℝ) * A) - stdExp ((k : ℝ) * A)) /
        (-2 * Real.pi * Complex.I * k)) +
      ∫ t in A..B, fourierPairKernel k t * ((g' t : ℂ) * stdExp (g t)) := by
  have h1 := integral_stdExp_sub_mul_eq hAB hg hg' (by omega : (k : ℤ) ≠ 0)
  have h2 := integral_stdExp_sub_mul_eq hAB hg hg' (by omega : -(k : ℤ) ≠ 0)
  have hk_c : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hpi : (-2 * (Real.pi : ℂ) * Complex.I * k) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero, hk_c]
  have hpi2 : (-2 * (Real.pi : ℂ) * Complex.I * -(k : ℂ)) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero, hk_c]
  simp only [Int.cast_natCast, Int.cast_neg, neg_neg] at h1 h2 ⊢
  rw [h1, h2,
    show ∀ a b c d : ℂ, (a + b) + (c + d) = (a + c) + (b + d) from fun _ _ _ _ ↦ by ring,
    ← intervalIntegral.integral_add
      (intervalIntegrable_exp_mul_rhs hAB hg hg' (k : ℂ)⁻¹ (-(k : ℝ)))
      (intervalIntegrable_exp_mul_rhs hAB hg hg' (-(k : ℂ))⁻¹ (k : ℝ))]
  congr 1
  · simp only [sub_eq_add_neg, neg_neg, stdExp_add, neg_mul]; field_simp [hpi, hpi2, hk_c]; ring
  · exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [fourierPairKernel]; ring

/-- Logarithmic truncated Poisson summation bound: for $0 \le A \le B$, $g \in C^2([A, B])$ with
monotone $g'$ satisfying $|g'(t)| \le M$ on $[A, B]$ ($M \ge 0$), and $K = \lfloor M \rfloor + 1$,
$\bigl|\sum_{\lfloor A \rfloor < x \le \lfloor B \rfloor} e(g(x)) -
\sum_{m = -K}^{K} \int_A^B e(g(t) - mt)\,dt\bigr| \le 10 + 4 \log(M + 2)$. -/
theorem norm_sum_Ioc_stdExp_sub_sum_integral_le_log {A B M : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B)
    {g g' g'' : ℝ → ℝ} (hg : ∀ t ∈ Set.Icc A B, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc A B, HasDerivAt g' (g'' t) t)
    (hmono : MonotoneOn g' (Set.Icc A B) ∨ AntitoneOn g' (Set.Icc A B))
    (hM0 : 0 ≤ M) (hM : ∀ t ∈ Set.Icc A B, |g' t| ≤ M) :
    ‖(∑ x ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, stdExp (g x)) -
        ∑ m ∈ Finset.Icc (-(⌊M⌋₊ + 1 : ℤ)) (⌊M⌋₊ + 1 : ℤ),
          ∫ t in A..B, stdExp (g t - (m : ℝ) * t)‖ ≤ 10 + 4 * Real.log (M + 2) := by
  let K : ℕ := ⌊M⌋₊ + 1
  have hsum_term_int : ∀ S : Finset ℕ, IntervalIntegrable
      (fun t ↦ ∑ k ∈ S, fourierPairKernel k t * ((g' t : ℂ) * stdExp (g t))) volume A B :=
    fun S ↦ Finset.induction_on S (by simp) fun k s hk ih ↦ by
      simpa only [Finset.sum_insert hk] using
        IntervalIntegrable.add (intervalIntegrable_fourierPairKernel_mul hAB hg hg' k) ih
  have hsum_K : ∑ m ∈ Finset.Icc (-(⌊M⌋₊ + 1 : ℤ)) (⌊M⌋₊ + 1 : ℤ),
      ∫ t in A..B, stdExp (g t - (m : ℝ) * t) =
      (∫ t in A..B, stdExp (g t)) + ∑ k ∈ Finset.Icc 1 K,
        (stdExp (g B) * ((stdExp (-(k : ℝ) * B) - stdExp ((k : ℝ) * B)) /
          (-2 * Real.pi * Complex.I * k)) -
        stdExp (g A) * ((stdExp (-(k : ℝ) * A) - stdExp ((k : ℝ) * A)) /
          (-2 * Real.pi * Complex.I * k)) +
        ∫ t in A..B, fourierPairKernel k t * ((g' t : ℂ) * stdExp (g t))) := by
    change ∑ m ∈ Finset.Icc (-K : ℤ) K, ∫ t in A..B, stdExp (g t - (m : ℝ) * t) = _
    rw [sum_Icc_neg_self_eq le_rfl, Finset.Ioc_self, Finset.sum_empty, add_zero]
    simp only [Int.cast_zero, zero_mul, sub_zero, Int.cast_natCast, Int.cast_neg]
    exact congrArg _ (Finset.sum_congr rfl fun k hk ↦
      integral_stdExp_sub_nat_add_neg_eq hAB hg hg' (by rw [Finset.mem_Icc] at hk; omega))
  let bdryTerm : ℝ → ℂ := fun X ↦ stdExp (g X) * ∑ k ∈ Finset.Icc 1 K,
    (stdExp (-(k : ℝ) * X) - stdExp ((k : ℝ) * X)) / (-2 * Real.pi * Complex.I * k)
  let bA : ℂ := (Asymptotics.periodicBernoulli 1 A : ℂ) * stdExp (g A)
  let bB : ℂ := (Asymptotics.periodicBernoulli 1 B : ℂ) * stdExp (g B)
  let B_err : ℂ := -bB + bA - bdryTerm B + bdryTerm A
  have hB_err_norm : ‖B_err‖ ≤ 5 := by
    have hbdry : ∀ X : ℝ, ‖bdryTerm X‖ ≤ 2 := fun X ↦ by
      dsimp only [bdryTerm]; rw [norm_mul, norm_stdExp, one_mul]
      exact norm_sum_stdExp_bdry_le K X
    have ht1 : ‖-bB + bA‖ ≤ 1 := (norm_add_le _ _).trans (by
      dsimp only [bA, bB]
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_stdExp, mul_one]
      linarith [Asymptotics.abs_periodicBernoulli_one_le B,
        Asymptotics.abs_periodicBernoulli_one_le A])
    dsimp only [B_err]; linarith [norm_add_le (-bB + bA - bdryTerm B) (bdryTerm A),
      norm_sub_le (-bB + bA) (bdryTerm B), hbdry B, hbdry A]
  have hcont_g' : AEStronglyMeasurable (fun t ↦ (g' t : ℂ) * stdExp (g t))
      (volume.restrict (Set.uIoc A B)) :=
    ((continuousOn_deriv_mul_stdExp hg hg').aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono (Set.uIoc_of_le hAB ▸ Set.Ioc_subset_Icc_self) le_rfl)
  have hint_B1 : IntervalIntegrable (fun t ↦ (Asymptotics.periodicBernoulli 1 t : ℂ) *
      (2 * Real.pi * Complex.I * (g' t : ℂ) * stdExp (g t))) volume A B := by
    refine (intervalIntegrable_const (c := 2 * Real.pi * M)).mono_fun'
      (((Complex.continuous_ofReal.measurable.comp
        (Asymptotics.measurable_periodicBernoulli 1)).aestronglyMeasurable).mul
        (((aestronglyMeasurable_const
          (b := 2 * (Real.pi : ℂ) * Complex.I)).mul hcont_g').congr
          (Filter.Eventually.of_forall fun t ↦ by
            change (2 * (Real.pi : ℂ) * Complex.I) * ((g' t : ℂ) * stdExp (g t)) = _; ring))) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht; rw [Set.uIoc_of_le hAB] at ht
    rw [norm_mul, norm_mul, norm_mul, norm_twoPiI, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs, norm_stdExp, mul_one]
    exact (mul_le_mul ((Asymptotics.abs_periodicBernoulli_one_le t).trans (by norm_num))
      (mul_le_mul_of_nonneg_left (hM t ⟨ht.1.le, ht.2⟩) (by positivity))
      (by positivity) zero_le_one).trans_eq (one_mul _)
  rw [show (∑ x ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, stdExp (g x)) -
        ∑ m ∈ Finset.Icc (-(⌊M⌋₊ + 1 : ℤ)) (⌊M⌋₊ + 1 : ℤ),
          ∫ t in A..B, stdExp (g t - (m : ℝ) * t) =
      B_err + ∫ t in A..B,
        (2 * Real.pi * Complex.I * (Asymptotics.periodicBernoulli 1 t : ℂ) -
          ∑ k ∈ Finset.Icc 1 K, fourierPairKernel k t) * ((g' t : ℂ) * stdExp (g t)) by
    rw [hsum_K, ← sub_sub, sum_Ioc_stdExp_sub_integral_eq hA hAB hg hg',
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← intervalIntegral.integral_finsetSum fun k _ ↦
        intervalIntegrable_fourierPairKernel_mul hAB hg hg' k,
      show ∀ a b c d : ℂ, (a + b) - (c + d) = (a - c) + (b - d) from fun _ _ _ _ ↦ by ring,
      ← intervalIntegral.integral_sub hint_B1 (hsum_term_int (Finset.Icc 1 K))]
    congr 1; · dsimp only [B_err, bA, bB, bdryTerm]; ring
    · exact intervalIntegral.integral_congr fun t _ ↦ by rw [← Finset.sum_mul]; ring]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have htend_M : Filter.Tendsto (fun N : ℕ ↦ (2 * Real.pi * M) *
      ∫ t in A..B, ‖(Asymptotics.periodicBernoulli 1 t : ℂ) - bernoulliFourierSum N t‖)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_integral_norm_periodicBernoulli_sub_fourier A B hA hAB).const_mul (2 * Real.pi * M)
  obtain ⟨N, hN_eps, hKN⟩ :=
    ((htend_M.eventually (Iio_mem_nhds hε)).and (Filter.eventually_ge_atTop K)).exists
  have hfourier_decomp : ∀ t : ℝ, 2 * Real.pi * Complex.I * bernoulliFourierSum N t =
      (∑ k ∈ Finset.Icc 1 K, fourierPairKernel k t) +
        ∑ k ∈ Finset.Ioc K N, fourierPairKernel k t := fun t ↦ by
    have hcoeff_id : ∀ m : ℤ, m ≠ 0 →
        2 * Real.pi * Complex.I * bernoulliFourierCoeff 1 m = -(m : ℂ)⁻¹ := fun m hm ↦ by
      rw [bernoulliFourierCoeff_eq one_ne_zero m]
      have hm_c : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      simp only [Nat.factorial_one, Nat.cast_one, pow_one]; field_simp [hpi, hm_c]
    dsimp only [bernoulliFourierSum]
    rw [sum_Icc_neg_self_eq hKN, bernoulliFourierCoeff_zero one_ne_zero, zero_mul, zero_add,
      mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun k hk ↦ ?_ <;>
      [rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ioc] at hk] <;>
      (dsimp only [fourierPairKernel]
       rw [mul_add, ← mul_assoc, hcoeff_id k (by omega), ← mul_assoc, hcoeff_id (-k) (by omega)]
       simp only [Int.cast_natCast, Int.cast_neg, neg_neg, inv_neg]; ring)
  let E_N : ℝ → ℂ := fun t ↦ 2 * Real.pi * Complex.I *
    ((Asymptotics.periodicBernoulli 1 t : ℂ) - bernoulliFourierSum N t) *
    ((g' t : ℂ) * stdExp (g t))
  have hEN_int : IntervalIntegrable E_N volume A B :=
    (intervalIntegrable_const (c := 2 * Real.pi * (1 + ∑ m ∈ Finset.Icc (-N : ℤ) N,
      ‖bernoulliFourierCoeff 1 m‖) * M)).mono_fun'
      ((Set.uIoc_of_le hAB ▸ (IntervalIntegrable.const_mul
        (intervalIntegrable_bernoulli_sub_fourier A B N)
        (2 * (Real.pi : ℂ) * Complex.I)).1.aestronglyMeasurable).mul hcont_g')
      (by filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
          rw [Set.uIoc_of_le hAB] at ht; dsimp only [E_N]
          rw [norm_mul, norm_mul, norm_twoPiI, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            norm_stdExp, mul_one]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_bernoulli_sub_fourier_le N t)
            (by positivity)) (hM t ⟨ht.1.le, ht.2⟩) (abs_nonneg _) (by positivity))
  have hEN_norm : ‖∫ t in A..B, E_N t‖ ≤ ε :=
    (intervalIntegral.norm_integral_le_integral_norm hAB).trans ((by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hAB (IntervalIntegrable.norm hEN_int)
        (IntervalIntegrable.const_mul (IntervalIntegrable.norm
          (intervalIntegrable_bernoulli_sub_fourier A B N)) _) fun t ht ↦ ?_
      dsimp only [E_N]; rw [norm_mul, norm_mul, norm_twoPiI, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, norm_stdExp, mul_one]
      exact (mul_le_mul_of_nonneg_left (hM t ht) (by positivity)).trans_eq (by ring) :
      _ ≤ 2 * Real.pi * M *
        ∫ t in A..B, ‖(Asymptotics.periodicBernoulli 1 t : ℂ) - bernoulliFourierSum N t‖).trans
      hN_eps.le)
  rw [show ∫ t in A..B,
      (2 * Real.pi * Complex.I * (Asymptotics.periodicBernoulli 1 t : ℂ) -
        ∑ k ∈ Finset.Icc 1 K, fourierPairKernel k t) * ((g' t : ℂ) * stdExp (g t)) =
      (∫ t in A..B, E_N t) +
        ∑ k ∈ Finset.Ioc K N, ∫ t in A..B, fourierPairKernel k t * ((g' t : ℂ) * stdExp (g t)) by
    rw [← intervalIntegral.integral_finsetSum fun k _ ↦
        intervalIntegrable_fourierPairKernel_mul hAB hg hg' k,
      ← intervalIntegral.integral_add hEN_int (hsum_term_int (Finset.Ioc K N))]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      dsimp only [E_N]; rw [mul_sub, hfourier_decomp t, ← Finset.sum_mul]; ring]
  have htail_le := norm_sum_tail_stdExp_mul_deriv_le (K := K) (N := N) hAB hg hg' hmono hM0 hM
    (by dsimp only [K]; push_cast; exact Nat.lt_floor_add_one M)
    (by dsimp only [K]; have := Nat.floor_le hM0; push_cast; linarith)
  set T := ∑ k ∈ Finset.Ioc K N, ∫ t in A..B, fourierPairKernel k t * ((g' t : ℂ) * stdExp (g t))
  linarith [norm_add_le B_err ((∫ t in A..B, E_N t) + T), norm_add_le (∫ t in A..B, E_N t) T]

/-- Bounded-derivative truncated Poisson summation bound: for $0 \le A \le B$ and
$g \in C^2([A, B])$ with monotone $g'$ satisfying $|g'(t)| \le M$ on $[A, B]$ ($0 \le M \le 20$),
the truncated Poisson approximation with cutoff $K = \lfloor M \rfloor + 1$ has error at most
$30$. -/
theorem norm_sum_Ioc_stdExp_sub_sum_integral_le {A B M : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B)
    {g g' g'' : ℝ → ℝ} (hg : ∀ t ∈ Set.Icc A B, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc A B, HasDerivAt g' (g'' t) t)
    (hmono : MonotoneOn g' (Set.Icc A B) ∨ AntitoneOn g' (Set.Icc A B))
    (hM0 : 0 ≤ M) (hM : ∀ t ∈ Set.Icc A B, |g' t| ≤ M) (hM_le : M ≤ 20) :
    ‖(∑ x ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, stdExp (g x)) -
        ∑ m ∈ Finset.Icc (-(⌊M⌋₊ + 1 : ℤ)) (⌊M⌋₊ + 1 : ℤ),
          ∫ t in A..B, stdExp (g t - (m : ℝ) * t)‖ ≤ 30 := by
  have h1 : (2 : ℝ) ^ (5 : ℕ) ≤ Real.exp 1 ^ (5 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 5
  rw [← Real.exp_nat_mul] at h1; norm_num at h1
  linarith [norm_sum_Ioc_stdExp_sub_sum_integral_le_log hA hAB hg hg' hmono hM0 hM,
    (Real.log_le_iff_le_exp (by linarith : 0 < M + 2)).mpr (by linarith : M + 2 ≤ Real.exp 5)]

end Papers.arxiv_2409_16795
