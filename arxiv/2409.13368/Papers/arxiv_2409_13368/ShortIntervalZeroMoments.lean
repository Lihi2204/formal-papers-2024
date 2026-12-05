module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Thu Nguyen, "Goldbach representations
   with several primes", arXiv:2409.13368, https://arxiv.org/abs/2409.13368, DOI:
   https://doi.org/10.1016/j.jnt.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13368.ShortIntervalGallagher

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaExplicitFormula
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroCount
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Zero-Moment Estimates and Mean-Square Bounds for `ψ(u) - u`

This module formalizes half-integer zeta-zero moment bounds and mean-square error estimates for
Chebyshev's `ψ` function used in Thi Thu Nguyen, *Goldbach representations with several primes*
(`arXiv:2409.13368v1`, §2.3 & §4):

* `shortIntervalCenteredSum_eq_psi_sub`: comparison between `shortIntervalCenteredSum x h t` and
  `(ψ(u₂) - u₂) - (ψ(u₁) - u₁)` up to `O(1)`.
* `exists_sum_halfInt_cpow_sq_le`: discrete half-integer second-moment bound for Dirichlet
  polynomials over nontrivial zeros of `ζ`.
* `exists_psi_sub_self_le`, `exists_integral_psi_sub_self_dyadic_le`, and
  `exists_integral_psi_sub_self_le`: pointwise and `L²` bounds for `ψ(u) - u` in terms of the
  zero-free width `B₀`, together with `sq_le_three_sq_of_abs_sub_le_two`,
  `sum_Icc_unit_intervalIntegral`, `intervalIntegral_sq_le_sub_mul`, `sum_union_le_of_nonneg`,
  `sum_zetaZerosInBox_le_sum_floor_im`,
  `intervalIntegrable_psi_sub_self_sq`, `intervalIntegrable_psi_sub_self_max_sq`, and
  `intervalIntegrable_shortIntervalCenteredSum_sq`.

* **Source correspondence** (`arXiv:2409.13368v1`): §2.3 and §4 half-integer zero-moment and
  `ψ(u) - u` `L²` estimates supporting Lemma `\label{EX}`.
* **Source discrepancies**: None.

All statements are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open Complex ComplexConjugate Filter Finset MeasureTheory Metric Real Set Topology
open scoped BigOperators ArithmeticFunction

namespace Papers.arxiv_2409_13368

/-! ### 5. Short-interval variance of `ψ` and Lemma `\label{EX}` -/

lemma shortIntervalCenteredSum_eq_psi_sub {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (t : ℝ) :
    let u₁ : ℝ := min (max (t - h) 0) x
    let u₂ : ℝ := min (max t 0) x
    |shortIntervalCenteredSum x h t - ((Chebyshev.psi u₂ - u₂) - (Chebyshev.psi u₁ - u₁))| ≤ 2 := by
  dsimp only
  set u₁ : ℝ := min (max (t - h) 0) x; set u₂ : ℝ := min (max t 0) x
  have hu₁_nn : 0 ≤ u₁ := le_min (le_max_right _ _) hx
  have hu₂_nn : 0 ≤ u₂ := le_min (le_max_right _ _) hx
  have hu₁₂ : u₁ ≤ u₂ := min_le_min (max_le_max (by linarith) le_rfl) le_rfl
  have hfilt : (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ t - h < (n : ℝ) ∧ (n : ℝ) ≤ t) =
      Finset.Ioc ⌊u₁⌋₊ ⌊u₂⌋₊ := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hn1, hnx⟩, hlo, hhi⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      exact ⟨(Nat.floor_lt hu₁_nn).mpr ((min_le_left _ _).trans_lt (max_lt hlo hn_pos)),
        (Nat.le_floor_iff hu₂_nn).mpr
          (le_min (le_max_of_le_left hhi) ((Nat.le_floor_iff hx).mp hnx))⟩
    · rintro ⟨hlo, hhi⟩
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hnx : n ≤ ⌊x⌋₊ := hhi.trans (Nat.floor_mono (min_le_right _ _))
      have hnx' : (n : ℝ) ≤ x := (Nat.le_floor_iff hx).mp hnx
      have hu₁_lt : u₁ < (n : ℝ) := (Nat.floor_lt hu₁_nn).mp hlo
      have hmax1 : max (t - h) 0 < (n : ℝ) := by
        dsimp only [u₁] at hu₁_lt
        rcases lt_or_ge (max (t - h) 0) x with hlt | hge
        · rwa [min_eq_left hlt.le] at hu₁_lt
        · exfalso; rw [min_eq_right hge] at hu₁_lt; linarith
      have hn_le_max2 : (n : ℝ) ≤ max t 0 :=
        ((Nat.le_floor_iff hu₂_nn).mp hhi).trans (min_le_left _ _)
      have hn_le_t : (n : ℝ) ≤ t := by
        rcases le_or_gt t 0 with ht0 | htpos
        · rw [max_eq_right ht0] at hn_le_max2; linarith
        · rwa [max_eq_left htpos.le] at hn_le_max2
      exact ⟨⟨hn1, hnx⟩, (max_lt_iff.mp hmax1).1, hn_le_t⟩
  rw [shortIntervalCenteredSum_def, hfilt]
  have hpsi : ∑ n ∈ Finset.Ioc ⌊u₁⌋₊ ⌊u₂⌋₊, Λ n = Chebyshev.psi u₂ - Chebyshev.psi u₁ := by
    rw [Chebyshev.psi, Chebyshev.psi,
      ← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le ⌊u₁⌋₊) (Nat.floor_mono hu₁₂),
      Finset.sum_union (Finset.disjoint_left.mpr fun n hn1 hn2 ↦ by
        simp only [Finset.mem_Ioc] at hn1 hn2; omega)]
    ring
  have hsum : ∑ n ∈ Finset.Ioc ⌊u₁⌋₊ ⌊u₂⌋₊, vonMangoldtCentered n =
      (Chebyshev.psi u₂ - Chebyshev.psi u₁) - ((⌊u₂⌋₊ : ℝ) - (⌊u₁⌋₊ : ℝ)) := by
    simp only [vonMangoldtCentered_def, Finset.sum_sub_distrib, hpsi, Finset.sum_const,
      Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.cast_sub (Nat.floor_mono hu₁₂)]
  rw [hsum]
  have h1 := Nat.floor_le hu₁_nn; have h2 := Nat.lt_floor_add_one u₁
  have h3 := Nat.floor_le hu₂_nn; have h4 := Nat.lt_floor_add_one u₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma sq_le_three_sq_of_abs_sub_le_two {a b c : ℝ} (h : |a - (b - c)| ≤ 2) :
    a ^ 2 ≤ 3 * b ^ 2 + 3 * c ^ 2 + 12 := by
  have habs : |a| ≤ |b| + |c| + 2 := by
    have h1 := abs_sub_abs_le_abs_sub a (b - c)
    have h2 := abs_sub b c
    linarith
  have hsq : |a| ^ 2 ≤ 3 * |b| ^ 2 + 3 * |c| ^ 2 + 12 := by
    nlinarith [sq_nonneg (|b| - |c|), sq_nonneg (|b| + |c| - 4),
      abs_nonneg a, abs_nonneg b, abs_nonneg c]
  simpa only [sq_abs] using hsq

private lemma sum_Icc_inv_le_log_add_one (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (1 / (m : ℝ)) ≤ Real.log ((M : ℝ) + 1) + 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM1
  · simp
  have hpos_bd : ∀ N : ℕ, 1 ≤ N → ∑ m ∈ Finset.Icc 1 N, (1 / (m : ℝ)) ≤ Real.log (N : ℝ) + 1 := by
    intro N hN
    induction hN with
    | refl => simp
    | @step k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have h1 := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < ((k : ℝ) + 1) / (k : ℝ))
      rw [inv_div] at h1
      have h2 : 1 - (k : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by
        field_simp [hk_pos.ne', show (k : ℝ) + 1 ≠ 0 by positivity]; ring
      have h3 : Real.log (((k : ℝ) + 1) / (k : ℝ)) = Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) :=
        Real.log_div (by positivity) hk_pos.ne'
      push_cast at ih ⊢; linarith
  exact (hpos_bd M hM1).trans (by gcongr; linarith)

lemma sum_Icc_unit_intervalIntegral {f : ℝ → ℝ} {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (hf : ∀ k ∈ Finset.Icc M₁ M₂, IntervalIntegrable f MeasureTheory.volume (k : ℝ) ((k : ℝ) + 1)) :
    ∑ k ∈ Finset.Icc M₁ M₂, ∫ t in (k : ℝ)..((k : ℝ) + 1), f t =
      ∫ t in (M₁ : ℝ)..((M₂ : ℝ) + 1), f t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM
  have hleft_int : ∀ m : ℕ, (∀ k ∈ Finset.Icc M₁ (M₁ + m),
      IntervalIntegrable f MeasureTheory.volume (k : ℝ) ((k : ℝ) + 1)) →
      IntervalIntegrable f MeasureTheory.volume (M₁ : ℝ) (((M₁ + m : ℕ) : ℝ) + 1) := by
    intro m; induction m with
    | zero => intro hm; simpa using hm M₁ (Finset.left_mem_Icc.mpr le_rfl)
    | succ m' ihm =>
      intro hm
      have h1 := ihm fun k hk ↦ hm k (Finset.Icc_subset_Icc le_rfl (by omega) hk)
      have h2 := hm (M₁ + m' + 1) (Finset.right_mem_Icc.mpr (by omega))
      rw [show M₁ + (m' + 1) = (M₁ + m') + 1 by omega]
      have h2' : IntervalIntegrable f MeasureTheory.volume (((M₁ + m' : ℕ) : ℝ) + 1)
          (((M₁ + m' + 1 : ℕ) : ℝ) + 1) := by
        simpa [Nat.cast_add] using h2
      exact h1.trans h2'
  induction d with
  | zero => simp
  | succ m ih =>
    rw [show M₁ + (m + 1) = (M₁ + m) + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
    rw [ih (by omega) fun k hk ↦ hf k (Finset.Icc_subset_Icc le_rfl (by omega) hk)]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hleft_int m fun k hk ↦ hf k (Finset.Icc_subset_Icc le_rfl (by omega) hk))
      (by simpa [Nat.cast_add] using hf (M₁ + m + 1) (Finset.right_mem_Icc.mpr (by omega)))
    push_cast at hadj ⊢; linarith

lemma intervalIntegral_sq_le_sub_mul {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.uIcc a b)) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, f t ^ 2 := by
  set c := ∫ t in a..b, f t
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [c]
  · have hba : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    set μ := c / (b - a)
    have hnn : 0 ≤ ∫ t in a..b, (f t - μ) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hadd : ∫ t in a..b, ((f t ^ 2 - 2 * μ * f t) + μ ^ 2) =
        (∫ t in a..b, (f t ^ 2 - 2 * μ * f t)) + ∫ t in a..b, μ ^ 2 := intervalIntegral.integral_add
        ((hf.pow 2).sub (continuousOn_const.mul hf)).intervalIntegrable intervalIntegrable_const
    have hsub : ∫ t in a..b, (f t ^ 2 - 2 * μ * f t) =
        (∫ t in a..b, f t ^ 2) - ∫ t in a..b, 2 * μ * f t := intervalIntegral.integral_sub
        (hf.pow 2).intervalIntegrable (continuousOn_const.mul hf).intervalIntegrable
    have hcongr : ∫ t in a..b, (f t - μ) ^ 2 = ∫ t in a..b, ((f t ^ 2 - 2 * μ * f t) + μ ^ 2) :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hcongr, hadd, hsub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hnn
    have hμc : μ * (b - a) = c := div_mul_cancel₀ c hba
    change 0 ≤ ((∫ t in a..b, f t ^ 2) - 2 * μ * c) + (b - a) * μ ^ 2 at hnn
    nlinarith [sq_nonneg μ]

private lemma sum_halfInt_norm_sq_le_integral {Y δ : ℝ} {M₁ M₂ : ℕ}
    (hY : 4 ≤ Y) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hM₁ : Y / 2 ≤ (M₁ : ℝ)) (hM₁₂ : M₁ ≤ M₂)
    {G H : ℝ → ℂ} (hG_cont : ContinuousOn G (Set.Ioi 0)) (hH_cont : ContinuousOn H (Set.Ioi 0))
    (hGH : ∀ t : ℝ, 0 < t → HasDerivAt G (H t) t) :
    ∑ k ∈ Finset.Icc M₁ M₂, ‖G ((k : ℝ) + 1 / 2)‖ ^ 2 ≤
      (2 / δ) * (∫ s in (M₁ : ℝ)..((M₂ : ℝ) + 1), ‖G s‖ ^ 2) +
        (2 * δ) * (∫ t in (M₁ : ℝ)..((M₂ : ℝ) + 1), ‖H t‖ ^ 2) := by
  have hk_bound : ∀ k ∈ Finset.Icc M₁ M₂, ‖G ((k : ℝ) + 1 / 2)‖ ^ 2 ≤
        (2 / δ) * (∫ s in (k : ℝ)..((k : ℝ) + 1), ‖G s‖ ^ 2) +
          (2 * δ) * (∫ t in (k : ℝ)..((k : ℝ) + 1), ‖H t‖ ^ 2) := by
    intro k hk
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) :=
      (by linarith : (2 : ℝ) ≤ Y / 2).trans (hM₁.trans (by exact_mod_cast (Finset.mem_Icc.mp hk).1))
    set x_k : ℝ := (k : ℝ) + 1 / 2
    set a_k : ℝ := x_k - δ / 2; set b_k : ℝ := x_k + δ / 2
    have hsub_k : Set.uIcc (k : ℝ) ((k : ℝ) + 1) ⊆ Set.Ioi 0 := fun t ht ↦ by
      rw [Set.uIcc_of_le (le_add_of_nonneg_right zero_le_one), Set.mem_Icc] at ht
      rw [Set.mem_Ioi]; linarith [ht.1, hk_ge2]
    have hsub_ab : Set.uIcc a_k b_k ⊆ Set.Ioi 0 := fun t ht ↦ by
      rw [Set.uIcc_of_le (by dsimp only [a_k, b_k]; linarith), Set.mem_Icc] at ht
      rw [Set.mem_Ioi]; dsimp only [a_k, x_k] at ht; linarith [ht.1, hk_ge2]
    have hpt : ∀ s ∈ Set.uIcc a_k b_k,
        ‖G x_k‖ ^ 2 ≤ 2 * ‖G s‖ ^ 2 + (2 * δ) * ∫ t in a_k..b_k, ‖H t‖ ^ 2 := by
      intro s hs
      rw [Set.uIcc_of_le (by dsimp only [a_k, b_k]; linarith), Set.mem_Icc] at hs
      have hu_sub : Set.uIcc s x_k ⊆ Set.Ioi 0 := fun t ht ↦ by
        rw [Set.uIcc_eq_union, Set.mem_union, Set.mem_Icc, Set.mem_Icc] at ht
        rw [Set.mem_Ioi]
        rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp only [a_k, x_k] at hs h1 ⊢ <;> linarith [hs.1,
          hk_ge2]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hGH t (hu_sub ht)) (hH_cont.mono hu_sub).intervalIntegrable
      have hint_H : ‖∫ t in s..x_k, H t‖ ≤ ∫ t in a_k..b_k, ‖H t‖ := by
        have hmono : ∀ a' b' : ℝ, a_k ≤ a' → a' ≤ b' → b' ≤ b_k →
            ‖∫ t in a'..b', H t‖ ≤ ∫ t in a_k..b_k, ‖H t‖ := fun a' b' ha' hab' hb' ↦
          (intervalIntegral.norm_integral_le_integral_norm hab').trans
            (intervalIntegral.integral_mono_interval ha' hab' hb'
              (MeasureTheory.ae_of_all _ fun _ ↦ norm_nonneg _)
              (hH_cont.norm.mono hsub_ab).intervalIntegrable)
        rcases le_total s x_k with hle | hge
        · exact hmono s x_k hs.1 hle (by dsimp only [x_k, b_k]; linarith)
        · rw [intervalIntegral.integral_symm, norm_neg]
          exact hmono x_k s (by dsimp only [x_k, a_k]; linarith) hge hs.2
      have htri : ‖G x_k‖ ≤ ‖G s‖ + ∫ t in a_k..b_k, ‖H t‖ := by
        have heq : G x_k = G s + ∫ t in s..x_k, H t := eq_add_of_sub_eq' hftc.symm
        rw [heq]; exact (norm_add_le _ _).trans (by linarith)
      have hsq1 : ‖G x_k‖ ^ 2 ≤ 2 * ‖G s‖ ^ 2 + 2 * (∫ t in a_k..b_k, ‖H t‖) ^ 2 := by
        nlinarith [sq_nonneg (‖G s‖ - ∫ t in a_k..b_k, ‖H t‖),
          sq_nonneg (‖G s‖ + ∫ t in a_k..b_k, ‖H t‖), norm_nonneg (G x_k), norm_nonneg (G s),
          intervalIntegral.integral_nonneg (μ := MeasureTheory.volume)
            (by dsimp only [a_k, b_k]; linarith : a_k ≤ b_k) (fun x _ ↦ norm_nonneg (H x))]
      have hcs := intervalIntegral_sq_le_sub_mul (by dsimp only [a_k, b_k]; linarith)
        (hH_cont.norm.mono hsub_ab)
      have hba : b_k - a_k = δ := by dsimp only [a_k, b_k]; ring
      rw [hba] at hcs; linarith
    have hint_s : ∫ _ in a_k..b_k, ‖G x_k‖ ^ 2 ≤
        ∫ s in a_k..b_k, (2 * ‖G s‖ ^ 2 + (2 * δ) * ∫ t in a_k..b_k, ‖H t‖ ^ 2) :=
      intervalIntegral.integral_mono_on (by dsimp only [a_k, b_k]; linarith : a_k ≤ b_k)
        intervalIntegrable_const
        ((continuousOn_const.mul
          ((hG_cont.norm.mono hsub_ab).pow 2)).add continuousOn_const).intervalIntegrable
        fun s hs ↦ hpt s (Set.Icc_subset_uIcc hs)
    have hadd_s : ∫ s in a_k..b_k, (2 * ‖G s‖ ^ 2 + (2 * δ) * ∫ t in a_k..b_k, ‖H t‖ ^ 2) =
        (∫ s in a_k..b_k, 2 * ‖G s‖ ^ 2) +
          ∫ _ in a_k..b_k, ((2 * δ) * ∫ t in a_k..b_k, ‖H t‖ ^ 2) := intervalIntegral.integral_add
        (continuousOn_const.mul ((hG_cont.norm.mono hsub_ab).pow 2)).intervalIntegrable
        intervalIntegrable_const
    rw [intervalIntegral.integral_const, hadd_s,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hint_s
    have hba : b_k - a_k = δ := by dsimp only [a_k, b_k]; ring
    rw [hba, smul_eq_mul, smul_eq_mul] at hint_s
    have hG_mono : ∫ s in a_k..b_k, ‖G s‖ ^ 2 ≤ ∫ s in (k : ℝ)..((k : ℝ) + 1), ‖G s‖ ^ 2 :=
      intervalIntegral.integral_mono_interval (by dsimp only [a_k, x_k]; linarith)
        (by dsimp only [a_k, b_k]; linarith) (by dsimp only [b_k, x_k]; linarith)
        (MeasureTheory.ae_of_all _ fun _ ↦ sq_nonneg _)
        ((hG_cont.norm.mono hsub_k).pow 2).intervalIntegrable
    have hH_mono : ∫ t in a_k..b_k, ‖H t‖ ^ 2 ≤ ∫ t in (k : ℝ)..((k : ℝ) + 1), ‖H t‖ ^ 2 :=
      intervalIntegral.integral_mono_interval (by dsimp only [a_k, x_k]; linarith)
        (by dsimp only [a_k, b_k]; linarith) (by dsimp only [b_k, x_k]; linarith)
        (MeasureTheory.ae_of_all _ fun _ ↦ sq_nonneg _)
        ((hH_cont.norm.mono hsub_k).pow 2).intervalIntegrable
    have hdiv_δ : ‖G x_k‖ ^ 2 ≤ (2 / δ) * (∫ s in a_k..b_k, ‖G s‖ ^ 2) +
        (2 * δ) * ∫ t in a_k..b_k, ‖H t‖ ^ 2 := by
      have hdiv1 : (2 / δ) * (∫ s in a_k..b_k, ‖G s‖ ^ 2) + (2 * δ) * ∫ t in a_k..b_k, ‖H t‖ ^ 2 =
          ((2 * ∫ s in a_k..b_k, ‖G s‖ ^ 2) + δ * ((2 * δ) * ∫ t in a_k..b_k, ‖H t‖ ^ 2)) / δ := by
        field_simp [hδ0.ne']
      rw [hdiv1, le_div_iff₀ hδ0]; linarith
    exact hdiv_δ.trans (add_le_add (mul_le_mul_of_nonneg_left hG_mono (by positivity))
      (mul_le_mul_of_nonneg_left hH_mono (by positivity)))
  have hsub_unit : ∀ k ∈ Finset.Icc M₁ M₂, Set.uIcc (k : ℝ) ((k : ℝ) + 1) ⊆ Set.Ioi 0 :=
    fun k hk t ht ↦ by
      rw [Set.uIcc_of_le (le_add_of_nonneg_right zero_le_one), Set.mem_Icc] at ht
      rw [Set.mem_Ioi]
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := (by linarith : (2 : ℝ) ≤
          Y / 2).trans (hM₁.trans (by exact_mod_cast (Finset.mem_Icc.mp hk).1))
      linarith [ht.1, hk2]
  have hG_sum := sum_Icc_unit_intervalIntegral (f := fun s ↦ ‖G s‖ ^ 2) hM₁₂
    fun k hk ↦ ((hG_cont.norm.mono (hsub_unit k hk)).pow 2).intervalIntegrable
  have hH_sum := sum_Icc_unit_intervalIntegral (f := fun t ↦ ‖H t‖ ^ 2) hM₁₂
    fun k hk ↦ ((hH_cont.norm.mono (hsub_unit k hk)).pow 2).intervalIntegrable
  calc ∑ k ∈ Finset.Icc M₁ M₂, ‖G ((k : ℝ) + 1 / 2)‖ ^ 2
      ≤ ∑ k ∈ Finset.Icc M₁ M₂, ((2 / δ) * (∫ s in (k : ℝ)..((k : ℝ) + 1), ‖G s‖ ^ 2) +
            (2 * δ) * (∫ t in (k : ℝ)..((k : ℝ) + 1), ‖H t‖ ^ 2)) := Finset.sum_le_sum hk_bound
    _ = (2 / δ) * (∫ s in (M₁ : ℝ)..((M₂ : ℝ) + 1), ‖G s‖ ^ 2) +
          (2 * δ) * (∫ t in (M₁ : ℝ)..((M₂ : ℝ) + 1), ‖H t‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hG_sum, hH_sum]

lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (A B : Finset α)
    {f : α → ℝ} (hf : ∀ x ∈ A ∪ B, 0 ≤ f x) :
    ∑ x ∈ A ∪ B, f x ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have hnn : 0 ≤ ∑ x ∈ A ∩ B, f x :=
    Finset.sum_nonneg fun x hx ↦ hf x (Finset.mem_union_left _ (Finset.mem_of_mem_inter_left hx))
  linarith

lemma sum_zetaZerosInBox_le_sum_floor_im {T' : ℝ}
    {S : Finset ℂ} (hS : S ⊆ RiemannZeta.zetaZerosInBox 0 T')
    {f : ℂ → ℝ} (hf : ∀ ρ ∈ S, 0 ≤ f ρ) :
    ∑ ρ ∈ S, f ρ ≤ (∑ ρ ∈ S.filter (fun ρ ↦ Int.floor ρ.im ∈ ({-1, 0, 1} : Finset ℤ)), f ρ) +
        ∑ r ∈ Finset.Icc 2 (⌊T'⌋₊ + 1), ((∑ ρ ∈ S.filter (fun ρ ↦ Int.floor ρ.im = -(r : ℤ)), f ρ) +
            ∑ ρ ∈ S.filter (fun ρ ↦ Int.floor ρ.im = (r : ℤ)), f ρ) := by classical
  let M : ℕ := ⌊T'⌋₊ + 1
  let B_pm : ℕ → Finset ℂ := fun r ↦
    S.filter (fun ρ ↦ Int.floor ρ.im = -(r : ℤ) ∨ Int.floor ρ.im = (r : ℤ))
  have hS₁_sub : S.filter (fun ρ ↦ Int.floor ρ.im ∉ ({-1, 0, 1} : Finset ℤ)) ⊆
      (Finset.Icc 2 M).biUnion B_pm := by
    intro ρ hρ
    obtain ⟨hρS, hk_not⟩ := Finset.mem_filter.mp hρ
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
    have hhim := (RiemannZeta.mem_zetaZerosInBox.mp (hS hρS)).2.2.2
    have hlo := Int.floor_le ρ.im; have hhi := Int.lt_floor_add_one ρ.im
    have hk_cast : (((Int.floor ρ.im).natAbs : ℕ) : ℝ) = |(Int.floor ρ.im : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have hk_le : (Int.floor ρ.im).natAbs ≤ M := Nat.le_of_lt_succ (Nat.cast_lt.mp (by
      rw [hk_cast]; push_cast
      have habs : |(Int.floor ρ.im : ℝ)| ≤ |ρ.im| + 1 :=
        abs_le.mpr ⟨by linarith [neg_abs_le ρ.im], by linarith [le_abs_self ρ.im]⟩
      have hfl : T' < (⌊T'⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one T'
      dsimp only [M]; push_cast; linarith))
    refine Finset.mem_biUnion.mpr ⟨(Int.floor ρ.im).natAbs,
      Finset.mem_Icc.mpr ⟨by omega, hk_le⟩, Finset.mem_filter.mpr ⟨hρS, ?_⟩⟩
    omega
  have hbi : ∀ N : ℕ, ∑ ρ ∈ (Finset.Icc 2 N).biUnion B_pm, f ρ ≤
      ∑ r ∈ Finset.Icc 2 N, ∑ ρ ∈ B_pm r, f ρ := by
    intro N; induction N with
    | zero => simp
    | succ k ih =>
      rcases lt_or_ge k 1 with hk0 | hk1
      · have hk_eq : k = 0 := by omega
        subst hk_eq; simp
      · have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.biUnion_insert, Finset.sum_insert (by simp)]
        have hu := sum_union_le_of_nonneg (B_pm (k + 1)) ((Finset.Icc 2 k).biUnion B_pm)
          fun ρ hρ ↦ by
            rcases Finset.mem_union.mp hρ with h1 | h2
            · exact hf ρ (Finset.mem_filter.mp h1).1
            · exact hf ρ (Finset.mem_filter.mp (Finset.mem_biUnion.mp h2).choose_spec.2).1
        linarith
  rw [← Finset.sum_filter_add_sum_filter_not S (fun ρ ↦ Int.floor ρ.im ∈ ({-1, 0, 1} : Finset ℤ))]
  gcongr
  calc ∑ ρ ∈ S.filter (fun ρ ↦ Int.floor ρ.im ∉ ({-1, 0, 1} : Finset ℤ)), f ρ
      ≤ ∑ ρ ∈ (Finset.Icc 2 M).biUnion B_pm, f ρ :=
        Finset.sum_le_sum_of_subset_of_nonneg hS₁_sub fun ρ hρ _ ↦
          hf ρ (Finset.mem_filter.mp (Finset.mem_biUnion.mp hρ).choose_spec.2).1
    _ ≤ ∑ r ∈ Finset.Icc 2 M, ∑ ρ ∈ B_pm r, f ρ := hbi M
    _ ≤ ∑ r ∈ Finset.Icc 2 M, ((∑ ρ ∈ S.filter (fun ρ ↦ Int.floor ρ.im = -(r : ℤ)), f ρ) +
            ∑ ρ ∈ S.filter (fun ρ ↦ Int.floor ρ.im = (r : ℤ)), f ρ) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hunion : B_pm r = S.filter (fun ρ ↦ Int.floor ρ.im = -(r : ℤ)) ∪
              S.filter (fun ρ ↦ Int.floor ρ.im = (r : ℤ)) := by
          ext ρ; simp only [B_pm, Finset.mem_filter, Finset.mem_union]; tauto
        rw [hunion]
        exact sum_union_le_of_nonneg _ _ fun ρ hρ ↦ by
          rcases Finset.mem_union.mp hρ with h1 | h2
          · exact hf ρ (Finset.mem_filter.mp h1).1
          · exact hf ρ (Finset.mem_filter.mp h2).1

lemma exists_psi_sub_self_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {u B₀ : ℝ}, 4 ≤ u → 1 / 2 ≤ B₀ → B₀ ≤ 1 →
      (∀ ρ ∈ RiemannZeta.zetaZerosInBox 0 u, ρ.re ≤ B₀) →
      |Chebyshev.psi u - u| ≤ C * u ^ B₀ * (Real.log u) ^ 2 := by classical
  obtain ⟨C_p, hC_p, hexp⟩ := RiemannZeta.exists_psi_truncated_explicit_formula
  obtain ⟨C_u, hC_u, hunit⟩ := exists_sum_zetaZeroOrder_floor_im_le
  set C₀ : ℝ := ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 2, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖
  have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨8 * (C₀ + 8 * C_u + 9 * C_p) + 1 / (Real.log 4) ^ 2 + 1, by positivity,
    fun {u B₀} hu hB₀_lo hB₀_hi hzero ↦ ?_⟩
  have hlogu : Real.log 4 ≤ Real.log u := Real.log_le_log (by norm_num) hu
  set m : ℕ := ⌊u⌋₊; set x : ℝ := (m : ℝ) + 1 / 2
  have hm4 : 4 ≤ m := Nat.le_floor hu
  have hpsi_eq : Chebyshev.psi u = Chebyshev.psi x := by
    rw [Chebyshev.psi, Chebyshev.psi]; congr 2; symm
    refine (Nat.floor_eq_iff (by dsimp only [x]; positivity)).mpr ?_
    dsimp only [x, m]
    exact ⟨by linarith [Nat.floor_le (by linarith : 0 ≤ u)], by linarith [Nat.lt_floor_add_one u]⟩
  have hux_abs : |u - x| ≤ 1 / 2 := by
    dsimp only [x, m]
    exact abs_le.mpr ⟨by linarith [Nat.floor_le (by linarith : 0 ≤ u)],
      by linarith [Nat.lt_floor_add_one u]⟩
  obtain ⟨T', hT'lo, hT'hi, hT'⟩ := hexp (max (u / 8) 2) (le_max_right _ _)
  have hmax_le : max (u / 8) 2 ≤ u / 2 := max_le (by linarith) (by linarith)
  have hT'_le_u : T' ≤ u := by linarith
  have hper := hT' m (by omega) (by
    have : u < (m : ℝ) + 1 := Nat.lt_floor_add_one u
    linarith)
  dsimp only at hper
  set S : Finset ℂ := RiemannZeta.zetaZerosInBox 0 T'
  have hS_sub : S ⊆ RiemannZeta.zetaZerosInBox 0 u := fun ρ hρ ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
    exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨h1, h2, h3, h4.trans hT'_le_u⟩
  have hlog_u6 : Real.log (u + 6) ≤ 2 * Real.log u := by
    have hu6 : u + 6 ≤ u ^ 2 := by nlinarith [sq_nonneg u]
    exact (Real.log_le_log (by positivity) hu6).trans_eq (by rw [Real.log_pow]; push_cast; ring)
  have h1_log_u6 : 1 ≤ Real.log (u + 6) := (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
  have hT'0 : 0 ≤ T' := by linarith [le_max_right (u / 8) 2]
  have hZ_sum : ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤
      (C₀ + 8 * C_u) * (Real.log (u + 6)) ^ 2 := by
    have hsplit := sum_zetaZerosInBox_le_sum_floor_im (Subset.refl S)
      (f := fun ρ ↦ (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖) (fun _ _ ↦ by positivity)
    have hS₀_le : ∑ ρ ∈ S.filter (fun ρ ↦ Int.floor ρ.im ∈ ({-1, 0, 1} : Finset ℤ)),
        (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤ C₀ :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ ↦ by
        rw [Finset.mem_filter] at hρ
        obtain ⟨h1, h2, h3, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ.1
        have hlo := Int.floor_le ρ.im; have hhi := Int.lt_floor_add_one ρ.im
        simp only [Finset.mem_insert, Finset.mem_singleton] at hρ
        rcases hρ.2 with h0 | h0 | h0 <;> rw [h0] at hlo hhi <;> push_cast at hlo hhi <;>
          exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨h1, h2, h3,
            abs_le.mpr ⟨by linarith, by linarith⟩⟩)
        fun _ _ _ ↦ by positivity
    have hk_bd : ∀ r ∈ Finset.Icc 2 (⌊T'⌋₊ + 1), ∀ k ∈ ({-(r : ℤ), (r : ℤ)} : Finset ℤ),
        ∑ ρ ∈ S.filter (fun ρ ↦ Int.floor ρ.im = k), (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤
          (2 * C_u * Real.log (u + 6)) * (1 / (r : ℝ)) := by
      intro r hr k hk; have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
      have hr2' : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr2
      have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      have hnorm : ∀ ρ ∈ S.filter (fun ρ ↦ Int.floor ρ.im = k), (r : ℝ) / 2 ≤ ‖ρ‖ := fun ρ hρ ↦ by
        have hk_eq := (Finset.mem_filter.mp hρ).2
        have hlo := Int.floor_le ρ.im; rw [hk_eq] at hlo
        have hhi := Int.lt_floor_add_one ρ.im; rw [hk_eq] at hhi
        refine le_trans ?_ (Complex.abs_im_le_norm ρ)
        rcases hk with rfl | rfl
        · push_cast at hlo hhi; rw [abs_of_neg (by linarith)]; linarith
        · push_cast at hlo hhi; rw [abs_of_nonneg (by linarith)]; linarith
      have hmult : ∑ ρ ∈ S.filter (fun ρ ↦ Int.floor ρ.im = k),
          (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤ C_u * Real.log (u + 6) := by
        have hk_abs : |(k : ℝ)| = (r : ℝ) := by
          rcases hk with rfl | rfl <;> simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)]
        have hr_le : (r : ℝ) ≤ u + 2 := by
          have : (r : ℝ) ≤ ((⌊T'⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).2
          push_cast at this; linarith [Nat.floor_le hT'0]
        exact (hunit T' k).trans
          (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hC_u.le)
      calc ∑ ρ ∈ S.filter (fun ρ ↦ Int.floor ρ.im = k), (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖
          ≤ ∑ ρ ∈ S.filter (fun ρ ↦ Int.floor ρ.im = k),
              (RiemannZeta.zetaZeroOrder ρ : ℝ) / ((r : ℝ) / 2) :=
            Finset.sum_le_sum fun ρ hρ ↦ div_le_div_of_nonneg_left (Nat.cast_nonneg _)
              (by positivity) (hnorm ρ hρ)
        _ = (2 / (r : ℝ)) * ∑ ρ ∈ S.filter (fun ρ ↦ Int.floor ρ.im = k),
              (RiemannZeta.zetaZeroOrder ρ : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hmult (by positivity)).trans_eq (by ring)
    have hS₁_le : ∑ r ∈ Finset.Icc 2 (⌊T'⌋₊ + 1),
          ((∑ ρ ∈ S.filter (fun ρ ↦ Int.floor ρ.im = -(r : ℤ)),
              (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖) +
            ∑ ρ ∈ S.filter (fun ρ ↦ Int.floor ρ.im = (r : ℤ)),
              (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖) ≤ 8 * C_u * (Real.log (u + 6)) ^ 2 := by
      have hsub_icc : Finset.Icc 2 (⌊T'⌋₊ + 1) ⊆ Finset.Icc 1 (⌊T'⌋₊ + 1) :=
        Finset.Icc_subset_Icc (by decide) le_rfl
      calc _ ≤ ∑ r ∈ Finset.Icc 2 (⌊T'⌋₊ + 1), 2 * ((2 * C_u * Real.log (u + 6)) * (1 / (r : ℝ))) :=
            Finset.sum_le_sum fun r hr ↦ by
              linarith [hk_bd r hr (-(r : ℤ)) (by simp), hk_bd r hr (r : ℤ) (by simp)]
        _ = 4 * C_u * Real.log (u + 6) * ∑ r ∈ Finset.Icc 2 (⌊T'⌋₊ + 1), (1 / (r : ℝ)) := by
            simp_rw [← Finset.mul_sum]; ring
        _ ≤ 4 * C_u * Real.log (u + 6) * ∑ r ∈ Finset.Icc 1 (⌊T'⌋₊ + 1), (1 / (r : ℝ)) := by gcongr
        _ ≤ 4 * C_u * Real.log (u + 6) * (2 * Real.log (u + 6)) := by
            gcongr; refine (sum_Icc_inv_le_log_add_one (⌊T'⌋₊ + 1)).trans ?_
            have hM_le : ((⌊T'⌋₊ + 1 : ℕ) : ℝ) + 1 ≤ u + 6 := by
              push_cast; linarith [Nat.floor_le hT'0]
            linarith [Real.log_le_log (by positivity) hM_le]
        _ = 8 * C_u * (Real.log (u + 6)) ^ 2 := by ring
    have hC₀_le : C₀ ≤ C₀ * (Real.log (u + 6)) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (Real.log (u + 6)) ^ 2 := by
        calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
          _ ≤ Real.log (u + 6) * Real.log (u + 6) := mul_self_le_mul_self zero_le_one h1_log_u6
          _ = (Real.log (u + 6)) ^ 2 := (sq _).symm
      calc C₀ = C₀ * 1 := (mul_one _).symm
        _ ≤ C₀ * (Real.log (u + 6)) ^ 2 := mul_le_mul_of_nonneg_left h1 hC₀_nn
    linarith [hsplit, hS₀_le, hS₁_le, hC₀_le]
  have hx_le_2u : x ≤ 2 * u := by dsimp only [x, m]; linarith [Nat.floor_le (by linarith : 0 ≤ u)]
  have hsum_norm : ‖∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
      2 * u ^ B₀ * (C₀ + 8 * C_u) * (Real.log (u + 6)) ^ 2 := by
    calc ‖∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖
        ≤ ∑ ρ ∈ S, ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ S, (2 * u ^ B₀) * ((RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          rw [norm_div, norm_mul, Complex.norm_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos (by dsimp only [x]; positivity)]
          have h2B : (2 : ℝ) ^ B₀ ≤ 2 :=
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hB₀_hi).trans_eq (by norm_num)
          have hpow : x ^ ρ.re ≤ 2 * u ^ B₀ :=
            ((Real.rpow_le_rpow (by dsimp only [x]; positivity) hx_le_2u
              (RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ).1.le).trans
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (hzero ρ (hS_sub hρ)))).trans
              ((Real.mul_rpow (by norm_num) (by positivity)).trans_le
                (mul_le_mul_of_nonneg_right h2B (by positivity)))
          calc (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re / ‖ρ‖
              ≤ (RiemannZeta.zetaZeroOrder ρ : ℝ) * (2 * u ^ B₀) / ‖ρ‖ := by gcongr
            _ = (2 * u ^ B₀) * ((RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖) := by ring
      _ = (2 * u ^ B₀) * ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ :=
        by rw [← Finset.mul_sum]
      _ ≤ (2 * u ^ B₀) * ((C₀ + 8 * C_u) * (Real.log (u + 6)) ^ 2) :=
          mul_le_mul_of_nonneg_left hZ_sum (by positivity)
      _ = _ := by ring
  have h1_le_uB : 1 ≤ u ^ B₀ := Real.one_le_rpow (by linarith) (by linarith)
  have hx_pos : 0 < x := by dsimp only [x]; positivity
  have hlog_x : Real.log x ≤ 2 * Real.log u := by
    have h2u_sq : 2 * u ≤ u ^ 2 := by nlinarith [sq_nonneg u]
    exact (Real.log_le_log hx_pos hx_le_2u).trans
      ((Real.log_le_log (by positivity) h2u_sq).trans_eq (by rw [Real.log_pow]; push_cast; ring))
  have herr_le : C_p * (x * (Real.log x) ^ 2 / max (u / 8) 2 + Real.log x) ≤
      68 * C_p * u ^ B₀ * (Real.log u) ^ 2 := by
    have hdiv : x * (Real.log x) ^ 2 / max (u / 8) 2 ≤ 16 * (Real.log x) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hmax : u / 8 ≤ max (u / 8) 2 := le_max_left _ _
      calc x * (Real.log x) ^ 2 ≤ (16 * (u / 8)) * (Real.log x) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ ≤ (16 * max (u / 8) 2) * (Real.log x) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (by norm_num)) (sq_nonneg _)
        _ = 16 * (Real.log x) ^ 2 * max (u / 8) 2 := by ring
    have hlog_sq : Real.log x ≤ (Real.log x) ^ 2 := by
      have h1x : 1 ≤ Real.log x :=
        (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (by
          dsimp only [x, m]; have : (4 : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast hm4
          linarith [Real.exp_one_lt_d9]))
      calc Real.log x = Real.log x * 1 := (mul_one _).symm
        _ ≤ Real.log x * Real.log x := mul_le_mul_of_nonneg_left h1x (by linarith)
        _ = (Real.log x) ^ 2 := (sq _).symm
    have hx_ge1 : 1 ≤ x := by
      dsimp only [x, m]; have : (1 : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      linarith
    have hx_sq : (Real.log x) ^ 2 ≤ 4 * (Real.log u) ^ 2 := by
      have hx_nn : 0 ≤ Real.log x := Real.log_nonneg hx_ge1
      calc (Real.log x) ^ 2 = Real.log x * Real.log x := sq _
        _ ≤ (2 * Real.log u) * (2 * Real.log u) := mul_self_le_mul_self hx_nn hlog_x
        _ = 4 * (Real.log u) ^ 2 := by ring
    have h1 : x * (Real.log x) ^ 2 / max (u / 8) 2 + Real.log x ≤ 68 * (Real.log u) ^ 2 := by
      linarith [hdiv, hlog_sq, hx_sq]
    have h2 : C_p * (x * (Real.log x) ^ 2 / max (u / 8) 2 + Real.log x) ≤
        68 * C_p * (Real.log u) ^ 2 := (mul_le_mul_of_nonneg_left h1 hC_p.le).trans_eq (by ring)
    have h3 : 68 * C_p * (Real.log u) ^ 2 ≤ 68 * C_p * u ^ B₀ * (Real.log u) ^ 2 := by
      have hnn : 0 ≤ 68 * C_p * (Real.log u) ^ 2 := by positivity
      calc 68 * C_p * (Real.log u) ^ 2 = (68 * C_p * (Real.log u) ^ 2) * 1 := (mul_one _).symm
        _ ≤ (68 * C_p * (Real.log u) ^ 2) * u ^ B₀ := mul_le_mul_of_nonneg_left h1_le_uB hnn
        _ = 68 * C_p * u ^ B₀ * (Real.log u) ^ 2 := by ring
    exact h2.trans h3
  have hdiff_x : |Chebyshev.psi x - x| ≤ ‖(Chebyshev.psi x : ℂ) - (x : ℂ) +
        ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ +
      ‖∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    simpa only [add_sub_cancel_right, Complex.ofReal_sub] using norm_sub_le
      ((Chebyshev.psi x : ℂ) - (x : ℂ) + ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
        (x : ℂ) ^ ρ / ρ)
      (∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ)
  have h4_log : (1 / 4 : ℝ) ≤ 1 / (Real.log 4) ^ 2 := by
    have hle2 : Real.log 4 ≤ 2 := by
      have h4e : (4 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (4 : ℝ) = 2 * 2 := by norm_num
          _ ≤ Real.exp 1 * Real.exp 1 := mul_self_le_mul_self (by norm_num) he1
      exact (Real.log_le_log (by norm_num) h4e).trans_eq (Real.log_exp 2)
    have hsq4 : (Real.log 4) ^ 2 ≤ 4 := by
      calc (Real.log 4) ^ 2 = Real.log 4 * Real.log 4 := sq _
        _ ≤ 2 * 2 := mul_self_le_mul_self hlog4.le hle2
        _ = 4 := by norm_num
    exact one_div_le_one_div_of_le (by positivity) hsq4
  have hhalf_le : (1 / 2 : ℝ) ≤ (1 / (Real.log 4) ^ 2) * u ^ B₀ * (Real.log u) ^ 2 := by
    have h1_logu : (1 : ℝ) ≤ Real.log u := (Real.log_exp 1).symm.trans_le
        (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
    have hlogu_sq : (1 : ℝ) ≤ (Real.log u) ^ 2 := by
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ Real.log u * Real.log u := mul_self_le_mul_self zero_le_one h1_logu
        _ = (Real.log u) ^ 2 := (sq _).symm
    have h4_half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h2_uB : (2 : ℝ) ≤ u ^ B₀ := h4_half ▸
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hB₀_lo).trans
        (Real.rpow_le_rpow (by norm_num) hu (by linarith)))
    calc (1 / 2 : ℝ) = (1 / 4) * 2 * 1 := by norm_num
      _ ≤ (1 / (Real.log 4) ^ 2) * u ^ B₀ * (Real.log u) ^ 2 := by gcongr
  rw [hpsi_eq]
  have htri : |Chebyshev.psi x - u| ≤ |Chebyshev.psi x - x| + |u - x| := by
    simpa [sub_sub_sub_cancel_right] using abs_sub (Chebyshev.psi x - x) (u - x)
  have hlog_u6_sq : (Real.log (u + 6)) ^ 2 ≤ 4 * (Real.log u) ^ 2 := by
    calc (Real.log (u + 6)) ^ 2 = Real.log (u + 6) * Real.log (u + 6) := sq _
      _ ≤ (2 * Real.log u) * (2 * Real.log u) := mul_self_le_mul_self (by linarith) hlog_u6
      _ = 4 * (Real.log u) ^ 2 := by ring
  calc |Chebyshev.psi x - u|
      ≤ (C_p * (x * (Real.log x) ^ 2 / max (u / 8) 2 + Real.log x) +
          2 * u ^ B₀ * (C₀ + 8 * C_u) * (Real.log (u + 6)) ^ 2) + 1 / 2 := by linarith
    _ ≤ 68 * C_p * u ^ B₀ * (Real.log u) ^ 2 + 8 * u ^ B₀ * (C₀ + 8 * C_u) * (Real.log u) ^ 2 +
          (1 / (Real.log 4) ^ 2) * u ^ B₀ * (Real.log u) ^ 2 := by
        have h1 : 2 * u ^ B₀ * (C₀ + 8 * C_u) * (Real.log (u + 6)) ^ 2 ≤
            8 * u ^ B₀ * (C₀ + 8 * C_u) * (Real.log u) ^ 2 := by
          calc 2 * u ^ B₀ * (C₀ + 8 * C_u) * (Real.log (u + 6)) ^ 2
              ≤ 2 * u ^ B₀ * (C₀ + 8 * C_u) * (4 * (Real.log u) ^ 2) :=
                mul_le_mul_of_nonneg_left hlog_u6_sq (by positivity)
            _ = 8 * u ^ B₀ * (C₀ + 8 * C_u) * (Real.log u) ^ 2 := by ring
        linarith
    _ ≤ ((8 * (C₀ + 8 * C_u + 9 * C_p) + 1 / (Real.log 4) ^ 2) * u ^ B₀ * (Real.log u) ^ 2) := by
        have h1 : 68 * C_p + 8 * (C₀ + 8 * C_u) + 1 / (Real.log 4) ^ 2 ≤
            8 * (C₀ + 8 * C_u + 9 * C_p) + 1 / (Real.log 4) ^ 2 := by linarith [hC_p]
        calc 68 * C_p * u ^ B₀ * (Real.log u) ^ 2 + 8 * u ^ B₀ * (C₀ + 8 * C_u) * (Real.log u) ^ 2 +
              (1 / (Real.log 4) ^ 2) * u ^ B₀ * (Real.log u) ^ 2
            = (68 * C_p + 8 * (C₀ + 8 * C_u) + 1 / (Real.log 4) ^ 2) * u ^ B₀ *
              (Real.log u) ^ 2 := by ring
          _ ≤ (8 * (C₀ + 8 * C_u + 9 * C_p) + 1 / (Real.log 4) ^ 2) * u ^ B₀ * (Real.log u) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity))
                (by positivity)
    _ ≤ (8 * (C₀ + 8 * C_u + 9 * C_p) + 1 / (Real.log 4) ^ 2 + 1) * u ^ B₀ * (Real.log u) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          (by positivity)

private lemma exists_sum_zetaZeroOrder_div_norm_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {T' : ℝ} {S : Finset ℂ}, S ⊆ RiemannZeta.zetaZerosInBox 0 T' →
      ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ^ 2 ≤ C := by
  obtain ⟨C_u, hC_u, hunit⟩ := exists_sum_zetaZeroOrder_floor_im_le
  set C₀ : ℝ := ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 2, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ^ 2
  have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨C₀ + 384 * C_u + 1, by positivity, fun {T' S} hS ↦ ?_⟩
  have hsplit := sum_zetaZerosInBox_le_sum_floor_im hS
    (f := fun ρ ↦ (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ^ 2) (fun _ _ ↦ by positivity)
  have hS₀_le : ∑ ρ ∈ S.filter (fun ρ ↦ Int.floor ρ.im ∈ ({-1, 0, 1} : Finset ℤ)),
      (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ^ 2 ≤ C₀ :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ ↦ by
      rw [Finset.mem_filter] at hρ
      obtain ⟨h1, h2, h3, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp (hS hρ.1)
      have hlo := Int.floor_le ρ.im; have hhi := Int.lt_floor_add_one ρ.im
      simp only [Finset.mem_insert, Finset.mem_singleton] at hρ
      rcases hρ.2 with h0 | h0 | h0 <;> rw [h0] at hlo hhi <;> push_cast at hlo hhi <;>
        exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨h1, h2, h3,
          abs_le.mpr ⟨by linarith, by linarith⟩⟩)
      fun _ _ _ ↦ by positivity
  have hk_bd : ∀ r ∈ Finset.Icc 2 (⌊T'⌋₊ + 1), ∀ k ∈ ({-(r : ℤ), (r : ℤ)} : Finset ℤ),
      ∑ ρ ∈ S.filter (fun ρ ↦ Int.floor ρ.im = k), (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ^ 2 ≤
        (4 * C_u) * (Real.log ((r : ℝ) + 4) / (r : ℝ) ^ 2) := by
    intro r hr k hk; have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr2' : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr2
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    have hk_abs : |(k : ℝ)| = (r : ℝ) := by
      rcases hk with rfl | rfl <;> simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)]
    have hnorm : ∀ ρ ∈ S.filter (fun ρ ↦ Int.floor ρ.im = k), ((r : ℝ) / 2) ^ 2 ≤ ‖ρ‖ ^ 2 :=
      fun ρ hρ ↦ by
        have hk_eq := (Finset.mem_filter.mp hρ).2
        have hlo := Int.floor_le ρ.im; rw [hk_eq] at hlo
        have hhi := Int.lt_floor_add_one ρ.im; rw [hk_eq] at hhi
        have him : (r : ℝ) / 2 ≤ |ρ.im| := by
          rcases hk with rfl | rfl
          · push_cast at hlo hhi; rw [abs_of_neg (by linarith)]; linarith
          · push_cast at hlo hhi; rw [abs_of_nonneg (by linarith)]; linarith
        refine sq_le_sq.mpr ?_
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
        exact him.trans (Complex.abs_im_le_norm ρ)
    have hmult : ∑ ρ ∈ S.filter (fun ρ ↦ Int.floor ρ.im = k),
        (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤ C_u * Real.log ((r : ℝ) + 4) := by
      have hsub : S.filter (fun ρ ↦ Int.floor ρ.im = k) ⊆
          (RiemannZeta.zetaZerosInBox 0 T').filter (fun ρ ↦ Int.floor ρ.im = k) :=
        fun ρ hρ ↦ by rw [Finset.mem_filter] at hρ ⊢; exact ⟨hS hρ.1, hρ.2⟩
      exact ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _).trans
        (hunit T' k)).trans_eq (by rw [hk_abs])
    calc ∑ ρ ∈ S.filter (fun ρ ↦ Int.floor ρ.im = k), (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ^ 2
        ≤ ∑ ρ ∈ S.filter (fun ρ ↦ Int.floor ρ.im = k),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) / ((r : ℝ) / 2) ^ 2 :=
          Finset.sum_le_sum fun ρ hρ ↦ div_le_div_of_nonneg_left (Nat.cast_nonneg _)
            (by positivity) (hnorm ρ hρ)
      _ = (4 / (r : ℝ) ^ 2) * ∑ ρ ∈ S.filter (fun ρ ↦ Int.floor ρ.im = k),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hmult (by positivity)).trans_eq (by ring)
  have hstep_sq : ∀ r : ℕ, 1 ≤ r →
      Real.log ((r : ℝ) + 4) / (r : ℝ) ^ 2 ≤
        48 * (1 / Real.sqrt (r : ℝ) - 1 / Real.sqrt ((r : ℝ) + 1)) := by
    intro r hr1
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
    have hlog_le : Real.log ((r : ℝ) + 4) ≤ 6 * Real.sqrt (r : ℝ) := by
      have h1 := log_le_rpow_div (by positivity : 0 < (r : ℝ) + 4) (by norm_num : (0 : ℝ) < 1 / 2)
      rw [one_div_div, ← Real.sqrt_eq_rpow] at h1
      have hsq : Real.sqrt ((r : ℝ) + 4) ≤ 3 * Real.sqrt (r : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * Real.sqrt (r : ℝ)), mul_pow,
          Real.sq_sqrt hr_pos.le]
        exact Real.sqrt_le_sqrt (by linarith [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr1])
      linarith
    have hdiff_ge : 1 / (8 * (r : ℝ) * Real.sqrt (r : ℝ)) ≤
        1 / Real.sqrt (r : ℝ) - 1 / Real.sqrt ((r : ℝ) + 1) := by
      have hs1 : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
      have hs2 : 0 < Real.sqrt ((r : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hconj : (Real.sqrt ((r : ℝ) + 1) - Real.sqrt (r : ℝ)) *
          (Real.sqrt ((r : ℝ) + 1) + Real.sqrt (r : ℝ)) = 1 := by
        nlinarith [Real.sq_sqrt hr_pos.le, Real.sq_sqrt (by positivity : 0 ≤ (r : ℝ) + 1)]
      have hsum_le : Real.sqrt ((r : ℝ) + 1) + Real.sqrt (r : ℝ) ≤ 4 * Real.sqrt (r : ℝ) := by
        have : Real.sqrt ((r : ℝ) + 1) ≤ 2 * Real.sqrt (r : ℝ) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (r : ℝ)), mul_pow,
            Real.sq_sqrt hr_pos.le]
          exact Real.sqrt_le_sqrt (by linarith [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr1])
        linarith
      have hnum : 1 ≤ 4 * Real.sqrt (r : ℝ) * (Real.sqrt ((r : ℝ) + 1) - Real.sqrt (r : ℝ)) := by
        nlinarith [show 0 ≤ Real.sqrt ((r : ℝ) + 1) - Real.sqrt (r : ℝ) from
          sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))]
      have hden : Real.sqrt (r : ℝ) * Real.sqrt ((r : ℝ) + 1) ≤ 2 * (r : ℝ) := by
        nlinarith [Real.sq_sqrt hr_pos.le, show Real.sqrt ((r : ℝ) + 1) ≤ 2 * Real.sqrt (r : ℝ) by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (r : ℝ)), mul_pow,
            Real.sq_sqrt hr_pos.le]
          exact Real.sqrt_le_sqrt (by linarith [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr1])]
      rw [div_sub_div _ _ hs1.ne' hs2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc Real.log ((r : ℝ) + 4) / (r : ℝ) ^ 2
        ≤ (6 * Real.sqrt (r : ℝ)) / (r : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hlog_le (by positivity)
      _ = 48 * (1 / (8 * (r : ℝ) * Real.sqrt (r : ℝ))) := by
          have : (r : ℝ) ^ 2 = (r : ℝ) * (Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ)) := by
            rw [Real.mul_self_sqrt hr_pos.le]; ring
          rw [this]; field_simp [hr_pos.ne', (Real.sqrt_pos.mpr hr_pos).ne']; norm_num
      _ ≤ 48 * (1 / Real.sqrt (r : ℝ) - 1 / Real.sqrt ((r : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hdiff_ge (by norm_num)
  have htele : ∑ r ∈ Finset.Icc 1 (⌊T'⌋₊ + 1),
      (1 / Real.sqrt (r : ℝ) - 1 / Real.sqrt ((r : ℝ) + 1)) ≤ 1 := by
    have hsum : ∀ N : ℕ, ∑ r ∈ Finset.Icc 1 N,
        (1 / Real.sqrt (r : ℝ) - 1 / Real.sqrt ((r : ℝ) + 1)) = 1 - 1 / Real.sqrt ((N : ℝ) + 1) :=
          by
      intro N; induction N with
      | zero => simp
      | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring
    rw [hsum]; linarith [show 0 ≤ 1 / Real.sqrt (((⌊T'⌋₊ + 1 : ℕ) : ℝ) + 1) by positivity]
  have hS₁_le : ∑ r ∈ Finset.Icc 2 (⌊T'⌋₊ + 1),
        ((∑ ρ ∈ S.filter (fun ρ ↦ Int.floor ρ.im = -(r : ℤ)),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ^ 2) +
          ∑ ρ ∈ S.filter (fun ρ ↦ Int.floor ρ.im = (r : ℤ)),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ^ 2) ≤ 384 * C_u := by
    have hsub_icc : Finset.Icc 2 (⌊T'⌋₊ + 1) ⊆ Finset.Icc 1 (⌊T'⌋₊ + 1) :=
      Finset.Icc_subset_Icc (by decide) le_rfl
    calc _ ≤ ∑ r ∈ Finset.Icc 2 (⌊T'⌋₊ + 1),
            2 * ((4 * C_u) * (Real.log ((r : ℝ) + 4) / (r : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun r hr ↦ by
            linarith [hk_bd r hr (-(r : ℤ)) (by simp), hk_bd r hr (r : ℤ) (by simp)]
      _ ≤ ∑ r ∈ Finset.Icc 2 (⌊T'⌋₊ + 1),
            (384 * C_u) * (1 / Real.sqrt (r : ℝ) - 1 / Real.sqrt ((r : ℝ) + 1)) :=
          Finset.sum_le_sum fun r hr ↦ by
            have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
            have := mul_le_mul_of_nonneg_left (hstep_sq r hr1)
              (by positivity : 0 ≤ 8 * C_u)
            linarith [show 8 * C_u * (48 * (1 / Real.sqrt (r : ℝ) - 1 / Real.sqrt ((r : ℝ) + 1))) =
              384 * C_u * (1 / Real.sqrt (r : ℝ) - 1 / Real.sqrt ((r : ℝ) + 1)) by ring]
      _ ≤ ∑ r ∈ Finset.Icc 1 (⌊T'⌋₊ + 1),
            (384 * C_u) * (1 / Real.sqrt (r : ℝ) - 1 / Real.sqrt ((r : ℝ) + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_icc fun r hr _ ↦ by
            have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
            have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
            have hnn : 0 ≤ 1 / Real.sqrt (r : ℝ) - 1 / Real.sqrt ((r : ℝ) + 1) :=
              sub_nonneg.mpr (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hr_pos)
                (Real.sqrt_le_sqrt (by linarith)))
            positivity
      _ = (384 * C_u) * ∑ r ∈ Finset.Icc 1 (⌊T'⌋₊ + 1),
            (1 / Real.sqrt (r : ℝ) - 1 / Real.sqrt ((r : ℝ) + 1)) := by rw [← Finset.mul_sum]
      _ ≤ 384 * C_u := by nlinarith
  linarith [hsplit, hS₀_le, hS₁_le]

lemma exists_sum_halfInt_cpow_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y δ T' : ℝ) {M₁ M₂ : ℕ} {S : Finset ℂ}, 4 ≤ Y → 0 < δ → δ ≤ 1 →
      Y / 2 ≤ (M₁ : ℝ) → M₁ ≤ M₂ → (M₂ : ℝ) + 1 ≤ Y →
      S ⊆ RiemannZeta.zetaZerosInBox 0 T' → ∀ (w : ℂ → ℂ), ∑ m ∈ Finset.Icc M₁ M₂,
          ‖∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) * w ρ * (((m : ℝ) + 1 / 2 : ℝ) : ℂ) ^ ρ‖ ^ 2 ≤
        (C / δ) * Y * ∑ ρ ∈ S,
          (RiemannZeta.zetaZeroOrder ρ : ℝ) * ‖w ρ‖ ^ 2 * (2 * Y) ^ (2 * ρ.re) *
            (1 + (δ * |ρ.im| / Y) ^ 2) * Real.log (|ρ.im| + 4) := by
  obtain ⟨C₀, hC₀, hint⟩ := exists_integral_norm_cpow_zero_sum_le
  refine ⟨10 * C₀, by positivity, fun Y δ T' {M₁ M₂ S} hY hδ0 hδ1 hM₁ hM₁₂ hM₂ hS w ↦ ?_⟩
  let mc : ℂ → ℂ := fun ρ ↦ (RiemannZeta.zetaZeroOrder ρ : ℂ)
  let m : ℂ → ℝ := fun ρ ↦ (RiemannZeta.zetaZeroOrder ρ : ℝ)
  let G : ℝ → ℂ := fun t ↦ ∑ ρ ∈ S, mc ρ * w ρ * (t : ℂ) ^ ρ
  let H : ℝ → ℂ := fun t ↦ ∑ ρ ∈ S, mc ρ * (w ρ * ρ) * (t : ℂ) ^ (ρ - 1)
  have hG_cont : ContinuousOn G (Set.Ioi 0) :=
    continuousOn_finset_sum' S _ fun _ _ ↦ continuousOn_const.mul
      (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ ht ↦
        Or.inl (by simpa [Complex.ofReal_re] using ht))
  have hH_cont : ContinuousOn H (Set.Ioi 0) :=
    continuousOn_finset_sum' S _ fun _ _ ↦ continuousOn_const.mul
      (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ ht ↦
        Or.inl (by simpa [Complex.ofReal_re] using ht))
  have hGH : ∀ t : ℝ, 0 < t → HasDerivAt G (H t) t := fun t ht ↦ by
    have h1 : HasDerivAt (∑ ρ ∈ S, fun r : ℝ ↦ mc ρ * w ρ * (r : ℂ) ^ ρ)
        (∑ ρ ∈ S, (mc ρ * w ρ) * ((ρ * (t : ℂ) ^ (ρ - 1) * 1) * (1 : ℂ))) t :=
      HasDerivAt.sum (u := S) fun ρ _ ↦ (((hasDerivAt_id (t : ℂ)).cpow_const
          (Or.inl (by simpa [Complex.ofReal_re] using ht))).comp t
            (Complex.ofRealCLM.hasDerivAt (x := t))).const_mul (mc ρ * w ρ)
    have hfn : (∑ ρ ∈ S, fun r : ℝ ↦ mc ρ * w ρ * (r : ℂ) ^ ρ) = G := funext fun r ↦ by simp [G]
    rw [hfn] at h1
    exact h1.congr_deriv (Finset.sum_congr rfl fun ρ _ ↦ by ring)
  have hdisc := sum_halfInt_norm_sq_le_integral hY hδ0 hδ1 hM₁ hM₁₂ hG_cont hH_cont hGH
  have hM₁₂' : (M₁ : ℝ) ≤ (M₂ : ℝ) + 1 := by
    have : (M₁ : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hM₁₂
    linarith
  have hG_int := hint (by positivity) hM₁ hM₁₂' (by linarith) hS w
  have hH_int := hint (by positivity) hM₁ hM₁₂' (by linarith) hS (fun ρ ↦ w ρ * ρ)
  have hH_le_G : ∫ t in (M₁ : ℝ)..((M₂ : ℝ) + 1), ‖H t‖ ^ 2 ≤
      (4 / Y ^ 2) * ∫ t in (M₁ : ℝ)..((M₂ : ℝ) + 1),
        ‖∑ ρ ∈ S, mc ρ * (w ρ * ρ) * (t : ℂ) ^ ρ‖ ^ 2 := by
    have hsub : Set.uIcc (M₁ : ℝ) ((M₂ : ℝ) + 1) ⊆ Set.Ioi 0 := fun t ht ↦ by
      rw [Set.uIcc_of_le hM₁₂', Set.mem_Icc] at ht; rw [Set.mem_Ioi]; linarith [ht.1, hM₁, hY]
    have hG2_cont : ContinuousOn (fun t : ℝ ↦ ‖∑ ρ ∈ S, mc ρ * (w ρ * ρ) * (t : ℂ) ^ ρ‖ ^ 2)
        (Set.Ioi 0) := (continuousOn_finset_sum' S _ fun _ _ ↦ continuousOn_const.mul
        (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ ht ↦
          Or.inl (by simpa [Complex.ofReal_re] using ht))).norm.pow 2
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hM₁₂'
      ((hH_cont.norm.mono hsub).pow 2).intervalIntegrable
      ((hG2_cont.mono hsub).const_mul _).intervalIntegrable fun t ht ↦ ?_
    rw [Set.mem_Icc] at ht
    have ht_pos : 0 < t := by linarith [hM₁.trans ht.1]
    have hH_eq : H t = (t : ℂ)⁻¹ * ∑ ρ ∈ S, mc ρ * (w ρ * ρ) * (t : ℂ) ^ ρ := by
      dsimp only [H]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr ht_pos.ne'), Complex.cpow_one]; ring
    rw [hH_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, mul_pow,
      inv_pow]
    have hinv_le : (t ^ 2)⁻¹ ≤ 4 / Y ^ 2 := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hM₁.trans ht.1]
    exact mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
  have hsum_H : ∑ ρ ∈ S, m ρ * ‖w ρ * ρ‖ ^ 2 * (2 * Y) ^ (2 * ρ.re) * Real.log (|ρ.im| + 4) ≤
      (Y ^ 2 / δ ^ 2) * ∑ ρ ∈ S, m ρ * ‖w ρ‖ ^ 2 * (2 * Y) ^ (2 * ρ.re) *
        (1 + (δ * |ρ.im| / Y) ^ 2) * Real.log (|ρ.im| + 4) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ρ hρ ↦ ?_
    obtain ⟨hgt0, hlt1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl (hS hρ)
    have hnorm_ρ : ‖ρ‖ ^ 2 ≤ (Y ^ 2 / δ ^ 2) * (1 + (δ * |ρ.im| / Y) ^ 2) := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, ← sq_abs ρ.im]
      have h1 : ρ.re ^ 2 ≤ 1 := by nlinarith
      have h2 : (Y ^ 2 / δ ^ 2) * (1 + (δ * |ρ.im| / Y) ^ 2) = Y ^ 2 / δ ^ 2 + |ρ.im| ^ 2 := by
        field_simp [show Y ≠ 0 by linarith, hδ0.ne']
      have hδ_sq : δ ^ 2 ≤ 1 := by nlinarith
      have h3 : Y ^ 2 ≤ Y ^ 2 / δ ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg Y]
      nlinarith
    rw [norm_mul, mul_pow]
    calc m ρ * (‖w ρ‖ ^ 2 * ‖ρ‖ ^ 2) * (2 * Y) ^ (2 * ρ.re) * Real.log (|ρ.im| + 4)
        ≤ m ρ * (‖w ρ‖ ^ 2 * ((Y ^ 2 / δ ^ 2) * (1 + (δ * |ρ.im| / Y) ^ 2))) *
            (2 * Y) ^ (2 * ρ.re) * Real.log (|ρ.im| + 4) := by
          gcongr; exact Real.log_nonneg (by linarith [abs_nonneg ρ.im])
      _ = _ := by ring
  have hsum_G : ∑ ρ ∈ S, m ρ * ‖w ρ‖ ^ 2 * (2 * Y) ^ (2 * ρ.re) * Real.log (|ρ.im| + 4) ≤
      ∑ ρ ∈ S, m ρ * ‖w ρ‖ ^ 2 * (2 * Y) ^ (2 * ρ.re) *
        (1 + (δ * |ρ.im| / Y) ^ 2) * Real.log (|ρ.im| + 4) := Finset.sum_le_sum fun ρ _ ↦ by
      have h1 : 1 ≤ 1 + (δ * |ρ.im| / Y) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      have hlog_nn : 0 ≤ Real.log (|ρ.im| + 4) := Real.log_nonneg (by linarith [abs_nonneg ρ.im])
      calc m ρ * ‖w ρ‖ ^ 2 * (2 * Y) ^ (2 * ρ.re) * Real.log (|ρ.im| + 4)
          = m ρ * ‖w ρ‖ ^ 2 * (2 * Y) ^ (2 * ρ.re) * 1 * Real.log (|ρ.im| + 4) := by ring
        _ ≤ m ρ * ‖w ρ‖ ^ 2 * (2 * Y) ^ (2 * ρ.re) *
              (1 + (δ * |ρ.im| / Y) ^ 2) * Real.log (|ρ.im| + 4) := by gcongr
  have h1 : (2 / δ) * (∫ s in (M₁ : ℝ)..((M₂ : ℝ) + 1), ‖G s‖ ^ 2) ≤
      (2 / δ) * (C₀ * Y * ∑ ρ ∈ S, m ρ * ‖w ρ‖ ^ 2 * (2 * Y) ^ (2 * ρ.re) *
        (1 + (δ * |ρ.im| / Y) ^ 2) * Real.log (|ρ.im| + 4)) :=
    mul_le_mul_of_nonneg_left (hG_int.trans (mul_le_mul_of_nonneg_left hsum_G (by positivity)))
      (by positivity)
  have h2 : (2 * δ) * (∫ t in (M₁ : ℝ)..((M₂ : ℝ) + 1), ‖H t‖ ^ 2) ≤
      (2 * δ) * ((4 / Y ^ 2) * (C₀ * Y * ((Y ^ 2 / δ ^ 2) * ∑ ρ ∈ S, m ρ * ‖w ρ‖ ^ 2 *
        (2 * Y) ^ (2 * ρ.re) * (1 + (δ * |ρ.im| / Y) ^ 2) * Real.log (|ρ.im| + 4)))) :=
    mul_le_mul_of_nonneg_left (hH_le_G.trans (mul_le_mul_of_nonneg_left
      (hH_int.trans (mul_le_mul_of_nonneg_left hsum_H (by positivity))) (by positivity)))
      (by positivity)
  calc ∑ k ∈ Finset.Icc M₁ M₂, ‖G ((k : ℝ) + 1 / 2)‖ ^ 2
      ≤ (2 / δ) * (∫ s in (M₁ : ℝ)..((M₂ : ℝ) + 1), ‖G s‖ ^ 2) +
          (2 * δ) * (∫ t in (M₁ : ℝ)..((M₂ : ℝ) + 1), ‖H t‖ ^ 2) := hdisc
    _ ≤ _ := by
        have heq : (2 / δ) * (C₀ * Y * ∑ ρ ∈ S, m ρ * ‖w ρ‖ ^ 2 * (2 * Y) ^ (2 * ρ.re) *
              (1 + (δ * |ρ.im| / Y) ^ 2) * Real.log (|ρ.im| + 4)) +
            (2 * δ) * ((4 / Y ^ 2) * (C₀ * Y * ((Y ^ 2 / δ ^ 2) * ∑ ρ ∈ S, m ρ * ‖w ρ‖ ^ 2 *
              (2 * Y) ^ (2 * ρ.re) * (1 + (δ * |ρ.im| / Y) ^ 2) * Real.log (|ρ.im| + 4)))) =
            (10 * C₀ / δ) * Y * ∑ ρ ∈ S, m ρ * ‖w ρ‖ ^ 2 * (2 * Y) ^ (2 * ρ.re) *
              (1 + (δ * |ρ.im| / Y) ^ 2) * Real.log (|ρ.im| + 4) := by
          field_simp [show Y ≠ 0 by linarith, hδ0.ne']; ring
        linarith

lemma intervalIntegrable_psi_sub_self_sq (a b : ℝ) :
    IntervalIntegrable (fun u ↦ (Chebyshev.psi u - u) ^ 2) MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff]
  refine MeasureTheory.Integrable.mono'
    (integrableOn_const (C := (Chebyshev.psi (max a b) + max |a| |b|) ^ 2)
      (hs := measure_Ioc_lt_top.ne))
    ((Chebyshev.psi_mono.measurable.sub measurable_id).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Set.mem_uIoc] at hu
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hu1 : -max |a| |b| ≤ u := by
    rcases hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      linarith [neg_abs_le a, neg_abs_le b, le_max_left |a| |b|, le_max_right |a| |b|]
  have hu2 : u ≤ max |a| |b| := by
    rcases hu with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
      linarith [le_abs_self a, le_abs_self b, le_max_left |a| |b|, le_max_right |a| |b|]
  have hu3 : u ≤ max a b := by
    rcases hu with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [le_max_left a b, le_max_right a b]
  have habs : |Chebyshev.psi u - u| ≤ Chebyshev.psi (max a b) + max |a| |b| := by
    calc |Chebyshev.psi u - u| ≤ |Chebyshev.psi u| + |u| := abs_sub _ _
      _ = Chebyshev.psi u + |u| := by rw [abs_of_nonneg (Chebyshev.psi_nonneg u)]
      _ ≤ Chebyshev.psi (max a b) + max |a| |b| :=
          add_le_add (Chebyshev.psi_mono hu3) (abs_le.mpr ⟨hu1, hu2⟩)
  have hnn : 0 ≤ Chebyshev.psi (max a b) + max |a| |b| :=
    add_nonneg (Chebyshev.psi_nonneg _) (le_trans (abs_nonneg a) (le_max_left |a| |b|))
  exact sq_le_sq.mpr (by rw [abs_of_nonneg hnn]; exact habs)

lemma intervalIntegrable_psi_sub_self_max_sq (h a b : ℝ) :
    IntervalIntegrable (fun t ↦ (Chebyshev.psi (max (t - h) 0) - max (t - h) 0) ^ 2)
      MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff]
  refine MeasureTheory.Integrable.mono'
    (integrableOn_const (C := (Chebyshev.psi (max (max (a - h) 0) (max (b - h) 0)) +
      max (max (a - h) 0) (max (b - h) 0)) ^ 2) (hs := measure_Ioc_lt_top.ne))
    (((Chebyshev.psi_mono.measurable.comp ((measurable_id.sub measurable_const).max
      measurable_const)).sub ((measurable_id.sub measurable_const).max measurable_const)).pow_const
      2).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Set.mem_uIoc] at ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 : 0 ≤ max (t - h) 0 := le_max_right _ _
  have h2 : max (t - h) 0 ≤ max (max (a - h) 0) (max (b - h) 0) := by
    rcases ht with ⟨_, h2'⟩ | ⟨_, h2'⟩
    · exact max_le ((sub_le_sub_right h2' h).trans (le_trans (le_max_left _ _) (le_max_right _ _)))
        (le_trans (le_max_right _ _) (le_max_left _ _))
    · exact max_le ((sub_le_sub_right h2' h).trans (le_trans (le_max_left _ _) (le_max_left _ _)))
        (le_trans (le_max_right _ _) (le_max_left _ _))
  have habs : |Chebyshev.psi (max (t - h) 0) - max (t - h) 0| ≤
      Chebyshev.psi (max (max (a - h) 0) (max (b - h) 0)) +
        max (max (a - h) 0) (max (b - h) 0) := by
    calc |Chebyshev.psi (max (t - h) 0) - max (t - h) 0|
        ≤ |Chebyshev.psi (max (t - h) 0)| + |max (t - h) 0| := abs_sub _ _
      _ = Chebyshev.psi (max (t - h) 0) + max (t - h) 0 := by
          rw [abs_of_nonneg (Chebyshev.psi_nonneg _), abs_of_nonneg h1]
      _ ≤ Chebyshev.psi (max (max (a - h) 0) (max (b - h) 0)) +
            max (max (a - h) 0) (max (b - h) 0) := add_le_add (Chebyshev.psi_mono h2) h2
  have hnn : 0 ≤ Chebyshev.psi (max (max (a - h) 0) (max (b - h) 0)) +
      max (max (a - h) 0) (max (b - h) 0) :=
    add_nonneg (Chebyshev.psi_nonneg _) (le_trans (le_max_right _ _) (le_max_left _ _))
  exact sq_le_sq.mpr (by rw [abs_of_nonneg hnn]; exact habs)

lemma intervalIntegrable_shortIntervalCenteredSum_sq (x h a b : ℝ) :
    IntervalIntegrable (fun t ↦ (shortIntervalCenteredSum x h t) ^ 2) MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff]
  set M : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |vonMangoldtCentered n|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine MeasureTheory.Integrable.mono'
    (integrableOn_const (C := M ^ 2) (hs := measure_Ioc_lt_top.ne))
    ((measurable_shortIntervalCenteredSum x h).pow_const 2).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have habs : |shortIntervalCenteredSum x h t| ≤ M := by
    rw [shortIntervalCenteredSum_def]; dsimp only [M]
    calc |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ t - h < (n : ℝ) ∧ (n : ℝ) ≤ t),
            vonMangoldtCentered n|
        ≤ ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ t - h < (n : ℝ) ∧ (n : ℝ) ≤ t),
            |vonMangoldtCentered n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |vonMangoldtCentered n| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  exact sq_le_sq.mpr (by rw [abs_of_nonneg hM_nn]; exact habs)

private lemma exists_sum_dyadic_halfInt_cpow_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y Z T' B₀ : ℝ}, 8 ≤ Z → Z ≤ Y →
      T' ≤ Z / 2 → 1 / 2 ≤ B₀ → B₀ ≤ 1 →
      (∀ ρ ∈ RiemannZeta.zetaZerosInBox 0 Y, ρ.re ≤ B₀) →
      ∑ k ∈ Finset.Icc ⌊Z / 2⌋₊ ⌊Z⌋₊,
        ‖∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (1 / ρ) *
            (((k : ℝ) + 1 / 2 : ℝ) : ℂ) ^ ρ‖ ^ 2 ≤
        C * Z ^ (2 * B₀ + 1) * Real.log (2 * Y) := by
  obtain ⟨C_inv, hC_inv, hinv_sq⟩ := exists_sum_zetaZeroOrder_div_norm_sq_le
  obtain ⟨C_h, hC_h, hhalf⟩ := exists_sum_halfInt_cpow_sq_le
  refine ⟨128 * C_h * C_inv, by positivity,
    fun {Y Z T' B₀} hZ hZY hT'_le_Z2 hB₀_lo hB₀_hi hzero ↦ ?_⟩
  set M₁ : ℕ := ⌊Z / 2⌋₊; set M₂ : ℕ := ⌊Z⌋₊
  have hM₁_ge : 4 ≤ M₁ := Nat.le_floor (by linarith)
  have hM₁₂ : M₁ ≤ M₂ := Nat.floor_mono (by linarith)
  have hM₂_le_2M₁ : M₂ ≤ 2 * M₁ + 1 := by
    have h1 : (M₂ : ℝ) ≤ Z := Nat.floor_le (by linarith)
    have h2 : Z / 2 < (M₁ : ℝ) + 1 := Nat.lt_floor_add_one (Z / 2)
    have h3 : (M₂ : ℝ) < ((2 * M₁ + 2 : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp h3)
  have hT'_le_Y : T' ≤ Y := by linarith
  set S : Finset ℂ := RiemannZeta.zetaZerosInBox 0 T'
  have hS_sub : S ⊆ RiemannZeta.zetaZerosInBox 0 Y := fun ρ hρ ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
    exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨h1, h2, h3, h4.trans hT'_le_Y⟩
  have hblk_bd : ∀ (A B : ℕ) (Y_blk : ℝ), 4 ≤ Y_blk → Z / 2 ≤ Y_blk → Y_blk / 2 ≤ (A : ℝ) →
      A ≤ B → (B : ℝ) + 1 ≤ Y_blk → Y_blk ≤ 2 * Z →
      ∑ k ∈ Finset.Icc A B, ‖∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (1 / ρ) *
        (((k : ℝ) + 1 / 2 : ℝ) : ℂ) ^ ρ‖ ^ 2 ≤
      64 * C_h * C_inv * Z ^ (2 * B₀ + 1) * Real.log (2 * Y) := by
    intro A B Y_blk hYb1 hYb_lo hYbA hAB hYbB hYbZ
    have hZ_pow : (2 * Y_blk) ^ (2 * B₀) ≤ 16 * Z ^ (2 * B₀) := by
      have h4B : (4 : ℝ) ^ (2 * B₀) ≤ 16 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show 2 * B₀ ≤ 2 by linarith)).trans_eq
          (by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num)
      calc (2 * Y_blk) ^ (2 * B₀) ≤ (4 * Z) ^ (2 * B₀) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
        _ = (4 : ℝ) ^ (2 * B₀) * Z ^ (2 * B₀) := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 16 * Z ^ (2 * B₀) := mul_le_mul_of_nonneg_right h4B (by positivity)
    have hlog2Y_nn : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
    have hsum_bd : ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℝ) * ‖(1 : ℂ) / ρ‖ ^ 2 *
          (2 * Y_blk) ^ (2 * ρ.re) * (1 + (1 * |ρ.im| / Y_blk) ^ 2) * Real.log (|ρ.im| + 4) ≤
        32 * C_inv * Z ^ (2 * B₀) * Real.log (2 * Y) := by
      simp only [one_mul]
      calc ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℝ) * ‖(1 : ℂ) / ρ‖ ^ 2 *
              (2 * Y_blk) ^ (2 * ρ.re) * (1 + (|ρ.im| / Y_blk) ^ 2) * Real.log (|ρ.im| + 4)
          ≤ ∑ ρ ∈ S, ((RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ^ 2) *
              ((16 * Z ^ (2 * B₀)) * 2 * Real.log (2 * Y)) := by
            refine Finset.sum_le_sum fun ρ hρ ↦ ?_
            have him_T' : |ρ.im| ≤ T' := (RiemannZeta.mem_zetaZerosInBox.mp hρ).2.2.2
            have him_le : |ρ.im| ≤ Y_blk := him_T'.trans (by linarith)
            have h1_im : 1 + (|ρ.im| / Y_blk) ^ 2 ≤ 2 := by
              have hdiv : |ρ.im| / Y_blk ≤ 1 := (div_le_one (by positivity)).mpr him_le
              nlinarith [sq_nonneg (1 - |ρ.im| / Y_blk), show 0 ≤ |ρ.im| / Y_blk by positivity]
            have hpow : (2 * Y_blk) ^ (2 * ρ.re) ≤ 16 * Z ^ (2 * B₀) :=
              (Real.rpow_le_rpow_of_exponent_le (by linarith)
                (by linarith [hzero ρ (hS_sub hρ)])).trans hZ_pow
            have hlog_nn : 0 ≤ Real.log (|ρ.im| + 4) :=
              Real.log_nonneg (by linarith [abs_nonneg ρ.im])
            have hlog : Real.log (|ρ.im| + 4) ≤ Real.log (2 * Y) :=
              Real.log_le_log (by positivity) (by linarith)
            rw [norm_div, norm_one, one_div, inv_pow, ← div_eq_mul_inv]
            calc ((RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ^ 2) * (2 * Y_blk) ^ (2 * ρ.re) *
                  (1 + (|ρ.im| / Y_blk) ^ 2) * Real.log (|ρ.im| + 4)
                ≤ ((RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ^ 2) * (16 * Z ^ (2 * B₀)) *
                    2 * Real.log (2 * Y) := by gcongr
              _ = _ := by ring
        _ = (32 * Z ^ (2 * B₀) * Real.log (2 * Y)) *
              ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (32 * Z ^ (2 * B₀) * Real.log (2 * Y)) * C_inv :=
            mul_le_mul_of_nonneg_left (hinv_sq hS_sub) (mul_nonneg (by positivity) hlog2Y_nn)
        _ = _ := by ring
    have h1 := hhalf Y_blk 1 T' (S := S) hYb1 zero_lt_one le_rfl hYbA hAB hYbB
      (Finset.Subset.refl _) (fun ρ ↦ 1 / ρ)
    rw [div_one] at h1
    calc ∑ k ∈ Finset.Icc A B, ‖∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (1 / ρ) *
            (((k : ℝ) + 1 / 2 : ℝ) : ℂ) ^ ρ‖ ^ 2
        ≤ C_h * Y_blk * (32 * C_inv * Z ^ (2 * B₀) * Real.log (2 * Y)) :=
          h1.trans (mul_le_mul_of_nonneg_left hsum_bd (by positivity))
      _ ≤ C_h * (2 * Z) * (32 * C_inv * Z ^ (2 * B₀) * Real.log (2 * Y)) := by gcongr
      _ = 64 * C_h * C_inv * (Z * Z ^ (2 * B₀)) * Real.log (2 * Y) := by ring
      _ = 64 * C_h * C_inv * Z ^ (2 * B₀ + 1) * Real.log (2 * Y) := by
          rw [add_comm (2 * B₀) 1, Real.rpow_add (by positivity), Real.rpow_one]
  set M_mid : ℕ := min M₂ (2 * M₁ - 1)
  have hM₁_real : (4 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁_ge
  have hM₁_Z2 : (M₁ : ℝ) ≤ Z / 2 := Nat.floor_le (by linarith)
  have hZ2_le_2M₁ : Z / 2 ≤ 2 * (M₁ : ℝ) := by
    have := Nat.lt_floor_add_one (Z / 2); linarith
  have hpartA : ∑ k ∈ Finset.Icc M₁ M_mid, ‖∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (1 / ρ) *
        (((k : ℝ) + 1 / 2 : ℝ) : ℂ) ^ ρ‖ ^ 2 ≤
      64 * C_h * C_inv * Z ^ (2 * B₀ + 1) * Real.log (2 * Y) := by
    have hle_mid : (M_mid : ℝ) + 1 ≤ 2 * (M₁ : ℝ) := by
      have : M_mid + 1 ≤ 2 * M₁ := by dsimp only [M_mid]; omega
      exact_mod_cast this
    exact hblk_bd M₁ M_mid (2 * (M₁ : ℝ)) (by linarith) hZ2_le_2M₁ (by linarith)
      (by dsimp only [M_mid]; omega) hle_mid (by linarith)
  have hpartB : ∑ k ∈ Finset.Icc (2 * M₁) M₂, ‖∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
        (1 / ρ) * (((k : ℝ) + 1 / 2 : ℝ) : ℂ) ^ ρ‖ ^ 2 ≤
      64 * C_h * C_inv * Z ^ (2 * B₀ + 1) * Real.log (2 * Y) := by
    rcases lt_or_ge M₂ (2 * M₁) with hlt | hge
    · rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty]
      exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
    · have hle_M₂ : (M₂ : ℝ) + 1 ≤ 4 * (M₁ : ℝ) := by
        have : M₂ + 1 ≤ 4 * M₁ := by omega
        exact_mod_cast this
      exact hblk_bd (2 * M₁) M₂ (4 * (M₁ : ℝ)) (by linarith) (by linarith) (by push_cast; linarith)
        hge hle_M₂ (by linarith)
  have hunion : Finset.Icc M₁ M₂ ⊆ Finset.Icc M₁ M_mid ∪ Finset.Icc (2 * M₁) M₂ := by
    intro k hk; simp only [Finset.mem_Icc, Finset.mem_union, M_mid] at hk ⊢; omega
  calc ∑ k ∈ Finset.Icc M₁ M₂, ‖∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (1 / ρ) *
          (((k : ℝ) + 1 / 2 : ℝ) : ℂ) ^ ρ‖ ^ 2
      ≤ ∑ k ∈ Finset.Icc M₁ M_mid ∪ Finset.Icc (2 * M₁) M₂, _ :=
        Finset.sum_le_sum_of_subset_of_nonneg hunion fun _ _ _ ↦ sq_nonneg _
    _ ≤ (∑ k ∈ Finset.Icc M₁ M_mid, _) + ∑ k ∈ Finset.Icc (2 * M₁) M₂, _ :=
        sum_union_le_of_nonneg _ _ fun _ _ ↦ sq_nonneg _
    _ ≤ _ := by linarith [hpartA, hpartB]

private lemma unit_integral_psi_sub_self_le {C_p Y Z T' B₀ : ℝ} {k : ℕ}
    (hC_p : 0 < C_p) (hZ : 8 ≤ Z) (hZY : Z ≤ Y) (hB₀_lo : 1 / 2 ≤ B₀)
    (hk_lo : ⌊Z / 2⌋₊ ≤ k) (hk_hi : k ≤ ⌊Z⌋₊)
    (hper : ‖(Chebyshev.psi ((k : ℝ) + 1 / 2) : ℂ) - (((k : ℝ) + 1 / 2 : ℝ) : ℂ) +
      ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (((k : ℝ) + 1 / 2 : ℝ) : ℂ) ^ ρ / ρ‖ ≤
      C_p * (((k : ℝ) + 1 / 2) * (Real.log ((k : ℝ) + 1 / 2)) ^ 2 / max (Z / 8) 2 +
        Real.log ((k : ℝ) + 1 / 2))) :
    ∫ u in (k : ℝ)..((k : ℝ) + 1), (Chebyshev.psi u - u) ^ 2 ≤
      4 * ‖∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (1 / ρ) *
          (((k : ℝ) + 1 / 2 : ℝ) : ℂ) ^ ρ‖ ^ 2 +
        (4 * 2312 * C_p ^ 2 + 1) * Z ^ (2 * B₀) * (Real.log (2 * Y)) ^ 2 := by
  have hsq_add : ∀ a b c : ℝ, 0 ≤ c → c ≤ a + b → c ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 :=
    fun a b c hc h ↦ by nlinarith [sq_nonneg (a - b)]
  set S : Finset ℂ := RiemannZeta.zetaZerosInBox 0 T'
  set x_k : ℝ := (k : ℝ) + 1 / 2
  have hk_ge : 4 ≤ k := (Nat.le_floor (by linarith)).trans hk_lo
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
  have hk_le_Z : (k : ℝ) ≤ Z := (Nat.cast_le.mpr hk_hi).trans (Nat.floor_le (by linarith))
  have hxk_le_2Z : x_k ≤ 2 * Z := by dsimp only [x_k]; linarith
  have hlog2Z_ge2 : 2 ≤ Real.log (2 * Z) := by
    have h16 : Real.exp 2 ≤ 2 * Z := by
      have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have hexp2 : Real.exp 2 ≤ 9 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
      linarith
    exact (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) h16)
  have herr_k : |Chebyshev.psi x_k - x_k| ≤
      ‖∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (1 / ρ) * (x_k : ℂ) ^ ρ‖ +
        C_p * ((2 * Z) * (Real.log (2 * Z)) ^ 2 / max (Z / 8) 2 + Real.log (2 * Z)) := by
    have htri : |Chebyshev.psi x_k - x_k| ≤ ‖(Chebyshev.psi x_k : ℂ) - (x_k : ℂ) +
          ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x_k : ℂ) ^ ρ / ρ‖ +
        ‖∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x_k : ℂ) ^ ρ / ρ‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      simpa only [add_sub_cancel_right, Complex.ofReal_sub] using norm_sub_le
        ((Chebyshev.psi x_k : ℂ) - (x_k : ℂ) +
          ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x_k : ℂ) ^ ρ / ρ)
        (∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x_k : ℂ) ^ ρ / ρ)
    have hsum_eq : ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x_k : ℂ) ^ ρ / ρ =
        ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (1 / ρ) * (x_k : ℂ) ^ ρ :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have hlog_xk : Real.log x_k ≤ Real.log (2 * Z) :=
      Real.log_le_log (by dsimp only [x_k]; positivity) hxk_le_2Z
    have h1 : x_k * (Real.log x_k) ^ 2 / max (Z / 8) 2 + Real.log x_k ≤
        (2 * Z) * (Real.log (2 * Z)) ^ 2 / max (Z / 8) 2 + Real.log (2 * Z) := by
      have hlog_nn : 0 ≤ Real.log x_k := Real.log_nonneg (by dsimp only [x_k]; linarith)
      have hlog_sq_le : (Real.log x_k) ^ 2 ≤ (Real.log (2 * Z)) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg hlog_nn,
          abs_of_nonneg (hlog_nn.trans hlog_xk)]; exact hlog_xk)
      have hnum : x_k * (Real.log x_k) ^ 2 ≤ (2 * Z) * (Real.log (2 * Z)) ^ 2 :=
        mul_le_mul hxk_le_2Z hlog_sq_le (sq_nonneg _) (by linarith)
      exact add_le_add (div_le_div_of_nonneg_right hnum (by positivity)) hlog_xk
    rw [hsum_eq] at htri hper
    exact htri.trans ((add_le_add
      (hper.trans (mul_le_mul_of_nonneg_left h1 hC_p.le)) le_rfl).trans_eq (add_comm _ _))
  have hpt_u : ∀ u ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1), (Chebyshev.psi u - u) ^ 2 ≤
        4 * ‖∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (1 / ρ) * (x_k : ℂ) ^ ρ‖ ^ 2 +
          4 * (C_p * ((2 * Z) * (Real.log (2 * Z)) ^ 2 / max (Z / 8) 2 +
            Real.log (2 * Z))) ^ 2 + 1 := by
    intro u hu
    rw [Set.mem_Ioo] at hu
    have hpsi_u : Chebyshev.psi u = Chebyshev.psi x_k := by
      have hfl_u : ⌊u⌋₊ = k := (Nat.floor_eq_iff (by linarith [hu.1])).mpr ⟨hu.1.le, hu.2⟩
      have hfl_x : ⌊x_k⌋₊ = k := (Nat.floor_eq_iff (by dsimp only [x_k]; linarith)).mpr
          ⟨by dsimp only [x_k]; linarith, by dsimp only [x_k]; linarith⟩
      rw [Chebyshev.psi, Chebyshev.psi, hfl_u, hfl_x]
    have hux : |u - x_k| ≤ 1 / 2 := abs_le.mpr ⟨by dsimp only [x_k]; linarith [hu.1],
      by dsimp only [x_k]; linarith [hu.2]⟩
    have hdiff : |Chebyshev.psi u - u| ≤ |Chebyshev.psi x_k - x_k| + 1 / 2 := by
      rw [hpsi_u]
      have := abs_sub (Chebyshev.psi x_k - x_k) (u - x_k)
      simpa [sub_sub_sub_cancel_right] using this.trans (by linarith)
    have hsq_u : (Chebyshev.psi u - u) ^ 2 ≤ 2 * (Chebyshev.psi x_k - x_k) ^ 2 + 1 / 2 := by
      rw [← sq_abs (Chebyshev.psi u - u), ← sq_abs (Chebyshev.psi x_k - x_k)]
      calc |Chebyshev.psi u - u| ^ 2 ≤ 2 * |Chebyshev.psi x_k - x_k| ^ 2 + 2 * (1 / 2 : ℝ) ^ 2 :=
            hsq_add _ (1 / 2) _ (abs_nonneg _) hdiff
        _ = 2 * |Chebyshev.psi x_k - x_k| ^ 2 + 1 / 2 := by norm_num
    have hsq_xk : (Chebyshev.psi x_k - x_k) ^ 2 ≤
        2 * ‖∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (1 / ρ) * (x_k : ℂ) ^ ρ‖ ^ 2 +
          2 * (C_p * ((2 * Z) * (Real.log (2 * Z)) ^ 2 / max (Z / 8) 2 +
            Real.log (2 * Z))) ^ 2 := by
      rw [← sq_abs (Chebyshev.psi x_k - x_k)]
      exact hsq_add _ _ _ (abs_nonneg _) herr_k
    linarith
  have herr_sq : (C_p * ((2 * Z) * (Real.log (2 * Z)) ^ 2 / max (Z / 8) 2 + Real.log (2 * Z))) ^ 2 ≤
      2312 * C_p ^ 2 * Z ^ (2 * B₀) * (Real.log (2 * Y)) ^ 2 := by
    have hdiv : (2 * Z) * (Real.log (2 * Z)) ^ 2 / max (Z / 8) 2 ≤ 16 * (Real.log (2 * Z)) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (2 * Z) * (Real.log (2 * Z)) ^ 2 =
          (16 * (Real.log (2 * Z)) ^ 2) * (Z / 8) := by ring
      rw [h1]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    have hlog_sq : Real.log (2 * Z) ≤ (Real.log (2 * Z)) ^ 2 := by nlinarith
    have h1 : (2 * Z) * (Real.log (2 * Z)) ^ 2 / max (Z / 8) 2 + Real.log (2 * Z) ≤
        17 * (Real.log (2 * Z)) ^ 2 := by linarith
    have hlog2Z_sq_le : (Real.log (2 * Z)) ^ 2 ≤ 8 * Z ^ (2 * B₀) := by
      have hl1 := log_le_rpow_div (by positivity : 0 < 2 * Z) (by norm_num : (0 : ℝ) < 1 / 2)
      have hl2 : Real.log (2 * Z) ≤ 2 * (2 * Z) ^ (1 / 2 : ℝ) := by convert hl1 using 1; norm_num
      have hl3 : (Real.log (2 * Z)) ^ 2 ≤ (2 * (2 * Z) ^ (1 / 2 : ℝ)) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg (by positivity)]
          exact hl2)
      have hrp : ((2 * Z) ^ (1 / 2 : ℝ)) ^ 2 = 2 * Z := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hZ_le : Z ≤ Z ^ (2 * B₀) := (Real.rpow_one Z).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
      calc (Real.log (2 * Z)) ^ 2 ≤ 4 * ((2 * Z) ^ (1 / 2 : ℝ)) ^ 2 := by linarith
        _ = 8 * Z := by rw [hrp]; ring
        _ ≤ 8 * Z ^ (2 * B₀) := by gcongr
    have hlog_ZY : (Real.log (2 * Z)) ^ 2 ≤ (Real.log (2 * Y)) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (Real.log_nonneg (by linarith)),
          abs_of_nonneg (Real.log_nonneg (by linarith))]
        exact Real.log_le_log (by positivity) (by linarith))
    have hbase_sq : (C_p * ((2 * Z) * (Real.log (2 * Z)) ^ 2 / max (Z / 8) 2 +
        Real.log (2 * Z))) ^ 2 ≤ (C_p * (17 * (Real.log (2 * Z)) ^ 2)) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left h1 hC_p.le)
    calc (C_p * ((2 * Z) * (Real.log (2 * Z)) ^ 2 / max (Z / 8) 2 + Real.log (2 * Z))) ^ 2
        ≤ 289 * C_p ^ 2 * (Real.log (2 * Z)) ^ 2 * (Real.log (2 * Z)) ^ 2 :=
          hbase_sq.trans_eq (by ring)
      _ ≤ 289 * C_p ^ 2 * (8 * Z ^ (2 * B₀)) * (Real.log (2 * Y)) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog2Z_sq_le (by positivity))
            hlog_ZY (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hlog2Y_sq_ge1 : 1 ≤ (Real.log (2 * Y)) ^ 2 := by
    have : 2 ≤ Real.log (2 * Y) := hlog2Z_ge2.trans (Real.log_le_log (by positivity) (by linarith))
    nlinarith
  have hZ_ge1 : 1 ≤ Z ^ (2 * B₀) := Real.one_le_rpow (by linarith) (by linarith)
  have hint_k : ∫ u in (k : ℝ)..((k : ℝ) + 1), (Chebyshev.psi u - u) ^ 2 ≤
      4 * ‖∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (1 / ρ) * (x_k : ℂ) ^ ρ‖ ^ 2 +
        4 * (C_p * ((2 * Z) * (Real.log (2 * Z)) ^ 2 / max (Z / 8) 2 +
          Real.log (2 * Z))) ^ 2 + 1 := by
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine (MeasureTheory.setIntegral_mono_on
      ((intervalIntegrable_psi_sub_self_sq (k : ℝ)
        ((k : ℝ) + 1)).1.mono_set Set.Ioo_subset_Ioc_self)
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo hpt_u).trans_eq ?_
    simp
  have h1_le : (1 : ℝ) ≤ Z ^ (2 * B₀) * (Real.log (2 * Y)) ^ 2 :=
    one_le_mul_of_one_le_of_one_le hZ_ge1 hlog2Y_sq_ge1
  calc ∫ u in (k : ℝ)..((k : ℝ) + 1), (Chebyshev.psi u - u) ^ 2
      ≤ 4 * ‖∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (1 / ρ) * (x_k : ℂ) ^ ρ‖ ^ 2 +
          4 * (2312 * C_p ^ 2 * Z ^ (2 * B₀) * (Real.log (2 * Y)) ^ 2) +
          Z ^ (2 * B₀) * (Real.log (2 * Y)) ^ 2 := by linarith
    _ = 4 * ‖∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (1 / ρ) * (x_k : ℂ) ^ ρ‖ ^ 2 +
          (4 * 2312 * C_p ^ 2 + 1) * Z ^ (2 * B₀) * (Real.log (2 * Y)) ^ 2 := by ring

private lemma exists_integral_psi_sub_self_dyadic_le :
    ∃ D : ℝ, 0 < D ∧ ∀ {Y Z B₀ : ℝ}, 8 ≤ Z → Z ≤ Y → 1 / 2 ≤ B₀ → B₀ ≤ 1 →
      (∀ ρ ∈ RiemannZeta.zetaZerosInBox 0 Y, ρ.re ≤ B₀) →
      ∫ u in (Z / 2)..Z, (Chebyshev.psi u - u) ^ 2 ≤
        D * Z ^ (2 * B₀ + 1) * (Real.log (2 * Y)) ^ 2 := by
  obtain ⟨C_p, hC_p, hexp⟩ := RiemannZeta.exists_psi_truncated_explicit_formula
  obtain ⟨C_d, hC_d, hhalf_bd⟩ := exists_sum_dyadic_halfInt_cpow_sq_le
  refine ⟨4 * C_d + 4 * 2312 * C_p ^ 2 + 1, by positivity,
    fun {Y Z B₀} hZ hZY hB₀_lo hB₀_hi hzero ↦ ?_⟩
  set M₁ : ℕ := ⌊Z / 2⌋₊; set M₂ : ℕ := ⌊Z⌋₊
  have hM₁_ge : 4 ≤ M₁ := Nat.le_floor (by linarith)
  have hM₁₂ : M₁ ≤ M₂ := Nat.floor_mono (by linarith)
  obtain ⟨T', hT'lo, hT'hi, hT'⟩ := hexp (max (Z / 8) 2) (le_max_right _ _)
  have hmax_le : max (Z / 8) 2 ≤ Z / 4 := max_le (by linarith) (by linarith)
  have hT'_le_Z2 : T' ≤ Z / 2 := by linarith
  have hcov : ∫ u in (Z / 2)..Z, (Chebyshev.psi u - u) ^ 2 ≤
      ∑ k ∈ Finset.Icc M₁ M₂, ∫ u in (k : ℝ)..((k : ℝ) + 1), (Chebyshev.psi u - u) ^ 2 := by
    rw [sum_Icc_unit_intervalIntegral hM₁₂
      fun k _ ↦ intervalIntegrable_psi_sub_self_sq (k : ℝ) ((k : ℝ) + 1)]
    exact intervalIntegral.integral_mono_interval (Nat.floor_le (by linarith))
      (by linarith) (Nat.lt_floor_add_one Z).le (MeasureTheory.ae_of_all _ fun _ ↦ sq_nonneg _)
      (intervalIntegrable_psi_sub_self_sq (M₁ : ℝ) ((M₂ : ℝ) + 1))
  have hcard_le : ((Finset.Icc M₁ M₂).card : ℝ) ≤ Z := by
    rw [Nat.card_Icc]; have : M₂ + 1 - M₁ ≤ M₂ := by omega
    exact (by exact_mod_cast this : ((M₂ + 1 - M₁ : ℕ) : ℝ) ≤ M₂).trans (Nat.floor_le (by linarith))
  have hunit_sum :
      ∑ k ∈ Finset.Icc M₁ M₂, ∫ u in (k : ℝ)..((k : ℝ) + 1), (Chebyshev.psi u - u) ^ 2 ≤
      4 * (C_d * Z ^ (2 * B₀ + 1) * Real.log (2 * Y)) +
        Z * ((4 * 2312 * C_p ^ 2 + 1) * Z ^ (2 * B₀) * (Real.log (2 * Y)) ^ 2) := by
    have hsum1 : ∑ k ∈ Finset.Icc M₁ M₂, ∫ u in (k : ℝ)..((k : ℝ) + 1), (Chebyshev.psi u - u) ^ 2 ≤
        ∑ k ∈ Finset.Icc M₁ M₂,
          (4 * ‖∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
            (RiemannZeta.zetaZeroOrder ρ : ℂ) * (1 / ρ) *
              (((k : ℝ) + 1 / 2 : ℝ) : ℂ) ^ ρ‖ ^ 2 +
            (4 * 2312 * C_p ^ 2 + 1) * Z ^ (2 * B₀) * (Real.log (2 * Y)) ^ 2) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_mem := Finset.mem_Icc.mp hk
      have hk_ge : 4 ≤ k := hM₁_ge.trans hk_mem.1
      have hk_ge_max : max (Z / 8) 2 + 1 ≤ (k : ℝ) := by
        have : Z / 2 - 1 ≤ (M₁ : ℝ) := by linarith [Nat.lt_floor_add_one (Z / 2)]
        have : (M₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_mem.1
        linarith
      have hper := hT' k (by omega) hk_ge_max
      dsimp only at hper
      exact unit_integral_psi_sub_self_le hC_p hZ hZY hB₀_lo hk_mem.1 hk_mem.2 hper
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum1
    have h1 := mul_le_mul_of_nonneg_left
      (hhalf_bd hZ hZY hT'_le_Z2 hB₀_lo hB₀_hi hzero) (by norm_num : (0 : ℝ) ≤ 4)
    have h2 := mul_le_mul_of_nonneg_right hcard_le (by positivity :
      0 ≤ (4 * 2312 * C_p ^ 2 + 1) * Z ^ (2 * B₀) * (Real.log (2 * Y)) ^ 2)
    linarith
  have hZ_pow_split : Z ^ (2 * B₀ + 1) = Z * Z ^ (2 * B₀) := by
    rw [add_comm, Real.rpow_add (by positivity), Real.rpow_one, mul_comm]
  have hlog2Y_ge2 : 2 ≤ Real.log (2 * Y) := by
    have h16 : Real.exp 2 ≤ 2 * Y := by
      have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have hexp2 : Real.exp 2 ≤ 9 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
      linarith
    exact (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) h16)
  have hlog_le_sq : Real.log (2 * Y) ≤ (Real.log (2 * Y)) ^ 2 := by nlinarith
  have h1 : 4 * C_d * Z ^ (2 * B₀ + 1) * Real.log (2 * Y) ≤
      4 * C_d * Z ^ (2 * B₀ + 1) * (Real.log (2 * Y)) ^ 2 :=
    mul_le_mul_of_nonneg_left hlog_le_sq (by positivity)
  calc ∫ u in (Z / 2)..Z, (Chebyshev.psi u - u) ^ 2
      ≤ 4 * (C_d * Z ^ (2 * B₀ + 1) * Real.log (2 * Y)) +
          Z * ((4 * 2312 * C_p ^ 2 + 1) * Z ^ (2 * B₀) * (Real.log (2 * Y)) ^ 2) :=
        hcov.trans hunit_sum
    _ = 4 * C_d * Z ^ (2 * B₀ + 1) * Real.log (2 * Y) +
          (4 * 2312 * C_p ^ 2 + 1) * (Z * Z ^ (2 * B₀)) * (Real.log (2 * Y)) ^ 2 := by ring
    _ ≤ 4 * C_d * Z ^ (2 * B₀ + 1) * (Real.log (2 * Y)) ^ 2 +
          (4 * 2312 * C_p ^ 2 + 1) * Z ^ (2 * B₀ + 1) * (Real.log (2 * Y)) ^ 2 := by
        have h2 : (4 * 2312 * C_p ^ 2 + 1) * (Z * Z ^ (2 * B₀)) * (Real.log (2 * Y)) ^ 2 =
            (4 * 2312 * C_p ^ 2 + 1) * Z ^ (2 * B₀ + 1) * (Real.log (2 * Y)) ^ 2 := by
          rw [hZ_pow_split]
        linarith [h1, h2]
    _ = (4 * C_d + 4 * 2312 * C_p ^ 2 + 1) * Z ^ (2 * B₀ + 1) * (Real.log (2 * Y)) ^ 2 := by ring

lemma exists_integral_psi_sub_self_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y B₀ : ℝ}, 1 ≤ Y → 1 / 2 ≤ B₀ → B₀ ≤ 1 →
      (∀ ρ ∈ RiemannZeta.zetaZerosInBox 0 Y, ρ.re ≤ B₀) →
      ∫ u in (0 : ℝ)..Y, (Chebyshev.psi u - u) ^ 2 ≤
        C * Y ^ (2 * B₀ + 1) * (Real.log (2 * Y)) ^ 2 := by
  obtain ⟨D, hD_pos, hdyad⟩ := exists_integral_psi_sub_self_dyadic_le
  set K₈ : ℝ := (Chebyshev.psi 8 + 8) ^ 2
  have hK₈_nn : 0 ≤ K₈ := sq_nonneg _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨8 * K₈ / (Real.log 2) ^ 2 + 2 * D + 1, by positivity,
    fun {Y B₀} hY1 hB₀_lo hB₀_hi hzero ↦ ?_⟩
  have hbase8 : ∀ {Z : ℝ}, 1 ≤ Z → Z ≤ 8 →
      ∫ u in (0 : ℝ)..Z, (Chebyshev.psi u - u) ^ 2 ≤
        (8 * K₈ / (Real.log 2) ^ 2 + 1) * Z ^ (2 * B₀ + 1) * (Real.log (2 * Z)) ^ 2 := by
    intro Z hZ1 hZ8
    have hpt : ∀ u ∈ Set.Icc (0 : ℝ) Z, (Chebyshev.psi u - u) ^ 2 ≤ K₈ := fun u hu ↦ by
      have hpsi_nn : 0 ≤ Chebyshev.psi u :=
        (by simp [Chebyshev.psi] : Chebyshev.psi 0 = 0) ▸ Chebyshev.psi_mono hu.1
      have hpsi_le : Chebyshev.psi u ≤ Chebyshev.psi 8 := Chebyshev.psi_mono (by linarith [hu.2])
      refine sq_le_sq.mpr ?_
      rw [abs_of_nonneg (show 0 ≤ Chebyshev.psi 8 + 8 by positivity)]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg hpsi_nn, abs_of_nonneg hu.1]; linarith [hu.2])
    have hint8 : ∫ u in (0 : ℝ)..Z, (Chebyshev.psi u - u) ^ 2 ≤ K₈ * Z :=
      (intervalIntegral.integral_mono_on (by linarith)
        (intervalIntegrable_psi_sub_self_sq 0 Z)
        (intervalIntegrable_const (c := _)) hpt).trans_eq (by simp [mul_comm])
    have hZ_pow : Z ≤ Z ^ (2 * B₀ + 1) := by
      have h1 : 1 ≤ Z ^ (2 * B₀) := Real.one_le_rpow hZ1 (by linarith)
      calc Z = 1 * Z := (one_mul Z).symm
        _ ≤ Z ^ (2 * B₀) * Z := mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = Z ^ (2 * B₀ + 1) := by
            rw [add_comm, Real.rpow_add (by linarith), Real.rpow_one, mul_comm]
    have hlog_ge : (Real.log 2) ^ 2 ≤ (Real.log (2 * Z)) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg hlog2.le, abs_of_nonneg (Real.log_nonneg (by linarith))]
        exact Real.log_le_log (by norm_num) (by linarith))
    have h2 : K₈ ≤ (8 * K₈ / (Real.log 2) ^ 2 + 1) * (Real.log (2 * Z)) ^ 2 := by
      calc K₈ = (K₈ / (Real.log 2) ^ 2) * (Real.log 2) ^ 2 := by field_simp [hlog2.ne']
        _ ≤ (K₈ / (Real.log 2) ^ 2) * (Real.log (2 * Z)) ^ 2 :=
            mul_le_mul_of_nonneg_left hlog_ge (by positivity)
        _ ≤ (8 * K₈ / (Real.log 2) ^ 2 + 1) * (Real.log (2 * Z)) ^ 2 := by
            have hdiv_le : K₈ / (Real.log 2) ^ 2 ≤ 8 * K₈ / (Real.log 2) ^ 2 :=
              div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
            exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    exact hint8.trans (by nlinarith [show 0 ≤ Z ^ (2 * B₀ + 1) by positivity])
  have hind : ∀ (N : ℕ) {Y : ℝ}, 1 ≤ Y →
      (∀ ρ ∈ RiemannZeta.zetaZerosInBox 0 Y, ρ.re ≤ B₀) → Y ≤ 8 * (2 : ℝ) ^ N →
      ∫ u in (0 : ℝ)..Y, (Chebyshev.psi u - u) ^ 2 ≤
        (8 * K₈ / (Real.log 2) ^ 2 + 2 * D + 1) * Y ^ (2 * B₀ + 1) * (Real.log (2 * Y)) ^ 2 := by
    intro N; induction N with
    | zero =>
      intro Y hY1 _ hY8; simp only [pow_zero, mul_one] at hY8
      exact (hbase8 hY1 hY8).trans (by
        have : 8 * K₈ / (Real.log 2) ^ 2 + 1 ≤ 8 * K₈ / (Real.log 2) ^ 2 + 2 * D + 1 := by linarith
        nlinarith [show 0 ≤ Y ^ (2 * B₀ + 1) * (Real.log (2 * Y)) ^ 2 by positivity])
    | succ N ih =>
      intro Y hY1 hzero hYN
      rcases le_or_gt Y 8 with hY8 | hY8
      · exact (hbase8 hY1 hY8).trans (by
          have : 8 * K₈ / (Real.log 2) ^ 2 + 1 ≤ 8 * K₈ / (Real.log 2) ^ 2 + 2 * D + 1 :=
            by linarith
          nlinarith [show 0 ≤ Y ^ (2 * B₀ + 1) * (Real.log (2 * Y)) ^ 2 by positivity])
      · have hzero_half : ∀ ρ ∈ RiemannZeta.zetaZerosInBox 0 (Y / 2), ρ.re ≤ B₀ := fun ρ hρ ↦
          hzero ρ (by obtain ⟨h1, h2, h3, h4⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
                      exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨h1, h2, h3, by linarith⟩)
        have hleft := ih (by linarith) hzero_half (by rw [pow_succ] at hYN; linarith)
        have hright := hdyad (by linarith) le_rfl hB₀_lo hB₀_hi hzero
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_psi_sub_self_sq 0 (Y / 2))
          (intervalIntegrable_psi_sub_self_sq (Y / 2) Y)
        have hhalf_pow : (Y / 2) ^ (2 * B₀ + 1) ≤ (1 / 4) * Y ^ (2 * B₀ + 1) := by
          have h1 : (Y / 2) ^ (2 * B₀ + 1) = (1 / 2 : ℝ) ^ (2 * B₀ + 1) * Y ^ (2 * B₀ + 1) := by
            rw [div_eq_mul_inv, mul_comm, Real.mul_rpow (by norm_num) (by positivity)]; norm_num
          have h2 : (1 / 2 : ℝ) ^ (2 * B₀ + 1) ≤ 1 / 4 := by
            have hle : (1 / 2 : ℝ) ^ (2 * B₀ + 1) ≤ (1 / 2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
            exact hle.trans_eq (by norm_num)
          rw [h1]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
        have hlog_sq : (Real.log (2 * (Y / 2))) ^ 2 ≤ (Real.log (2 * Y)) ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg (Real.log_nonneg (by linarith)),
              abs_of_nonneg (Real.log_nonneg (by linarith))]
            exact Real.log_le_log (by positivity) (by linarith))
        set C := 8 * K₈ / (Real.log 2) ^ 2 + 2 * D + 1
        have hC_ge : 2 * D ≤ C := by
          dsimp only [C]
          linarith [show 0 ≤ 8 * K₈ / (Real.log 2) ^ 2 by positivity]
        calc ∫ u in (0 : ℝ)..Y, (Chebyshev.psi u - u) ^ 2
            = (∫ u in (0 : ℝ)..(Y / 2), (Chebyshev.psi u - u) ^ 2) +
                ∫ u in (Y / 2)..Y, (Chebyshev.psi u - u) ^ 2 := hsplit.symm
          _ ≤ C * (Y / 2) ^ (2 * B₀ + 1) * (Real.log (2 * (Y / 2))) ^ 2 +
                D * Y ^ (2 * B₀ + 1) * (Real.log (2 * Y)) ^ 2 := add_le_add hleft hright
          _ ≤ C * ((1 / 4) * Y ^ (2 * B₀ + 1)) * (Real.log (2 * Y)) ^ 2 +
                D * Y ^ (2 * B₀ + 1) * (Real.log (2 * Y)) ^ 2 := by gcongr
          _ ≤ C * Y ^ (2 * B₀ + 1) * (Real.log (2 * Y)) ^ 2 := by
              nlinarith [show 0 ≤ Y ^ (2 * B₀ + 1) * (Real.log (2 * Y)) ^ 2 by positivity]
  set N : ℕ := ⌈Y / 8⌉₊
  have hYN : Y ≤ 8 * (2 : ℝ) ^ N := by
    have h1 : Y / 8 ≤ (N : ℝ) := Nat.le_ceil _
    have h2 : (N : ℝ) ≤ (2 : ℝ) ^ N := by
      have hnat : N ≤ 2 ^ N := Nat.lt_two_pow_self.le
      exact_mod_cast hnat
    linarith
  exact hind N hY1 hzero hYN

end Papers.arxiv_2409_13368
