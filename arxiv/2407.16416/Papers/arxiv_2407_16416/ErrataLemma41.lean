module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Köhldorfer, Peter Balazs, "Wiener
   pairs of Banach algebras of operator-valued matrices", arXiv:2407.16416 (v1),
   https://arxiv.org/abs/2407.16416, DOI: https://doi.org/10.1016/j.jmaa.2025.129525. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16416.Errata

import Mathlib.Analysis.Complex.Norm
import Mathlib.Basic.Real.Basic

/-!
# Counterexample for Literal Lemma 4.1 in arXiv:2407.16416

Constructs a Gröchenig–Leinert admissible weight `ν` on `ℝ¹` satisfying both `(\ref{generalv1})`
and the literal un-inverted inequality `(\ref{generalv2})` (`< C ν(k - l)`) of Lemma 4.1 on the
relatively separated index set `erratumIndexZ`, together with a matrix `A ∈ J_ν` (`‖A‖ = 1`) whose
matrix product `opMatrixMul A.toMatrix A.toMatrix` fails to belong to `J_ν`.

## Main declarations

* `erratum_lem41_literal_v2_fails_algebra_closure`: counterexample showing that replacing
  `ν(k - l)⁻¹` by `ν(k - l)` on the right-hand side of `(\ref{generalv2})` fails to make
  `J_ν(X; B(H))` closed under matrix multiplication.
-/

public section

noncomputable section

open Filter Topology PaperLib
open scoped ENNReal NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2407_16416

section Erratum3

private noncomputable def seqA : ℕ → ℝ
  | 0 => 0
  | n + 1 => seqA n + ((n : ℝ) + 1) * (2 : ℝ) ^ (n + 5)

private noncomputable def seqS : ℕ → ℝ
  | 0 => 1
  | n + 1 => (2 : ℝ) ^ (n + 4) * Real.exp (-seqA (n + 1))

private noncomputable def seqX : ℕ → ℝ
  | 0 => 0
  | n + 1 => seqX n + (seqA (n + 1) - seqA n) / seqS n

private noncomputable def seqD : ℕ → ℝ
  | 0 => 0
  | n + 1 => seqD n + (seqS n - seqS (n + 1)) * seqX (n + 1)

private lemma seqA_zero : seqA 0 = 0 := rfl

private lemma seqA_succ (n : ℕ) : seqA (n + 1) = seqA n + ((n : ℝ) + 1) * (2 : ℝ) ^ (n + 5) :=
  rfl

private lemma seqA_nonneg (n : ℕ) : 0 ≤ seqA n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [seqA_succ]; positivity

private lemma seqA_strictMono : StrictMono seqA := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [seqA_succ]; linarith [show (0 : ℝ) < ((n : ℝ) + 1) * (2 : ℝ) ^ (n + 5) by positivity]

private lemma seqA_one : seqA 1 = 32 := by
  rw [seqA_succ, seqA_zero]; norm_num

private lemma thirtyTwo_le_seqA {n : ℕ} (hn : 1 ≤ n) : 32 ≤ seqA n := by
  rw [← seqA_one]; exact seqA_strictMono.monotone hn

private lemma seqS_pos (n : ℕ) : 0 < seqS n := by
  cases n with
  | zero => exact zero_lt_one
  | succ n => rw [seqS]; positivity

private lemma seqS_succ_lt_half (n : ℕ) : seqS (n + 1) < seqS n / 2 := by
  cases n with
  | zero =>
    rw [seqS, seqS, seqA_one]
    have hexp : (33 : ℝ) ≤ Real.exp 32 := by linarith [Real.add_one_le_exp (32 : ℝ)]
    have hinv : Real.exp (-32) ≤ (33 : ℝ)⁻¹ := by
      rw [Real.exp_neg]; exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr hexp
    have hmul : (2 : ℝ) ^ (0 + 4) * Real.exp (-32) ≤ (2 : ℝ) ^ (0 + 4) * (33 : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left hinv (by norm_num)
    linarith
  | succ k =>
    have hdiff : 128 ≤ seqA (k + 2) - seqA (k + 1) := by
      rw [seqA_succ]; simp only [add_sub_cancel_left]
      have h1 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      have h2 : (64 : ℝ) ≤ (2 : ℝ) ^ (k + 1 + 5) := by
        have : 6 ≤ k + 1 + 5 := by omega
        exact_mod_cast (show 2 ^ 6 ≤ 2 ^ (k + 1 + 5) from Nat.pow_le_pow_right (by norm_num) this)
      nlinarith
    have hexp : 129 ≤ Real.exp (seqA (k + 2) - seqA (k + 1)) := by
      linarith [Real.add_one_le_exp (seqA (k + 2) - seqA (k + 1))]
    have hrat : Real.exp (-(seqA (k + 2) - seqA (k + 1))) ≤ (129 : ℝ)⁻¹ := by
      rw [Real.exp_neg]; exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr hexp
    have hrec : seqS (k + 2) = 2 * Real.exp (-(seqA (k + 2) - seqA (k + 1))) * seqS (k + 1) := by
      simp only [seqS]
      rw [show -(seqA (k + 2) - seqA (k + 1)) = -seqA (k + 2) + seqA (k + 1) by ring,
        Real.exp_add]
      have he : Real.exp (seqA (k + 1)) * Real.exp (-seqA (k + 1)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc (2 : ℝ) ^ (k + 1 + 4) * Real.exp (-seqA (k + 2))
          = 2 * ((2 : ℝ) ^ (k + 4) * Real.exp (-seqA (k + 2))) := by
              rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ]; ring
        _ = 2 * (Real.exp (-seqA (k + 2)) * 1 * (2 : ℝ) ^ (k + 4)) := by ring
        _ = 2 * (Real.exp (-seqA (k + 2)) *
              (Real.exp (seqA (k + 1)) * Real.exp (-seqA (k + 1))) * (2 : ℝ) ^ (k + 4)) := by
              rw [he]
        _ = 2 * (Real.exp (-seqA (k + 2)) * Real.exp (seqA (k + 1))) *
              ((2 : ℝ) ^ (k + 4) * Real.exp (-seqA (k + 1))) := by ring
    rw [hrec]
    have hs_pos := seqS_pos (k + 1)
    nlinarith

private lemma seqS_strictAnti : StrictAnti seqS :=
  strictAnti_nat_of_succ_lt fun n ↦ lt_trans (seqS_succ_lt_half n) (half_lt_self (seqS_pos n))

private lemma seqS_le_pow_half (n : ℕ) : seqS n ≤ (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp [seqS]
  | succ n ih =>
    have h := (seqS_succ_lt_half n).le
    rw [div_eq_mul_inv, mul_comm] at h
    calc seqS (n + 1) ≤ (1 / 2 : ℝ) * seqS n := by linarith
      _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by gcongr
      _ = (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ']

private lemma seqS_le_one (n : ℕ) : seqS n ≤ 1 :=
  (seqS_le_pow_half n).trans (pow_le_one₀ (by norm_num) (by norm_num))

private lemma seqX_nonneg (n : ℕ) : 0 ≤ seqX n := by
  induction n with
  | zero => simp [seqX]
  | succ n ih =>
    rw [seqX]
    exact add_nonneg ih (div_nonneg (sub_nonneg.mpr (seqA_strictMono.monotone (Nat.le_succ n)))
      (seqS_pos n).le)

private lemma seqX_step_ge_32 (n : ℕ) : seqX n + 32 ≤ seqX (n + 1) := by
  rw [seqX]
  have hdiff : (32 : ℝ) ≤ seqA (n + 1) - seqA n := by
    rw [seqA_succ, add_sub_cancel_left]
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : (32 : ℝ) ≤ (2 : ℝ) ^ (n + 5) := by
      have : 5 ≤ n + 5 := by omega
      exact_mod_cast (show 2 ^ 5 ≤ 2 ^ (n + 5) from Nat.pow_le_pow_right (by norm_num) this)
    nlinarith
  have hdiv : 32 ≤ (seqA (n + 1) - seqA n) / seqS n := by
    rw [le_div_iff₀ (seqS_pos n)]
    calc 32 * seqS n ≤ 32 * 1 := mul_le_mul_of_nonneg_left (seqS_le_one n) (by norm_num)
      _ = 32 := mul_one 32
      _ ≤ seqA (n + 1) - seqA n := hdiff
  linarith

private lemma seqX_strictMono : StrictMono seqX :=
  strictMono_nat_of_lt_succ fun n ↦ by linarith [seqX_step_ge_32 n]

private lemma mul_le_seqX (n : ℕ) : (32 : ℝ) * n ≤ seqX n := by
  induction n with
  | zero => simp [seqX]
  | succ n ih =>
    push_cast
    linarith [seqX_step_ge_32 n]

private lemma seqD_nonneg (n : ℕ) : 0 ≤ seqD n := by
  induction n with
  | zero => simp [seqD]
  | succ n ih =>
    rw [seqD]
    have hsub : 0 ≤ seqS n - seqS (n + 1) :=
      sub_nonneg.mpr (seqS_strictAnti.antitone (Nat.le_succ n))
    exact add_nonneg ih (mul_nonneg hsub (seqX_nonneg (n + 1)))

private noncomputable def seqL (m : ℕ) (t : ℝ) : ℝ := seqD m + seqS m * t

private lemma seqL_succ_sub (m : ℕ) (t : ℝ) :
    seqL (m + 1) t - seqL m t = (seqS m - seqS (m + 1)) * (seqX (m + 1) - t) := by
  simp only [seqL, seqD]; ring

private lemma seqL_at_seqX (n : ℕ) : seqL n (seqX n) = seqA n := by
  induction n with
  | zero => simp [seqL, seqD, seqX, seqA]
  | succ n ih =>
    have heq : seqL (n + 1) (seqX (n + 1)) = seqL n (seqX (n + 1)) := by
      have h0 := seqL_succ_sub n (seqX (n + 1))
      rw [sub_self, mul_zero, sub_eq_zero] at h0; exact h0
    rw [heq, seqL, seqX, mul_add, mul_div_cancel₀ _ (seqS_pos n).ne']
    have hL : seqD n + seqS n * seqX n = seqA n := ih
    linarith

private lemma seqD_le_seqA (n : ℕ) : seqD n ≤ seqA n := by
  rw [← seqL_at_seqX n, seqL]
  exact le_add_of_nonneg_right (mul_nonneg (seqS_pos n).le (seqX_nonneg n))

private lemma seqL_min_on_interval {n : ℕ} {t : ℝ} (ht1 : seqX n ≤ t) (ht2 : t ≤ seqX (n + 1)) :
    ∀ m : ℕ, seqL n t ≤ seqL m t := by
  intro m
  rcases le_total m n with hmn | hnm
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hmn
    subst hk
    induction k generalizing m with
    | zero => exact le_rfl
    | succ k ih =>
      have ht1' : seqX (m + 1 + k) ≤ t := by
        simpa only [add_assoc, add_comm 1 k] using ht1
      have ht2' : t ≤ seqX (m + 1 + k + 1) := by
        simpa only [add_assoc, add_comm 1 k] using ht2
      have hih : seqL (m + 1 + k) t ≤ seqL (m + 1) t :=
        ih (m + 1) ht1' ht2' (by omega)
      have hxm : seqX (m + 1) ≤ t :=
        (seqX_strictMono.monotone (by omega)).trans ht1
      have hstep : seqL (m + 1) t ≤ seqL m t := by
        have hdiff := seqL_succ_sub m t
        have hneg : (seqS m - seqS (m + 1)) * (seqX (m + 1) - t) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos
            (sub_nonneg.mpr (seqS_strictAnti.antitone (Nat.le_succ _))) (sub_nonpos.mpr hxm)
        linarith
      calc seqL (m + (k + 1)) t = seqL (m + 1 + k) t := by ring_nf
        _ ≤ seqL (m + 1) t := hih
        _ ≤ seqL m t := hstep
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hnm
    subst hk
    clear hnm
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have htk : t ≤ seqX (n + k + 1) :=
        ht2.trans (seqX_strictMono.monotone (by omega))
      have hstep : seqL (n + k) t ≤ seqL (n + k + 1) t := by
        have hdiff := seqL_succ_sub (n + k) t
        have hpos : 0 ≤ (seqS (n + k) - seqS (n + k + 1)) * (seqX (n + k + 1) - t) :=
          mul_nonneg
            (sub_nonneg.mpr (seqS_strictAnti.antitone (Nat.le_succ _))) (sub_nonneg.mpr htk)
        linarith
      exact ih.trans hstep

private noncomputable def seqRho (t : ℝ) : ℝ := ⨅ m : ℕ, seqL m t

private lemma seqL_nonneg {t : ℝ} (ht : 0 ≤ t) (m : ℕ) : 0 ≤ seqL m t :=
  add_nonneg (seqD_nonneg m) (mul_nonneg (seqS_pos m).le ht)

private lemma seqRho_bddBelow {t : ℝ} (ht : 0 ≤ t) :
    BddBelow (Set.range fun m : ℕ ↦ seqL m t) :=
  ⟨0, by rintro _ ⟨m, rfl⟩; exact seqL_nonneg ht m⟩

private lemma seqRho_le {t : ℝ} (ht : 0 ≤ t) (m : ℕ) : seqRho t ≤ seqL m t :=
  ciInf_le (seqRho_bddBelow ht) m

private lemma seqRho_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ seqRho t :=
  le_ciInf fun m ↦ seqL_nonneg ht m

private lemma seqRho_eq_on_interval {n : ℕ} {t : ℝ} (ht1 : seqX n ≤ t) (ht2 : t ≤ seqX (n + 1)) :
    seqRho t = seqL n t :=
  le_antisymm (seqRho_le ((seqX_nonneg n).trans ht1) n)
    (le_ciInf (seqL_min_on_interval ht1 ht2))

private lemma seqRho_zero : seqRho 0 = 0 := by
  have hx0 : seqX 0 ≤ (0 : ℝ) := by simp [seqX]
  rw [seqRho_eq_on_interval (n := 0) hx0 (seqX_nonneg 1)]
  simp [seqL, seqD]

private lemma exists_interval_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    ∃ n : ℕ, seqX n ≤ t ∧ t ≤ seqX (n + 1) := by
  have harch : ∃ N : ℕ, t < seqX N := by
    obtain ⟨K, hK⟩ := exists_nat_gt (t / 32)
    refine ⟨K + 1, ?_⟩
    have hK' : t < 32 * (K : ℝ) := by linarith
    have hk2 : 32 * (K : ℝ) < 32 * ((K + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact hK'.trans (hk2.trans_le (mul_le_seqX (K + 1)))
  obtain ⟨N, hN⟩ := harch
  have hle : t ≤ seqX (N + 1) := hN.le.trans (seqX_strictMono.monotone (Nat.le_succ N))
  have key : ∀ K : ℕ, 0 < K → t ≤ seqX K →
      ∃ n : ℕ, n < K ∧ seqX n ≤ t ∧ t ≤ seqX (n + 1) := by
    intro K hKpos hK
    induction K with
    | zero => omega
    | succ K ih =>
      by_cases hK0 : K = 0
      · subst hK0; exact ⟨0, Nat.zero_lt_one, by simpa [seqX] using ht, hK⟩
      · by_cases hlt : t ≤ seqX K
        · obtain ⟨n, hn, h1, h2⟩ := ih (Nat.pos_of_ne_zero hK0) hlt
          exact ⟨n, Nat.lt_succ_of_lt hn, h1, h2⟩
        · push Not at hlt
          exact ⟨K, Nat.lt_succ_self K, hlt.le, hK⟩
  obtain ⟨n, _, h1, h2⟩ := key (N + 1) (Nat.succ_pos N) hle
  exact ⟨n, h1, h2⟩

private lemma exists_interval_lt {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (htN : t ≤ seqX N) (hN : 0 < N) :
    ∃ n : ℕ, n < N ∧ seqX n ≤ t ∧ t ≤ seqX (n + 1) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hN0 : N = 0
    · subst hN0; exact ⟨0, Nat.zero_lt_one, by simpa [seqX] using ht, htN⟩
    · by_cases hle : t ≤ seqX N
      · obtain ⟨n, hn, h1, h2⟩ := ih hle (Nat.pos_of_ne_zero hN0)
        exact ⟨n, Nat.lt_succ_of_lt hn, h1, h2⟩
      · push Not at hle
        exact ⟨N, Nat.lt_succ_self N, hle.le, htN⟩

private lemma seqRho_concave : ConcaveOn ℝ (Set.Ici 0) seqRho := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcomb : a • x + b • y ∈ Set.Ici (0 : ℝ) := (convex_Ici 0) hx hy ha hb hab
  obtain ⟨n, hn1, hn2⟩ := exists_interval_of_nonneg hcomb
  rw [seqRho_eq_on_interval hn1 hn2, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hlin : seqL n (a * x + b * y) = a * seqL n x + b * seqL n y := by
    simp only [seqL]
    calc seqD n + seqS n * (a * x + b * y)
        = (a + b) * seqD n + seqS n * (a * x + b * y) := by rw [hab, one_mul]
      _ = a * (seqD n + seqS n * x) + b * (seqD n + seqS n * y) := by ring
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left (seqRho_le hx n) ha)
    (mul_le_mul_of_nonneg_left (seqRho_le hy n) hb)

private noncomputable def finMinL : ℕ → ℝ → ℝ
  | 0, t => seqL 0 t
  | N + 1, t => min (finMinL N t) (seqL (N + 1) t)

private lemma continuous_finMinL (N : ℕ) : Continuous (finMinL N) := by
  induction N with
  | zero => exact continuous_const.add (continuous_const.mul continuous_id)
  | succ N ih => exact ih.min (continuous_const.add (continuous_const.mul continuous_id))

private lemma finMinL_le_seqL {N m : ℕ} (hm : m ≤ N) (t : ℝ) : finMinL N t ≤ seqL m t := by
  induction N with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact le_rfl
  | succ N ih =>
    rw [finMinL]
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (ih (Nat.lt_succ_iff.mp hlt))

private lemma le_finMinL_of_forall {N : ℕ} {t r : ℝ} (hr : ∀ m ≤ N, r ≤ seqL m t) :
    r ≤ finMinL N t := by
  induction N with
  | zero => exact hr 0 le_rfl
  | succ N ih =>
    rw [finMinL]
    exact le_min (ih fun m hm ↦ hr m (hm.trans (Nat.le_succ N))) (hr (N + 1) le_rfl)

private lemma seqRho_eq_finMinL {N : ℕ} {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ seqX (N + 1)) :
    seqRho t = finMinL N t := by
  obtain ⟨n, hn, h1, h2⟩ := exists_interval_lt ht htN (Nat.succ_pos N)
  rw [seqRho_eq_on_interval h1 h2]
  exact le_antisymm (le_finMinL_of_forall fun m _ ↦ seqL_min_on_interval h1 h2 m)
    (finMinL_le_seqL (Nat.lt_succ_iff.mp hn) t)

private lemma seqRho_continuousOn : ContinuousOn seqRho (Set.Ici 0) := by
  intro x hx
  have hx0 : 0 ≤ x := hx
  obtain ⟨N, _, hxN⟩ := exists_interval_of_nonneg hx0
  have hlt : x < seqX (N + 2) := hxN.trans_lt (seqX_strictMono (Nat.lt_succ_self (N + 1)))
  have hev : seqRho =ᶠ[𝓝[Set.Ici 0] x] finMinL (N + 1) := by
    have hmem : Set.Iio (seqX (N + 2)) ∈ 𝓝 x := Iio_mem_nhds hlt
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht_lt ht_ge
    exact seqRho_eq_finMinL ht_ge ht_lt.le
  exact ((continuous_finMinL (N + 1)).continuousWithinAt).congr_of_eventuallyEq hev
    (seqRho_eq_finMinL hx0 hlt.le)

private lemma seqRho_tendsto_div_atTop :
    Tendsto (fun t : ℝ ↦ seqRho t / t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlimS : Tendsto seqS atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (seqS_pos n).le) seqS_le_pow_half
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp hlimS) (ε / 2) (half_pos hε)
  have hmS : seqS m < ε / 2 := by
    have h1 := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (seqS_pos m)] at h1
    exact h1
  refine ⟨max 1 (2 * seqD m / ε + 1), fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have htD : 2 * seqD m / ε < t :=
    lt_of_lt_of_le (by linarith [le_max_right (1 : ℝ) (2 * seqD m / ε + 1)]) ht
  have hDt : seqD m / t < ε / 2 := by
    rw [div_lt_iff₀ ht0]
    have h1 : seqD m < ε / 2 * t := by
      have := mul_lt_mul_of_pos_left htD (half_pos hε)
      have heq : ε / 2 * (2 * seqD m / ε) = seqD m := by field_simp [hε.ne']
      linarith
    linarith
  have hle : seqRho t / t ≤ seqD m / t + seqS m := by
    have h1 : seqRho t ≤ seqD m + seqS m * t := seqRho_le ht0.le m
    rw [div_le_iff₀ ht0]
    calc seqRho t ≤ seqD m + seqS m * t := h1
      _ = (seqD m / t + seqS m) * t := by field_simp [ht0.ne']
  have hnn : 0 ≤ seqRho t / t := div_nonneg (seqRho_nonneg ht0.le) ht0.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

private noncomputable def v2CounterWeight : EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun x ↦ Real.exp (seqRho ‖x‖)

private lemma v2CounterWeight_isAdmissible :
    WeightSpace.IsAdmissibleWeight v2CounterWeight :=
  WeightSpace.isAdmissibleWeight_of_tendsto_div_atTop
    (normSeminorm ℝ (EuclideanSpace ℝ (Fin 1))) seqRho
    (fun _ hx ↦ norm_eq_zero.mp hx) continuous_norm seqRho_continuousOn seqRho_concave
    (fun _ ht ↦ seqRho_nonneg ht) seqRho_zero seqRho_tendsto_div_atTop

private lemma seqRho_ge_on_interval {j : ℕ} {t : ℝ} (ht1 : seqX j ≤ t) (ht2 : t ≤ seqX (j + 1)) :
    seqA j + seqS j * (t - seqX j) ≤ seqRho t := by
  rw [seqRho_eq_on_interval ht1 ht2, seqL, show seqD j + seqS j * t =
    (seqD j + seqS j * seqX j) + seqS j * (t - seqX j) by ring, ← seqL, seqL_at_seqX]

private lemma one_sub_exp_neg_ge_half {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s / 2 ≤ 1 - Real.exp (-s) := by
  have hexp : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hinv : Real.exp (-s) ≤ (1 + s)⁻¹ := by
    rw [Real.exp_neg]; exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr hexp
  have hs_div : s / 2 ≤ s / (1 + s) := by
    rcases hs0.eq_or_lt with rfl | hpos
    · simp
    · exact div_le_div_of_nonneg_left hpos.le (by linarith) (by linarith)
  have heq : 1 - (1 + s)⁻¹ = s / (1 + s) := by
    have hne : (1 : ℝ) + s ≠ 0 := by linarith
    field_simp; ring
  linarith

private lemma exp_neg_seqA_div_one_sub_le (j : ℕ) :
    Real.exp (-seqA j) / (1 - Real.exp (-seqS j)) ≤ 2 * (1 / 2 : ℝ) ^ j := by
  have hs0 : 0 < seqS j := seqS_pos j
  have hs1 : seqS j ≤ 1 := seqS_le_one j
  have hden : seqS j / 2 ≤ 1 - Real.exp (-seqS j) := one_sub_exp_neg_ge_half hs0.le hs1
  have hden_pos : 0 < seqS j / 2 := half_pos hs0
  have h1 : Real.exp (-seqA j) / (1 - Real.exp (-seqS j)) ≤ Real.exp (-seqA j) / (seqS j / 2) :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hden
  refine h1.trans ?_
  cases j with
  | zero => simp [seqA, seqS]
  | succ k =>
    rw [seqS]
    have heq : Real.exp (-seqA (k + 1)) / ((2 : ℝ) ^ (k + 4) * Real.exp (-seqA (k + 1)) / 2) =
        (1 / 2 : ℝ) ^ (k + 3) := by
      have hexp : Real.exp (-seqA (k + 1)) ≠ 0 := (Real.exp_pos _).ne'
      have hpow : (2 : ℝ) ^ (k + 4) = 2 * (2 : ℝ) ^ (k + 3) := by
        rw [show k + 4 = (k + 3) + 1 by omega, pow_succ']
      rw [hpow, one_div, inv_pow]
      field_simp [hexp]
    rw [heq]
    have hpow : (1 / 2 : ℝ) ^ (k + 3) ≤ 2 * (1 / 2 : ℝ) ^ (k + 1) := by
      rw [show k + 3 = (k + 1) + 2 by omega, pow_add]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)]
    exact hpow

private lemma sum_nat_exp_neg_seqRho_le (K : ℕ) :
    ∑ n ∈ Finset.range K, Real.exp (-seqRho n) ≤ 4 := by
  by_cases hK0 : K = 0
  · subst hK0; simp
  have hlt : ((K - 1 : ℕ) : ℝ) < seqX (K + 1) := by
    have h1 : (K : ℝ) ≤ 32 * ((K + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h2 : ((K - 1 : ℕ) : ℝ) < (K : ℝ) := by
      have : K - 1 < K := Nat.sub_lt (Nat.pos_of_ne_zero hK0) Nat.one_pos
      exact_mod_cast this
    exact h2.trans_le (h1.trans (mul_le_seqX (K + 1)))
  let B : ℕ → Finset ℕ := fun j ↦
    (Finset.range K).filter fun n ↦ seqX j ≤ (n : ℝ) ∧ (n : ℝ) < seqX (j + 1)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (K + 1))) B := by
    intro i _ j _ hij
    change Disjoint (B i) (B j)
    rw [Finset.disjoint_left]
    intro n hni hnj
    simp only [B, Finset.mem_filter] at hni hnj
    rcases lt_or_gt_of_ne hij with hlt_ij | hlt_ji
    · have := (hnj.2.1.trans' (seqX_strictMono.monotone (Nat.succ_le_of_lt hlt_ij))).not_gt
      exact this hni.2.2
    · have := (hni.2.1.trans' (seqX_strictMono.monotone (Nat.succ_le_of_lt hlt_ji))).not_gt
      exact this hnj.2.2
  have hcov : Finset.range K ⊆ (Finset.range (K + 1)).biUnion B := by
    intro n hn
    have hnt : (n : ℝ) < seqX (K + 1) := by
      have hnle : n ≤ K - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hn)
      exact (Nat.cast_le (α := ℝ).mpr hnle).trans_lt hlt
    have hex : ∃ j, j < K + 1 ∧ seqX j ≤ (n : ℝ) ∧ (n : ℝ) < seqX (j + 1) := by
      have key : ∀ M : ℕ, 0 < M → (n : ℝ) < seqX M →
          ∃ j, j < M ∧ seqX j ≤ (n : ℝ) ∧ (n : ℝ) < seqX (j + 1) := by
        intro M hM hltM
        induction M with
        | zero => omega
        | succ M ih =>
          by_cases hM0 : M = 0
          · subst hM0; exact ⟨0, Nat.zero_lt_one, by simp [seqX], hltM⟩
          · by_cases hlt' : (n : ℝ) < seqX M
            · obtain ⟨j, hj, h1, h2⟩ := ih (Nat.pos_of_ne_zero hM0) hlt'
              exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
            · push Not at hlt'
              exact ⟨M, Nat.lt_succ_self M, hlt', hltM⟩
      exact key (K + 1) (Nat.succ_pos K) hnt
    obtain ⟨j, hj, h1, h2⟩ := hex
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj,
      Finset.mem_filter.mpr ⟨hn, h1, h2⟩⟩
  have hpiece (j : ℕ) :
      ∑ n ∈ B j, Real.exp (-seqRho n) ≤ Real.exp (-seqA j) / (1 - Real.exp (-seqS j)) := by
    let m₀ : ℕ := Nat.ceil (seqX j)
    have hm₀ : seqX j ≤ (m₀ : ℝ) := Nat.le_ceil (seqX j)
    have hshift : ∑ n ∈ B j, Real.exp (-seqRho n) ≤
        ∑ n ∈ B j, Real.exp (-seqA j) * (Real.exp (-seqS j)) ^ (n - m₀) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      simp only [B, Finset.mem_filter] at hn
      have hm₀_le : m₀ ≤ n := Nat.ceil_le.mpr hn.2.1
      have hsub : ((n - m₀ : ℕ) : ℝ) * seqS j ≤ seqS j * ((n : ℝ) - seqX j) := by
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (seqS_pos j).le
        have : ((n - m₀ : ℕ) : ℝ) = (n : ℝ) - (m₀ : ℝ) := Nat.cast_sub hm₀_le
        linarith
      have hrho : seqA j + ((n - m₀ : ℕ) : ℝ) * seqS j ≤ seqRho n :=
        (add_le_add_right hsub (seqA j)).trans (seqRho_ge_on_interval hn.2.1 hn.2.2.le)
      calc Real.exp (-seqRho n) ≤ Real.exp (-(seqA j + ((n - m₀ : ℕ) : ℝ) * seqS j)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-seqA j) * Real.exp (-(((n - m₀ : ℕ) : ℝ) * seqS j)) := by
            rw [neg_add, Real.exp_add]
        _ = Real.exp (-seqA j) * (Real.exp (-seqS j)) ^ (n - m₀) := by
            congr 1; rw [← Real.exp_nat_mul]; congr 1; ring
    have hinj : ∀ a ∈ B j, ∀ b ∈ B j, a - m₀ = b - m₀ → a = b := by
      intro a ha b hb hab
      simp only [B, Finset.mem_filter] at ha hb
      have hma : m₀ ≤ a := Nat.ceil_le.mpr ha.2.1
      have hmb : m₀ ≤ b := Nat.ceil_le.mpr hb.2.1
      omega
    have himg : ∑ n ∈ B j, Real.exp (-seqA j) * (Real.exp (-seqS j)) ^ (n - m₀) =
        ∑ r ∈ (B j).image (· - m₀), Real.exp (-seqA j) * (Real.exp (-seqS j)) ^ r := by
      refine (Finset.sum_image (f := fun r ↦ Real.exp (-seqA j) * (Real.exp (-seqS j)) ^ r)
        (g := (· - m₀)) (fun a ha b hb h ↦ hinj a ha b hb h)).symm
    have hsumm : Summable (fun r : ℕ ↦ Real.exp (-seqA j) * (Real.exp (-seqS j)) ^ r) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (seqS_pos j)))).mul_left _
    have htsum_le : ∑ r ∈ (B j).image (· - m₀), Real.exp (-seqA j) * (Real.exp (-seqS j)) ^ r ≤
        ∑' r : ℕ, Real.exp (-seqA j) * (Real.exp (-seqS j)) ^ r :=
      hsumm.sum_le_tsum ((B j).image (· - m₀)) fun _ _ ↦ by positivity
    have htsum_eq : ∑' r : ℕ, Real.exp (-seqA j) * (Real.exp (-seqS j)) ^ r =
        Real.exp (-seqA j) / (1 - Real.exp (-seqS j)) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (seqS_pos j))), div_eq_mul_inv]
    exact hshift.trans (himg ▸ htsum_le.trans_eq htsum_eq)
  calc ∑ n ∈ Finset.range K, Real.exp (-seqRho n)
      ≤ ∑ n ∈ (Finset.range (K + 1)).biUnion B, Real.exp (-seqRho n) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ (Real.exp_pos _).le
    _ = ∑ j ∈ Finset.range (K + 1), ∑ n ∈ B j, Real.exp (-seqRho n) :=
        Finset.sum_biUnion hdisj
    _ ≤ ∑ j ∈ Finset.range (K + 1), 2 * (1 / 2 : ℝ) ^ j :=
        Finset.sum_le_sum fun j _ ↦ (hpiece j).trans (exp_neg_seqA_div_one_sub_le j)
    _ = 2 * ∑ j ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ j := by rw [Finset.mul_sum]
    _ ≤ 2 * ∑' j : ℕ, (1 / 2 : ℝ) ^ j := by
        gcongr
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum
          (Finset.range (K + 1)) fun _ _ ↦ by positivity
    _ = 4 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num

private lemma summable_nat_exp_neg_seqRho :
    Summable (fun n : ℕ ↦ Real.exp (-seqRho n)) ∧
      ∑' n : ℕ, Real.exp (-seqRho n) ≤ 4 :=
  ⟨summable_of_sum_range_le (fun _ ↦ (Real.exp_pos _).le) sum_nat_exp_neg_seqRho_le,
    Real.tsum_le_of_sum_range_le (fun _ ↦ (Real.exp_pos _).le) sum_nat_exp_neg_seqRho_le⟩

private lemma v2CounterWeight_inv_int (k : ℤ) :
    (v2CounterWeight (intPt k).1)⁻¹ = Real.exp (-seqRho (k.natAbs : ℝ)) := by
  have hnorm : ‖(intPt k).1‖ = (k.natAbs : ℝ) := by
    have h0 := intPt_sub_norm k 0
    rw [intPt_zero_val, sub_zero, Int.cast_zero, sub_zero, ← Int.cast_abs, Int.abs_eq_natAbs] at h0
    exact h0
  rw [v2CounterWeight, hnorm, Real.exp_neg]

private lemma summable_int_v2CounterWeight_inv :
    Summable (fun k : ℤ ↦ (v2CounterWeight (intPt k).1)⁻¹) ∧
      ∑' k : ℤ, (v2CounterWeight (intPt k).1)⁻¹ ≤ 8 := by
  have hsum_bd : ∀ s : Finset ℤ, ∑ k ∈ s, (v2CounterWeight (intPt k).1)⁻¹ ≤ 8 := by
    intro s
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k ∈ s, k.natAbs ≤ N := by
      rcases s.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
      · exact ⟨s.sup' hne Int.natAbs, fun k hk ↦ Finset.le_sup' Int.natAbs hk⟩
    let s₁ : Finset ℤ := (Finset.range (N + 1)).image Int.ofNat
    let s₂ : Finset ℤ := (Finset.range (N + 1)).image (fun n : ℕ ↦ -(n : ℤ))
    have hcov : s ⊆ s₁ ∪ s₂ := by
      intro k hk
      have hkn := hN k hk
      rcases le_total 0 k with hk0 | hk0
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.natAbs,
          Finset.mem_range.mpr (by omega), Int.natAbs_of_nonneg hk0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k.natAbs,
          Finset.mem_range.mpr (by omega), by
            have : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos hk0
            omega⟩)
    have hunion : ∑ k ∈ s₁ ∪ s₂, (v2CounterWeight (intPt k).1)⁻¹ ≤
        ∑ k ∈ s₁, (v2CounterWeight (intPt k).1)⁻¹ +
          ∑ k ∈ s₂, (v2CounterWeight (intPt k).1)⁻¹ := by
      have hsub : ∑ k ∈ s₁ ∩ s₂, (v2CounterWeight (intPt k).1)⁻¹ ≥ 0 :=
        Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Real.exp_pos _).le
      linarith [Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂)
        (f := fun k ↦ (v2CounterWeight (intPt k).1)⁻¹)]
    calc ∑ k ∈ s, (v2CounterWeight (intPt k).1)⁻¹
        ≤ ∑ k ∈ s₁ ∪ s₂, (v2CounterWeight (intPt k).1)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ inv_nonneg.mpr
            (Real.exp_pos _).le
      _ ≤ ∑ k ∈ s₁, (v2CounterWeight (intPt k).1)⁻¹ +
            ∑ k ∈ s₂, (v2CounterWeight (intPt k).1)⁻¹ := hunion
      _ = (∑ n ∈ Finset.range (N + 1), Real.exp (-seqRho n)) +
            ∑ n ∈ Finset.range (N + 1), Real.exp (-seqRho n) := by
          have him1 : ∑ k ∈ s₁, (v2CounterWeight (intPt k).1)⁻¹ =
              ∑ n ∈ Finset.range (N + 1), Real.exp (-seqRho n) := by
            rw [Finset.sum_image (fun a _ b _ hab ↦ Int.ofNat.inj hab)]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [v2CounterWeight_inv_int, Int.ofNat_eq_natCast, Int.natAbs_natCast]
          have him2 : ∑ k ∈ s₂, (v2CounterWeight (intPt k).1)⁻¹ =
              ∑ n ∈ Finset.range (N + 1), Real.exp (-seqRho n) := by
            rw [Finset.sum_image (fun a _ b _ hab ↦ Int.natCast_inj.mp (neg_inj.mp hab))]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [v2CounterWeight_inv_int, Int.natAbs_neg, Int.natAbs_natCast]
          rw [him1, him2]
      _ ≤ 4 + 4 := add_le_add (sum_nat_exp_neg_seqRho_le (N + 1))
          (sum_nat_exp_neg_seqRho_le (N + 1))
      _ = 8 := by norm_num
  exact ⟨summable_of_sum_le (fun _ ↦ inv_nonneg.mpr (Real.exp_pos _).le) hsum_bd,
    Real.tsum_le_of_sum_le (fun _ ↦ inv_nonneg.mpr (Real.exp_pos _).le) hsum_bd⟩

private lemma seqX_le_one_eighth_exp_seqA {n : ℕ} (hn : 1 ≤ n) :
    seqX n ≤ (1 / 8 : ℝ) * Real.exp (seqA n) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | m
    · rw [seqX, seqX, seqA_one, seqS, seqA_zero, sub_zero, div_one, zero_add]
      have hexp : (545 : ℝ) ≤ Real.exp 32 := by
        have h := Real.sum_le_exp_of_nonneg (x := (32 : ℝ)) (by norm_num) 3
        norm_num [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      linarith
    · have him : seqX (m + 1) ≤ (1 / 8 : ℝ) * Real.exp (seqA (m + 1)) := ih (by omega)
      have hstep : seqX (m + 2) - seqX (m + 1) =
          4 * ((m : ℝ) + 2) * Real.exp (seqA (m + 1)) := by
        rw [seqX, add_sub_cancel_left, seqA_succ, add_sub_cancel_left, seqS]
        have heq : (2 : ℝ) ^ (m + 1 + 5) / (2 : ℝ) ^ (m + 4) = 4 := by
          rw [show m + 1 + 5 = (m + 4) + 2 by omega, pow_add]
          field_simp; norm_num
        have hdiv : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
        rw [hdiv, Real.exp_neg]
        calc ((m : ℝ) + 2) * (2 : ℝ) ^ (m + 1 + 5) /
              ((2 : ℝ) ^ (m + 4) * (Real.exp (seqA (m + 1)))⁻¹)
            = ((m : ℝ) + 2) * ((2 : ℝ) ^ (m + 1 + 5) / (2 : ℝ) ^ (m + 4)) *
                Real.exp (seqA (m + 1)) := by field_simp
          _ = 4 * ((m : ℝ) + 2) * Real.exp (seqA (m + 1)) := by rw [heq]; ring
      have hbd1 : seqX (m + 2) ≤ (4 * ((m : ℝ) + 2) + 1) * Real.exp (seqA (m + 1)) := by
        have hm1 : seqX (m + 1) ≤ Real.exp (seqA (m + 1)) :=
          him.trans (by linarith [Real.exp_pos (seqA (m + 1))])
        linarith
      have hdiff : 8 * (4 * ((m : ℝ) + 2) + 1) ≤ seqA (m + 2) - seqA (m + 1) := by
        rw [seqA_succ, add_sub_cancel_left]
        have h2 : (64 : ℝ) ≤ (2 : ℝ) ^ (m + 1 + 5) := by
          have : 6 ≤ m + 1 + 5 := by omega
          exact_mod_cast (show 2 ^ 6 ≤ 2 ^ (m + 1 + 5) from Nat.pow_le_pow_right (by norm_num) this)
        have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
        rw [hcast]
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hexp : 8 * (4 * ((m : ℝ) + 2) + 1) ≤ Real.exp (seqA (m + 2) - seqA (m + 1)) := by
        linarith [Real.add_one_le_exp (seqA (m + 2) - seqA (m + 1))]
      have hmul : 8 * seqX (m + 2) ≤
          Real.exp (seqA (m + 2) - seqA (m + 1)) * Real.exp (seqA (m + 1)) := by
        calc 8 * seqX (m + 2) ≤ 8 * ((4 * ((m : ℝ) + 2) + 1) * Real.exp (seqA (m + 1))) := by
              linarith
          _ = (8 * (4 * ((m : ℝ) + 2) + 1)) * Real.exp (seqA (m + 1)) := by ring
          _ ≤ Real.exp (seqA (m + 2) - seqA (m + 1)) * Real.exp (seqA (m + 1)) :=
              mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      rw [← Real.exp_add, sub_add_cancel] at hmul
      linarith

/-- **Counterexample to Lemma 4.1**: there
exists an admissible weight `ν` on `ℝ¹` satisfying both `(\ref{generalv1})` and the literal
un-inverted inequality `(\ref{generalv2})` (`< C * ν(k - l)`) on `erratumIndexZ` for which
`J_ν(erratumIndexZ; ℂ)` is not closed under matrix multiplication (`opMatrixMul`). -/
theorem erratum_lem41_literal_v2_fails_algebra_closure :
    ∃ (ν : EuclideanSpace ℝ (Fin 1) → ℝ),
      WeightSpace.IsAdmissibleWeight ν ∧
      (∃ M > 0, ∀ k : erratumIndexZ,
        Summable (fun l : erratumIndexZ ↦ (ν (k.1 - l.1))⁻¹) ∧
        ∑' l : erratumIndexZ, (ν (k.1 - l.1))⁻¹ ≤ M) ∧
      (∃ C > 0, ∀ k l : erratumIndexZ,
        Summable (fun n : erratumIndexZ ↦ (ν (k.1 - n.1))⁻¹ * (ν (n.1 - l.1))⁻¹) ∧
        ∑' n : erratumIndexZ, (ν (k.1 - n.1))⁻¹ * (ν (n.1 - l.1))⁻¹ < C * ν (k.1 - l.1)) ∧
      ∃ A : JaffardMatrix ν erratumIndexZ ℂ,
        ‖A‖ = 1 ∧
        jaffardENorm ν erratumIndexZ (opMatrixMul A.toMatrix A.toMatrix) = ⊤ := by
  let ν := v2CounterWeight
  have hν : WeightSpace.IsAdmissibleWeight ν := v2CounterWeight_isAdmissible
  have hv1_int : Summable (fun m : ℤ ↦ (ν (intPt m).1)⁻¹) ∧
      ∑' m : ℤ, (ν (intPt m).1)⁻¹ ≤ 8 := summable_int_v2CounterWeight_inv
  have hdiff (k l : erratumIndexZ) :
      (ν (k.1 - l.1))⁻¹ = (ν (intPt (intEquivZ.symm k - intEquivZ.symm l)).1)⁻¹ := by
    have hk : k = intPt (intEquivZ.symm k) := by
      rw [← intEquivZ_apply, intEquivZ.apply_symm_apply]
    have hl : l = intPt (intEquivZ.symm l) := by
      rw [← intEquivZ_apply, intEquivZ.apply_symm_apply]
    have hsub : k.1 - l.1 = (intPt (intEquivZ.symm k - intEquivZ.symm l)).1 := by
      conv_lhs => rw [hk, hl]
      exact intPt_sub_val (intEquivZ.symm k) (intEquivZ.symm l)
    rw [hsub]
  have hv1 : ∀ k : erratumIndexZ,
      Summable (fun l : erratumIndexZ ↦ (ν (k.1 - l.1))⁻¹) ∧
      ∑' l : erratumIndexZ, (ν (k.1 - l.1))⁻¹ ≤ 8 := by
    intro k
    let e : ℤ ≃ erratumIndexZ := (Equiv.subLeft (intEquivZ.symm k)).trans intEquivZ
    have hcongr (m : ℤ) : (ν (k.1 - (e m).1))⁻¹ = (ν (intPt m).1)⁻¹ := by
      rw [hdiff]
      have hm : intEquivZ.symm (e m) = intEquivZ.symm k - m := by
        dsimp only [e]; rw [Equiv.trans_apply, Equiv.subLeft_apply, intEquivZ.symm_apply_apply]
      rw [hm, sub_sub_cancel]
    have hsum : Summable (fun l : erratumIndexZ ↦ (ν (k.1 - l.1))⁻¹) :=
      e.summable_iff.mp (hv1_int.1.congr fun m ↦ (hcongr m).symm)
    have hts : ∑' l : erratumIndexZ, (ν (k.1 - l.1))⁻¹ = ∑' m : ℤ, (ν (intPt m).1)⁻¹ :=
      (e.tsum_eq fun l ↦ (ν (k.1 - l.1))⁻¹).symm.trans (tsum_congr hcongr)
    exact ⟨hsum, hts ▸ hv1_int.2⟩
  have hv2 : ∀ k l : erratumIndexZ,
      Summable (fun n : erratumIndexZ ↦ (ν (k.1 - n.1))⁻¹ * (ν (n.1 - l.1))⁻¹) ∧
      ∑' n : erratumIndexZ, (ν (k.1 - n.1))⁻¹ * (ν (n.1 - l.1))⁻¹ < 9 * ν (k.1 - l.1) := by
    intro k l
    have hle_pt (n : erratumIndexZ) :
        (ν (k.1 - n.1))⁻¹ * (ν (n.1 - l.1))⁻¹ ≤ (ν (k.1 - n.1))⁻¹ :=
      mul_le_of_le_one_right (inv_nonneg.mpr (hν.isPosWeight _).le)
        (inv_le_one_of_one_le₀ (hν.one_le _))
    have hsum : Summable fun n : erratumIndexZ ↦ (ν (k.1 - n.1))⁻¹ * (ν (n.1 - l.1))⁻¹ :=
      Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg (inv_nonneg.mpr (hν.isPosWeight _).le)
          (inv_nonneg.mpr (hν.isPosWeight _).le))
        hle_pt (hv1 k).1
    have hts : ∑' n : erratumIndexZ, (ν (k.1 - n.1))⁻¹ * (ν (n.1 - l.1))⁻¹ ≤ 8 :=
      (hsum.tsum_le_tsum hle_pt (hv1 k).1).trans (hv1 k).2
    have h9 : (8 : ℝ) < 9 * ν (k.1 - l.1) := by linarith [hν.one_le (k.1 - l.1)]
    exact ⟨hsum, lt_of_le_of_lt hts h9⟩
  let A_mat : OpMatrix erratumIndexZ ℂ :=
    fun k l ↦ ((ν (k.1 - l.1))⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ
  have hA_enorm : jaffardENorm ν erratumIndexZ A_mat = 1 := by
    rw [jaffardENorm_def]
    refine le_antisymm (iSup₂_le fun k l ↦ ENNReal.ofReal_le_one.mpr ?_) ?_
    · dsimp only [A_mat]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hν.isPosWeight _), ContinuousLinearMap.norm_id, mul_one,
        mul_inv_cancel₀ (hν.isPosWeight _).ne']
    · calc (1 : ℝ≥0∞) = ENNReal.ofReal
            (ν ((intPt 0).1 - (intPt 0).1) * ‖A_mat (intPt 0) (intPt 0)‖) := by
            dsimp only [A_mat]
            rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (hν.isPosWeight _), ContinuousLinearMap.norm_id, mul_one,
              mul_inv_cancel₀ (hν.isPosWeight _).ne', ENNReal.ofReal_one]
        _ ≤ _ := le_iSup₂ (f := fun k l : erratumIndexZ ↦
            ENNReal.ofReal (ν (k.1 - l.1) * ‖A_mat k l‖)) (intPt 0) (intPt 0)
  let A : JaffardMatrix ν erratumIndexZ ℂ :=
    JaffardMatrix.ofMatrix A_mat (by rw [hA_enorm]; exact ENNReal.one_lt_top)
  have hA_norm : ‖A‖ = 1 := by
    rw [JaffardMatrix.norm_def]
    change (jaffardENorm ν erratumIndexZ A_mat).toReal = 1
    rw [hA_enorm]; norm_num
  have hAA_norm (k l : erratumIndexZ) :
      ‖opMatrixMul A.toMatrix A.toMatrix k l‖ =
        ∑' n : erratumIndexZ, (ν (k.1 - n.1))⁻¹ * (ν (n.1 - l.1))⁻¹ := by
    rw [opMatrixMul_apply]
    let φ : ℝ →L[ℝ] (ℂ →L[ℂ] ℂ) :=
      (Complex.ofRealCLM).smulRight (ContinuousLinearMap.id ℂ ℂ)
    have hφ_apply (r : ℝ) : φ r = (r : ℂ) • ContinuousLinearMap.id ℂ ℂ := rfl
    have hsum : HasSum (fun n : erratumIndexZ ↦ A.toMatrix k n ∘L A.toMatrix n l)
        (φ (∑' n : erratumIndexZ, (ν (k.1 - n.1))⁻¹ * (ν (n.1 - l.1))⁻¹)) := by
      have h0 := (hv2 k l).1.hasSum.mapL φ
      refine h0.congr_fun fun n ↦ ?_
      rw [hφ_apply]
      change (((ν (k.1 - n.1))⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ) ∘L
          (((ν (n.1 - l.1))⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ) =
        (((ν (k.1 - n.1))⁻¹ * (ν (n.1 - l.1))⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ
      rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.id_comp, smul_smul, mul_comm]
      push_cast; rfl
    rw [hsum.tsum_eq, hφ_apply]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one,
      abs_of_nonneg (tsum_nonneg fun n ↦ mul_nonneg (inv_nonneg.mpr (hν.isPosWeight _).le)
        (inv_nonneg.mpr (hν.isPosWeight _).le))]
  have hgrow (n : ℕ) (hn : 1 ≤ n) :
      ((2 * ((n : ℝ) + 1)) : ℝ) ≤
        ν ((intPt ⌊seqX (n + 1)⌋).1 - (intPt 0).1) *
          ‖opMatrixMul A.toMatrix A.toMatrix (intPt ⌊seqX (n + 1)⌋) (intPt 0)‖ := by
    let K : ℤ := ⌊seqX (n + 1)⌋
    let a : ℤ := ⌈seqX n⌉
    let s : Finset ℤ := Finset.Icc a (K - a)
    have hK_le : (K : ℝ) ≤ seqX (n + 1) := Int.floor_le _
    have hK_gt : seqX (n + 1) - 1 < (K : ℝ) := Int.sub_one_lt_floor _
    have ha_ge : seqX n ≤ (a : ℝ) := Int.le_ceil _
    have ha_lt : (a : ℝ) < seqX n + 1 := Int.ceil_lt_add_one _
    have ha_nn : 0 ≤ a := Int.ceil_nonneg (seqX_nonneg n)
    have hstep_eq : seqX (n + 1) - seqX n = 4 * ((n : ℝ) + 1) * Real.exp (seqA n) := by
      rcases n with _ | m
      · omega
      · rw [seqX, add_sub_cancel_left, seqA_succ, add_sub_cancel_left, seqS]
        have heq : (2 : ℝ) ^ (m + 1 + 5) / (2 : ℝ) ^ (m + 4) = 4 := by
          rw [show m + 1 + 5 = (m + 4) + 2 by omega, pow_add]
          field_simp; norm_num
        rw [Real.exp_neg]
        calc ((((m + 1 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (m + 1 + 5)) /
              ((2 : ℝ) ^ (m + 4) * (Real.exp (seqA (m + 1)))⁻¹)
            = (((m + 1 : ℕ) : ℝ) + 1) * ((2 : ℝ) ^ (m + 1 + 5) / (2 : ℝ) ^ (m + 4)) *
                Real.exp (seqA (m + 1)) := by field_simp
          _ = 4 * (((m + 1 : ℕ) : ℝ) + 1) * Real.exp (seqA (m + 1)) := by rw [heq]; ring
    have hexp_ge : 33 ≤ Real.exp (seqA n) := by
      linarith [Real.add_one_le_exp (seqA n), thirtyTwo_le_seqA hn]
    have hcard_ge : 2 * ((n : ℝ) + 1) * Real.exp (seqA n) ≤ (K - 2 * a + 1 : ℤ) := by
      have hx_le := seqX_le_one_eighth_exp_seqA hn
      have hn1 : (2 : ℝ) ≤ (n : ℝ) + 1 := by linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
      have hlin : 2 * ((n : ℝ) + 1) * Real.exp (seqA n) ≤ seqX (n + 1) - 2 * seqX n - 2 := by
        calc 2 * ((n : ℝ) + 1) * Real.exp (seqA n)
            ≤ (4 * ((n : ℝ) + 1) - 1 / 8) * Real.exp (seqA n) - 2 := by nlinarith
          _ ≤ 4 * ((n : ℝ) + 1) * Real.exp (seqA n) - seqX n - 2 := by linarith
          _ = seqX (n + 1) - 2 * seqX n - 2 := by linarith [hstep_eq]
      push_cast; linarith
    have ha_le_Kb : a ≤ K - a := by
      have hpos : (0 : ℝ) < (K - 2 * a + 1 : ℤ) := by
        have h1 : 0 < 2 * ((n : ℝ) + 1) * Real.exp (seqA n) := by positivity
        linarith
      have hpos' : (0 : ℤ) < K - 2 * a + 1 := by exact_mod_cast hpos
      omega
    have hK_nn : 0 ≤ K := by omega
    have hnorm_K : ‖(intPt K).1 - (intPt 0).1‖ = (K : ℝ) := by
      rw [intPt_sub_norm, Int.cast_zero, sub_zero, abs_of_nonneg (by exact_mod_cast hK_nn)]
    have hK_in : seqX n ≤ (K : ℝ) := by
      have : (a : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : a ≤ K)
      exact ha_ge.trans this
    have hνK : ν ((intPt K).1 - (intPt 0).1) = Real.exp (seqD n + seqS n * (K : ℝ)) := by
      change v2CounterWeight _ = _
      rw [v2CounterWeight, hnorm_K, seqRho_eq_on_interval hK_in hK_le, seqL]
    have hterm_ge : ∀ m ∈ s, Real.exp (-seqA n) ≤
        ν ((intPt K).1 - (intPt 0).1) *
          ((ν ((intPt K).1 - (intPt m).1))⁻¹ * (ν ((intPt m).1 - (intPt 0).1))⁻¹) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hm_nn : 0 ≤ m := ha_nn.trans hm.1
      have hKm_nn : 0 ≤ K - m := by omega
      have hm1 : seqX n ≤ (m : ℝ) := ha_ge.trans (by exact_mod_cast hm.1)
      have hm2 : (m : ℝ) ≤ seqX (n + 1) :=
        (show (m : ℝ) ≤ K from by exact_mod_cast (by omega : m ≤ K)).trans hK_le
      have hKm1 : seqX n ≤ ((K - m : ℤ) : ℝ) :=
        ha_ge.trans (by exact_mod_cast (by omega : a ≤ K - m))
      have hKm2 : ((K - m : ℤ) : ℝ) ≤ seqX (n + 1) :=
        (show ((K - m : ℤ) : ℝ) ≤ K from by exact_mod_cast (by omega : K - m ≤ K)).trans hK_le
      have hnorm_m : ‖(intPt m).1 - (intPt 0).1‖ = (m : ℝ) := by
        rw [intPt_sub_norm, Int.cast_zero, sub_zero, abs_of_nonneg (by exact_mod_cast hm_nn)]
      have hnorm_Km : ‖(intPt K).1 - (intPt m).1‖ = ((K - m : ℤ) : ℝ) := by
        rw [intPt_sub_norm, Int.cast_sub, abs_of_nonneg (by exact_mod_cast hKm_nn)]
      have hνm : ν ((intPt m).1 - (intPt 0).1) = Real.exp (seqD n + seqS n * (m : ℝ)) := by
        change v2CounterWeight _ = _
        rw [v2CounterWeight, hnorm_m, seqRho_eq_on_interval hm1 hm2, seqL]
      have hνKm : ν ((intPt K).1 - (intPt m).1) =
          Real.exp (seqD n + seqS n * ((K - m : ℤ) : ℝ)) := by
        change v2CounterWeight _ = _
        rw [v2CounterWeight, hnorm_Km, seqRho_eq_on_interval hKm1 hKm2, seqL]
      rw [hνK, hνm, hνKm, ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hid : seqD n + seqS n * (K : ℝ) +
          (-(seqD n + seqS n * ((K - m : ℤ) : ℝ)) + -(seqD n + seqS n * (m : ℝ))) = -seqD n := by
        push_cast; ring
      rw [hid]
      linarith [seqD_le_seqA n]
    have hsum_le :
        ∑ m ∈ s, ((ν ((intPt K).1 - (intPt m).1))⁻¹ * (ν ((intPt m).1 - (intPt 0).1))⁻¹) ≤
        ‖opMatrixMul A.toMatrix A.toMatrix (intPt K) (intPt 0)‖ := by
      rw [hAA_norm]
      have himg : ∑ m ∈ s,
          ((ν ((intPt K).1 - (intPt m).1))⁻¹ * (ν ((intPt m).1 - (intPt 0).1))⁻¹) =
          ∑ x ∈ s.image intPt,
            ((ν ((intPt K).1 - x.1))⁻¹ * (ν (x.1 - (intPt 0).1))⁻¹) :=
        (Finset.sum_image (f := fun x : erratumIndexZ ↦
          (ν ((intPt K).1 - x.1))⁻¹ * (ν (x.1 - (intPt 0).1))⁻¹)
          (fun _ _ _ _ hab ↦ intPt_injective hab)).symm
      rw [himg]
      exact (hv2 (intPt K) (intPt 0)).1.sum_le_tsum (s.image intPt) fun _ _ ↦
        mul_nonneg (inv_nonneg.mpr (hν.isPosWeight _).le) (inv_nonneg.mpr (hν.isPosWeight _).le)
    have hcard_eq : (s.card : ℝ) = (K - 2 * a + 1 : ℤ) := by
      have hsc : s.card = (K - a + 1 - a).toNat := Int.card_Icc a (K - a)
      rw [hsc, show (K - a + 1 - a : ℤ) = K - 2 * a + 1 by omega]
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ K - 2 * a + 1)
    calc 2 * ((n : ℝ) + 1)
        = (2 * ((n : ℝ) + 1) * Real.exp (seqA n)) * Real.exp (-seqA n) := by
          rw [mul_assoc, Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
      _ ≤ (s.card : ℝ) * Real.exp (-seqA n) := by
          rw [hcard_eq]
          exact mul_le_mul_of_nonneg_right hcard_ge (Real.exp_pos _).le
      _ = ∑ _m ∈ s, Real.exp (-seqA n) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ s, ν ((intPt K).1 - (intPt 0).1) *
            ((ν ((intPt K).1 - (intPt m).1))⁻¹ * (ν ((intPt m).1 - (intPt 0).1))⁻¹) :=
          Finset.sum_le_sum hterm_ge
      _ = ν ((intPt K).1 - (intPt 0).1) *
            ∑ m ∈ s, ((ν ((intPt K).1 - (intPt m).1))⁻¹ * (ν ((intPt m).1 - (intPt 0).1))⁻¹) :=
          (Finset.mul_sum s _ _).symm
      _ ≤ ν ((intPt K).1 - (intPt 0).1) *
            ‖opMatrixMul A.toMatrix A.toMatrix (intPt K) (intPt 0)‖ :=
          mul_le_mul_of_nonneg_left hsum_le (hν.isPosWeight _).le
  refine ⟨ν, hν, ⟨8, by norm_num, hv1⟩, ⟨9, by norm_num, hv2⟩, A, hA_norm, ?_⟩
  by_contra hne
  have hlt : jaffardENorm ν erratumIndexZ (opMatrixMul A.toMatrix A.toMatrix) < ⊤ :=
    lt_top_iff_ne_top.mpr hne
  obtain ⟨N, hN⟩ := exists_nat_gt (jaffardENorm ν erratumIndexZ
    (opMatrixMul A.toMatrix A.toMatrix)).toReal
  have hbd : ∀ k l : erratumIndexZ, ν (k.1 - l.1) * ‖opMatrixMul A.toMatrix A.toMatrix k l‖ ≤
      (jaffardENorm ν erratumIndexZ (opMatrixMul A.toMatrix A.toMatrix)).toReal := fun k l ↦ by
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hlt.ne,
      jaffardENorm_def]
    exact le_iSup₂ (f := fun k' l' : erratumIndexZ ↦
      ENNReal.ofReal (ν (k'.1 - l'.1) * ‖opMatrixMul A.toMatrix A.toMatrix k' l'‖)) k l
  have h1 := (hgrow (N + 1) (by omega)).trans (hbd (intPt ⌊seqX (N + 2)⌋) (intPt 0))
  have h2 : (jaffardENorm ν erratumIndexZ (opMatrixMul A.toMatrix A.toMatrix)).toReal <
      2 * (((N + 1 : ℕ) : ℝ) + 1) := by
    push_cast at hN ⊢; linarith
  exact h2.not_ge h1

end Erratum3

end Papers.arxiv_2407_16416
