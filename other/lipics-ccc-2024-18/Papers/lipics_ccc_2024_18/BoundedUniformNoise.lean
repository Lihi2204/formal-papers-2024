module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Peter Ivanov, Chin Ho Lee,
   Emanuele Viola, "Pseudorandomness, Symmetry, Smoothing: I", lipics-ccc-2024-18, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2024.18. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2024_18.Defs
public import Papers.lipics_ccc_2024_18.KrawtchoukBounds
public import Papers.lipics_ccc_2024_18.SmallBiasDistance

import CslibFrontier.Foundations.BooleanAnalysis.Degree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded Uniformity Plus Noise (Section 3, Theorem 7(i))

This module formalizes Section 3 (Theorem 7(i)) of Derksen, Ivanov, Lee, and Viola
(LIPIcs CCC 2024, `doi:10.4230/LIPIcs.CCC.2024.18`):

- **Theorem 7(i)** (`kWiseUniform_noise_fools_symmetric`): `(2k)`-wise uniformity plus
  `ρ`-noise `10 * (e * ρ) ^ (k / 2)`-fools every bounded symmetric function
  `f : (Fin n → Bool) → [-1, 1]` for every `ρ ∈ [0, 1]`.

All results are proved from standard Lean axioms with zero `sorry`.
-/

public section

namespace Papers.lipics_ccc_2024_18

open Cslib Cslib.BitString Finset PaperLib.BooleanFunction
open scoped BigOperators ENNReal

private lemma expect_eq_sum {n : ℕ} (D : PMF (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) :
    expect D f = ∑ x : Fin n → Bool, (D x).toReal * f x := rfl

private lemma prob_eq_expect {n : ℕ} (D : PMF (Fin n → Bool)) (P : (Fin n → Bool) → Prop)
    [DecidablePred P] : prob D P = expect D (fun x ↦ if P x then 1 else 0) := rfl

private lemma tvDist_eq_sum {n : ℕ} (D₁ D₂ : PMF (Fin n → Bool)) :
    tvDist D₁ D₂ = (1 / 2 : ℝ) * ∑ x : Fin n → Bool, |(D₁ x).toReal - (D₂ x).toReal| := rfl

private lemma fools_iff {n : ℕ} (D : PMF (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) (δ : ℝ) :
    Fools D f δ ↔ |expect (uniformPMF n) f - expect D f| ≤ δ := Iff.rfl

private lemma signSum_eq {n : ℕ} (x : Fin n → Bool) :
    signSum x = ∑ i : Fin n, signVal (x i) := rfl

private lemma krawtchoukBar_eq {n k : ℕ} (x : Fin n → Bool) :
    krawtchoukBar n k x = ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, chi ℝ S x := rfl

private lemma binEntropy2_eq (p : ℝ) : binEntropy2 p = Real.binEntropy p / Real.log 2 := rfl

private lemma abs_expect_le_one {n : ℕ} (D : PMF (Fin n → Bool)) {f : (Fin n → Bool) → ℝ}
    (hf1 : ∀ x, |f x| ≤ 1) : |expect D f| ≤ 1 := by
  rw [expect_eq_sum]
  calc |∑ x : Fin n → Bool, (D x).toReal * f x|
      ≤ ∑ x : Fin n → Bool, |(D x).toReal * f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Fin n → Bool, (D x).toReal := sum_le_sum fun x _ ↦ by
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hf1 x)
    _ = 1 := sum_pmf_toReal D

private lemma expect_sq_nonneg {n : ℕ} (D : PMF (Fin n → Bool)) (g : (Fin n → Bool) → ℝ) :
    0 ≤ expect D (fun x ↦ g x ^ 2) := by
  rw [expect_eq_sum]
  exact sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

private lemma sq_expect_le_expect_sq {n : ℕ} (D : PMF (Fin n → Bool)) (g : (Fin n → Bool) → ℝ) :
    (expect D g) ^ 2 ≤ expect D (fun x ↦ g x ^ 2) := by
  rw [expect_eq_sum, expect_eq_sum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n → Bool))
    (fun x ↦ Real.sqrt (D x).toReal) (fun x ↦ Real.sqrt (D x).toReal * g x)
  have h1 : ∑ x : Fin n → Bool, Real.sqrt (D x).toReal * (Real.sqrt (D x).toReal * g x) =
      ∑ x : Fin n → Bool, (D x).toReal * g x := sum_congr rfl fun x _ ↦ by
    rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have h2 : ∑ x : Fin n → Bool, (Real.sqrt (D x).toReal) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg, sum_pmf_toReal]
  have h3 : ∑ x : Fin n → Bool, (Real.sqrt (D x).toReal * g x) ^ 2 =
      ∑ x : Fin n → Bool, (D x).toReal * g x ^ 2 := sum_congr rfl fun x _ ↦ by
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  rwa [h1, h2, h3, one_mul] at hcs

private lemma expect_xorPMF_noise_zero {n : ℕ} (D : PMF (Fin n → Bool))
    (h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1) (f : (Fin n → Bool) → ℝ) :
    expect (xorPMF D (noisePMF n 0 h0)) f = expect (uniformPMF n) f := by
  rw [expect_xorPMF_noise]
  have hpt : ∀ x : Fin n → Bool, noiseOp 0 f x = expect (uniformPMF n) f := fun x ↦ by
    change biasedExpect 0 (fun y ↦ f (x + y)) = _
    rw [biasedExpect_zero, expect_uniformPMF]
    exact Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl
  rw [expect_eq_sum]
  simp_rw [hpt, ← Finset.sum_mul, sum_pmf_toReal, one_mul]

private lemma isKWiseUniform_xorPMF_noise {n k : ℕ} {D : PMF (Fin n → Bool)}
    (hD : IsKWiseUniform D k) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    IsKWiseUniform (xorPMF D (noisePMF n ρ hρ)) k := by
  intro S hS1 hSk
  have h0 := hD S hS1 hSk
  rw [abs_nonpos_iff] at h0
  rw [expect_xorPMF_chi, h0, zero_mul, abs_zero]

private lemma expect_eq_uniform_of_mem_lowDegree {n k : ℕ} {D : PMF (Fin n → Bool)}
    (hD : IsKWiseUniform D k) {g : (Fin n → Bool) → ℝ} (hg : g ∈ lowDegree ℝ (Fin n) k) :
    expect D g = expect (uniformPMF n) g := by
  rw [expect_eq_sum_fourierCoeff, expect_eq_sum_fourierCoeff]
  refine sum_congr rfl fun S _ ↦ ?_
  by_cases hS0 : S = ∅
  · subst hS0
    have hchi : chi ℝ (∅ : Finset (Fin n)) = fun _ ↦ 1 := funext chi_empty
    rw [hchi, expect_const, expect_const]
  · by_cases hSk : S.card ≤ k
    · have h0 := hD S (card_pos.mpr (nonempty_iff_ne_empty.mpr hS0)) hSk
      rw [abs_nonpos_iff] at h0
      rw [h0, expect_uniformPMF, expect_chi, ite_eq_right_iff.mpr fun h ↦ absurd h hS0, mul_zero]
    · rw [fourierCoeff_eq_zero_of_mem_lowDegree hg (not_le.mp hSk), zero_mul, zero_mul]

private lemma choose_le_exp_mul_div_pow (n l : ℕ) (hl : 1 ≤ l) :
    (n.choose l : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (l : ℝ)) ^ l := by
  rcases Nat.lt_or_ge n l with hlt | hln
  · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
    positivity
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hl.trans hln)
    have h1 : ((l : ℝ) / (n : ℝ)) ^ l * (n.choose l : ℝ) ≤
        ∑ j ∈ range (n + 1), (n.choose j : ℝ) * ((l : ℝ) / (n : ℝ)) ^ j := by
      have hmem : l ∈ range (n + 1) := mem_range.mpr (Nat.lt_succ_of_le hln)
      have hterm := single_le_sum (f := fun j ↦ (n.choose j : ℝ) * ((l : ℝ) / (n : ℝ)) ^ j)
        (fun _ _ ↦ by positivity) hmem
      linarith
    have h2 : ∑ j ∈ range (n + 1), (n.choose j : ℝ) * ((l : ℝ) / (n : ℝ)) ^ j ≤
        Real.exp (l : ℝ) := by
      calc ∑ j ∈ range (n + 1), (n.choose j : ℝ) * ((l : ℝ) / (n : ℝ)) ^ j
          = (1 + (l : ℝ) / (n : ℝ)) ^ n := by
            rw [add_comm (1 : ℝ), add_pow]
            exact sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one]; ring
        _ ≤ (Real.exp ((l : ℝ) / (n : ℝ))) ^ n := pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp ((l : ℝ) / (n : ℝ))]) n
        _ = Real.exp (l : ℝ) := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn_pos.ne']
    calc (n.choose l : ℝ)
        ≤ Real.exp (l : ℝ) * ((n : ℝ) / (l : ℝ)) ^ l := by
          have hmul := mul_le_mul_of_nonneg_left (h1.trans h2)
            (by positivity : 0 ≤ ((n : ℝ) / (l : ℝ)) ^ l)
          refine (le_of_eq ?_).trans (hmul.trans_eq (mul_comm _ _))
          rw [← mul_assoc, ← mul_pow,
            show ((n : ℝ) / (l : ℝ)) * ((l : ℝ) / (n : ℝ)) = 1 by field_simp, one_pow, one_mul]
      _ = (Real.exp 1 * (n : ℝ) / (l : ℝ)) ^ l := by
          rw [show Real.exp 1 * (n : ℝ) / (l : ℝ) = Real.exp 1 * ((n : ℝ) / (l : ℝ)) by ring,
            mul_pow, ← Real.exp_nat_mul, mul_one]

private lemma sum_geom_Icc_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a b : ℕ) :
    ∑ l ∈ Icc a b, r ^ l ≤ r ^ a / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rcases lt_or_ge b a with hba | hab
  · rw [Icc_eq_empty (by omega), sum_empty]; positivity
  · have hmul : (1 - r) * ∑ l ∈ Icc a b, r ^ l ≤ r ^ a := by
      rw [sub_mul, one_mul, mul_sum]
      have hshift : ∑ l ∈ Icc a b, r * r ^ l = ∑ l ∈ Icc (a + 1) (b + 1), r ^ l := by
        refine sum_bij (fun l _ ↦ l + 1) (fun l hl ↦ mem_Icc.mpr (by
          have := mem_Icc.mp hl; omega)) (fun _ _ _ _ h ↦ by omega) (fun l hl ↦ ?_)
          (fun l _ ↦ by rw [pow_succ'])
        obtain ⟨h1, h2⟩ := mem_Icc.mp hl
        exact ⟨l - 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      have ha_not : a ∉ Icc (a + 1) b := by simp
      have hb_not : b + 1 ∉ Icc (a + 1) b := by simp
      rw [hshift, show Icc a b = insert a (Icc (a + 1) b) by
          ext l; simp only [mem_Icc, mem_insert]; omega,
        show Icc (a + 1) (b + 1) = insert (b + 1) (Icc (a + 1) b) by
          ext l; simp only [mem_Icc, mem_insert]; omega,
        sum_insert ha_not, sum_insert hb_not]
      have : 0 ≤ r ^ (b + 1) := pow_nonneg hr0 _
      linarith
    exact (le_div_iff₀' h1r).mpr hmul

private lemma exp_one_gt_two_point_seven : (2.7 : ℝ) < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

private lemma exp_one_lt_two_point_seventy_two : Real.exp 1 < (2.72 : ℝ) := by
  linarith [Real.exp_one_lt_d9]

/-! ### 1. Theorem 7(i): `(2k)`-Wise Uniformity Plus Noise Fools Symmetric Functions -/

private lemma theorem7_i_tail_bound {n k : ℕ} (hk : 1 ≤ k) {f : (Fin n → Bool) → ℝ}
    (hf : BooleanFunction.IsSymmetric f) (hf1 : ∀ x, |f x| ≤ 1) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρe : ρ < 1 / Real.exp 1) {x : Fin n → Bool}
    (hx : |signSum x| ≤ Real.sqrt ((n : ℝ) * (k : ℝ) / (3 * ρ))) :
    |expect (noisePMF n ρ ⟨hρ0.le, le_of_lt (hρe.trans
        ((div_lt_one (Real.exp_pos 1)).mpr (by linarith [exp_one_gt_two_point_seven])))⟩)
      (fun y ↦ (∑ S with k < S.card, fourierCoeff f S * chi ℝ S (x + y)))| ≤
      7 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by
  have hρ1 : ρ ≤ 1 := le_of_lt (hρe.trans
    ((div_lt_one (Real.exp_pos 1)).mpr (by linarith [exp_one_gt_two_point_seven])))
  set hρ : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ0.le, hρ1⟩
  have hexp_gt : (2.7 : ℝ) < Real.exp 1 := exp_one_gt_two_point_seven
  have hexp_lt : Real.exp 1 < (2.72 : ℝ) := exp_one_lt_two_point_seventy_two
  have hgt_eq : expect (noisePMF n ρ hρ)
      (fun y ↦ ∑ S with k < S.card, fourierCoeff f S * chi ℝ S (x + y)) =
      ∑ l ∈ Icc (k + 1) n, ρ ^ l * ∑ S ∈ (univ : Finset (Fin n)).powersetCard l,
        fourierCoeff f S * chi ℝ S x := by
    have hpt : ∀ y : Fin n → Bool,
        (∑ S with k < S.card, fourierCoeff f S * chi ℝ S (x + y)) =
          ∑ S with k < S.card, (fourierCoeff f S * chi ℝ S x) * chi ℝ S y := fun y ↦
      sum_congr rfl fun S _ ↦ by rw [chi_add]; ring
    simp_rw [hpt, expect_eq_sum, mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ S : Finset (Fin n),
        (∑ y : Fin n → Bool, (noisePMF n ρ hρ y).toReal * ((fourierCoeff f S * chi ℝ S x) *
          chi ℝ S y)) =
          (fourierCoeff f S * chi ℝ S x) * ρ ^ S.card := fun S ↦ by
      have hr : ∑ y : Fin n → Bool, (noisePMF n ρ hρ y).toReal *
          ((fourierCoeff f S * chi ℝ S x) * chi ℝ S y) =
          (fourierCoeff f S * chi ℝ S x) * expect (noisePMF n ρ hρ) (chi ℝ S) := by
        rw [expect_eq_sum, Finset.mul_sum]
        exact sum_congr rfl fun y _ ↦ by ring
      rw [hr, expect_noisePMF_chi]
    simp_rw [hterm]
    have hmap : ∀ S ∈ univ.filter (fun S : Finset (Fin n) ↦ k < S.card),
        S.card ∈ Icc (k + 1) n := fun S hS ↦
      mem_Icc.mpr ⟨(mem_filter.mp hS).2, S.card_le_univ.trans_eq (by simp)⟩
    rw [← sum_fiberwise_of_maps_to hmap]
    refine sum_congr rfl fun l hl ↦ ?_
    have hkl : k < l := (mem_Icc.mp hl).1
    have hfilt : (univ.filter (fun S : Finset (Fin n) ↦ k < S.card)).filter (fun S ↦ S.card = l) =
        (univ : Finset (Fin n)).powersetCard l := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.symm ▸ hkl, h⟩⟩
    rw [hfilt]
    refine sum_congr rfl fun S hS ↦ ?_
    rw [(mem_powersetCard.mp hS).2]; ring
  rw [hgt_eq]
  rcases Nat.lt_or_ge n (k + 1) with hnk | hkn
  · rw [Icc_eq_empty (by omega), sum_empty, abs_zero]; positivity
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    set r : ℝ := (1 + Real.exp 1 / 3) * ρ
    have hr_nn : 0 ≤ r := by positivity
    have hr_lt : r < (0.7056 : ℝ) := by
      have hdiv : 1 / Real.exp 1 < (1 : ℝ) / 2.7 :=
        one_div_lt_one_div_of_lt (by norm_num) hexp_gt
      have hr1 : r < (1 + Real.exp 1 / 3) * (1 / Real.exp 1) :=
        mul_lt_mul_of_pos_left hρe (by positivity)
      have hr2 : (1 + Real.exp 1 / 3) * (1 / Real.exp 1) = 1 / Real.exp 1 + 1 / 3 := by
        field_simp
      linarith
    have hsqrtr_lt : Real.sqrt r < (0.84 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    have hr_le_e : r ≤ Real.exp 1 * ρ := by
      refine mul_le_mul_of_nonneg_right ?_ hρ0.le
      linarith
    have hterm_le : ∀ l ∈ Icc (k + 1) n,
        |ρ ^ l * ∑ S ∈ (univ : Finset (Fin n)).powersetCard l,
          fourierCoeff f S * chi ℝ S x| ≤ Real.sqrt r ^ l := by
      intro l hl
      obtain ⟨hlk, hln⟩ := mem_Icc.mp hl
      have hl1 : 1 ≤ l := by omega
      have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl1
      obtain ⟨S₀, _, hS₀⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin n)))
        (by simpa using hln)
      have hsum_eq : ∑ S ∈ (univ : Finset (Fin n)).powersetCard l, fourierCoeff f S * chi ℝ S x =
          fourierCoeff f S₀ * krawtchoukBar n l x := by
        rw [krawtchoukBar_eq, Finset.mul_sum]
        refine sum_congr rfl fun S hS ↦ ?_
        rw [fourierCoeff_eq_of_isSymmetric hf ((mem_powersetCard.mp hS).2.trans hS₀.symm)]
      rw [hsum_eq, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hρ0.le l)]
      have hfc := abs_fourierCoeff_le_inv_sqrt_choose hf hf1 hS₀
      have hkraw := abs_krawtchoukBar_le hl1 hln x
      have hch_pos : (0 : ℝ) < n.choose l := Nat.cast_pos.mpr (Nat.choose_pos hln)
      have hfc_kraw : |fourierCoeff f S₀| * |krawtchoukBar n l x| ≤
          (n.choose l : ℝ) ^ (1 / 2 : ℝ) *
            ((l : ℝ) / n + (signSum x) ^ 2 / (n : ℝ) ^ 2) ^ ((l : ℝ) / 2) := by
        calc |fourierCoeff f S₀| * |krawtchoukBar n l x|
            ≤ (n.choose l : ℝ) ^ (-(1 / 2 : ℝ)) * ((n.choose l : ℝ) *
                ((l : ℝ) / n + (signSum x) ^ 2 / (n : ℝ) ^ 2) ^ ((l : ℝ) / 2)) :=
              mul_le_mul hfc hkraw (abs_nonneg _) (by positivity)
          _ = ((n.choose l : ℝ) ^ (-(1 / 2 : ℝ)) * (n.choose l : ℝ) ^ (1 : ℝ)) *
                ((l : ℝ) / n + (signSum x) ^ 2 / (n : ℝ) ^ 2) ^ ((l : ℝ) / 2) := by
              rw [Real.rpow_one]; ring
          _ = (n.choose l : ℝ) ^ (1 / 2 : ℝ) *
                ((l : ℝ) / n + (signSum x) ^ 2 / (n : ℝ) ^ 2) ^ ((l : ℝ) / 2) := by
              rw [← Real.rpow_add hch_pos]; norm_num
      have hx_sq : (signSum x) ^ 2 ≤ (n : ℝ) * (k : ℝ) / (3 * ρ) := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hx 2
        rwa [sq_abs, Real.sq_sqrt (by positivity)] at h
      have hbase_le : (l : ℝ) / n + (signSum x) ^ 2 / (n : ℝ) ^ 2 ≤
          ((l : ℝ) / n) * (1 + 1 / (3 * ρ)) := by
        have h1 : (signSum x) ^ 2 / (n : ℝ) ^ 2 ≤ (k : ℝ) / (3 * ρ * n) := by
          calc (signSum x) ^ 2 / (n : ℝ) ^ 2
              ≤ ((n : ℝ) * (k : ℝ) / (3 * ρ)) / (n : ℝ) ^ 2 :=
                div_le_div_of_nonneg_right hx_sq (sq_nonneg _)
            _ = (k : ℝ) / (3 * ρ * n) := by field_simp [hn_pos.ne']
        have hkl_le : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : k ≤ l)
        calc (l : ℝ) / n + (signSum x) ^ 2 / (n : ℝ) ^ 2
            ≤ (l : ℝ) / n + (k : ℝ) / (3 * ρ * n) := by linarith
          _ ≤ (l : ℝ) / n + (l : ℝ) / (3 * ρ * n) := by
              gcongr
          _ = ((l : ℝ) / n) * (1 + 1 / (3 * ρ)) := by field_simp [hn_pos.ne', hρ0.ne']
      have hch_rpow : (n.choose l : ℝ) ^ (1 / 2 : ℝ) ≤
          (Real.exp 1 * (n : ℝ) / (l : ℝ)) ^ ((l : ℝ) / 2) := by
        calc (n.choose l : ℝ) ^ (1 / 2 : ℝ)
            ≤ ((Real.exp 1 * (n : ℝ) / (l : ℝ)) ^ l) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (choose_le_exp_mul_div_pow n l hl1)
                (by norm_num)
          _ = (Real.exp 1 * (n : ℝ) / (l : ℝ)) ^ ((l : ℝ) / 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div]
      have hpow_le : ((l : ℝ) / n + (signSum x) ^ 2 / (n : ℝ) ^ 2) ^ ((l : ℝ) / 2) ≤
          (((l : ℝ) / n) * (1 + 1 / (3 * ρ))) ^ ((l : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
      calc ρ ^ l * (|fourierCoeff f S₀| * |krawtchoukBar n l x|)
          ≤ ρ ^ l * ((Real.exp 1 * (n : ℝ) / (l : ℝ)) ^ ((l : ℝ) / 2) *
              (((l : ℝ) / n) * (1 + 1 / (3 * ρ))) ^ ((l : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (hfc_kraw.trans (mul_le_mul hch_rpow hpow_le
              (by positivity) (by positivity))) (pow_nonneg hρ0.le l)
        _ = (ρ ^ 2) ^ ((l : ℝ) / 2) *
              ((Real.exp 1 * (n : ℝ) / (l : ℝ)) * (((l : ℝ) / n) * (1 + 1 / (3 * ρ)))) ^
                ((l : ℝ) / 2) := by
            rw [← Real.rpow_natCast ρ l, ← Real.rpow_natCast ρ 2,
              ← Real.rpow_mul hρ0.le, Nat.cast_ofNat,
              show (2 : ℝ) * ((l : ℝ) / 2) = (l : ℝ) by ring,
              ← Real.mul_rpow (by positivity) (by positivity)]
        _ = ((ρ * Real.exp 1 + Real.exp 1 / 3) * ρ) ^ ((l : ℝ) / 2) := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
            congr 1; field_simp [hn_pos.ne', hl_pos.ne', hρ0.ne']
        _ ≤ r ^ ((l : ℝ) / 2) := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
            have hre1 : ρ * Real.exp 1 ≤ 1 := by
              rw [mul_comm, ← le_div_iff₀' (Real.exp_pos 1)]; exact hρe.le
            exact mul_le_mul_of_nonneg_right (by linarith) hρ0.le
        _ = Real.sqrt r ^ l := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr_nn]
            congr 1; ring
    calc |∑ l ∈ Icc (k + 1) n, ρ ^ l * ∑ S ∈ (univ : Finset (Fin n)).powersetCard l,
            fourierCoeff f S * chi ℝ S x|
        ≤ ∑ l ∈ Icc (k + 1) n, |ρ ^ l * ∑ S ∈ (univ : Finset (Fin n)).powersetCard l,
            fourierCoeff f S * chi ℝ S x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ Icc (k + 1) n, Real.sqrt r ^ l := sum_le_sum hterm_le
      _ ≤ Real.sqrt r ^ (k + 1) / (1 - Real.sqrt r) :=
          sum_geom_Icc_le (Real.sqrt_nonneg _) (lt_trans hsqrtr_lt (by norm_num)) (k + 1) n
      _ = Real.sqrt r ^ k * (Real.sqrt r / (1 - Real.sqrt r)) := by
          rw [pow_succ]; ring
      _ ≤ (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) * 7 := by
          have h1 : Real.sqrt r ^ k ≤ (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr_nn, mul_comm (1 / 2 : ℝ),
              ← mul_div_assoc, mul_one]
            exact Real.rpow_le_rpow hr_nn hr_le_e (by positivity)
          have h2 : Real.sqrt r / (1 - Real.sqrt r) ≤ 7 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          exact mul_le_mul h1 h2 (div_nonneg (Real.sqrt_nonneg _) (by linarith)) (by positivity)
      _ = 7 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by ring

/-- **Theorem 7(i)**: If $D$ is $(2k)$-wise uniform on $\{-1, 1\}^n$ and
$f : \{-1, 1\}^n \to [-1, 1]$ is symmetric, then $D \cdot N_\rho$ $10 (e \rho)^{k/2}$-fools $f$
for every $\rho \in [0, 1]$. -/
theorem kWiseUniform_noise_fools_symmetric {n k : ℕ} {D : PMF (Fin n → Bool)}
    {f : (Fin n → Bool) → ℝ} {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hD : IsKWiseUniform D (2 * k)) (hf : BooleanFunction.IsSymmetric f)
    (hf1 : ∀ x, |f x| ≤ 1) :
    Fools (xorPMF D (noisePMF n ρ hρ)) f (10 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2)) := by
  rw [fools_iff]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
    calc |expect (uniformPMF n) f - expect (xorPMF D (noisePMF n ρ hρ)) f|
        ≤ |expect (uniformPMF n) f| + |expect (xorPMF D (noisePMF n ρ hρ)) f| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (abs_expect_le_one _ hf1) (abs_expect_le_one _ hf1)
      _ ≤ 10 := by norm_num
  rcases eq_or_lt_of_le hρ.1 with rfl | hρ0
  · rw [expect_xorPMF_noise_zero, sub_self, abs_zero]
    positivity
  rcases le_or_gt (1 / Real.exp 1) ρ with hρe | hρe
  · have hge1 : 1 ≤ Real.exp 1 * ρ := (div_le_iff₀' (Real.exp_pos 1)).mp hρe
    have hrpow : 1 ≤ (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) :=
      Real.one_le_rpow hge1 (by positivity)
    calc |expect (uniformPMF n) f - expect (xorPMF D (noisePMF n ρ hρ)) f|
        ≤ |expect (uniformPMF n) f| + |expect (xorPMF D (noisePMF n ρ hρ)) f| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (abs_expect_le_one _ hf1) (abs_expect_le_one _ hf1)
      _ ≤ 10 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hunif : ∀ g : (Fin 0 → Bool) → ℝ, ∀ μ : PMF (Fin 0 → Bool),
        expect μ g = g (fun i ↦ i.elim0) := fun g μ ↦ by
      rw [expect_eq_sum]
      have hpt : ∀ x : Fin 0 → Bool, (μ x).toReal * g x =
          (μ x).toReal * g (fun i ↦ i.elim0) := fun x ↦ by
        congr 1; exact congrArg g (funext fun i ↦ i.elim0)
      rw [sum_congr rfl fun x _ ↦ hpt x, ← Finset.sum_mul, sum_pmf_toReal, one_mul]
    rw [hunif f _, hunif f _, sub_self, abs_zero]
    positivity
  set Z := xorPMF D (noisePMF n ρ hρ)
  set t : ℝ := Real.sqrt ((n : ℝ) * (k : ℝ) / (3 * ρ))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  let G : Finset (Fin n → Bool) := univ.filter fun x ↦ |signSum x| ≤ t
  let f_le : (Fin n → Bool) → ℝ :=
    fun x ↦ ∑ S with S.card ≤ k, fourierCoeff f S * chi ℝ S x
  let f_gt : (Fin n → Bool) → ℝ :=
    fun x ↦ ∑ S with k < S.card, fourierCoeff f S * chi ℝ S x
  have hf_split : ∀ x, f x = f_le x + f_gt x := fun x ↦ by
    dsimp only [f_le, f_gt]
    rw [← (sum_fourierCoeff_mul_chi f x)]
    rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin n)))
      (fun S : Finset (Fin n) ↦ S.card ≤ k) (fun S ↦ fourierCoeff f S * chi ℝ S x)]
    simp only [not_le]
  have hf_le_deg : f_le ∈ lowDegree ℝ (Fin n) k := by
    have heq : f_le = ∑ S with S.card ≤ k, fourierCoeff f S • chi ℝ S := funext fun x ↦ by
      simp only [f_le, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    exact Submodule.sum_mem _ fun S hS ↦
      Submodule.smul_mem _ _ (lowDegree_mono (mem_filter.mp hS).2 (chi_mem_lowDegree S))
  have hZ_kw : IsKWiseUniform Z (2 * k) := isKWiseUniform_xorPMF_noise hD hρ
  have hZ_fle : expect Z f_le = expect (uniformPMF n) f := by
    rw [expect_eq_uniform_of_mem_lowDegree hZ_kw (lowDegree_mono (by omega : k ≤ 2 * k) hf_le_deg)]
    rw [expect_uniformPMF, expect_uniformPMF]
    have heq : f_le = fun x ↦ ∑ S : Finset (Fin n),
        (if S.card ≤ k then fourierCoeff f S else 0) * chi ℝ S x := funext fun x ↦ by
      simp [f_le, Finset.sum_filter]
    rw [← fourierCoeff_empty f_le, heq, fourierCoeff_sum_mul_chi]
    simp [fourierCoeff_empty]
  have hZ_fle_sq : expect Z (fun z ↦ f_le z ^ 2) ≤ 1 := by
    have hdeg2 : (fun z ↦ f_le z ^ 2) ∈ lowDegree ℝ (Fin n) (2 * k) := by
      have hmul : (fun z ↦ f_le z ^ 2) = f_le * f_le := funext fun z ↦ sq (f_le z)
      rw [hmul, two_mul]
      exact mul_mem_lowDegree hf_le_deg hf_le_deg
    rw [expect_eq_uniform_of_mem_lowDegree hZ_kw hdeg2, expect_uniformPMF,
      expect_sq_eq_sum_fourierCoeff_sq]
    have hfc_le : ∀ S : Finset (Fin n),
        fourierCoeff f_le S = if S.card ≤ k then fourierCoeff f S else 0 := fun S ↦ by
      have heq : f_le = fun x ↦ ∑ T : Finset (Fin n),
          (if T.card ≤ k then fourierCoeff f T else 0) * chi ℝ T x := funext fun x ↦ by
        simp [f_le, Finset.sum_filter]
      rw [heq, fourierCoeff_sum_mul_chi]
    simp_rw [hfc_le]
    calc ∑ S : Finset (Fin n), (if S.card ≤ k then fourierCoeff f S else 0) ^ 2
        ≤ ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 :=
          sum_le_sum fun S _ ↦ by split_ifs <;> simp [sq_nonneg]
      _ = 𝔼 x, f x ^ 2 := (expect_sq_eq_sum_fourierCoeff_sq f).symm
      _ ≤ 1 := expect_le univ_nonempty fun x _ ↦ (sq_le_one_iff_abs_le_one _).mpr (hf1 x)
  have hprob_notG : prob D (· ∉ G) ≤ Real.sqrt 2 * (Real.exp 1 * ρ) ^ k := by
    have hsub : prob D (· ∉ G) ≤ prob D (fun x ↦ t ≤ |signSum x|) := by
      rw [prob_eq_expect, prob_eq_expect]
      refine expect_mono D fun x ↦ ?_
      by_cases hx : x ∈ G
      · simp only [hx, not_true_eq_false, ↓reduceIte]
        split_ifs <;> norm_num
      · have hgt : t < |signSum x| := by
          simpa [G] using hx
        simp [hx, hgt.le]
    have hcor := prob_abs_signSum_ge_le hD ht_pos
    have hbase : 2 * (k : ℝ) * (n : ℝ) / (Real.exp 1 * t ^ 2) ≤ Real.exp 1 * ρ := by
      have ht2 : t ^ 2 = (n : ℝ) * (k : ℝ) / (3 * ρ) := Real.sq_sqrt (by positivity)
      rw [ht2]
      have hsimp : 2 * (k : ℝ) * (n : ℝ) / (Real.exp 1 * ((n : ℝ) * (k : ℝ) / (3 * ρ))) =
          6 * ρ / Real.exp 1 := by
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp [hk_ne, hn_ne, (Real.exp_pos 1).ne', hρ0.ne']; ring
      rw [hsimp, div_le_iff₀ (Real.exp_pos 1)]
      have h6 : (6 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by
        nlinarith [exp_one_gt_two_point_seven]
      nlinarith [h6, hρ0.le]
    refine hsub.trans (hcor.trans ?_)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hbase k) (Real.sqrt_nonneg 2)
  have her_le1 : Real.exp 1 * ρ < 1 := (lt_div_iff₀' (Real.exp_pos 1)).mp hρe
  have hrpow_k : (Real.exp 1 * ρ) ^ k ≤ (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by
    rw [← Real.rpow_natCast (Real.exp 1 * ρ) k]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) her_le1.le (by linarith)
  have hdiff_eq : expect Z f - expect (uniformPMF n) f =
      (∑ x ∈ G, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f_gt (x + y))) +
        (∑ x ∉ G, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f (x + y))) -
        (∑ x ∉ G, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f_le (x + y))) := by
    rw [← hZ_fle, expect_xorPMF, expect_xorPMF, expect_eq_sum, expect_eq_sum]
    have hG_sub :
        (∑ x ∈ G, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f (x + y))) -
          (∑ x ∈ G, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f_le (x + y))) =
          ∑ x ∈ G, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f_gt (x + y)) := by
      rw [← Finset.sum_sub_distrib]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← mul_sub, ← expect_sub]
      exact congrArg ((D x).toReal * ·) (congrArg (expect (noisePMF n ρ hρ))
        (funext fun y ↦ by linarith [hf_split (x + y)]))
    have hs1 : ∑ x : Fin n → Bool, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f (x + y)) =
        (∑ x ∈ G, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f (x + y))) +
          ∑ x ∈ univ \ G, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f (x + y)) :=
      (Finset.sum_sdiff (subset_univ G)).symm.trans (add_comm _ _)
    have hs2 :
        ∑ x : Fin n → Bool, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f_le (x + y)) =
        (∑ x ∈ G, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f_le (x + y))) +
          ∑ x ∈ univ \ G, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f_le (x + y)) :=
      (Finset.sum_sdiff (subset_univ G)).symm.trans (add_comm _ _)
    have hnotG_eq (g : (Fin n → Bool) → ℝ) :
        ∑ x ∈ univ \ G, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ g (x + y)) =
          ∑ x ∉ G, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ g (x + y)) := by
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext x; simp
    rw [hs1, hs2, hnotG_eq, hnotG_eq]
    linarith [hG_sub]
  have hterm1 : |∑ x ∈ G, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f_gt (x + y))| ≤
      7 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by
    calc |∑ x ∈ G, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f_gt (x + y))|
        ≤ ∑ x ∈ G, |(D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f_gt (x + y))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ G, (D x).toReal * (7 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2)) := by
          refine sum_le_sum fun x hx ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left
            (theorem7_i_tail_bound hk hf hf1 hρ0 hρe (mem_filter.mp hx).2)
            ENNReal.toReal_nonneg
      _ = (∑ x ∈ G, (D x).toReal) * (7 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2)) := by
          rw [← Finset.sum_mul]
      _ ≤ 1 * (7 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← sum_pmf_toReal D]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
      _ = 7 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := one_mul _
  let notG : Finset (Fin n → Bool) := univ.filter (fun x : Fin n → Bool ↦ x ∉ G)
  have hnotG_compl : Gᶜ = notG := by ext x; simp [notG]
  have hprob_eq : ∑ x ∈ notG, (D x).toReal = prob D (· ∉ G) := by
    rw [prob_eq_expect, expect_eq_sum]
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, notG]
  have hterm2 : |∑ x ∉ G, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f (x + y))| ≤
      Real.sqrt 2 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by
    rw [hnotG_compl]
    calc |∑ x ∈ notG, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f (x + y))|
        ≤ ∑ x ∈ notG, |(D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f (x + y))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ notG, (D x).toReal := sum_le_sum fun x _ ↦ by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_of_le_one_right ENNReal.toReal_nonneg
            (abs_expect_le_one _ fun y ↦ hf1 (x + y))
      _ = prob D (· ∉ G) := hprob_eq
      _ ≤ Real.sqrt 2 * (Real.exp 1 * ρ) ^ k := hprob_notG
      _ ≤ Real.sqrt 2 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hrpow_k (Real.sqrt_nonneg 2)
  have hterm3 : |∑ x ∉ G, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f_le (x + y))| ≤
      Real.sqrt (Real.sqrt 2) * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by
    rw [hnotG_compl]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq notG (fun x ↦ Real.sqrt (D x).toReal)
      (fun x ↦ Real.sqrt (D x).toReal * |expect (noisePMF n ρ hρ) (fun y ↦ f_le (x + y))|)
    have h1 : ∑ x ∈ notG, Real.sqrt (D x).toReal *
          (Real.sqrt (D x).toReal * |expect (noisePMF n ρ hρ) (fun y ↦ f_le (x + y))|) =
        ∑ x ∈ notG, (D x).toReal * |expect (noisePMF n ρ hρ) (fun y ↦ f_le (x + y))| :=
      sum_congr rfl fun x _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
    have h2 : ∑ x ∈ notG, Real.sqrt (D x).toReal ^ 2 = prob D (· ∉ G) := by
      simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]; exact hprob_eq
    have h3 : ∑ x ∈ notG,
          (Real.sqrt (D x).toReal * |expect (noisePMF n ρ hρ) (fun y ↦ f_le (x + y))|) ^ 2 ≤
        expect Z (fun z ↦ f_le z ^ 2) := by
      calc ∑ x ∈ notG,
              (Real.sqrt (D x).toReal * |expect (noisePMF n ρ hρ) (fun y ↦ f_le (x + y))|) ^ 2
          = ∑ x ∈ notG, (D x).toReal *
              (expect (noisePMF n ρ hρ) (fun y ↦ f_le (x + y))) ^ 2 :=
            sum_congr rfl fun x _ ↦ by
              rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, sq_abs]
        _ ≤ ∑ x ∈ notG, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f_le (x + y) ^ 2) :=
            sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
              (sq_expect_le_expect_sq _ _) ENNReal.toReal_nonneg
        _ ≤ ∑ x : Fin n → Bool,
              (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f_le (x + y) ^ 2) :=
            sum_le_univ_sum_of_nonneg fun x ↦
              mul_nonneg ENNReal.toReal_nonneg (expect_sq_nonneg _ _)
        _ = expect Z (fun z ↦ f_le z ^ 2) := by
            rw [← expect_eq_sum]
            exact (expect_xorPMF D (noisePMF n ρ hρ) (fun z ↦ f_le z ^ 2)).symm
    rw [h1, h2] at hcs
    have hsq_le : (∑ x ∈ notG,
          (D x).toReal * |expect (noisePMF n ρ hρ) (fun y ↦ f_le (x + y))|) ^ 2 ≤
        prob D (· ∉ G) * 1 :=
      hcs.trans (mul_le_mul_of_nonneg_left (h3.trans hZ_fle_sq) (by
        rw [← hprob_eq]; exact sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rw [mul_one, Real.sqrt_sq (sum_nonneg fun _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))] at hsqrt
    have habs_le : |∑ x ∈ notG, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f_le (x + y))| ≤
        ∑ x ∈ notG, (D x).toReal * |expect (noisePMF n ρ hρ) (fun y ↦ f_le (x + y))| := by
      calc |∑ x ∈ notG, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f_le (x + y))|
          ≤ ∑ x ∈ notG, |(D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f_le (x + y))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = _ := sum_congr rfl fun x _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine habs_le.trans (hsqrt.trans ?_)
    calc Real.sqrt (prob D (· ∉ G))
        ≤ Real.sqrt (Real.sqrt 2 * (Real.exp 1 * ρ) ^ k) := Real.sqrt_le_sqrt hprob_notG
      _ = Real.sqrt (Real.sqrt 2) * Real.sqrt ((Real.exp 1 * ρ) ^ k) :=
          Real.sqrt_mul (Real.sqrt_nonneg 2) _
      _ = Real.sqrt (Real.sqrt 2) * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow ((Real.exp 1 * ρ) ^ k),
            ← Real.rpow_natCast (Real.exp 1 * ρ) k,
            ← Real.rpow_mul (by positivity), mul_one_div]
  have hconst : Real.sqrt (Real.sqrt 2) + 7 + Real.sqrt 2 ≤ (10 : ℝ) := by
    have h2 : Real.sqrt 2 < (1.42 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h4 : Real.sqrt (Real.sqrt 2) < (1.2 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    linarith
  rw [abs_sub_comm, hdiff_eq]
  have htri : |((∑ x ∈ G, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f_gt (x + y))) +
        (∑ x ∉ G, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f (x + y)))) -
        (∑ x ∉ G, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f_le (x + y)))| ≤
      7 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) +
        Real.sqrt 2 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) +
        Real.sqrt (Real.sqrt 2) * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) :=
    (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hterm1 hterm2)) hterm3)
  calc |((∑ x ∈ G, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f_gt (x + y))) +
          (∑ x ∉ G, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f (x + y)))) -
          (∑ x ∉ G, (D x).toReal * expect (noisePMF n ρ hρ) (fun y ↦ f_le (x + y)))|
      ≤ (Real.sqrt (Real.sqrt 2) + 7 + Real.sqrt 2) * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by
        linarith
    _ ≤ 10 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hconst (by positivity)

end Papers.lipics_ccc_2024_18

