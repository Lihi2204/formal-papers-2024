module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Peter Ivanov, Chin Ho Lee,
   Emanuele Viola, "Pseudorandomness, symmetry, smoothing: I", arXiv:2405.13143,
   https://arxiv.org/abs/2405.13143. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13143.KrawtchoukLower
public import Papers.arxiv_2405_13143.OdonnellZhao
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded Uniformity Plus Noise Fools Symmetric Functions, and Typical Shifts

This module formalizes Section 3 (`thm:bipnvssym`) and Section 5 (`thm:improve-Bazzi`) of
`arXiv:2405.13143`, together with the Stirling lower bound `choose_ge_div_sqrt_mul_two_rpow`:

- `bipn_fools_symmetric` (`thm:bipnvssym` Part (i)): for any `(2k)`-wise uniform distribution `D`
  on `BitString n`, `ρ ∈ [0, 1]`, and symmetric `f : BitString n → ℝ` with `|f x| ≤ 1`,
  `|𝔼[f(D · N_ρ)] - 𝔼[f(U)]| ≤ 10 * (e * ρ)^(k / 2)`.
- `sbpn_fools_symmetric` (`thm:bipnvssym` Part (ii), repaired under `4 k ≤ √(e ρ) n` or
  `ρ ≥ 1 / e`): for any `((k / (4 n))^(4k))`-biased distribution `D`,
  `|𝔼[f(D · N_ρ)] - 𝔼[f(U)]| ≤ 12 * (e * ρ)^(k / 2)`, accompanied by a universal counterexample
  `sbpn_fools_symmetric_unguarded_counterexample` showing the unguarded statement fails as
  `ρ → 0⁺` for every `c, C > 0` at `k = 4`.
- `typical_shift_fools_symmetric` (`thm:improve-Bazzi`): exact literal bound
  `𝔼_u [|𝔼[f(u + D)] - 𝔼[f]|] ≤ 6 * (k / n)^((k - 1) / 4)` for any distribution `D` fooling all
  parities of sizes `[1, k] ∪ [n - k, n]` and any symmetric `f : BitString n → [-1, 1]`.
-/

public section

namespace Papers.arxiv_2405_13143

open Finset Cslib Cslib.BitString Cslib.Probability.PMF
open scoped BigOperators Cslib.Probability.PMF

/-! ### Theorem (`thm:bipnvssym`): Bounded uniformity / small-bias plus noise vs. symmetry -/

/-- **Theorem (`thm:bipnvssym` Part (i))**: if `D` is `(2k)`-wise uniform on `BitString n`
(`1 ≤ k`), `ρ ∈ [0, 1]`, and `f : BitString n → ℝ` is symmetric with `|f x| ≤ 1`, then
`|𝔼[f(D · N_ρ)] - 𝔼[f(U)]| ≤ 10 * (e * ρ)^(k / 2)`. -/
theorem bipn_fools_symmetric {n k : ℕ} {ρ : ℝ} {D : PMF (BitString n)} {f : BitString n → ℝ}
    (hk1 : 1 ≤ k) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hD : IsKWiseIndependent (2 * k) D)
    (hf : IsSymmetricFun f) (hbd : ∀ x, |f x| ≤ 1) :
    |(∑ z, (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1) z).toReal * f z) - 𝔼 x, f x| ≤
      10 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by
  classical
  -- Trivial cases: `n = 0`, `ρ = 0`, or `1 ≤ e * ρ`
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hEq : convolve D (noiseDist (Fin 0) ρ (by linarith) hρ1) =
        uniformOfFintype (BitString 0) := by
      ext x
      have h1 := D.tsum_coe
      have hsub : Subsingleton (BitString 0) := inferInstance
      have h2 (p : PMF (BitString 0)) : p x = 1 := by
        have h := p.tsum_coe
        rwa [tsum_fintype, Fintype.sum_subsingleton _ x] at h
      rw [h2, h2]
    rw [hEq, sum_uniformOfFintype_mul, sub_self, abs_zero]
    positivity
  rcases hρ0.eq_or_lt with rfl | hρ_pos
  · rw [noiseDist_zero, convolve_uniformOfFintype_right, sum_uniformOfFintype_mul, sub_self,
      abs_zero]
    positivity
  by_cases hρ_large : 1 ≤ Real.exp 1 * ρ
  · have htriv : |(∑ z, (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1) z).toReal * f z) -
        𝔼 x, f x| ≤ 2 := by
      have h1 : |∑ z, (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1) z).toReal * f z| ≤ 1 := by
        calc _ ≤ ∑ z, |(convolve D (noiseDist (Fin n) ρ (by linarith) hρ1) z).toReal * f z| :=
              abs_sum_le_sum_abs _ _
          _ ≤ ∑ z, (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1) z).toReal * 1 := by
              refine sum_le_sum fun z _ => ?_
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              exact mul_le_mul_of_nonneg_left (hbd z) ENNReal.toReal_nonneg
          _ = 1 := by simp [sum_toReal]
      have h2 : |𝔼 x, f x| ≤ 1 := by
        calc |𝔼 x, f x| ≤ 𝔼 x, |f x| := abs_expect_le _ _
          _ ≤ 𝔼 _x : BitString n, (1 : ℝ) := expect_le_expect fun x _ => hbd x
          _ = 1 := expect_const univ_nonempty 1
      calc _ ≤ |∑ z, (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1) z).toReal * f z| +
            |𝔼 x, f x| := abs_sub _ _
        _ ≤ 2 := by linarith
    have hrhs : 10 ≤ 10 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by
      have h1 : 1 ≤ (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) :=
        Real.one_le_rpow hρ_large (by positivity)
      linarith
    linarith
  have hρe_lt1 : Real.exp 1 * ρ < 1 := not_le.1 hρ_large
  -- Main regime: `0 < ρ` and `e * ρ < 1`
  rw [sum_convolve_noiseDist_mul]
  let f_le : BitString n → ℝ := fun x =>
    ∑ S : Finset (Fin n) with #S ≤ k, fourierCoeff f S * chi ℝ S x
  let f_gt : BitString n → ℝ := fun x =>
    ∑ S : Finset (Fin n) with k < #S, fourierCoeff f S * chi ℝ S x
  have hf_split (x : BitString n) : f x = f_le x + f_gt x := by
    rw [← sum_fourierCoeff_mul_chi f x]
    have h := sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin n))) (fun S => #S ≤ k)
      (fun S => fourierCoeff f S * chi ℝ S x)
    simpa only [not_le] using h.symm
  have hT_split (x : BitString n) : noiseOp ρ f x = noiseOp ρ f_le x + noiseOp ρ f_gt x := by
    rw [show f = fun y => f_le y + f_gt y from funext hf_split, noiseOp_add]
  have hf_le_fc (S : Finset (Fin n)) :
      fourierCoeff f_le S = if #S ≤ k then fourierCoeff f S else 0 := by
    have h : f_le = fun x => ∑ T : Finset (Fin n),
        (if #T ≤ k then fourierCoeff f T else 0) * chi ℝ T x := by
      funext x
      simp only [f_le, ite_mul, zero_mul, sum_filter]
    rw [h, fourierCoeff_sum_mul_chi]
  have hf_gt_fc (S : Finset (Fin n)) :
      fourierCoeff f_gt S = if k < #S then fourierCoeff f S else 0 := by
    have h : f_gt = fun x => ∑ T : Finset (Fin n),
        (if k < #T then fourierCoeff f T else 0) * chi ℝ T x := by
      funext x
      simp only [f_gt, ite_mul, zero_mul, sum_filter]
    rw [h, fourierCoeff_sum_mul_chi]
  have hTf_le_deg : noiseOp ρ f_le ∈ lowDegree ℝ (Fin n) k := by
    rw [mem_lowDegree_iff_fourierCoeff_eq_zero]
    intro S hS
    simp only [fourierCoeff_noiseOp, hf_le_fc, not_le.2 hS, ↓reduceIte, mul_zero]
  have hEf_le : ∑ x, (D x).toReal * noiseOp ρ f_le x = 𝔼 x, f x := by
    have hD_k : IsKWiseIndependent k D := fun S hS hSk => hD S hS (by omega)
    rw [IsKWiseIndependent.sum_mul_eq_expect_of_mem_lowDegree hD_k hTf_le_deg, ← fourierCoeff_empty,
      fourierCoeff_noiseOp, hf_le_fc]
    simp
  -- Good event `G := {x | |signSum x| ≤ √(n * k / (3 * ρ))}`
  set t : ℝ := Real.sqrt ((n : ℝ) * k / (3 * ρ))
  have ht_pos : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht_sq : t ^ 2 = (n : ℝ) * k / (3 * ρ) := Real.sq_sqrt (by positivity)
  let G : Set (BitString n) := {x | |signSum x| ≤ t}
  -- Split error into 3 terms
  have herr_eq :
      (∑ x, (D x).toReal * noiseOp ρ f x) - 𝔼 x, f x =
        (∑ x, (D x).toReal * (if x ∈ G then noiseOp ρ f_gt x else 0)) +
        (∑ x, (D x).toReal * (if x ∉ G then noiseOp ρ f x else 0)) -
        (∑ x, (D x).toReal * (if x ∉ G then noiseOp ρ f_le x else 0)) := by
    rw [← hEf_le, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ G
    · simp [hx, hT_split]; ring
    · simp [hx, hT_split]
  -- Tail probability `Pr[D ∉ G] ≤ √2 * (e * ρ)^k`
  have htail : (D.toOuterMeasure Gᶜ).toReal ≤ Real.sqrt 2 * (Real.exp 1 * ρ) ^ k := by
    have hsub : Gᶜ ⊆ {x : BitString n | t ≤ |signSum x|} :=
      fun x hx => le_of_not_ge (show ¬|signSum x| ≤ t from hx)
    have hmono : (D.toOuterMeasure Gᶜ).toReal ≤
        (D.toOuterMeasure {x : BitString n | t ≤ |signSum x|}).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top D _) (D.toOuterMeasure.mono hsub)
    refine hmono.trans ((IsKWiseIndependent.prob_abs_signSum_ge_le hD ht_pos).trans ?_)
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) (Real.sqrt_nonneg 2)
    rw [ht_sq]
    have hkn_ne : (n : ℝ) * k ≠ 0 := by positivity
    have hsimp : 2 * (k : ℝ) * n / (Real.exp 1 * ((n : ℝ) * k / (3 * ρ))) =
        (6 / Real.exp 1) * ρ := by
      field_simp [hkn_ne, (Real.exp_pos 1).ne', hρ_pos.ne']
      ring
    rw [hsimp]
    have h6e : 6 / Real.exp 1 ≤ Real.exp 1 := by
      rw [div_le_iff₀ (Real.exp_pos 1)]
      have he : (2.7 : ℝ) < Real.exp 1 :=
        (by norm_num : (2.7 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
      nlinarith
    nlinarith
  -- Term 2: `|∑_{x ∉ G} D(x) T_ρ f(x)| ≤ Pr[D ∉ G] ≤ √2 * (e ρ)^(k/2)`
  have hterm2 : |∑ x, (D x).toReal * (if x ∉ G then noiseOp ρ f x else 0)| ≤
      Real.sqrt 2 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by
    have hTbd (x : BitString n) : |noiseOp ρ f x| ≤ 1 := by
      rw [abs_le]
      constructor
      · calc (-1 : ℝ) = bernoulliAverage ((1 - ρ) / 2) (fun _ => -1) :=
        (bernoulliAverage_const _ _).symm
          _ ≤ noiseOp ρ f x :=
            bernoulliAverage_mono (by linarith) (by linarith) fun P => (abs_le.1 (hbd _)).1
      · calc noiseOp ρ f x ≤ bernoulliAverage ((1 - ρ) / 2) (fun _ => 1) :=
              bernoulliAverage_mono (by linarith) (by linarith) fun P => (abs_le.1 (hbd _)).2
          _ = 1 := bernoulliAverage_const _ _
    have h1 : |∑ x, (D x).toReal * (if x ∉ G then noiseOp ρ f x else 0)| ≤
        (D.toOuterMeasure Gᶜ).toReal := by
      rw [toOuterMeasure_apply_toReal]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
      by_cases hx : x ∈ G
      · simp [hx]
      · simp only [hx, not_false_eq_true, ↓reduceIte, Set.mem_compl_iff, abs_mul,
          abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hTbd x)
    refine h1.trans (htail.trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hρe_lt1.le (by linarith)
  -- Term 3: `|∑_{x ∉ G} D(x) T_ρ f_le(x)| ≤ 2^(1/4) * (e ρ)^(k/2)` via Cauchy–Schwarz
  have hterm3 : |∑ x, (D x).toReal * (if x ∉ G then noiseOp ρ f_le x else 0)| ≤
      Real.sqrt (Real.sqrt 2) * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (BitString n))
      (fun x => Real.sqrt (D x).toReal * |noiseOp ρ f_le x|)
      (fun x => if x ∉ G then Real.sqrt (D x).toReal else 0)
    have h1 : |∑ x, (D x).toReal * (if x ∉ G then noiseOp ρ f_le x else 0)| ≤
        Real.sqrt (∑ x, (D x).toReal * noiseOp ρ f_le x ^ 2) *
          Real.sqrt (D.toOuterMeasure Gᶜ).toReal := by
      calc |∑ x, (D x).toReal * (if x ∉ G then noiseOp ρ f_le x else 0)|
          ≤ ∑ x, |(D x).toReal * (if x ∉ G then noiseOp ρ f_le x else 0)| := abs_sum_le_sum_abs _ _
        _ = ∑ x, (Real.sqrt (D x).toReal * |noiseOp ρ f_le x|) *
              (if x ∉ G then Real.sqrt (D x).toReal else 0) := by
            refine sum_congr rfl fun x _ => ?_
            by_cases hx : x ∈ G
            · simp [hx]
            · simp only [hx, not_false_eq_true, ↓reduceIte, abs_mul,
                abs_of_nonneg ENNReal.toReal_nonneg]
              rw [mul_right_comm, Real.mul_self_sqrt ENNReal.toReal_nonneg]
        _ ≤ Real.sqrt (∑ x, (Real.sqrt (D x).toReal * |noiseOp ρ f_le x|) ^ 2) *
              Real.sqrt (∑ x, (if x ∉ G then Real.sqrt (D x).toReal else 0) ^ 2) := hcs
        _ = Real.sqrt (∑ x, (D x).toReal * noiseOp ρ f_le x ^ 2) *
              Real.sqrt (D.toOuterMeasure Gᶜ).toReal := by
            congr 1
            · congr 1
              refine sum_congr rfl fun x _ => ?_
              rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, sq_abs]
            · rw [toOuterMeasure_apply_toReal]
              congr 1
              refine sum_congr rfl fun x _ => ?_
              by_cases hx : x ∈ G <;> simp [hx, Real.sq_sqrt ENNReal.toReal_nonneg]
    have hsq_deg : (fun x => noiseOp ρ f_le x ^ 2) ∈ lowDegree ℝ (Fin n) (2 * k) := by
      have hsq : (fun x => noiseOp ρ f_le x ^ 2) = noiseOp ρ f_le * noiseOp ρ f_le := by
        ext x; simp [sq]
      rw [hsq, show (2 * k) = k + k by omega]
      exact mul_mem_lowDegree hTf_le_deg hTf_le_deg
    have hsq_le1 : ∑ x, (D x).toReal * noiseOp ρ f_le x ^ 2 ≤ 1 := by
      rw [IsKWiseIndependent.sum_mul_eq_expect_of_mem_lowDegree hD hsq_deg,
        expect_sq_eq_sum_fourierCoeff_sq]
      calc ∑ S : Finset (Fin n), fourierCoeff (noiseOp ρ f_le) S ^ 2
          ≤ ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 := by
            refine sum_le_sum fun S _ => ?_
            rw [fourierCoeff_noiseOp, hf_le_fc]
            split_ifs
            · rw [mul_pow]
              exact mul_le_of_le_one_left (sq_nonneg _)
                (pow_le_one₀ (pow_nonneg hρ0 _) (pow_le_one₀ hρ0 hρ1))
            · simp [sq_nonneg]
        _ = 𝔼 x, f x ^ 2 := (expect_sq_eq_sum_fourierCoeff_sq f).symm
        _ ≤ 1 := by
            calc 𝔼 x, f x ^ 2 ≤ 𝔼 _x : BitString n, (1 : ℝ) :=
                  expect_le_expect fun x _ => (sq_le_one_iff_abs_le_one _).2 (hbd x)
              _ = 1 := expect_const univ_nonempty 1
    calc |∑ x, (D x).toReal * (if x ∉ G then noiseOp ρ f_le x else 0)|
        ≤ Real.sqrt (∑ x, (D x).toReal * noiseOp ρ f_le x ^ 2) *
            Real.sqrt (D.toOuterMeasure Gᶜ).toReal := h1
      _ ≤ 1 * Real.sqrt (Real.sqrt 2 * (Real.exp 1 * ρ) ^ k) :=
          mul_le_mul (Real.sqrt_le_one.2 hsq_le1) (Real.sqrt_le_sqrt htail)
            (Real.sqrt_nonneg _) zero_le_one
      _ = Real.sqrt (Real.sqrt 2) * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by
          rw [one_mul, Real.sqrt_mul (Real.sqrt_nonneg 2)]
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; ring
  -- Term 1: for every `x ∈ G`, `|noiseOp ρ f_gt x| ≤ 7 * (e ρ)^(k/2)`
  have hgt_bound : ∀ x ∈ G, |noiseOp ρ f_gt x| ≤ 7 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by
    intro x hxG
    have hT_exp : noiseOp ρ f_gt x =
        ∑ ℓ ∈ Ioc k n, ρ ^ ℓ * ∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ,
          fourierCoeff f S * chi ℝ S x := by
      rw [noiseOp_eq_sum]
      have hfilt : ∑ S : Finset (Fin n), ρ ^ #S * fourierCoeff f_gt S * chi ℝ S x =
          ∑ S ∈ univ.filter (fun S : Finset (Fin n) => k < #S),
            ρ ^ #S * fourierCoeff f S * chi ℝ S x := by
        rw [sum_filter]
        refine sum_congr rfl fun S _ => ?_
        rw [hf_gt_fc]; split_ifs <;> ring
      rw [hfilt, ← sum_fiberwise_of_maps_to (g := Finset.card) (t := Ioc k n)
        (fun S hS => mem_Ioc.2 ⟨(mem_filter.1 hS).2, by simpa using card_le_univ S⟩)]
      refine sum_congr rfl fun ℓ hℓ => ?_
      have hEq : (univ.filter (fun S : Finset (Fin n) => k < #S)).filter (fun S => #S = ℓ) =
          (univ : Finset (Fin n)).powersetCard ℓ := by
        ext S
        simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ (mem_Ioc.1 hℓ).1, h⟩⟩
      rw [hEq, mul_sum]
      refine sum_congr rfl fun S hS => ?_
      rw [(mem_powersetCard.1 hS).2, mul_assoc]
    have hlevel : ∀ ℓ ∈ Ioc k n,
        |ρ ^ ℓ * ∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ, fourierCoeff f S * chi ℝ S x| ≤
          (2 * ρ) ^ ((ℓ : ℝ) / 2) := by
      intro ℓ hℓ
      have hℓk : k < ℓ := (mem_Ioc.1 hℓ).1
      have hℓn : ℓ ≤ n := (mem_Ioc.1 hℓ).2
      have hℓ1 : 1 ≤ ℓ := by omega
      obtain ⟨S₀, hS₀⟩ : ∃ S₀ : Finset (Fin n), #S₀ = ℓ := by
        obtain ⟨S₀, hS₀⟩ := powersetCard_nonempty.2 (show ℓ ≤ #(univ : Finset (Fin n)) by simpa)
        exact ⟨S₀, (mem_powersetCard.1 hS₀).2⟩
      have hfactor : ∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ, fourierCoeff f S * chi ℝ S x =
          fourierCoeff f S₀ * Real.krawtchoukEval 2 n ℓ (weight x) := by
        rw [← sum_powersetCard_chi_eq_krawtchoukEval, mul_sum]
        refine sum_congr rfl fun S hS => ?_
        rw [hf.fourierCoeff_eq_of_card_eq ((mem_powersetCard.1 hS).2.trans hS₀.symm)]
      rw [hfactor, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hρ0 ℓ)]
      have hfc := hf.abs_fourierCoeff_le hbd S₀
      rw [hS₀] at hfc
      have hchoose_pos : (0 : ℝ) < (n.choose ℓ : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hℓn)
      have hK_le : |Real.krawtchoukEval 2 n ℓ (weight x)| ≤
          (n.choose ℓ : ℝ) *
            ((ℓ : ℝ) / n + ((n : ℝ) - 2 * (weight x : ℝ)) ^ 2 / (n : ℝ) ^ 2) ^ ((ℓ : ℝ) / 2) := by
        have h := abs_normKrawtchouk_le hℓ1 hℓn (weight_le_length x)
        rwa [normKrawtchouk_eq_div, abs_div, abs_of_pos hchoose_pos, div_le_iff₀ hchoose_pos,
          mul_comm] at h
      have htx : ((n : ℝ) - 2 * (weight x : ℝ)) ^ 2 / (n : ℝ) ^ 2 ≤ (k : ℝ) / (3 * ρ * n) := by
        have h1 : |signSum x| ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hxG 2
        rw [sq_abs, signSum_fin, ht_sq] at h1
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
        calc ((n : ℝ) - 2 * (weight x : ℝ)) ^ 2 / (n : ℝ) ^ 2
            ≤ ((n : ℝ) * k / (3 * ρ)) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right h1 (by positivity)
          _ = (k : ℝ) / (3 * ρ * n) := by field_simp [hn_pos.ne', hρ_pos.ne']
      have hchoose_sqrt : Real.sqrt (n.choose ℓ : ℝ) ≤
        (Real.exp 1 * (n : ℝ) / ℓ) ^ ((ℓ : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow]
        calc (n.choose ℓ : ℝ) ^ ((1 : ℝ) / 2)
            ≤ ((Real.exp 1 * (n : ℝ) / ℓ) ^ ℓ) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (choose_le_exp_div_pow hℓ1) (by positivity)
          _ = (Real.exp 1 * (n : ℝ) / ℓ) ^ ((ℓ : ℝ) / 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
      calc ρ ^ ℓ * (|fourierCoeff f S₀| * |Real.krawtchoukEval 2 n ℓ (weight x)|)
          ≤ ρ ^ ℓ * ((Real.sqrt (n.choose ℓ : ℝ))⁻¹ *
              ((n.choose ℓ : ℝ) * ((ℓ : ℝ) / n + (k : ℝ) / (3 * ρ * n)) ^ ((ℓ : ℝ) / 2))) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ0 ℓ)
            refine mul_le_mul hfc (hK_le.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) (add_le_add le_rfl htx) (by positivity))
              hchoose_pos.le)) (abs_nonneg _) (by positivity)
        _ = ρ ^ ℓ * (Real.sqrt (n.choose ℓ : ℝ) *
              ((ℓ : ℝ) / n + (k : ℝ) / (3 * ρ * n)) ^ ((ℓ : ℝ) / 2)) := by
            have hinv : (Real.sqrt (n.choose ℓ : ℝ))⁻¹ * (n.choose ℓ : ℝ) =
                Real.sqrt (n.choose ℓ : ℝ) := by
              rw [inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.2 hchoose_pos).ne',
                Real.mul_self_sqrt hchoose_pos.le]
            rw [← mul_assoc (Real.sqrt (n.choose ℓ : ℝ))⁻¹, hinv]
        _ ≤ (ρ ^ 2) ^ ((ℓ : ℝ) / 2) * ((Real.exp 1 * (n : ℝ) / ℓ) ^ ((ℓ : ℝ) / 2) *
              ((ℓ : ℝ) / n + (k : ℝ) / (3 * ρ * n)) ^ ((ℓ : ℝ) / 2)) := by
            have hρpow : ρ ^ ℓ = (ρ ^ 2) ^ ((ℓ : ℝ) / 2) := by
              rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ0, Nat.cast_ofNat,
                show (2 : ℝ) * ((ℓ : ℝ) / 2) = ℓ by ring, Real.rpow_natCast]
            rw [hρpow]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hchoose_sqrt (by positivity)) (by positivity)
        _ = (ρ ^ 2 * (Real.exp 1 * (n : ℝ) / ℓ) * ((ℓ : ℝ) / n + (k : ℝ) / (3 * ρ * n))) ^
              ((ℓ : ℝ) / 2) := by
            rw [← Real.mul_rpow (by positivity) (by positivity),
              ← Real.mul_rpow (by positivity) (by positivity), ← mul_assoc]
        _ ≤ (2 * ρ) ^ ((ℓ : ℝ) / 2) := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
            have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ1
            have hsimp : ρ ^ 2 * (Real.exp 1 * (n : ℝ) / ℓ) *
                ((ℓ : ℝ) / n + (k : ℝ) / (3 * ρ * n)) =
                ρ * (Real.exp 1 * ρ + Real.exp 1 / 3 * ((k : ℝ) / ℓ)) := by
              field_simp [hn_pos.ne', hℓ_pos.ne', hρ_pos.ne']
            rw [hsimp]
            have hkl : (k : ℝ) / ℓ ≤ 1 := (div_le_one hℓ_pos).2 (Nat.cast_le.2 hℓk.le)
            have he3 : Real.exp 1 / 3 < 1 := by linarith [Real.exp_one_lt_d9]
            have hterm : Real.exp 1 / 3 * ((k : ℝ) / ℓ) ≤ Real.exp 1 / 3 :=
              mul_le_of_le_one_right (by positivity) hkl
            nlinarith
    -- Sum geometric series `∑_{ℓ = k+1}^n (2 ρ)^(ℓ/2) ≤ 7 * (e ρ)^(k/2)`
    set r : ℝ := Real.sqrt (2 * ρ)
    have hr_pos : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hr_lt : r < 86 / 100 := by
      have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have h2ρ : 2 * ρ < (86 / 100 : ℝ) ^ 2 := by nlinarith
      rw [Real.sqrt_lt' (by norm_num)]
      exact h2ρ
    have hr_pow (ℓ : ℕ) : (2 * ρ) ^ ((ℓ : ℝ) / 2) = r ^ ℓ := by
      rw [show (ℓ : ℝ) / 2 = (1 / 2) * (ℓ : ℝ) by ring, Real.rpow_mul (by positivity),
        ← Real.sqrt_eq_rpow, Real.rpow_natCast]
    calc |noiseOp ρ f_gt x|
        ≤ ∑ ℓ ∈ Ioc k n,
            |ρ ^ ℓ * ∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ,
              fourierCoeff f S * chi ℝ S x| := by
          rw [hT_exp]; exact abs_sum_le_sum_abs _ _
      _ ≤ ∑ ℓ ∈ Ioc k n, r ^ ℓ := sum_le_sum fun ℓ hℓ => (hlevel ℓ hℓ).trans_eq (hr_pow ℓ)
      _ ≤ r ^ (k + 1) / (1 - r) := by
          by_cases hkn : k < n
          · have hsub : Ioc k n = (range (n - k)).image (fun j => k + 1 + j) := by
              ext ℓ
              simp only [mem_Ioc, mem_image, mem_range]
              constructor
              · intro ⟨h1, h2⟩; exact ⟨ℓ - (k + 1), by omega, by omega⟩
              · rintro ⟨j, hj, rfl⟩; omega
            rw [hsub, sum_image (fun a _ b _ h => by omega)]
            simp_rw [pow_add r (k + 1), ← mul_sum]
            have hgeom : ∑ j ∈ range (n - k), r ^ j ≤ 1 / (1 - r) := by
              rw [geom_sum_eq (by linarith : r ≠ 1),
                show (r ^ (n - k) - 1) / (r - 1) = (1 - r ^ (n - k)) / (1 - r) by
                  have hne1 : 1 - r ≠ 0 := by linarith
                  have hne2 : r - 1 ≠ 0 := by linarith
                  field_simp [hne1, hne2]; ring]
              exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le (n - k)])
                (by linarith)
            calc r ^ (k + 1) * ∑ j ∈ range (n - k), r ^ j
                ≤ r ^ (k + 1) * (1 / (1 - r)) :=
                  mul_le_mul_of_nonneg_left hgeom (pow_nonneg hr_pos.le _)
              _ = r ^ (k + 1) / (1 - r) := by ring
          · have hemp : Ioc k n = ∅ := Ioc_eq_empty hkn
            rw [hemp, sum_empty]
            exact div_nonneg (pow_nonneg hr_pos.le _) (by linarith)
      _ ≤ 7 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by
          rw [pow_succ, mul_div_assoc]
          have hfrac : r / (1 - r) ≤ 7 := by
            rw [div_le_iff₀ (by linarith)]
            linarith
          have hrk : r ^ k ≤ (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by
            rw [← hr_pow]
            exact Real.rpow_le_rpow (by positivity)
              (by nlinarith [Real.exp_one_gt_d9]) (by positivity)
          calc r ^ k * (r / (1 - r))
              ≤ (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) * 7 :=
                mul_le_mul hrk hfrac (div_nonneg hr_pos.le (by linarith)) (by positivity)
            _ = 7 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := mul_comm _ _
  have hterm1 : |∑ x, (D x).toReal * (if x ∈ G then noiseOp ρ f_gt x else 0)| ≤
      7 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by
    calc _ ≤ ∑ x, |(D x).toReal * (if x ∈ G then noiseOp ρ f_gt x else 0)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, (D x).toReal * (7 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2)) := by
          refine sum_le_sum fun x _ => ?_
          by_cases hx : x ∈ G
          · simp only [hx, ↓reduceIte, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (hgt_bound x hx) ENNReal.toReal_nonneg
          · simp only [hx, ↓reduceIte, mul_zero, abs_zero]
            positivity
      _ = 7 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by rw [← sum_mul, sum_toReal, one_mul]
  -- Combine the three bounds: `7 + √2 + 2^(1/4) < 10`
  have hconst : 7 + Real.sqrt 2 + Real.sqrt (Real.sqrt 2) ≤ 10 := by
    have hs2 : Real.sqrt 2 < 1.42 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hs4 : Real.sqrt (Real.sqrt 2) < 1.2 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    linarith
  rw [herr_eq]
  calc _ ≤ |∑ x, (D x).toReal * (if x ∈ G then noiseOp ρ f_gt x else 0)| +
          |∑ x, (D x).toReal * (if x ∉ G then noiseOp ρ f x else 0)| +
          |∑ x, (D x).toReal * (if x ∉ G then noiseOp ρ f_le x else 0)| := by
        exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (7 + Real.sqrt 2 + Real.sqrt (Real.sqrt 2)) * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by
        linarith
    _ ≤ 10 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hconst (by positivity)

/-- **Theorem (`thm:bipnvssym` Part (ii), repaired)**: if `D` is `((k / (4 n))^(4 k))`-biased on
`BitString n` (`1 ≤ k`), `ρ ∈ [0, 1]`, and either `1 / e ≤ ρ` or `4 k ≤ √(e ρ) n`, then for every
symmetric `f : BitString n → [-1, 1]`, `|𝔼[f(D · N_ρ)] - 𝔼[f(U)]| ≤ 12 * (e * ρ)^(k / 2)`. -/
theorem sbpn_fools_symmetric {n k : ℕ} {ρ : ℝ} {D : PMF (BitString n)} {f : BitString n → ℝ}
    (hk1 : 1 ≤ k) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hreg : 1 / Real.exp 1 ≤ ρ ∨ (4 * k : ℝ) ≤ Real.sqrt (Real.exp 1 * ρ) * n)
    (hD : IsSmallBias (((k : ℝ) / (4 * n)) ^ (4 * k)) D)
    (hf : IsSymmetricFun f) (hbd : ∀ x, |f x| ≤ 1) :
    |(∑ z, (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1) z).toReal * f z) - 𝔼 x, f x| ≤
      12 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by
  by_cases hρ_large : 1 ≤ Real.exp 1 * ρ
  · have htriv : |(∑ z, (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1) z).toReal * f z) -
        𝔼 x, f x| ≤ 2 := by
      have h1 : |∑ z, (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1) z).toReal * f z| ≤ 1 := by
        calc _ ≤ ∑ z, |(convolve D (noiseDist (Fin n) ρ (by linarith) hρ1) z).toReal * f z| :=
              abs_sum_le_sum_abs _ _
          _ ≤ ∑ z, (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1) z).toReal * 1 :=
              sum_le_sum fun z _ => by
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                exact mul_le_mul_of_nonneg_left (hbd z) ENNReal.toReal_nonneg
          _ = 1 := by simp [sum_toReal]
      have h2 : |𝔼 x, f x| ≤ 1 := by
        calc |𝔼 x, f x| ≤ 𝔼 x, |f x| := abs_expect_le _ _
          _ ≤ 1 := by
              simpa [expect_const univ_nonempty] using
                expect_le_expect (s := (univ : Finset (BitString n))) fun x _ => hbd x
      exact (abs_sub _ _).trans (by linarith)
    have hrhs : 12 ≤ 12 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by
      have := Real.one_le_rpow hρ_large (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)
      linarith
    linarith
  have hρe_lt1 : Real.exp 1 * ρ < 1 := not_le.1 hρ_large
  have h4k_le : (4 * k : ℝ) ≤ Real.sqrt (Real.exp 1 * ρ) * n := by
    refine hreg.resolve_left ?_
    rw [not_le, lt_div_iff₀ (Real.exp_pos 1)]
    linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have hρ_pos : 0 < ρ := by
    by_contra h
    have h0 : ρ = 0 := le_antisymm (not_lt.1 h) hρ0
    rw [h0, mul_zero, Real.sqrt_zero, zero_mul] at h4k_le
    linarith
  have hn_pos : (0 : ℝ) < n := by
    by_contra h
    have h0 : (n : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg n)
    rw [h0, mul_zero] at h4k_le
    linarith
  set ρ₁ : ℝ := Real.sqrt (Real.exp 1 * ρ)
  set ρ₂ : ℝ := Real.sqrt (ρ / Real.exp 1)
  have hρ₁_0 : 0 ≤ ρ₁ := Real.sqrt_nonneg _
  have hρ₁_1 : ρ₁ ≤ 1 := Real.sqrt_le_one.2 hρe_lt1.le
  have hρ₂_0 : 0 ≤ ρ₂ := Real.sqrt_nonneg _
  have hρ₂_1 : ρ₂ ≤ 1 := Real.sqrt_le_one.2 (by
    rw [div_le_one (Real.exp_pos 1)]
    exact hρ1.trans (by linarith [Real.exp_one_gt_d9]))
  have hρ_prod : ρ₁ * ρ₂ = ρ := by
    rw [← Real.sqrt_mul (by positivity)]
    have h : Real.exp 1 * ρ * (ρ / Real.exp 1) = ρ ^ 2 := by
      field_simp [(Real.exp_pos 1).ne']
    rw [h, Real.sqrt_sq hρ0]
  -- Apply `odonnell_zhao_noise` to `D · N_{ρ₁}` at `4 k`
  obtain ⟨Q, hQ, hdist⟩ := odonnell_zhao_noise (k := 4 * k) (ρ := ρ₁)
    (ε := ((k : ℝ) / (4 * n)) ^ (4 * k)) (by omega) hρ₁_0 hρ₁_1
    (by simpa [Nat.cast_mul, Nat.cast_ofNat] using h4k_le) (by positivity)
    (hD.isKWiseSmallBias (4 * k))
  -- Convolve with `N_{ρ₂}`: `D · N_ρ = (D · N_{ρ₁}) · N_{ρ₂}` is close to `Q · N_{ρ₂}`
  have hconv_eq : convolve (convolve D (noiseDist (Fin n) ρ₁ (by linarith) hρ₁_1))
      (noiseDist (Fin n) ρ₂ (by linarith) hρ₂_1) =
      convolve D (noiseDist (Fin n) ρ (by linarith) hρ1) := by
    rw [convolve_assoc, convolve_noiseDist_noiseDist]
    congr 1
    ext z
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1
    simp only [noiseDist_apply_toReal, hρ_prod]
  have hdist_final : dist (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1))
      (convolve Q (noiseDist (Fin n) ρ₂ (by linarith) hρ₂_1)) ≤
        (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by
    rw [← hconv_eq]
    refine (dist_convolve_le_left _ _ _).trans (hdist.trans ?_)
    have hexp : ((4 * k : ℕ) : ℝ) / 2 = (2 * k : ℕ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
    have h4k_eq : ((4 * k : ℕ) : ℝ) = 4 * (k : ℝ) := by push_cast; ring
    rw [h4k_eq]
    have hprod_eq : (Real.exp 3 * ρ₁ * n / (4 * k)) ^ (2 * k) * ((k : ℝ) / (4 * n)) ^ (4 * k) =
        ((Real.exp 3 / 64) ^ 2 * ((k : ℝ) / n) ^ 2 * (Real.exp 1 * ρ)) ^ k := by
      have h1 : ((k : ℝ) / (4 * n)) ^ (4 * k) = (((k : ℝ) / (4 * n)) ^ 2) ^ (2 * k) := by
        rw [← pow_mul]; ring_nf
      rw [h1, ← mul_pow]
      have h2 : Real.exp 3 * ρ₁ * n / (4 * k) * ((k : ℝ) / (4 * n)) ^ 2 =
          (Real.exp 3 / 64) * ((k : ℝ) / n) * ρ₁ := by
        field_simp [hk_pos.ne', hn_pos.ne']; ring
      rw [h2, pow_mul, mul_pow, mul_pow,
        show ρ₁ ^ 2 = Real.exp 1 * ρ from Real.sq_sqrt (by positivity), ← mul_pow]
      congr 1; ring
    rw [hprod_eq]
    have hkn_le1 : (k : ℝ) / n ≤ 1 := by
      have : (k : ℝ) ≤ n := by nlinarith [h4k_le, hρ₁_1]
      exact (div_le_one hn_pos).2 this
    have he3_le : Real.exp 3 / 64 ≤ 1 := by
      rw [div_le_one (by norm_num)]
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      calc Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 3
        _ ≤ 64 := by norm_num
    have hbase_le : (Real.exp 3 / 64) ^ 2 * ((k : ℝ) / n) ^ 2 * (Real.exp 1 * ρ) ≤
        Real.exp 1 * ρ := by
      have hsq1 : (Real.exp 3 / 64) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) he3_le
      have hsq2 : ((k : ℝ) / n) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hkn_le1
      have hprod : (Real.exp 3 / 64) ^ 2 * ((k : ℝ) / n) ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg (Real.exp 3 / 64), sq_nonneg ((k : ℝ) / n)]
      exact mul_le_of_le_one_left (by positivity) hprod
    calc ((Real.exp 3 / 64) ^ 2 * ((k : ℝ) / n) ^ 2 * (Real.exp 1 * ρ)) ^ k
        ≤ (Real.exp 1 * ρ) ^ k := pow_le_pow_left₀ (by positivity) hbase_le k
      _ ≤ (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hρe_lt1.le (by linarith)
  -- Apply `bipn_fools_symmetric` to `Q · N_{ρ₂}` at `2 * k`
  have hQ_fool := bipn_fools_symmetric (k := 2 * k) (ρ := ρ₂) (by omega) hρ₂_0 hρ₂_1
    (by simpa [show 2 * (2 * k) = 4 * k by omega] using hQ) hf hbd
  have hQ_rhs : (Real.exp 1 * ρ₂) ^ (((2 * k : ℕ) : ℝ) / 2) = (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by
    have hprod_sqrt : Real.exp 1 * ρ₂ = Real.sqrt (Real.exp 1 * ρ) := by
      have hsq : (Real.exp 1 * ρ₂) ^ 2 = Real.exp 1 * ρ := by
        simp only [ρ₂]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [(Real.exp_pos 1).ne']
      rw [← hsq, Real.sqrt_sq (by positivity)]
    rw [show ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) by push_cast; ring, Real.rpow_natCast,
      hprod_sqrt, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
    congr 1; ring
  rw [hQ_rhs] at hQ_fool
  have hdiff := abs_sum_mul_sub_le
    (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1))
    (convolve Q (noiseDist (Fin n) ρ₂ (by linarith) hρ₂_1)) f (bound := 1) hbd
  have htri :
      |(∑ z, (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1) z).toReal * f z) - 𝔼 x, f x| ≤
        |(∑ z, (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1) z).toReal * f z) -
          ∑ z, (convolve Q (noiseDist (Fin n) ρ₂ (by linarith) hρ₂_1) z).toReal * f z| +
        |(∑ z, (convolve Q (noiseDist (Fin n) ρ₂ (by linarith) hρ₂_1) z).toReal * f z) -
          𝔼 x, f x| := by
    simpa only [sub_add_sub_cancel] using abs_add_le
      ((∑ z, (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1) z).toReal * f z) -
        ∑ z, (convolve Q (noiseDist (Fin n) ρ₂ (by linarith) hρ₂_1) z).toReal * f z)
      ((∑ z, (convolve Q (noiseDist (Fin n) ρ₂ (by linarith) hρ₂_1) z).toReal * f z) - 𝔼 x, f x)
  linarith

/-- **Counterexample to unguarded `thm:bipnvssym` Part (ii)**: for ANY constants `c > 0` and
`C > 0`, at `n = 4` and `k = 4`, there exist `ρ ∈ (0, 1]`, a `(c k / n)^(4 k)`-biased distribution
`D`, and a symmetric function `f : BitString 4 → [-1, 1]` violating
`|𝔼[f(D · N_ρ)] - 𝔼[f(U)]| ≤ C * (e * ρ)^(k / 2)`. -/
theorem sbpn_fools_symmetric_unguarded_counterexample (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (D : PMF (BitString 4)) (f : BitString 4 → ℝ),
      IsSmallBias ((c * 4 / 4) ^ (4 * 4)) D ∧ IsSymmetricFun f ∧ (∀ x, |f x| ≤ 1) ∧
      C * (Real.exp 1 * ρ) ^ ((4 : ℝ) / 2) <
        |(∑ z, (convolve D (noiseDist (Fin 4) ρ (by linarith) hρ1) z).toReal * f z) -
          𝔼 x, f x| := by
  set ε : ℝ := min (1 / 2) (c ^ 16)
  have hε_pos : 0 < ε := lt_min (by norm_num) (pow_pos hc 16)
  have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hε_lec : ε ≤ (c * 4 / 4) ^ (4 * 4) := by
    rw [show (c * 4 / 4) ^ (4 * 4) = c ^ 16 by ring]
    exact min_le_right _ _
  -- `D(x) = (1 + ε * chi {0} x) / 16`
  let p : BitString 4 → ℝ := fun x => (1 + ε * chi ℝ {0} x) / 16
  have hp_nn (x : BitString 4) : 0 ≤ p x := by
    have hge : -1 ≤ chi ℝ {0} x := (abs_le.1 (abs_chi {0} x).le).1
    simp only [p]; nlinarith
  have hp_sum : ∑ x : BitString 4, p x = 1 := by
    have hchi : ∑ x : BitString 4, chi ℝ ({0} : Finset (Fin 4)) x = 0 := by rw [sum_chi]; simp
    simp only [p, ← sum_div, sum_add_distrib, ← mul_sum, hchi, mul_zero, add_zero, sum_const,
      card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    norm_num
  let D : PMF (BitString 4) := PMF.ofFintype (fun x => ENNReal.ofReal (p x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hp_nn x), hp_sum, ENNReal.ofReal_one])
  have hD_apply (x : BitString 4) : (D x).toReal = p x := by
    simp [D, ENNReal.toReal_ofReal (hp_nn x)]
  have hD_bias (S : Finset (Fin 4)) : bias D S = if S = ∅ then 1 else if S = {0} then ε else 0 := by
    rw [bias]
    simp_rw [hD_apply]
    have h1 : ∑ x : BitString 4, p x * chi ℝ S x =
        𝔼 x : BitString 4, (1 + ε * chi ℝ {0} x) * chi ℝ S x := by
      rw [Fintype.expect_eq_sum_div_card, sum_div]
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
        Nat.cast_ofNat, p, div_mul_eq_mul_div]
      norm_num
    rw [h1]
    simp_rw [add_mul, one_mul, mul_assoc]
    rw [expect_add_distrib, ← mul_expect, expect_chi, expect_chi_mul_chi]
    by_cases hS0 : S = ∅
    · subst hS0; simp
    · by_cases hS1 : S = {0}
      · subst hS1; simp [singleton_ne_empty]
      · have hne : ({0} : Finset (Fin 4)) ≠ S := Ne.symm hS1
        simp only [hS0, hS1, hne, ↓reduceIte, mul_zero, add_zero]
  -- Symmetric test `f(x) = signSum x / 4`
  let f : BitString 4 → ℝ := fun x => signSum x / 4
  have hf_sym : IsSymmetricFun f := fun x y hxy => by simp [f, signSum_fin, hxy]
  have hf_bd (x : BitString 4) : |f x| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_one (by norm_num)]
    simpa using abs_signSum_le x
  -- Choose `ρ = min (1 / 2) (ε / (8 * C * e^2))`
  set ρ : ℝ := min (1 / 2) (ε / (8 * C * Real.exp 1 ^ 2))
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  refine ⟨ρ, hρ_pos.le, hρ1, D, f, ?_, hf_sym, hf_bd, ?_⟩
  · intro S hS
    simp only [hD_bias S, hS.ne_empty, ↓reduceIte]
    split_ifs
    · rw [abs_of_pos hε_pos]; exact hε_lec
    · rw [abs_zero]; exact hε_pos.le.trans hε_lec
  · have hEf : 𝔼 x : BitString 4, f x = 0 := by
      simp only [f, signSum_eq_sum_chi]
      rw [← expect_div, expect_sum_comm]
      have h0 : ∑ i : Fin 4, 𝔼 x : BitString 4, chi ℝ {i} x = 0 :=
        sum_eq_zero fun i _ => by rw [expect_chi]; simp
      rw [h0, zero_div]
    have hED : ∑ z, (convolve D (noiseDist (Fin 4) ρ (by linarith) hρ1) z).toReal * f z =
        ρ * ε / 4 := by
      simp only [f, mul_div_assoc', ← sum_div, signSum_eq_sum_chi, mul_sum]
      rw [sum_comm]
      have hterm (i : Fin 4) :
          ∑ z, (convolve D (noiseDist (Fin 4) ρ (by linarith) hρ1) z).toReal * chi ℝ {i} z =
            if i = 0 then ρ * ε else 0 := by
        change bias (convolve D (noiseDist (Fin 4) ρ (by linarith) hρ1)) {i} = _
        rw [bias_convolve_noiseDist, hD_bias {i}]
        simp only [card_singleton, pow_one, singleton_ne_empty, ↓reduceIte, singleton_inj]
        split_ifs <;> ring
      simp_rw [hterm]
      simp
    rw [hEf, hED, sub_zero, abs_of_pos (by positivity)]
    rw [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast, mul_pow]
    have hρ_le : ρ ≤ ε / (8 * C * Real.exp 1 ^ 2) := min_le_right _ _
    have h1 : C * (Real.exp 1 ^ 2 * ρ ^ 2) = (C * Real.exp 1 ^ 2 * ρ) * ρ := by ring
    rw [h1]
    have h2 : C * Real.exp 1 ^ 2 * ρ ≤ ε / 8 := by
      have hpos : 0 < 8 * C * Real.exp 1 ^ 2 := by positivity
      have := (le_div_iff₀ hpos).1 hρ_le
      linarith
    have h3 : (ε / 8) * ρ < ρ * ε / 4 := by nlinarith
    exact (mul_le_mul_of_nonneg_right h2 hρ_pos.le).trans_lt h3

/-! ### Theorem (`thm:improve-Bazzi`): Typical shifts fool symmetric functions -/

/-- Complement symmetry of normalized Krawtchouk magnitudes:
`|normKrawtchouk n (n - ℓ) w| = |normKrawtchouk n ℓ w|` for `ℓ ≤ n` and `w ≤ n`. -/
theorem abs_normKrawtchouk_sub {n ℓ w : ℕ} (hℓ : ℓ ≤ n) (hw : w ≤ n) :
    |normKrawtchouk n (n - ℓ) w| = |normKrawtchouk n ℓ w| := by
  obtain ⟨x, hx⟩ := weightLayer_nonempty hw
  have hwx : weight x = w := mem_weightLayer.1 hx
  have hsum : ∑ S ∈ (univ : Finset (Fin n)).powersetCard (n - ℓ), chi ℝ S x =
      chi ℝ univ x * ∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ, chi ℝ S x := by
    rw [mul_sum]
    refine sum_bij (fun S _ => Sᶜ) (fun S hS => ?_) (fun _ _ _ _ h => compl_inj_iff.1 h)
      (fun S hS => ⟨Sᶜ, mem_powersetCard.2 ⟨subset_univ _, by
        rw [card_compl, Fintype.card_fin, (mem_powersetCard.1 hS).2]⟩, compl_compl S⟩)
      (fun S _ => ?_)
    · rw [mem_powersetCard]
      refine ⟨subset_univ _, ?_⟩
      rw [card_compl, Fintype.card_fin, (mem_powersetCard.1 hS).2]
      omega
    · have hun : symmDiff univ Sᶜ = S := by
        ext i; simp [mem_symmDiff]
      rw [chi_mul_chi, hun]
  rw [normKrawtchouk_eq_div, normKrawtchouk_eq_div, Nat.choose_symm hℓ, ← hwx,
    ← sum_powersetCard_chi_eq_krawtchoukEval, ← sum_powersetCard_chi_eq_krawtchoukEval,
    hsum, abs_div, abs_div, abs_mul, abs_chi, one_mul]

/-- Auxiliary real-analytic inequality: `x * log x ≥ -1 / e` for all `x > 0`. -/
private theorem neg_inv_exp_le_mul_log {x : ℝ} (hx : 0 < x) :
    -(Real.exp 1)⁻¹ ≤ x * Real.log x := by
  have h := Real.add_one_le_exp (-1 - Real.log x)
  rw [Real.exp_sub, Real.exp_neg, Real.exp_log hx] at h
  have h1 : -Real.log x ≤ (Real.exp 1)⁻¹ / x := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hx.le
  rw [mul_div_cancel₀ _ hx.ne'] at h2
  linarith

/-- Auxiliary real-analytic inequality: `u ↦ u * log u` is antitone on `(0, 1 / e]`. -/
private theorem mul_log_antitoneOn :
    AntitoneOn (fun u : ℝ => u * Real.log u) (Set.Ioc 0 (Real.exp 1)⁻¹) := by
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.exp 1)⁻¹,
      HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log u + 1) u := by
    intro u hu
    have h1 := (hasDerivAt_id u).mul (Real.hasDerivAt_log hu.1.ne')
    refine h1.congr_deriv ?_
    simp only [id_eq, one_mul, mul_inv_cancel₀ hu.1.ne']
  have hcont : ContinuousOn (fun u : ℝ => u * Real.log u) (Set.Ioc 0 (Real.exp 1)⁻¹) :=
    fun u hu => (continuousAt_id.mul (Real.continuousAt_log hu.1.ne')).continuousWithinAt
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc _ _) hcont
    (fun u hu => (hderiv u (by rwa [interior_Ioc] at hu)).hasDerivWithinAt)
    (fun u hu => by
      have hu' : 0 < u ∧ u < (Real.exp 1)⁻¹ := by rwa [interior_Ioc] at hu
      have hlog : Real.log u ≤ -1 := by
        calc Real.log u ≤ Real.log (Real.exp 1)⁻¹ := Real.log_le_log hu'.1 hu'.2.le
          _ = -1 := by rw [Real.log_inv, Real.log_exp]
      linarith)

/-- Auxiliary bound: `√u * exp (-a * u) ≤ 1 / √(2 * a * e)` for `u ≥ 0` and `a > 0`. -/
private theorem sqrt_mul_exp_neg_le {u a : ℝ} (_hu : 0 ≤ u) (ha : 0 < a) :
    Real.sqrt u * Real.exp (-a * u) ≤ 1 / Real.sqrt (2 * a * Real.exp 1) := by
  have h1 : 2 * a * u ≤ Real.exp (2 * a * u - 1) := by
    linarith [Real.add_one_le_exp (2 * a * u - 1)]
  have h2 : 2 * a * Real.exp 1 * u ≤ Real.exp (2 * a * u) := by
    rw [Real.exp_sub] at h1
    have h3 := (le_div_iff₀ (Real.exp_pos 1)).1 h1
    linarith
  have h3 : Real.sqrt (2 * a * Real.exp 1) * Real.sqrt u ≤ Real.exp (a * u) := by
    rw [← Real.sqrt_mul (by positivity),
      show Real.exp (a * u) = Real.sqrt (Real.exp (2 * a * u)) by
        rw [show 2 * a * u = a * u + a * u by ring, Real.exp_add, ← sq,
          Real.sqrt_sq (Real.exp_pos _).le]]
    exact Real.sqrt_le_sqrt h2
  rw [show -a * u = -(a * u) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
  linarith

/-- Auxiliary 3-region level bound on `𝔼_{x ~ D₂}[|normKrawtchouk n ℓ (weight x)|]` for
`2 ≤ k < ℓ`, `2 ℓ ≤ n`, and `D₂` being `2 * (k / 2)`-wise independent. -/
private theorem level_normKrawtchouk_expect_le {n k ℓ : ℕ} {D₂ : PMF (BitString n)}
    (hk2 : 2 ≤ k) (hℓk : k < ℓ) (hℓhalf : 2 * ℓ ≤ n)
    (hD_kwise : IsKWiseIndependent (2 * (k / 2)) D₂) :
    ∑ x : BitString n, (D₂ x).toReal * |normKrawtchouk n ℓ (weight x)| ≤
      36 * ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓn : ℓ < n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ1
  set m : ℕ := k / 2
  have hm1 : 1 ≤ m := by omega
  have h2m_le : 2 * m ≤ k := by omega
  have hm_ge : ((k : ℝ) - 1) / 2 ≤ (m : ℝ) := by
    have : k - 1 ≤ 2 * m := by omega
    have hcast : ((k - 1 : ℕ) : ℝ) ≤ (2 * m : ℕ) := Nat.cast_le.2 this
    rw [Nat.cast_sub hk1, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hcast
    linarith
  have hkn_le1 : (k : ℝ) / n ≤ 1 := (div_le_one hn_pos).2 (Nat.cast_le.2 (by omega))
  have hpow_m_le : ((k : ℝ) / n) ^ m ≤ ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hkn_le1 hm_ge
  -- Region 3 (`|signSum x| > 0.61 * n`): contributes `≤ √2 * (k / n)^((k - 1) / 2)`
  set t3 : ℝ := (61 / 100 : ℝ) * n
  have ht3_pos : 0 < t3 := by positivity
  have hreg3 : ∑ x ∈ univ.filter (fun x : BitString n => t3 < |signSum x|),
      (D₂ x).toReal * |normKrawtchouk n ℓ (weight x)| ≤
      Real.sqrt 2 * ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2) := by
    have h1 : ∑ x ∈ univ.filter (fun x : BitString n => t3 < |signSum x|),
        (D₂ x).toReal * |normKrawtchouk n ℓ (weight x)| ≤
        (D₂.toOuterMeasure {x : BitString n | t3 ≤ |signSum x|}).toReal := by
      rw [toOuterMeasure_apply_toReal, sum_filter]
      refine sum_le_sum fun x _ => ?_
      by_cases hx : t3 < |signSum x|
      · simp only [Set.mem_ofPred_eq, hx, hx.le, ↓reduceIte]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg
          (abs_normKrawtchouk_le_one (weight_le_length x))
      · simp only [hx, ↓reduceIte]
        split_ifs <;> positivity
    refine h1.trans ((IsKWiseIndependent.prob_abs_signSum_ge_le hD_kwise ht3_pos).trans ?_)
    refine mul_le_mul_of_nonneg_left (le_trans (pow_le_pow_left₀ (by positivity) ?_ m) hpow_m_le)
      (Real.sqrt_nonneg 2)
    have h2m_cast : (2 * (m : ℝ)) ≤ (k : ℝ) := by exact_mod_cast h2m_le
    have he61 : (1 : ℝ) ≤ Real.exp 1 * (61 / 100 : ℝ) ^ 2 := by
      have he : (2.718 : ℝ) < Real.exp 1 :=
        (by norm_num : (2.718 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
      nlinarith
    have hsimp : 2 * (m : ℝ) * n / (Real.exp 1 * t3 ^ 2) =
        (2 * (m : ℝ) / n) / (Real.exp 1 * (61 / 100 : ℝ) ^ 2) := by
      simp only [t3]; field_simp [hn_pos.ne', (Real.exp_pos 1).ne']
    rw [hsimp]
    calc (2 * (m : ℝ) / n) / (Real.exp 1 * (61 / 100 : ℝ) ^ 2)
        ≤ (2 * (m : ℝ) / n) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one he61
      _ = 2 * (m : ℝ) / n := div_one _
      _ ≤ (k : ℝ) / n := div_le_div_of_nonneg_right h2m_cast hn_pos.le
  have hsplit_main : ∑ x : BitString n, (D₂ x).toReal * |normKrawtchouk n ℓ (weight x)| =
      (∑ x ∈ univ.filter (fun x : BitString n => |signSum x| ≤ t3),
        (D₂ x).toReal * |normKrawtchouk n ℓ (weight x)|) +
      (∑ x ∈ univ.filter (fun x : BitString n => t3 < |signSum x|),
        (D₂ x).toReal * |normKrawtchouk n ℓ (weight x)|) := by
    simpa only [not_le] using (sum_filter_add_sum_filter_not (univ : Finset (BitString n))
      (fun x => |signSum x| ≤ t3) (fun x => (D₂ x).toReal * |normKrawtchouk n ℓ (weight x)|)).symm
  rw [hsplit_main]
  have hs2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  by_cases hcase : (ℓ : ℝ) / n ≤ 36 / 100
  · -- **Case A**: `ℓ / n ≤ 0.36` — split `|signSum x| ≤ t3` at `t1 = (8 / 10) * √(ℓ * n)`
    set t1 : ℝ := (8 / 10 : ℝ) * Real.sqrt ((ℓ : ℝ) * n)
    have hsplit_A :
        ∑ x ∈ univ.filter (fun x : BitString n => |signSum x| ≤ t3),
          (D₂ x).toReal * |normKrawtchouk n ℓ (weight x)| =
        (∑ x ∈ (univ.filter fun x : BitString n => |signSum x| ≤ t3).filter
            (fun x => |signSum x| ≤ t1),
          (D₂ x).toReal * |normKrawtchouk n ℓ (weight x)|) +
        (∑ x ∈ (univ.filter fun x : BitString n => |signSum x| ≤ t3).filter
            (fun x => t1 < |signSum x|),
          (D₂ x).toReal * |normKrawtchouk n ℓ (weight x)|) := by
      simpa only [not_le] using (sum_filter_add_sum_filter_not
        (univ.filter fun x : BitString n => |signSum x| ≤ t3) (fun x => |signSum x| ≤ t1)
        (fun x => (D₂ x).toReal * |normKrawtchouk n ℓ (weight x)|)).symm
    rw [hsplit_A]
    -- Region 1 (`|signSum x| ≤ t1`): pointwise bound `≤ 10 * (k / n)^((k - 1) / 2)`
    have hreg1_pt : ∀ x : BitString n, |signSum x| ≤ t1 →
        |normKrawtchouk n ℓ (weight x)| ≤ 10 * ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2) := by
      intro x hx1
      set p : ℝ := (ℓ : ℝ) / n
      have hp0 : 0 < p := div_pos hℓ_pos hn_pos
      have hp_le : p ≤ 36 / 100 := hcase
      have h1mp_pos : 0 < 1 - p := by linarith
      have hK_harm :=
        abs_krawtchoukEval_two_le_two_rpow_sq (by omega : 1 ≤ n) hℓn.le (weight_le_length x)
      have hchoose_lb := choose_ge_div_three_sqrt_left hℓ1 hℓn
      have hchoose_pos : (0 : ℝ) < (n.choose ℓ : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hℓn.le)
      have hnorm_le : |normKrawtchouk n ℓ (weight x)| ≤
          3 * Real.sqrt ℓ *
            (2 : ℝ) ^ (((n : ℝ) / 2) *
              (((n : ℝ) - 2 * (weight x : ℝ)) ^ 2 / (n : ℝ) ^ 2 - Real.qaryEntropyReal 2 p)) := by
        rw [normKrawtchouk_eq_div, abs_div, abs_of_pos hchoose_pos, div_le_iff₀ hchoose_pos]
        have hpow_split :
            (2 : ℝ) ^ (((n : ℝ) / 2) * (Real.qaryEntropyReal 2 p +
              ((n : ℝ) - 2 * (weight x : ℝ)) ^ 2 / (n : ℝ) ^ 2)) =
            (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyReal 2 p) *
              (2 : ℝ) ^ (((n : ℝ) / 2) *
                (((n : ℝ) - 2 * (weight x : ℝ)) ^ 2 / (n : ℝ) ^ 2 - Real.qaryEntropyReal 2 p)) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
        have hstep := mul_le_mul_of_nonneg_right hchoose_lb
          (mul_nonneg (show 0 ≤ 3 * Real.sqrt ℓ by positivity)
            (Real.rpow_nonneg zero_le_two
              (((n : ℝ) / 2) *
                (((n : ℝ) - 2 * (weight x : ℝ)) ^ 2 / (n : ℝ) ^ 2 - Real.qaryEntropyReal 2 p))))
        have hcancel : 1 / (3 * Real.sqrt ℓ) * (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyReal 2 p) *
            (3 * Real.sqrt ℓ * (2 : ℝ) ^ (((n : ℝ) / 2) *
              (((n : ℝ) - 2 * (weight x : ℝ)) ^ 2 / (n : ℝ) ^ 2 - Real.qaryEntropyReal 2 p))) =
            (2 : ℝ) ^ (((n : ℝ) / 2) * (Real.qaryEntropyReal 2 p +
              ((n : ℝ) - 2 * (weight x : ℝ)) ^ 2 / (n : ℝ) ^ 2)) := by
          have h3 : (3 : ℝ) * Real.sqrt ℓ ≠ 0 := by positivity
          rw [hpow_split]; field_simp [h3]
        linarith only [hK_harm, hstep, hcancel]
      have hr_sq : ((n : ℝ) - 2 * (weight x : ℝ)) ^ 2 / (n : ℝ) ^ 2 ≤ (64 / 100 : ℝ) * p := by
        have h1 : |signSum x| ^ 2 ≤ t1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx1 2
        rw [sq_abs, signSum_fin] at h1
        have ht1_sq : t1 ^ 2 = (64 / 100 : ℝ) * ((ℓ : ℝ) * n) := by
          simp only [t1, mul_pow, Real.sq_sqrt (mul_nonneg hℓ_pos.le hn_pos.le)]; ring
        rw [ht1_sq] at h1
        rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
        simp only [p]; field_simp [hn_pos.ne']; linarith only [h1]
      have hH_lb : (-(p * Real.log p) + p * (1 - p)) / Real.log 2 ≤ Real.qaryEntropyReal 2 p := by
        rw [Real.qaryEntropyReal_def, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, mul_zero,
          zero_add, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
        simp only [Real.negMulLog_def]
        refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
        have hlog1mp : Real.log (1 - p) ≤ -p := by
          rw [Real.log_le_iff_le_exp h1mp_pos]
          linarith only [Real.add_one_le_exp (-p)]
        nlinarith only [hlog1mp, h1mp_pos]
      have hexp_le :
          (2 : ℝ) ^ (((n : ℝ) / 2) *
            (((n : ℝ) - 2 * (weight x : ℝ)) ^ 2 / (n : ℝ) ^ 2 - Real.qaryEntropyReal 2 p)) ≤
          Real.exp (-(9 / 100 : ℝ) * ℓ) * p ^ ((ℓ : ℝ) / 2) := by
        rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hp0, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hlog2_lt : Real.log 2 < 7 / 10 := by linarith only [Real.log_two_lt_d9]
        have hnp : (n : ℝ) * p = ℓ := mul_div_cancel₀ _ hn_pos.ne'
        have h1 : Real.log 2 * (((n : ℝ) / 2) *
            (((n : ℝ) - 2 * (weight x : ℝ)) ^ 2 / (n : ℝ) ^ 2 - Real.qaryEntropyReal 2 p)) ≤
            Real.log 2 * (((n : ℝ) / 2) *
              ((64 / 100 : ℝ) * p - (-(p * Real.log p) + p * (1 - p)) / Real.log 2)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ?_ (by positivity)) hlog2_pos.le
          linarith only [hr_sq, hH_lb]
        have h2 : Real.log 2 * (((n : ℝ) / 2) *
            ((64 / 100 : ℝ) * p - (-(p * Real.log p) + p * (1 - p)) / Real.log 2)) =
            ((ℓ : ℝ) / 2) * Real.log p - ((ℓ : ℝ) / 2) * ((1 - p) -
              (64 / 100 : ℝ) * Real.log 2) := by
          field_simp [hlog2_pos.ne']
          rw [hnp]; ring
        have hmargin : (18 / 100 : ℝ) ≤ (1 - p) - (64 / 100 : ℝ) * Real.log 2 := by
          linarith only [hp_le, hlog2_lt]
        nlinarith only [h1, h2, hmargin, hℓ_pos]
      have hp_pow : p ^ ((ℓ : ℝ) / 2) ≤ ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2) := by
        have hkn_p : (k : ℝ) / n ≤ p := div_le_div_of_nonneg_right (Nat.cast_le.2 hℓk.le) hn_pos.le
        have hp_inv_e : p ≤ (Real.exp 1)⁻¹ := by
          rw [← one_div, le_div_iff₀ (Real.exp_pos 1)]
          have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
          nlinarith only [hp_le, he, hp0]
        have hml := mul_log_antitoneOn
          ⟨div_pos hk_pos hn_pos, hkn_p.trans hp_inv_e⟩ ⟨hp0, hp_inv_e⟩ hkn_p
        have hstep1 : p ^ ((ℓ : ℝ) / 2) ≤ ((k : ℝ) / n) ^ ((k : ℝ) / 2) := by
          rw [Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos (div_pos hk_pos hn_pos)]
          refine Real.exp_le_exp.2 ?_
          have h1 : Real.log p * ((ℓ : ℝ) / 2) = ((n : ℝ) / 2) * (p * Real.log p) := by
            simp only [p]; field_simp [hn_pos.ne']
          have h2 : Real.log ((k : ℝ) / n) * ((k : ℝ) / 2) =
              ((n : ℝ) / 2) * (((k : ℝ) / n) * Real.log ((k : ℝ) / n)) := by
            field_simp [hn_pos.ne']
          rw [h1, h2]
          exact mul_le_mul_of_nonneg_left hml (by positivity)
        exact hstep1.trans
          (Real.rpow_le_rpow_of_exponent_ge (by positivity) hkn_le1 (by linarith only))
      have hpref : 3 * Real.sqrt ℓ * Real.exp (-(9 / 100 : ℝ) * ℓ) ≤ 10 := by
        have h := sqrt_mul_exp_neg_le (u := (ℓ : ℝ)) (a := 9 / 100)
          (Nat.cast_nonneg ℓ) (by norm_num)
        have h1 : 1 / Real.sqrt (2 * (9 / 100 : ℝ) * Real.exp 1) ≤ 3 := by
          rw [div_le_iff₀ (by positivity)]
          have h2 : (1 : ℝ) ≤ (3 * Real.sqrt (2 * (9 / 100 : ℝ) * Real.exp 1)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            linarith only [Real.exp_one_gt_d9]
          nlinarith only [h2, Real.sqrt_nonneg (2 * (9 / 100 : ℝ) * Real.exp 1)]
        linarith only [mul_le_mul_of_nonneg_left (h.trans h1) (by norm_num : (0 : ℝ) ≤ 3)]
      calc |normKrawtchouk n ℓ (weight x)|
          ≤ 3 * Real.sqrt ℓ * (Real.exp (-(9 / 100 : ℝ) * ℓ) * p ^ ((ℓ : ℝ) / 2)) :=
            hnorm_le.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
        _ = (3 * Real.sqrt ℓ * Real.exp (-(9 / 100 : ℝ) * ℓ)) * p ^ ((ℓ : ℝ) / 2) := by ring
        _ ≤ 10 * ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2) :=
            mul_le_mul hpref hp_pow (by positivity) (by norm_num)
    have hreg1 : ∑ x ∈ (univ.filter fun x : BitString n => |signSum x| ≤ t3).filter
          (fun x => |signSum x| ≤ t1),
        (D₂ x).toReal * |normKrawtchouk n ℓ (weight x)| ≤
        10 * ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2) := by
      calc _ ≤ ∑ x ∈ (univ.filter fun x : BitString n => |signSum x| ≤ t3).filter
              (fun x => |signSum x| ≤ t1),
            (D₂ x).toReal * (10 * ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2)) :=
            sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
              (hreg1_pt x (mem_filter.1 hx).2) ENNReal.toReal_nonneg
        _ ≤ ∑ x : BitString n, (D₂ x).toReal * (10 * ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2)) :=
            sum_le_univ_sum_of_nonneg fun _ => by positivity
        _ = 10 * ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2) := by rw [← sum_mul, sum_toReal, one_mul]
    have hreg2 : ∑ x ∈ (univ.filter fun x : BitString n => |signSum x| ≤ t3).filter
          (fun x => t1 < |signSum x|),
        (D₂ x).toReal * |normKrawtchouk n ℓ (weight x)| ≤
        Real.sqrt 2 * ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2) := by
      have hpt2 : ∀ x : BitString n, |signSum x| ≤ t3 → t1 < |signSum x| →
          |normKrawtchouk n ℓ (weight x)| ≤
            ((41 / 16 : ℝ) / (n : ℝ) ^ 2) ^ m * signSum x ^ (2 * m) := by
        intro x hx3 hx1
        have hbij := abs_normKrawtchouk_le hℓ1 hℓn.le (weight_le_length x)
        rw [← signSum_fin x] at hbij
        have hbase_lt1 : (ℓ : ℝ) / n + signSum x ^ 2 / (n : ℝ) ^ 2 ≤ 1 := by
          have hsq : signSum x ^ 2 ≤ t3 ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx3 2
          have hdiv : signSum x ^ 2 / (n : ℝ) ^ 2 ≤ (61 / 100 : ℝ) ^ 2 := by
            rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
            calc signSum x ^ 2 ≤ ((61 / 100 : ℝ) * n) ^ 2 := hsq
              _ = (61 / 100 : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
          linarith
        have hbase_le : (ℓ : ℝ) / n + signSum x ^ 2 / (n : ℝ) ^ 2 ≤
            (41 / 16 : ℝ) * (signSum x ^ 2 / (n : ℝ) ^ 2) := by
          have hsq1 : t1 ^ 2 ≤ signSum x ^ 2 := by
            rw [← sq_abs (signSum x)]; exact pow_le_pow_left₀ (by positivity) hx1.le 2
          have ht1_sq : t1 ^ 2 = (16 / 25 : ℝ) * ((ℓ : ℝ) * n) := by
            simp only [t1, mul_pow, Real.sq_sqrt (mul_nonneg hℓ_pos.le hn_pos.le)]; ring
          rw [ht1_sq] at hsq1
          have hℓ_bound : (ℓ : ℝ) / n ≤ (25 / 16 : ℝ) * (signSum x ^ 2 / (n : ℝ) ^ 2) := by
            rw [mul_div_assoc', div_le_div_iff₀ hn_pos (sq_pos_of_pos hn_pos)]
            nlinarith
          linarith
        have hml_le : (m : ℝ) ≤ (ℓ : ℝ) / 2 := by
          have : 2 * m ≤ ℓ := by omega
          have hcast : (2 * m : ℝ) ≤ ℓ := by exact_mod_cast this
          linarith
        calc |normKrawtchouk n ℓ (weight x)|
            ≤ ((ℓ : ℝ) / n + signSum x ^ 2 / (n : ℝ) ^ 2) ^ ((ℓ : ℝ) / 2) := hbij
          _ ≤ ((ℓ : ℝ) / n + signSum x ^ 2 / (n : ℝ) ^ 2) ^ (m : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by positivity) hbase_lt1 hml_le
          _ = ((ℓ : ℝ) / n + signSum x ^ 2 / (n : ℝ) ^ 2) ^ m := Real.rpow_natCast _ m
          _ ≤ ((41 / 16 : ℝ) * (signSum x ^ 2 / (n : ℝ) ^ 2)) ^ m :=
              pow_le_pow_left₀ (by positivity) hbase_le m
          _ = ((41 / 16 : ℝ) / (n : ℝ) ^ 2) ^ m * signSum x ^ (2 * m) := by
              rw [show (41 / 16 : ℝ) * (signSum x ^ 2 / (n : ℝ) ^ 2) =
                ((41 / 16 : ℝ) / (n : ℝ) ^ 2) * signSum x ^ 2 by ring, mul_pow, pow_mul]
      calc _ ≤ ∑ x ∈ (univ.filter fun x : BitString n => |signSum x| ≤ t3).filter
              (fun x => t1 < |signSum x|),
            (D₂ x).toReal * (((41 / 16 : ℝ) / (n : ℝ) ^ 2) ^ m * signSum x ^ (2 * m)) :=
            sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
              (hpt2 x (mem_filter.1 (mem_filter.1 hx).1).2 (mem_filter.1 hx).2)
              ENNReal.toReal_nonneg
        _ ≤ ∑ x : BitString n,
            (D₂ x).toReal * (((41 / 16 : ℝ) / (n : ℝ) ^ 2) ^ m * signSum x ^ (2 * m)) :=
            sum_le_univ_sum_of_nonneg fun x => mul_nonneg ENNReal.toReal_nonneg
              (mul_nonneg (by positivity) ((even_two_mul m).pow_nonneg _))
        _ = ((41 / 16 : ℝ) / (n : ℝ) ^ 2) ^ m * ∑ x : BitString n,
          (D₂ x).toReal * signSum x ^ (2 * m) := by
            rw [mul_sum]; refine sum_congr rfl fun x _ => by ring
        _ ≤ ((41 / 16 : ℝ) / (n : ℝ) ^ 2) ^ m *
              (Real.sqrt 2 * (2 * (m : ℝ) * n / Real.exp 1) ^ m) :=
            mul_le_mul_of_nonneg_left
              (IsKWiseIndependent.expect_signSum_pow_two_mul_le hD_kwise) (by positivity)
        _ = Real.sqrt 2 * ((41 / 16 : ℝ) / Real.exp 1 * (2 * (m : ℝ) / n)) ^ m := by
            rw [mul_left_comm, ← mul_pow]
            congr 2; field_simp [hn_pos.ne', (Real.exp_pos 1).ne']
        _ ≤ Real.sqrt 2 * ((k : ℝ) / n) ^ m := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ m)
              (Real.sqrt_nonneg 2)
            have h41 : (41 / 16 : ℝ) / Real.exp 1 ≤ 1 := by
              rw [div_le_one (Real.exp_pos 1)]
              linarith [Real.exp_one_gt_d9]
            have h2m_cast : 2 * (m : ℝ) / n ≤ (k : ℝ) / n :=
              div_le_div_of_nonneg_right (by exact_mod_cast h2m_le) hn_pos.le
            calc (41 / 16 : ℝ) / Real.exp 1 * (2 * (m : ℝ) / n)
                ≤ 1 * ((k : ℝ) / n) := mul_le_mul h41 h2m_cast (by positivity) zero_le_one
              _ = (k : ℝ) / n := one_mul _
        _ ≤ Real.sqrt 2 * ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2) :=
            mul_le_mul_of_nonneg_left hpow_m_le (Real.sqrt_nonneg 2)
    have hpow_nn : 0 ≤ ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2) := by positivity
    nlinarith only [hreg1, hreg2, hreg3, hs2_lt, hpow_nn]
  · -- **Case B**: `0.36 < ℓ / n ≤ 1 / 2` — uniform pointwise bound on `|signSum x| ≤ t3`
    have hcaseB : (36 / 100 : ℝ) < (ℓ : ℝ) / n := not_le.1 hcase
    have hptB : ∀ x : BitString n, |signSum x| ≤ t3 →
        |normKrawtchouk n ℓ (weight x)| ≤ 30 * ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2) := by
      intro x hx3
      have hK_harm :=
        abs_krawtchoukEval_two_le_two_rpow_sq (by omega : 1 ≤ n) hℓn.le (weight_le_length x)
      have hchoose_lb := choose_ge_two_div_three_sqrt hℓ1 hℓn
      have hchoose_pos : (0 : ℝ) < (n.choose ℓ : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hℓn.le)
      have hH_ge : (9216 / 10000 : ℝ) ≤ Real.qaryEntropyReal 2 ((ℓ : ℝ) / n) := by
        have hmono := Real.qaryEntropyReal_strictMonoOn (s := 2) one_lt_two
        have h36 : Real.qaryEntropyReal 2 (36 / 100) ≤ Real.qaryEntropyReal 2 ((ℓ : ℝ) / n) := by
          have hhalf' : (ℓ : ℝ) / n ≤ 1 - 1 / 2 := by
            have : (2 * ℓ : ℝ) ≤ n := by exact_mod_cast hℓhalf
            rw [div_le_iff₀ hn_pos]; linarith only [this]
          exact (hmono ⟨by norm_num, by norm_num⟩ ⟨by positivity, hhalf'⟩ hcaseB).le
        have hquad := one_sub_four_sq_le_binEntropy2 (γ :=
          -(14 / 100 : ℝ)) (by norm_num) (by norm_num)
        norm_num at hquad
        linarith only [h36, hquad]
      have hr_sq : ((n : ℝ) - 2 * (weight x : ℝ)) ^ 2 / (n : ℝ) ^ 2 ≤ (3721 / 10000 : ℝ) := by
        have hsq : signSum x ^ 2 ≤ t3 ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx3 2
        rw [signSum_fin] at hsq
        rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
        calc ((n : ℝ) - 2 * (weight x : ℝ)) ^ 2 ≤ ((61 / 100 : ℝ) * n) ^ 2 := hsq
          _ = (3721 / 10000 : ℝ) * (n : ℝ) ^ 2 := by ring
      have hnorm_le : |normKrawtchouk n ℓ (weight x)| ≤
          (3 / 2 : ℝ) * Real.sqrt n * (2 : ℝ) ^ (-(27475 / 100000 : ℝ) * n) := by
        rw [normKrawtchouk_eq_div, abs_div, abs_of_pos hchoose_pos, div_le_iff₀ hchoose_pos]
        have hpow_le :
            (2 : ℝ) ^ (((n : ℝ) / 2) * (Real.qaryEntropyReal 2 ((ℓ : ℝ) / n) +
              ((n : ℝ) - 2 * (weight x : ℝ)) ^ 2 / (n : ℝ) ^ 2)) ≤
            (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyReal 2 ((ℓ : ℝ) / n)) *
              (2 : ℝ) ^ (-(27475 / 100000 : ℝ) * n) := by
          rw [← Real.rpow_add two_pos]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          nlinarith only [hH_ge, hr_sq, hn_pos]
        have hstep := mul_le_mul_of_nonneg_right hchoose_lb
          (show 0 ≤ (3 / 2 : ℝ) * Real.sqrt n * (2 : ℝ) ^ (-(27475 / 100000 : ℝ) * n) by positivity)
        have hcancel :
            2 / (3 * Real.sqrt n) *
              (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyReal 2 ((ℓ : ℝ) / n)) *
              ((3 / 2 : ℝ) * Real.sqrt n * (2 : ℝ) ^ (-(27475 / 100000 : ℝ) * n)) =
            (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyReal 2 ((ℓ : ℝ) / n)) *
              (2 : ℝ) ^ (-(27475 / 100000 : ℝ) * n) := by
          have hs : Real.sqrt n ≠ 0 := by positivity
          field_simp [hs]
        linarith only [hK_harm.trans hpow_le, hstep, hcancel]
      have hkn_lb : (2 : ℝ) ^ (-(266 / 1000 : ℝ) * n) ≤ ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2) := by
        have h1 : Real.exp (-(n : ℝ) / (2 * Real.exp 1)) ≤ ((k : ℝ) / n) ^ ((k : ℝ) / 2) := by
          rw [Real.rpow_def_of_pos (div_pos hk_pos hn_pos)]
          refine Real.exp_le_exp.2 ?_
          have hml := neg_inv_exp_le_mul_log (div_pos hk_pos hn_pos)
          have h2 : Real.log ((k : ℝ) / n) * ((k : ℝ) / 2) =
              ((n : ℝ) / 2) * (((k : ℝ) / n) * Real.log ((k : ℝ) / n)) := by
            field_simp [hn_pos.ne']
          rw [h2]
          have h3 := mul_le_mul_of_nonneg_left hml (show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity)
          refine le_trans ?_ h3
          rw [show -(n : ℝ) / (2 * Real.exp 1) =
            (n : ℝ) / 2 * -(Real.exp 1)⁻¹ by field_simp [(Real.exp_pos 1).ne']]
        have h2 : (2 : ℝ) ^ (-(266 / 1000 : ℝ) * n) ≤ Real.exp (-(n : ℝ) / (2 * Real.exp 1)) := by
          rw [Real.rpow_def_of_pos two_pos]
          refine Real.exp_le_exp.2 ?_
          have hlog2 : (693147 / 1000000 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
          have he : (2.71828 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
          have hcomp : 1 / (2 * Real.exp 1) ≤ (266 / 1000 : ℝ) * Real.log 2 := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith only [hlog2, he]
          have hmul := mul_le_mul_of_nonneg_left hcomp hn_pos.le
          have h3 : (n : ℝ) * (1 / (2 * Real.exp 1)) = (n : ℝ) / (2 * Real.exp 1) := by ring
          have h4 : Real.log 2 * (-(266 / 1000 : ℝ) * n) =
              -((n : ℝ) * ((266 / 1000 : ℝ) * Real.log 2)) := by ring
          have h5 : -(n : ℝ) / (2 * Real.exp 1) = -((n : ℝ) / (2 * Real.exp 1)) := by ring
          linarith only [hmul, h3, h4, h5]
        exact (h2.trans h1).trans
          (Real.rpow_le_rpow_of_exponent_ge (by positivity) hkn_le1 (by linarith only))
      have hdecay : (3 / 2 : ℝ) * Real.sqrt n * (2 : ℝ) ^ (-(875 / 100000 : ℝ) * n) ≤ 30 := by
        have ha : (6 / 1000 : ℝ) ≤ (875 / 100000 : ℝ) * Real.log 2 := by
          linarith only [Real.log_two_gt_d9]
        have h2exp : (2 : ℝ) ^ (-(875 / 100000 : ℝ) * n) ≤ Real.exp (-(6 / 1000 : ℝ) * n) := by
          rw [Real.rpow_def_of_pos two_pos]
          refine Real.exp_le_exp.2 ?_
          nlinarith only [ha, hn_pos]
        have hsq_exp := sqrt_mul_exp_neg_le (u := (n : ℝ)) (a :=
          6 / 1000) (Nat.cast_nonneg n) (by norm_num)
        have hnum : 1 / Real.sqrt (2 * (6 / 1000 : ℝ) * Real.exp 1) ≤ 20 := by
          rw [div_le_iff₀ (by positivity)]
          have h1 : (1 : ℝ) ≤ (20 * Real.sqrt (2 * (6 / 1000 : ℝ) * Real.exp 1)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            linarith only [Real.exp_one_gt_d9]
          nlinarith only [h1, Real.sqrt_nonneg (2 * (6 / 1000 : ℝ) * Real.exp 1)]
        calc (3 / 2 : ℝ) * Real.sqrt n * (2 : ℝ) ^ (-(875 / 100000 : ℝ) * n)
            ≤ (3 / 2 : ℝ) * (Real.sqrt n * Real.exp (-(6 / 1000 : ℝ) * n)) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h2exp (Real.sqrt_nonneg _)) (by positivity)
          _ ≤ (3 / 2 : ℝ) * 20 := mul_le_mul_of_nonneg_left (hsq_exp.trans hnum) (by norm_num)
          _ = 30 := by norm_num
      have hsplit_pow : (2 : ℝ) ^ (-(27475 / 100000 : ℝ) * n) =
          (2 : ℝ) ^ (-(875 / 100000 : ℝ) * n) * (2 : ℝ) ^ (-(266 / 1000 : ℝ) * n) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      rw [hsplit_pow, ← mul_assoc] at hnorm_le
      exact hnorm_le.trans (mul_le_mul hdecay hkn_lb (by positivity) (by norm_num))
    have hregB : ∑ x ∈ univ.filter (fun x : BitString n => |signSum x| ≤ t3),
        (D₂ x).toReal * |normKrawtchouk n ℓ (weight x)| ≤
        30 * ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2) := by
      calc _ ≤ ∑ x ∈ univ.filter (fun x : BitString n => |signSum x| ≤ t3),
            (D₂ x).toReal * (30 * ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2)) :=
            sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hptB x (mem_filter.1 hx).2)
              ENNReal.toReal_nonneg
        _ ≤ ∑ x : BitString n, (D₂ x).toReal * (30 * ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2)) :=
            sum_le_univ_sum_of_nonneg fun _ => by positivity
        _ = 30 * ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2) := by rw [← sum_mul, sum_toReal, one_mul]
    have hpow_nn : 0 ≤ ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2) := by positivity
    nlinarith only [hregB, hreg3, hs2_lt, hpow_nn]

/-- **Theorem (`thm:improve-Bazzi`)**: let `D` be a distribution on `BitString n` with
`bias D S = 0` for every subset `S` of cardinality in `[1, k] ∪ [n - k, n]` (`1 ≤ k`). Then for
every symmetric function `f : BitString n → ℝ` with `|f x| ≤ 1`,
`𝔼 u, |𝔼_{x ~ D}[f(u + x)] - 𝔼[f]| ≤ 6 * (k / n)^((k - 1) / 4)`. -/
theorem typical_shift_fools_symmetric {n k : ℕ} {D : PMF (BitString n)} {f : BitString n → ℝ}
    (hk1 : 1 ≤ k)
    (hD : ∀ S : Finset (Fin n), (1 ≤ #S ∧ #S ≤ k) ∨ (n - k ≤ #S) → bias D S = 0)
    (hf : IsSymmetricFun f) (hbd : ∀ x, |f x| ≤ 1) :
    𝔼 u : BitString n, |(∑ x, (D x).toReal * f (u + x)) - 𝔼 x, f x| ≤
      6 * ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 4) := by
  classical
  -- Edge case `k = 1`: exponent is `0`, RHS = `6 ≥ 2 ≥ LHS`
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    have htriv (u : BitString n) : |(∑ x, (D x).toReal * f (u + x)) - 𝔼 x, f x| ≤ 2 := by
      have h1 : |∑ x, (D x).toReal * f (u + x)| ≤ 1 := by
        calc _ ≤ ∑ x, |(D x).toReal * f (u + x)| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ x, (D x).toReal * 1 := sum_le_sum fun x _ => by
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              exact mul_le_mul_of_nonneg_left (hbd _) ENNReal.toReal_nonneg
          _ = 1 := by simp [sum_toReal]
      have h2 : |𝔼 x, f x| ≤ 1 :=
        (abs_expect_le _ _).trans (by
          simpa [expect_const univ_nonempty] using
            expect_le_expect (s := (univ : Finset (BitString n))) fun x _ => hbd x)
      exact (abs_sub _ _).trans (by linarith)
    have havg : 𝔼 u : BitString n, |(∑ x, (D x).toReal * f (u + x)) - 𝔼 x, f x| ≤ 2 := by
      simpa [expect_const univ_nonempty] using
        expect_le_expect (s := (univ : Finset (BitString n))) fun u _ => htriv u
    norm_num
    linarith
  have hk2 : 2 ≤ k := by omega
  let g : BitString n → ℝ := fun u => (∑ x, (D x).toReal * f (u + x)) - 𝔼 x, f x
  have hg_fc (S : Finset (Fin n)) :
      fourierCoeff g S = if S = ∅ then 0 else fourierCoeff f S * bias D S := by
    simp only [g, fourierCoeff_sub, fourierCoeff_const]
    have h1 : fourierCoeff (fun u => ∑ x, (D x).toReal * f (u + x)) S =
        fourierCoeff f S * bias D S := by
      rw [fourierCoeff_sum_mul]
      simp_rw [fourierCoeff_comp_add]
      rw [bias, mul_sum]
      exact sum_congr rfl fun x _ => by ring
    rw [h1]
    split_ifs with hS
    · subst hS; simp [bias_empty]
    · simp
  have hcs_sq : (𝔼 u, |g u|) ^ 2 ≤ 𝔼 u, g u ^ 2 := by
    have h := Real.expect_mul_le_sqrt_mul_sqrt (univ : Finset (BitString n))
      (fun u => |g u|) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, expect_const univ_nonempty, Real.sqrt_one, sq_abs] at h
    have hsq := pow_le_pow_left₀ (expect_nonneg fun _ _ => abs_nonneg _) h 2
    rwa [Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)] at hsq
  let D₂ : PMF (BitString n) := convolve D D
  have hg_sq : 𝔼 u, g u ^ 2 =
      ∑ S : Finset (Fin n) with k < #S ∧ #S < n - k, fourierCoeff f S ^ 2 * bias D₂ S := by
    rw [expect_sq_eq_sum_fourierCoeff_sq, sum_filter]
    refine sum_congr rfl fun S _ => ?_
    rw [hg_fc S]
    by_cases hS0 : S = ∅
    · subst hS0; simp
    · simp only [hS0, ↓reduceIte]
      rw [mul_pow, sq (bias D S), ← bias_convolve]
      by_cases hmid : k < #S ∧ #S < n - k
      · simp only [hmid, and_self, ↓reduceIte]; rfl
      · simp only [hmid, ↓reduceIte]
        have hScard : (1 ≤ #S ∧ #S ≤ k) ∨ n - k ≤ #S := by
          have hpos : 1 ≤ #S := card_pos.2 (nonempty_iff_ne_empty.2 hS0)
          omega
        rw [bias_convolve, hD S hScard]; simp
  by_cases hn2k : n ≤ 2 * k
  · have hemp : (univ.filter fun S : Finset (Fin n) => k < #S ∧ #S < n - k) = ∅ := by
      ext S; simp; omega
    rw [hemp, sum_empty] at hg_sq
    have h0 : 𝔼 u, |g u| = 0 := by
      have hle : (𝔼 u, |g u|) ^ 2 ≤ 0 := hg_sq ▸ hcs_sq
      nlinarith [sq_nonneg (𝔼 u, |g u|), expect_nonneg (s := (univ : Finset (BitString n)))
        fun u _ => abs_nonneg (g u)]
    change 𝔼 u, |g u| ≤ _
    rw [h0]; positivity
  have h2k_lt : 2 * k < n := not_le.1 hn2k
  have hD_kwise : IsKWiseIndependent (2 * (k / 2)) D₂ := fun S hS hSm => by
    have h2m_le : 2 * (k / 2) ≤ k := by omega
    rw [bias_convolve, hD S (Or.inl ⟨card_pos.2 hS, hSm.trans h2m_le⟩), zero_mul, abs_zero]
  have hbound_sq : 𝔼 u, g u ^ 2 ≤ 36 * ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2) := by
    rw [hg_sq, ← sum_fiberwise_of_maps_to (g := Finset.card) (t := Ioo k (n - k))
      (fun S hS => mem_Ioo.2 (mem_filter.1 hS).2)]
    have hterm_le : ∀ ℓ ∈ Ioo k (n - k),
        ∑ S ∈ (univ.filter fun S : Finset (Fin n) => k < #S ∧
          #S < n - k).filter (fun S => #S = ℓ),
          fourierCoeff f S ^ 2 * bias D₂ S ≤
        (∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ, fourierCoeff f S ^ 2) *
          (36 * ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2)) := by
      intro ℓ hℓ
      have hℓ_lt : k < ℓ ∧ ℓ < n - k := mem_Ioo.1 hℓ
      have hfilt : (univ.filter fun S : Finset (Fin n) => k < #S ∧ #S < n - k).filter
          (fun S => #S = ℓ) = (univ : Finset (Fin n)).powersetCard ℓ := by
        ext S
        simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hℓ_lt, h⟩⟩
      rw [hfilt]
      obtain ⟨S₀, hS₀⟩ : ∃ S₀ : Finset (Fin n), #S₀ = ℓ := by
        obtain ⟨S₀, hS₀⟩ := powersetCard_nonempty.2 (show ℓ ≤ #(univ : Finset (Fin n)) by
          simp; omega)
        exact ⟨S₀, (mem_powersetCard.1 hS₀).2⟩
      have hconst_fc : ∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ, fourierCoeff f S ^ 2 =
          (n.choose ℓ : ℝ) * fourierCoeff f S₀ ^ 2 := by
        rw [sum_congr rfl fun S hS => by
          rw [hf.fourierCoeff_eq_of_card_eq ((mem_powersetCard.1 hS).2.trans hS₀.symm)],
          sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsum_bias : ∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ,
            fourierCoeff f S ^ 2 * bias D₂ S =
          fourierCoeff f S₀ ^ 2 *
            ((n.choose ℓ : ℝ) * ∑ x : BitString n,
              (D₂ x).toReal * normKrawtchouk n ℓ (weight x)) := by
        rw [sum_congr rfl fun S hS => by
          rw [hf.fourierCoeff_eq_of_card_eq ((mem_powersetCard.1 hS).2.trans hS₀.symm)],
          ← mul_sum]
        congr 1
        simp_rw [bias]
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [← mul_sum, sum_powersetCard_chi_eq_krawtchoukEval, normKrawtchouk_eq_div]
        have hc_ne : (n.choose ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
        field_simp [hc_ne]
      rw [hsum_bias, hconst_fc]
      have hKbound : ∑ x : BitString n, (D₂ x).toReal * normKrawtchouk n ℓ (weight x) ≤
          36 * ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2) := by
        have habs_le : ∑ x : BitString n, (D₂ x).toReal * normKrawtchouk n ℓ (weight x) ≤
            ∑ x : BitString n, (D₂ x).toReal * |normKrawtchouk n ℓ (weight x)| :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (le_abs_self _) ENNReal.toReal_nonneg
        refine habs_le.trans ?_
        by_cases hhalf : 2 * ℓ ≤ n
        · exact level_normKrawtchouk_expect_le hk2 hℓ_lt.1 hhalf hD_kwise
        · have hsym_eq : ∑ x : BitString n, (D₂ x).toReal * |normKrawtchouk n ℓ (weight x)| =
              ∑ x : BitString n, (D₂ x).toReal * |normKrawtchouk n (n - ℓ) (weight x)| :=
            sum_congr rfl fun x _ => by
              rw [abs_normKrawtchouk_sub (by omega) (weight_le_length x)]
          rw [hsym_eq]
          exact level_normKrawtchouk_expect_le hk2 (by omega) (by omega) hD_kwise
      have hfac : 0 ≤ fourierCoeff f S₀ ^ 2 * (n.choose ℓ : ℝ) := by positivity
      calc fourierCoeff f S₀ ^ 2 *
              ((n.choose ℓ : ℝ) * ∑ x, (D₂ x).toReal * normKrawtchouk n ℓ (weight x))
          = (fourierCoeff f S₀ ^ 2 * (n.choose ℓ : ℝ)) *
              ∑ x, (D₂ x).toReal * normKrawtchouk n ℓ (weight x) := by ring
        _ ≤ (fourierCoeff f S₀ ^ 2 * (n.choose ℓ : ℝ)) *
              (36 * ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2)) :=
            mul_le_mul_of_nonneg_left hKbound hfac
        _ = (n.choose ℓ : ℝ) * fourierCoeff f S₀ ^ 2 *
              (36 * ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2)) := by ring
    calc _ ≤ ∑ ℓ ∈ Ioo k (n - k),
            (∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ, fourierCoeff f S ^ 2) *
              (36 * ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2)) := sum_le_sum hterm_le
      _ = (∑ ℓ ∈ Ioo k (n - k),
            ∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ, fourierCoeff f S ^ 2) *
            (36 * ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2)) := (sum_mul _ _ _).symm
      _ ≤ 1 * (36 * ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have htot : ∑ ℓ ∈ Ioo k (n - k),
              ∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ, fourierCoeff f S ^ 2 =
              ∑ S ∈ univ.filter (fun S : Finset (Fin n) => k < #S ∧ #S < n - k),
                fourierCoeff f S ^ 2 := by
            rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := Ioo k (n - k))
              (fun S hS => mem_Ioo.2 (mem_filter.1 hS).2)]
            refine sum_congr rfl fun ℓ hℓ => ?_
            have hfilt : (univ.filter fun S : Finset (Fin n) => k < #S ∧ #S < n - k).filter
                (fun S => #S = ℓ) = (univ : Finset (Fin n)).powersetCard ℓ := by
              ext S
              simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
              exact ⟨fun h => h.2, fun h => ⟨h ▸ mem_Ioo.1 hℓ, h⟩⟩
            rw [hfilt]
          rw [htot]
          exact sum_fourierCoeff_sq_le_one_of_abs_le_one hbd _
      _ = 36 * ((k : ℝ) / n) ^ (((k : ℝ) - 1) / 2) := one_mul _
  have hsqrt := Real.sqrt_le_sqrt (hcs_sq.trans hbound_sq)
  rw [Real.sqrt_sq (expect_nonneg fun _ _ => abs_nonneg _),
    Real.sqrt_mul (by norm_num), show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)] at hsqrt
  refine hsqrt.trans_eq ?_
  congr 2; ring

end Papers.arxiv_2405_13143
