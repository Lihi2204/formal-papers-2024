module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yassine Nabou and Ion Necoara, "Moving higher-order Taylor approximations method for smooth
constrained minimization problems", arXiv:2402.15022, https://arxiv.org/abs/2402.15022.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2402_15022.KLLyapunov

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexample to the Remark 4.10 KL-Closure Claim (Section 4.3)

Formalizes a genuine 2-dimensional smooth constrained optimization instance on
`EuclideanSpace ℝ (Fin 2)` refuting the literal KL-closure sentence in Remark 4.10
(`ex_article_rev2.tex:947`): smooth KL objective `F₀ + h` (`p = 1`) and KL constraint `F₀₁`
(`q = 1`, `m = 1`) satisfying `HasSmoothData`, `HasFeasibleBoundedSublevels`, and `HasMFCQ`
whose Lyapunov function `mtaLyapunovEReal` fails the KL property at a critical point
`(0, ![2], 0)` for all regularization parameters `θ₁, θ₂ : ℝ`.

## Main declarations

- `Papers.arxiv_2402_15022.counterexample_remark4_10_kl_closure`

## Source correspondence

Compiled TeX `ex_article_rev2.tex` (`arXiv:2402.15022`):
- Remark 4.10 (line 947): *"Note that if F and Fᵢ's, for i=1:m, satisfy the KL property, then ξ_p
  also satisfies the KL property."* `counterexample_remark4_10_kl_closure` documents why KL closure
  of `ξ_p` from KL data `(F, Fᵢ)` requires semialgebraicity/definability (`ex_article_rev2.tex:122`)
  or an explicit `IsSubdiffKLFun (mtaLyapunovEReal ...)` hypothesis as in Theorem 4.9.

## Formalization Notes

See `README.md#formalization-notes` for the Remark 4.10 KL-closure note.
-/

public section

open Filter Set Topology Finset
open scoped BigOperators RealInnerProductSpace Gradient

namespace Papers.arxiv_2402_15022

section Remark410Counterexample

private noncomputable def klCePhi (t : ℝ) : ℝ :=
  (t ^ 6 / (1 + t ^ 4)) * (1 + 4 * Real.sin (1 / t) ^ 2)

private noncomputable def klCePhiDeriv (t : ℝ) : ℝ :=
  (2 * t ^ 5 * (3 + t ^ 4) / (1 + t ^ 4) ^ 2) * (1 + 4 * Real.sin (1 / t) ^ 2) -
    (8 * t ^ 4 / (1 + t ^ 4)) * Real.sin (1 / t) * Real.cos (1 / t)

private noncomputable def klCePhiDeriv2 (t : ℝ) : ℝ :=
  ((30 * t ^ 4 + 2 * t ^ 12) / (1 + t ^ 4) ^ 3) * (1 + 4 * Real.sin (1 / t) ^ 2) +
    (2 * t ^ 5 * (3 + t ^ 4) / (1 + t ^ 4) ^ 2) *
      (-8 * Real.sin (1 / t) * Real.cos (1 / t) / t ^ 2) -
    ((32 * t ^ 3 / (1 + t ^ 4) ^ 2) * (Real.sin (1 / t) * Real.cos (1 / t)) +
      (8 * t ^ 4 / (1 + t ^ 4)) * ((Real.sin (1 / t) ^ 2 - Real.cos (1 / t) ^ 2) / t ^ 2))

private lemma klCe_one_add_pow_four_pos (t : ℝ) : 0 < 1 + t ^ 4 := by positivity

private lemma klCe_sin_sq_add_cos_sq_le (x : ℝ) :
    1 + 4 * Real.sin x ^ 2 ≤ 5 ∧ |Real.sin x * Real.cos x| ≤ 1 ∧
      |Real.sin x ^ 2 - Real.cos x ^ 2| ≤ 1 := by
  have hs := Real.sin_sq_le_one x
  have hc := Real.cos_sq_le_one x
  have hsa := Real.abs_sin_le_one x
  have hca := Real.abs_cos_le_one x
  refine ⟨by linarith, ?_, ?_⟩
  · rw [abs_mul]; exact (mul_le_mul hsa hca (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · rw [abs_le]
    refine ⟨by linarith [sq_nonneg (Real.sin x)], by linarith [sq_nonneg (Real.cos x)]⟩

private lemma klCePhi_hasDerivAt (t : ℝ) : HasDerivAt klCePhi (klCePhiDeriv t) t := by
  by_cases ht : t = 0
  · subst ht
    rw [hasDerivAt_iff_tendsto_slope]
    have h0 : klCePhi 0 = 0 := by simp [klCePhi]
    have h0d : klCePhiDeriv 0 = 0 := by simp [klCePhiDeriv]
    rw [h0d]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (g := fun y : ℝ ↦ 5 * |y| ^ 5) ?_ ?_
    · intro y
      by_cases hy : y = 0
      · simp [hy]
      · rw [slope_def_field, h0, sub_zero, sub_zero, Real.norm_eq_abs]
        dsimp only [klCePhi]
        have hy4 : y ^ 4 = (y ^ 2) ^ 2 := by ring
        have hd1 : 1 ≤ 1 + y ^ 4 := by linarith [pow_nonneg (sq_nonneg y) 2, hy4]
        have hu1 : 0 ≤ 1 + 4 * Real.sin (1 / y) ^ 2 := by positivity
        have hu2 : 1 + 4 * Real.sin (1 / y) ^ 2 ≤ 5 := (klCe_sin_sq_add_cos_sq_le _).1
        have heq : (y ^ 6 / (1 + y ^ 4) * (1 + 4 * Real.sin (1 / y) ^ 2)) / y =
            (y ^ 5 / (1 + y ^ 4)) * (1 + 4 * Real.sin (1 / y) ^ 2) := by
          field_simp [hy]
        rw [heq, abs_mul, abs_div, abs_of_pos (klCe_one_add_pow_four_pos y),
          abs_of_nonneg hu1, abs_pow]
        calc (|y| ^ 5 / (1 + y ^ 4)) * (1 + 4 * Real.sin (1 / y) ^ 2)
            ≤ (|y| ^ 5 / 1) * 5 := by gcongr
          _ = 5 * |y| ^ 5 := by ring
    · have hlim : Tendsto (fun y : ℝ ↦ 5 * |y| ^ 5) (𝓝[≠] 0) (𝓝 (5 * |(0 : ℝ)| ^ 5)) :=
        ((continuous_const.mul (continuous_abs.pow 5)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds)
      simpa using hlim
  · have hden : 1 + t ^ 4 ≠ 0 := (klCe_one_add_pow_four_pos t).ne'
    have hg : HasDerivAt (fun x : ℝ ↦ x ^ 6 / (1 + x ^ 4))
        ((6 * t ^ 5 * (1 + t ^ 4) - t ^ 6 * (4 * t ^ 3)) / (1 + t ^ 4) ^ 2) t := by
      have hd : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 4) (4 * t ^ 3) t :=
        (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 4 t)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
      exact (((hasDerivAt_pow 6 t).div hd hden).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hinv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-t ^ 2)⁻¹ t := by
      simpa using (hasDerivAt_inv ht).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
        simp)
    have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (1 / x))
        (Real.cos (1 / t) * (-t ^ 2)⁻¹) t :=
      (Real.hasDerivAt_sin (1 / t)).comp t hinv
    have hsq : HasDerivAt (fun x : ℝ ↦ 1 + 4 * Real.sin (1 / x) ^ 2)
        (4 * (2 * Real.sin (1 / t) * (Real.cos (1 / t) * (-t ^ 2)⁻¹))) t := by
      have hp := ((hsin.pow 2).const_mul 4)
      exact (((hasDerivAt_const t (1 : ℝ)).add hp).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    refine ((hg.mul hsq).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp only [klCePhiDeriv]
    field_simp [ht, hden]
    ring

private lemma klCePhiDeriv_continuous : Continuous klCePhiDeriv := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    have h0d : klCePhiDeriv 0 = 0 := by simp [klCePhiDeriv]
    rw [ContinuousAt, h0d]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (g := fun y : ℝ ↦ 10 * |y| ^ 5 * (3 + y ^ 4) + 8 * |y| ^ 4) ?_ ?_
    · intro y
      simp only [klCePhiDeriv, Real.norm_eq_abs]
      have hy4 : y ^ 4 = (y ^ 2) ^ 2 := by ring
      have hd1 : 1 ≤ 1 + y ^ 4 := by linarith [pow_nonneg (sq_nonneg y) 2, hy4]
      have hd2 : 1 ≤ (1 + y ^ 4) ^ 2 := by nlinarith
      have htri := abs_sub
        ((2 * y ^ 5 * (3 + y ^ 4) / (1 + y ^ 4) ^ 2) * (1 + 4 * Real.sin (1 / y) ^ 2))
        ((8 * y ^ 4 / (1 + y ^ 4)) * Real.sin (1 / y) * Real.cos (1 / y))
      have hb1 : |(2 * y ^ 5 * (3 + y ^ 4) / (1 + y ^ 4) ^ 2) * (1 + 4 * Real.sin (1 / y) ^ 2)| ≤
          10 * |y| ^ 5 * (3 + y ^ 4) := by
        rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
          abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 3 + y ^ 4),
          abs_of_pos (pow_pos (klCe_one_add_pow_four_pos y) 2),
          abs_of_nonneg (by positivity : 0 ≤ 1 + 4 * Real.sin (1 / y) ^ 2)]
        calc (2 * |y| ^ 5 * (3 + y ^ 4) / (1 + y ^ 4) ^ 2) * (1 + 4 * Real.sin (1 / y) ^ 2)
            ≤ (2 * |y| ^ 5 * (3 + y ^ 4) / 1) * 5 := by
              gcongr; exact (klCe_sin_sq_add_cos_sq_le _).1
          _ = 10 * |y| ^ 5 * (3 + y ^ 4) := by ring
      have hb2 : |(8 * y ^ 4 / (1 + y ^ 4)) * Real.sin (1 / y) * Real.cos (1 / y)| ≤
          8 * |y| ^ 4 := by
        rw [mul_assoc, abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8),
          abs_pow, abs_of_pos (klCe_one_add_pow_four_pos y)]
        calc (8 * |y| ^ 4 / (1 + y ^ 4)) * |Real.sin (1 / y) * Real.cos (1 / y)|
            ≤ (8 * |y| ^ 4 / 1) * 1 := by gcongr; exact (klCe_sin_sq_add_cos_sq_le _).2.1
          _ = 8 * |y| ^ 4 := by ring
      linarith
    · have hcont_g : Continuous (fun y : ℝ ↦ 10 * |y| ^ 5 * (3 + y ^ 4) + 8 * |y| ^ 4) := by
        fun_prop
      simpa using (hcont_g.continuousAt (x := 0)).tendsto
  · have hden : 1 + t ^ 4 ≠ 0 := (klCe_one_add_pow_four_pos t).ne'
    have hinv : ContinuousAt (fun x : ℝ ↦ 1 / x) t := continuousAt_const.div continuousAt_id ht
    have hsin_sq : ContinuousAt (fun x : ℝ ↦ 1 + 4 * Real.sin (1 / x) ^ 2) t :=
      continuousAt_const.add
        (continuousAt_const.mul ((Real.continuous_sin.continuousAt.comp hinv).pow 2))
    have hnum1 : ContinuousAt (fun x : ℝ ↦ 2 * x ^ 5 * (3 + x ^ 4)) t := by fun_prop
    have hden1 : ContinuousAt (fun x : ℝ ↦ (1 + x ^ 4) ^ 2) t := by fun_prop
    have hnum2 : ContinuousAt (fun x : ℝ ↦ 8 * x ^ 4) t := by fun_prop
    have hden2 : ContinuousAt (fun x : ℝ ↦ 1 + x ^ 4) t := by fun_prop
    exact ((hnum1.div hden1 (pow_ne_zero 2 hden)).mul hsin_sq).sub
      (((hnum2.div hden2 hden).mul (Real.continuous_sin.continuousAt.comp hinv)).mul
        (Real.continuous_cos.continuousAt.comp hinv))

private lemma klCePhiDeriv_hasDerivAt {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt klCePhiDeriv (klCePhiDeriv2 t) t := by
  have hden : 1 + t ^ 4 ≠ 0 := (klCe_one_add_pow_four_pos t).ne'
  have hinv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-t ^ 2)⁻¹ t := by
    simpa using (hasDerivAt_inv ht).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)
  have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (1 / x))
      (Real.cos (1 / t) * (-t ^ 2)⁻¹) t :=
    (Real.hasDerivAt_sin (1 / t)).comp t hinv
  have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (1 / x))
      (-Real.sin (1 / t) * (-t ^ 2)⁻¹) t :=
    (Real.hasDerivAt_cos (1 / t)).comp t hinv
  have hA1 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 5 * (3 + x ^ 4) / (1 + x ^ 4) ^ 2)
      ((30 * t ^ 4 + 2 * t ^ 12) / (1 + t ^ 4) ^ 3) t := by
    have hnum : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 5 * (3 + x ^ 4))
        (2 * (5 * t ^ 4) * (3 + t ^ 4) + 2 * t ^ 5 * (4 * t ^ 3)) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 5) (2 * (5 * t ^ 4)) t :=
        ((hasDerivAt_pow 5 t).const_mul 2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      have h2 : HasDerivAt (fun x : ℝ ↦ 3 + x ^ 4) (4 * t ^ 3) t :=
        (((hasDerivAt_const t (3 : ℝ)).add (hasDerivAt_pow 4 t)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
      exact (h1.mul h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hd : HasDerivAt (fun x : ℝ ↦ (1 + x ^ 4) ^ 2)
        (2 * (1 + t ^ 4) * (4 * t ^ 3)) t := by
      have hb : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 4) (4 * t ^ 3) t :=
        (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 4 t)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
      exact ((hb.pow 2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by ring)
    refine ((hnum.div hd (pow_ne_zero 2 hden)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    field_simp [hden]; ring
  have hA2 : HasDerivAt (fun x : ℝ ↦ 1 + 4 * Real.sin (1 / x) ^ 2)
      (-8 * Real.sin (1 / t) * Real.cos (1 / t) / t ^ 2) t := by
    have hp := ((hsin.pow 2).const_mul 4)
    refine (((hasDerivAt_const t (1 : ℝ)).add hp).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    field_simp [ht]; ring
  have hB1 : HasDerivAt (fun x : ℝ ↦ 8 * x ^ 4 / (1 + x ^ 4))
      (32 * t ^ 3 / (1 + t ^ 4) ^ 2) t := by
    have hnum : HasDerivAt (fun x : ℝ ↦ 8 * x ^ 4) (32 * t ^ 3) t :=
      (((hasDerivAt_pow 4 t).const_mul 8).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hd : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 4) (4 * t ^ 3) t :=
      (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 4 t)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    refine ((hnum.div hd hden).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    field_simp [hden]; ring
  have hB2 : HasDerivAt (fun x : ℝ ↦ Real.sin (1 / x) * Real.cos (1 / x))
      ((Real.sin (1 / t) ^ 2 - Real.cos (1 / t) ^ 2) / t ^ 2) t := by
    refine ((hsin.mul hcos).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    field_simp [ht]; ring
  have hAll := (hA1.mul hA2).sub (hB1.mul hB2)
  refine hAll.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
  dsimp only [klCePhiDeriv]
  simp only [Pi.sub_apply, Pi.mul_apply]
  ring

private lemma klCePhiDeriv2_bound {t : ℝ} (ht : t ≠ 0) : |klCePhiDeriv2 t| ≤ 200 := by
  have hd_pos : 0 < 1 + t ^ 4 := klCe_one_add_pow_four_pos t
  have ht4_eq : t ^ 4 = (t ^ 2) ^ 2 := by ring
  have h1d : 1 ≤ 1 + t ^ 4 := by linarith [pow_nonneg (sq_nonneg t) 2, ht4_eq]
  have htri1 : |t| ^ 3 ≤ 1 + t ^ 4 := by
    rcases le_total |t| 1 with h | h
    · exact (pow_le_one₀ (abs_nonneg t) h).trans h1d
    · have ht4 : |t| ^ 4 = t ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      calc |t| ^ 3 = |t| ^ 3 * 1 := (mul_one _).symm
        _ ≤ |t| ^ 3 * |t| := by gcongr
        _ = |t| ^ 4 := by ring
        _ = t ^ 4 := ht4
        _ ≤ 1 + t ^ 4 := by linarith
  have ht2_le : t ^ 2 ≤ 1 + t ^ 4 := by nlinarith [sq_nonneg (t ^ 2 - 1 / 2)]
  have ht12_le : (30 * t ^ 4 + 2 * t ^ 12) ≤ 10 * (1 + t ^ 4) ^ 3 := by
    have ht8 : 0 ≤ t ^ 8 := by positivity
    have ht12 : 0 ≤ t ^ 12 := by positivity
    have heq : (1 + t ^ 4) ^ 3 = 1 + 3 * t ^ 4 + 3 * t ^ 8 + t ^ 12 := by ring
    rw [heq]; linarith
  have ht7_le : |t| ^ 3 * (3 + t ^ 4) ≤ 4 * (1 + t ^ 4) ^ 2 := by
    have h7 : |t| ^ 7 ≤ (1 + t ^ 4) ^ 2 := by
      rcases le_total |t| 1 with h | h
      · exact (pow_le_one₀ (abs_nonneg t) h).trans (by nlinarith)
      · have ht8 : |t| ^ 8 = (t ^ 4) ^ 2 := by
          rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, sq_abs, show (t ^ 2) ^ 4 = (t ^ 4) ^ 2 by ring]
        calc |t| ^ 7 = |t| ^ 7 * 1 := (mul_one _).symm
          _ ≤ |t| ^ 7 * |t| := by gcongr
          _ = |t| ^ 8 := by ring
          _ = (t ^ 4) ^ 2 := ht8
          _ ≤ (1 + t ^ 4) ^ 2 := by nlinarith [show 0 ≤ t ^ 4 by positivity]
    calc |t| ^ 3 * (3 + t ^ 4) = 3 * |t| ^ 3 + |t| ^ 7 := by
          rw [mul_add, show t ^ 4 = (t ^ 2) ^ 2 by ring, ← sq_abs t]; ring
      _ ≤ 3 * (1 + t ^ 4) + (1 + t ^ 4) ^ 2 := by gcongr
      _ ≤ 3 * (1 + t ^ 4) ^ 2 + (1 + t ^ 4) ^ 2 := by nlinarith
      _ = 4 * (1 + t ^ 4) ^ 2 := by ring
  obtain ⟨hu, hsc, hsc2⟩ := klCe_sin_sq_add_cos_sq_le (1 / t)
  have hbA1 :
      |((30 * t ^ 4 + 2 * t ^ 12) / (1 + t ^ 4) ^ 3) * (1 + 4 * Real.sin (1 / t) ^ 2)| ≤ 50 := by
    rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hd3 : 0 < (1 + t ^ 4) ^ 3 := pow_pos hd_pos 3
    have h1 : (30 * t ^ 4 + 2 * t ^ 12) / (1 + t ^ 4) ^ 3 ≤ 10 := (div_le_iff₀ hd3).mpr ht12_le
    nlinarith
  have hbA2 : |(2 * t ^ 5 * (3 + t ^ 4) / (1 + t ^ 4) ^ 2) *
      (-8 * Real.sin (1 / t) * Real.cos (1 / t) / t ^ 2)| ≤ 64 := by
    have heq : (2 * t ^ 5 * (3 + t ^ 4) / (1 + t ^ 4) ^ 2) *
        (-8 * Real.sin (1 / t) * Real.cos (1 / t) / t ^ 2) =
        -(16 * t ^ 3 * (3 + t ^ 4) / (1 + t ^ 4) ^ 2) * (Real.sin (1 / t) * Real.cos (1 / t)) := by
      field_simp [ht]; ring
    rw [heq, abs_mul, abs_neg, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 16),
      abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 3 + t ^ 4),
      abs_of_pos (pow_pos hd_pos 2)]
    have h1 : 16 * |t| ^ 3 * (3 + t ^ 4) / (1 + t ^ 4) ^ 2 ≤ 64 := by
      rw [div_le_iff₀ (pow_pos hd_pos 2)]; linarith [ht7_le]
    nlinarith [abs_nonneg (Real.sin (1 / t) * Real.cos (1 / t))]
  have hbB1 : |(32 * t ^ 3 / (1 + t ^ 4) ^ 2) * (Real.sin (1 / t) * Real.cos (1 / t))| ≤ 32 := by
    rw [abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 32), abs_pow,
      abs_of_pos (pow_pos hd_pos 2)]
    have h1 : 32 * |t| ^ 3 / (1 + t ^ 4) ^ 2 ≤ 32 := by
      rw [div_le_iff₀ (pow_pos hd_pos 2)]
      nlinarith [htri1, h1d]
    nlinarith [abs_nonneg (Real.sin (1 / t) * Real.cos (1 / t))]
  have hbB2 :
      |(8 * t ^ 4 / (1 + t ^ 4)) * ((Real.sin (1 / t) ^ 2 - Real.cos (1 / t) ^ 2) / t ^ 2)| ≤
        8 := by
    have heq : (8 * t ^ 4 / (1 + t ^ 4)) * ((Real.sin (1 / t) ^ 2 - Real.cos (1 / t) ^ 2) / t ^ 2) =
        (8 * t ^ 2 / (1 + t ^ 4)) * (Real.sin (1 / t) ^ 2 - Real.cos (1 / t) ^ 2) := by
      field_simp [ht]
    rw [heq, abs_mul, abs_of_nonneg (by positivity)]
    have h1 : 8 * t ^ 2 / (1 + t ^ 4) ≤ 8 := by rw [div_le_iff₀ hd_pos]; linarith [ht2_le]
    nlinarith [abs_nonneg (Real.sin (1 / t) ^ 2 - Real.cos (1 / t) ^ 2)]
  dsimp only [klCePhiDeriv2]
  have htri_main := abs_sub
    (((30 * t ^ 4 + 2 * t ^ 12) / (1 + t ^ 4) ^ 3) * (1 + 4 * Real.sin (1 / t) ^ 2) +
      (2 * t ^ 5 * (3 + t ^ 4) / (1 + t ^ 4) ^ 2) *
        (-8 * Real.sin (1 / t) * Real.cos (1 / t) / t ^ 2))
    ((32 * t ^ 3 / (1 + t ^ 4) ^ 2) * (Real.sin (1 / t) * Real.cos (1 / t)) +
      (8 * t ^ 4 / (1 + t ^ 4)) * ((Real.sin (1 / t) ^ 2 - Real.cos (1 / t) ^ 2) / t ^ 2))
  have htri_a := abs_add_le
    (((30 * t ^ 4 + 2 * t ^ 12) / (1 + t ^ 4) ^ 3) * (1 + 4 * Real.sin (1 / t) ^ 2))
    ((2 * t ^ 5 * (3 + t ^ 4) / (1 + t ^ 4) ^ 2) *
      (-8 * Real.sin (1 / t) * Real.cos (1 / t) / t ^ 2))
  have htri_b := abs_add_le
    ((32 * t ^ 3 / (1 + t ^ 4) ^ 2) * (Real.sin (1 / t) * Real.cos (1 / t)))
    ((8 * t ^ 4 / (1 + t ^ 4)) * ((Real.sin (1 / t) ^ 2 - Real.cos (1 / t) ^ 2) / t ^ 2))
  linarith

private lemma klCePhiDeriv_sub_abs_le (x y : ℝ) :
    |klCePhiDeriv x - klCePhiDeriv y| ≤ 200 * |x - y| := by
  have hpos_seg : ∀ a b : ℝ, 0 < a → a ≤ b → |klCePhiDeriv b - klCePhiDeriv a| ≤ 200 * (b - a) := by
    intro a b ha hab
    simpa [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment'
      (fun z hz ↦ (klCePhiDeriv_hasDerivAt (by linarith [hz.1])).hasDerivWithinAt)
      (fun z hz ↦ by
        simpa [Real.norm_eq_abs] using klCePhiDeriv2_bound (by linarith [hz.1]))
      b ⟨hab, le_rfl⟩
  have hneg_seg : ∀ a b : ℝ, a ≤ b → b < 0 → |klCePhiDeriv b - klCePhiDeriv a| ≤ 200 * (b - a) := by
    intro a b hab hb
    simpa [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment'
      (fun z hz ↦ (klCePhiDeriv_hasDerivAt (by linarith [hz.2])).hasDerivWithinAt)
      (fun z hz ↦ by
        simpa [Real.norm_eq_abs] using klCePhiDeriv2_bound (by linarith [hz.2]))
      b ⟨hab, le_rfl⟩
  have hzero_right : ∀ b : ℝ, 0 ≤ b → |klCePhiDeriv b - klCePhiDeriv 0| ≤ 200 * b := by
    intro b hb
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp
    · let seq : ℕ → ℝ := fun n ↦ b / ((n : ℝ) + 2)
      have hseq_pos : ∀ n, 0 < seq n := fun n ↦ div_pos hb_pos (by positivity)
      have hseq_le : ∀ n, seq n ≤ b := fun n ↦
        div_le_self hb_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hseq_lim : Tendsto seq atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hbound : ∀ n, |klCePhiDeriv b - klCePhiDeriv (seq n)| ≤ 200 * (b - seq n) :=
        fun n ↦ hpos_seg (seq n) b (hseq_pos n) (hseq_le n)
      have hlhs : Tendsto (fun n ↦ |klCePhiDeriv b - klCePhiDeriv (seq n)|) atTop
          (𝓝 |klCePhiDeriv b - klCePhiDeriv 0|) :=
        (continuous_abs.comp
          (continuous_const.sub klCePhiDeriv_continuous)).continuousAt.tendsto.comp hseq_lim
      have hrhs : Tendsto (fun n ↦ 200 * (b - seq n)) atTop (𝓝 (200 * (b - 0))) :=
        (continuous_const.mul
          (continuous_const.sub continuous_id)).continuousAt.tendsto.comp hseq_lim
      simpa using le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hbound)
  have hzero_left : ∀ a : ℝ, a ≤ 0 → |klCePhiDeriv 0 - klCePhiDeriv a| ≤ 200 * (-a) := by
    intro a ha
    rcases eq_or_lt_of_le ha with rfl | ha_neg
    · simp
    · let seq : ℕ → ℝ := fun n ↦ a / ((n : ℝ) + 2)
      have hseq_neg : ∀ n, seq n < 0 := fun n ↦ div_neg_of_neg_of_pos ha_neg (by positivity)
      have ha_le : ∀ n, a ≤ seq n := fun n ↦ by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hseq_lim : Tendsto seq atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hbound : ∀ n, |klCePhiDeriv (seq n) - klCePhiDeriv a| ≤ 200 * (seq n - a) :=
        fun n ↦ hneg_seg a (seq n) (ha_le n) (hseq_neg n)
      have hlhs : Tendsto (fun n ↦ |klCePhiDeriv (seq n) - klCePhiDeriv a|) atTop
          (𝓝 |klCePhiDeriv 0 - klCePhiDeriv a|) :=
        (continuous_abs.comp
          (klCePhiDeriv_continuous.sub continuous_const)).continuousAt.tendsto.comp hseq_lim
      have hrhs : Tendsto (fun n ↦ 200 * (seq n - a)) atTop (𝓝 (200 * (0 - a))) :=
        (continuous_const.mul
          (continuous_id.sub continuous_const)).continuousAt.tendsto.comp hseq_lim
      simpa using le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hbound)
  have hord : ∀ a b : ℝ, a ≤ b → |klCePhiDeriv b - klCePhiDeriv a| ≤ 200 * (b - a) := by
    intro a b hab
    rcases lt_trichotomy 0 a with ha_pos | rfl | ha_neg
    · exact hpos_seg a b ha_pos hab
    · simpa using hzero_right b hab
    · rcases le_or_gt 0 b with hb_nn | hb_neg
      · have h1 := hzero_right b hb_nn
        have h2 := hzero_left a ha_neg.le
        have htri := abs_sub_le (klCePhiDeriv b) (klCePhiDeriv 0) (klCePhiDeriv a)
        linarith
      · exact hneg_seg a b hab hb_neg
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hord x y hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hord y x hyx

private lemma klCe_exists_local_min (n : ℕ) (hn : 10 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / ((n : ℝ) * Real.pi) ∧ klCePhi c > 0 ∧ klCePhi c ≤ 1 / ((n : ℝ) + 1) ∧
      klCePhiDeriv c = 0 := by
  have hπ_pos : 0 < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let a : ℝ := (2 * (n : ℝ) * Real.pi + Real.pi / 2)⁻¹
  let m : ℝ := (2 * (n : ℝ) * Real.pi)⁻¹
  let b : ℝ := (2 * (n : ℝ) * Real.pi - Real.pi / 2)⁻¹
  have hb_den_pos : 0 < 2 * (n : ℝ) * Real.pi - Real.pi / 2 := by
    have : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hm_pos : 0 < m := by dsimp [m]; positivity
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have ham : a < m := by dsimp [a, m]; rw [inv_lt_inv₀ (by positivity) (by positivity)]; linarith
  have hmb : m < b := by dsimp [m, b]; rw [inv_lt_inv₀ (by positivity) hb_den_pos]; linarith
  have hab : a ≤ b := (ham.trans hmb).le
  have hcomp : IsCompact (Set.Icc a b) := isCompact_Icc
  have hcont : Continuous klCePhi :=
    continuous_iff_continuousAt.mpr fun t ↦ (klCePhi_hasDerivAt t).continuousAt
  obtain ⟨c, hc_mem, hc_min⟩ := hcomp.exists_isMinOn ⟨m, ham.le, hmb.le⟩ hcont.continuousOn
  have hsin_m : Real.sin (1 / m) = 0 := by
    rw [show 1 / m = ((2 * n : ℕ) : ℝ) * Real.pi by
      dsimp [m]; rw [one_div, inv_inv]; push_cast; ring]
    exact Real.sin_nat_mul_pi (2 * n)
  have hsin_a : Real.sin (1 / a) = 1 := by
    dsimp [a]; rw [one_div, inv_inv]
    rw [show 2 * (n : ℝ) * Real.pi + Real.pi / 2 = Real.pi / 2 + (n : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hsin_b : Real.sin (1 / b) = -1 := by
    dsimp [b]; rw [one_div, inv_inv]
    rw [show 2 * (n : ℝ) * Real.pi - Real.pi / 2 = -(Real.pi / 2) + (n : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
  have hφ_m : klCePhi m = m ^ 6 / (1 + m ^ 4) := by
    dsimp [klCePhi]; rw [hsin_m]; ring
  have hφ_a : klCePhi a = 5 * (a ^ 6 / (1 + a ^ 4)) := by
    dsimp [klCePhi]; rw [hsin_a]; ring
  have hφ_b : klCePhi b = 5 * (b ^ 6 / (1 + b ^ 4)) := by
    dsimp [klCePhi]; rw [hsin_b]; ring
  have hma_ratio : m / a ≤ 41 / 40 := by
    dsimp [m, a]
    rw [div_inv_eq_mul, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    have hn10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hm_lt_a : klCePhi m < klCePhi a := by
    rw [hφ_m, hφ_a]
    have hden_le : 1 + a ^ 4 ≤ 1 + m ^ 4 := by gcongr
    have hpow_lt : m ^ 6 < 5 * a ^ 6 := by
      have hr : (m / a) ^ 6 < 5 :=
        (pow_le_pow_left₀ (div_nonneg hm_pos.le ha_pos.le) hma_ratio 6).trans_lt (by norm_num)
      rw [div_pow, div_lt_iff₀ (pow_pos ha_pos 6)] at hr
      linarith
    have h1 : m ^ 6 / (1 + m ^ 4) ≤ m ^ 6 / (1 + a ^ 4) := by gcongr
    have h2 : m ^ 6 / (1 + a ^ 4) < 5 * (a ^ 6 / (1 + a ^ 4)) := by
      rw [← mul_div_assoc]; gcongr
    exact h1.trans_lt h2
  have hm_lt_b : klCePhi m < klCePhi b := by
    rw [hφ_m, hφ_b]
    have hg_mono : m ^ 6 / (1 + m ^ 4) ≤ b ^ 6 / (1 + b ^ 4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hm6 : m ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ hm_pos.le hmb.le 6
      have hm2 : m ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hm_pos.le hmb.le 2
      have h10 : m ^ 6 * b ^ 4 ≤ b ^ 6 * m ^ 4 := by
        rw [show m ^ 6 * b ^ 4 = (m * b) ^ 4 * m ^ 2 by ring,
          show b ^ 6 * m ^ 4 = (m * b) ^ 4 * b ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left hm2 (by positivity)
      linarith
    have hgb_pos : 0 < b ^ 6 / (1 + b ^ 4) := by positivity
    linarith
  have hcm_le : klCePhi c ≤ klCePhi m := hc_min ⟨ham.le, hmb.le⟩
  have hc_ne_a : c ≠ a := fun h ↦ by linarith [h ▸ hcm_le]
  have hc_ne_b : c ≠ b := fun h ↦ by linarith [h ▸ hcm_le]
  have hc_ioo : c ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hc_mem.1 (Ne.symm hc_ne_a), lt_of_le_of_ne hc_mem.2 hc_ne_b⟩
  have hc_pos : 0 < c := ha_pos.trans hc_ioo.1
  have hc_min_loc : IsLocalMin klCePhi c :=
    hc_min.isLocalMin (Icc_mem_nhds hc_ioo.1 hc_ioo.2)
  have hc_deriv0 : klCePhiDeriv c = 0 := by
    rw [← (klCePhi_hasDerivAt c).deriv]
    exact hc_min_loc.deriv_eq_zero
  have hc_ub : c ≤ 1 / ((n : ℝ) * Real.pi) := by
    refine hc_mem.2.trans ?_
    dsimp [b]; rw [one_div]; exact inv_anti₀ (by positivity) (by
      have hn10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith)
  have hm_lt1 : m < 1 := by
    dsimp [m]; rw [inv_lt_one_iff₀]; right
    have hn10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [Real.two_le_pi]
  have hφ_c_pos : 0 < klCePhi c := by
    dsimp [klCePhi]
    have h1 : 0 < c ^ 6 / (1 + c ^ 4) := by positivity
    have h2 : 0 < 1 + 4 * Real.sin (1 / c) ^ 2 := by positivity
    exact mul_pos h1 h2
  have hφ_c_le : klCePhi c ≤ 1 / ((n : ℝ) + 1) := by
    refine hcm_le.trans ?_
    rw [hφ_m]
    have h1 : m ^ 6 / (1 + m ^ 4) ≤ m ^ 6 := div_le_self (by positivity)
      (by linarith [pow_nonneg hm_pos.le 4])
    have h2 : m ^ 6 ≤ m := by
      have : m ^ 5 ≤ 1 := pow_le_one₀ hm_pos.le hm_lt1.le
      calc m ^ 6 = m ^ 5 * m := by ring
        _ ≤ 1 * m := mul_le_mul_of_nonneg_right this hm_pos.le
        _ = m := one_mul m
    have h3 : m ≤ 1 / ((n : ℝ) + 1) := by
      dsimp [m]; rw [one_div]; exact inv_anti₀ (by positivity) (by
        have hn10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith [Real.two_le_pi])
    linarith
  exact ⟨c, hc_pos, hc_ub, hφ_c_pos, hφ_c_le, hc_deriv0⟩

/-- **Counterexample to the Remark 4.10 KL-closure claim** (`ex_article_rev2.tex:947`):
Constructs `F₀, h, F` on `EuclideanSpace ℝ (Fin 2)` with `m = 1`, `p = q = 1` satisfying
`HasSmoothData F₀ h F 1 1 200 (fun _ ↦ 1)`, `HasFeasibleBoundedSublevels F₀ h F`, `HasMFCQ F`,
and `VariationalAnalysis.IsSubdiffKLFun` for both the composite objective `F = F₀ + h` and the
constraint `F 0`, while for every `θ₁ θ₂ : ℝ`, the Lyapunov function `mtaLyapunovEReal` admits
zero limiting subgradient at `w* = (0, ![2], 0)` yet fails `HasLocalSubdiffKLAt` at `w*` and
fails `VariationalAnalysis.IsSubdiffKLFun`. -/
theorem counterexample_remark4_10_kl_closure :
    ∃ (F₀ h : EuclideanSpace ℝ (Fin 2) → ℝ) (F : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (L_p : ℝ) (L_q : Fin 1 → ℝ),
      HasSmoothData F₀ h F 1 1 L_p L_q ∧
      HasFeasibleBoundedSublevels F₀ h F ∧
      HasMFCQ F ∧
      VariationalAnalysis.IsSubdiffKLFun
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ (compositeObj F₀ h z : EReal)) ∧
      (∀ i : Fin 1,
        VariationalAnalysis.IsSubdiffKLFun (fun z : EuclideanSpace ℝ (Fin 2) ↦ (F i z : EReal))) ∧
      ∀ θ₁ θ₂ : ℝ,
        ((0 : (EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (mtaLyapunovEReal F₀ h F 1 1 θ₁ θ₂)
            ((0 : EuclideanSpace ℝ (Fin 2)), ![2], (0 : EuclideanSpace ℝ (Fin 2)))) ∧
        ¬ VariationalAnalysis.HasLocalSubdiffKLAt (mtaLyapunovEReal F₀ h F 1 1 θ₁ θ₂)
          ((0 : EuclideanSpace ℝ (Fin 2)), ![2], (0 : EuclideanSpace ℝ (Fin 2))) ∧
        ¬ VariationalAnalysis.IsSubdiffKLFun (mtaLyapunovEReal F₀ h F 1 1 θ₁ θ₂) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have he01 : ⟪e0, e1⟫ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
  have he10 : ⟪e1, e0⟫ = 0 := by rw [real_inner_comm, he01]
  let F₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ 2 * ⟪e1, z⟫ + klCePhi ⟪e0, z⟫
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
  let F : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ z ↦ -⟪e1, z⟫
  have hF₀_fderiv : ∀ z : EuclideanSpace ℝ (Fin 2), HasFDerivAt F₀
      ((2 : ℝ) • innerSL ℝ e1 + klCePhiDeriv ⟪e0, z⟫ • innerSL ℝ e0) z := fun z ↦ by
    have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ 2 * ⟪e1, w⟫)
        ((2 : ℝ) • innerSL ℝ e1) z := by
      simpa using (innerSL ℝ e1).hasFDerivAt.const_mul 2
    have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ klCePhi ⟪e0, w⟫)
        (klCePhiDeriv ⟪e0, z⟫ • innerSL ℝ e0) z :=
      (klCePhi_hasDerivAt ⟪e0, z⟫).comp_hasFDerivAt z (innerSL ℝ e0).hasFDerivAt
    exact h1.add h2
  have hF₀_grad : ∀ z : EuclideanSpace ℝ (Fin 2),
      HasGradientAt F₀ (klCePhiDeriv ⟪e0, z⟫ • e0 + (2 : ℝ) • e1) z := fun z ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hF₀_fderiv z).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [innerSL_apply_apply]; ring
  have hF₀_cd : ContDiff ℝ 1 F₀ := by
    refine contDiff_one_iff_hasFDerivAt.mpr ⟨_, ?_, hF₀_fderiv⟩
    refine continuous_const.add ?_
    exact (klCePhiDeriv_continuous.comp (innerSL ℝ e0).continuous).smul continuous_const
  have hF₀_lip : Optimization.HasLipschitzIteratedFDeriv F₀ 1 200 := by
    refine Optimization.HasLipschitzIteratedDeriv.hasLipschitzIteratedFDeriv
      ⟨by norm_num, fun x y v hv ↦ ?_⟩ hF₀_cd
    simp only [Optimization.iteratedDirectionalDeriv_one]
    rw [(hF₀_grad x).hasFDerivAt.fderiv, (hF₀_grad y).hasFDerivAt.fderiv,
      InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
      ← inner_sub_left,
      show (klCePhiDeriv ⟪e0, x⟫ • e0 + (2 : ℝ) • e1) -
          (klCePhiDeriv ⟪e0, y⟫ • e0 + (2 : ℝ) • e1) =
        (klCePhiDeriv ⟪e0, x⟫ - klCePhiDeriv ⟪e0, y⟫) • e0 by module,
      real_inner_smul_left, abs_mul]
    have h1 := klCePhiDeriv_sub_abs_le ⟪e0, x⟫ ⟪e0, y⟫
    have h2 : |⟪e0, x⟫ - ⟪e0, y⟫| ≤ ‖x - y‖ := by
      rw [← inner_sub_right]
      exact (abs_real_inner_le_norm e0 (x - y)).trans (by rw [he0_norm, one_mul])
    have h3 : |⟪e0, v⟫| ≤ 1 :=
      (abs_real_inner_le_norm e0 v).trans (by rw [he0_norm, one_mul]; exact hv)
    calc |klCePhiDeriv ⟪e0, x⟫ - klCePhiDeriv ⟪e0, y⟫| * |⟪e0, v⟫|
        ≤ (200 * ‖x - y‖) * 1 :=
          mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))) h3
            (abs_nonneg _) (by positivity)
      _ = 200 * ‖x - y‖ := mul_one _
  have hF0_grad : ∀ z : EuclideanSpace ℝ (Fin 2), HasGradientAt (F 0) (-e1) z := fun z ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hd : HasFDerivAt (F 0) (-(innerSL ℝ e1)) z := (innerSL ℝ e1).hasFDerivAt.neg
    exact hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  have hF0_cd : ContDiff ℝ 1 (F 0) := (innerSL ℝ e1).contDiff.neg
  have hF0_lip : Optimization.HasLipschitzIteratedFDeriv (F 0) 1 1 :=
    Optimization.HasLipschitzIteratedDeriv.hasLipschitzIteratedFDeriv
      ⟨zero_le_one, fun x y v _ ↦ by
        simp only [Optimization.iteratedDirectionalDeriv_one]
        simp [(hF0_grad x).hasFDerivAt.fderiv, (hF0_grad y).hasFDerivAt.fderiv]⟩ hF0_cd
  have hsmooth : HasSmoothData F₀ h F 1 1 200 (fun _ ↦ 1) :=
    hasSmoothData_iff.mpr ⟨le_rfl, le_rfl, by norm_num, fun _ ↦ zero_lt_one, hF₀_cd, hF₀_lip,
      fun i ↦ by fin_cases i; exact hF0_cd, fun i ↦ by fin_cases i; exact hF0_lip,
      convexOn_const 0 convex_univ, continuous_const⟩
  have hsub : HasFeasibleBoundedSublevels F₀ h F := by
    refine hasFeasibleBoundedSublevels_iff.mpr
      ⟨⟨0, mem_feasibleSet_iff.mpr fun i ↦ by fin_cases i; simp [F]⟩, fun z₀ hz₀ ↦ ?_⟩
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
    let B : ℝ := max (F₀ z₀) 0
    refine ⟨max 1 (Real.sqrt (2 * B)) + B + 1, fun z hz ↦ ?_⟩
    have hz_feas : 0 ≤ ⟪e1, z⟫ := by
      have h0 := mem_feasibleSet_iff.mp (mem_sublevelSet_iff.mp hz).1 0
      dsimp [F] at h0; linarith
    have hphi_nn : ∀ t : ℝ, 0 ≤ klCePhi t := fun t ↦ by
      dsimp [klCePhi]; positivity
    have hsub_le : 2 * ⟪e1, z⟫ + klCePhi ⟪e0, z⟫ ≤ B := by
      have hle := (mem_sublevelSet_iff.mp hz).2
      simp only [compositeObj_apply, h, add_zero] at hle ⊢
      exact hle.trans (le_max_left _ _)
    have he1_le : |⟪e1, z⟫| ≤ B := by
      have h1 : 2 * ⟪e1, z⟫ ≤ B := by linarith [hphi_nn ⟪e0, z⟫]
      rw [abs_of_nonneg hz_feas]; linarith
    have he0_le : |⟪e0, z⟫| ≤ max 1 (Real.sqrt (2 * B)) := by
      by_cases h1 : |⟪e0, z⟫| ≤ 1
      · exact h1.trans (le_max_left _ _)
      · push Not at h1
        have hs1 : 1 ≤ ⟪e0, z⟫ ^ 2 := by nlinarith [sq_abs ⟪e0, z⟫]
        have hx4 : ⟪e0, z⟫ ^ 4 ≤ ⟪e0, z⟫ ^ 4 := le_rfl
        have hphi_lb : ⟪e0, z⟫ ^ 2 / 2 ≤ klCePhi ⟪e0, z⟫ := by
          dsimp [klCePhi]
          have h1u : 1 ≤ 1 + 4 * Real.sin (1 / ⟪e0, z⟫) ^ 2 := by
            linarith [sq_nonneg (Real.sin (1 / ⟪e0, z⟫))]
          have hg_lb : ⟪e0, z⟫ ^ 2 / 2 ≤ ⟪e0, z⟫ ^ 6 / (1 + ⟪e0, z⟫ ^ 4) := by
            rw [div_le_div_iff₀ two_pos (klCe_one_add_pow_four_pos _)]
            nlinarith [sq_nonneg (⟪e0, z⟫ ^ 2)]
          exact hg_lb.trans (le_mul_of_one_le_right (by positivity) h1u)
        have hsq_le : ⟪e0, z⟫ ^ 2 ≤ 2 * B := by linarith
        have habs_le : |⟪e0, z⟫| ≤ Real.sqrt (2 * B) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_le
        exact habs_le.trans (le_max_right _ _)
    have hnorm_z : ‖z‖ ≤ |⟪e0, z⟫| + |⟪e1, z⟫| := by
      have hz_decomp : z = ⟪e0, z⟫ • e0 + ⟪e1, z⟫ • e1 := by
        ext k; fin_cases k <;> simp [e0, e1, EuclideanSpace.inner_single_left]
      calc ‖z‖ = ‖⟪e0, z⟫ • e0 + ⟪e1, z⟫ • e1‖ := by conv_lhs => rw [hz_decomp]
        _ ≤ ‖⟪e0, z⟫ • e0‖ + ‖⟪e1, z⟫ • e1‖ := norm_add_le _ _
        _ = |⟪e0, z⟫| + |⟪e1, z⟫| := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he0_norm, he1_norm,
              mul_one, mul_one]
    simp only [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hmfcq : HasMFCQ F := hasMFCQ_iff.mpr fun z _ ↦
    ⟨e1, fun i _ ↦ by
      fin_cases i; rw [(hF0_grad z).gradient, inner_neg_left, real_inner_self_eq_norm_sq, he1_norm]
      norm_num⟩
  have hdes : TauCeti.IsDesingularizingOn 1 (fun s : ℝ ↦ s) :=
    ⟨zero_lt_one, rfl, continuous_id.continuousOn, concaveOn_id (convex_Ico 0 1),
      fun _ _ ↦ ⟨differentiableAt_id, by simp⟩⟩
  have hkl_obj : VariationalAnalysis.IsSubdiffKLFun
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ (compositeObj F₀ h z : EReal)) := by
    intro z _
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, Set.univ, Filter.univ_mem, 1, (fun s : ℝ ↦ s),
      hdes, fun w _ _ _ _ ξ hξ ↦ ?_⟩
    have hcomp_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (compositeObj F₀ h y : EReal)) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ (F₀ y : EReal) := by
      ext y; simp [compositeObj_apply, h]
    rw [hcomp_eq, VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
      hF₀_cd.contDiffAt, Set.mem_singleton_iff] at hξ
    have hξe1 : |ξ e1| ≤ ‖ξ‖ := by
      have h1 := ξ.le_opNorm e1
      rw [he1_norm, mul_one, Real.norm_eq_abs] at h1
      exact h1
    have hval2 : ξ e1 = 2 := by
      rw [hξ, (hF₀_grad w).hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply,
        inner_add_left, real_inner_smul_left, real_inner_smul_left, he01,
        real_inner_self_eq_norm_sq, he1_norm]
      norm_num
    rw [deriv_id'', one_mul]
    linarith [hval2 ▸ hξe1, le_abs_self (ξ e1)]
  have hkl_con : ∀ i : Fin 1,
      VariationalAnalysis.IsSubdiffKLFun (fun z : EuclideanSpace ℝ (Fin 2) ↦ (F i z : EReal)) :=
    fun i z _ ↦ by
      fin_cases i
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, Set.univ, Filter.univ_mem, 1,
        (fun s : ℝ ↦ s), hdes, fun w _ _ _ _ ξ hξ ↦ ?_⟩
      rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
        hF0_cd.contDiffAt, Set.mem_singleton_iff] at hξ
      have hξe1 : |ξ e1| ≤ ‖ξ‖ := by
        have h1 := ξ.le_opNorm e1
        rw [he1_norm, mul_one, Real.norm_eq_abs] at h1
        exact h1
      have hval1 : ξ e1 = -1 := by
        rw [hξ, (hF0_grad w).hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply,
          inner_neg_left, real_inner_self_eq_norm_sq, he1_norm]
        norm_num
      rw [deriv_id'', one_mul]
      have h1 : (1 : ℝ) ≤ |ξ e1| := by rw [hval1]; norm_num
      exact h1.trans hξe1
  refine ⟨F₀, h, F, 200, fun _ ↦ 1, hsmooth, hsub, hmfcq, hkl_obj, hkl_con, fun θ₁ θ₂ ↦ ?_⟩
  let uStar : Fin 1 → ℝ := ![2]
  have hzero_sub :
      (0 : (EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (mtaLyapunovEReal F₀ h F 1 1 θ₁ θ₂)
          ((0 : EuclideanSpace ℝ (Fin 2)), uStar, (0 : EuclideanSpace ℝ (Fin 2))) := by
    have hsub0 : IsMTALyapunovSubgrad F₀ h F 1 1 θ₁ θ₂ (0 : EuclideanSpace ℝ (Fin 2)) uStar
        (0 : EuclideanSpace ℝ (Fin 2)) 0 (fun _ ↦ 0) 0 := by
      refine isMTALyapunovSubgrad_iff.mpr ⟨⟨0, by simp [h], ?_⟩, fun i ↦ ?_, by simp⟩
      · rw [(hF₀_grad 0).gradient, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          (hF0_grad 0).gradient]
        have hkl0 : klCePhiDeriv ⟪e0, (0 : EuclideanSpace ℝ (Fin 2))⟫ = 0 := by
          simp [klCePhiDeriv]
        rw [hkl0]; simp only [zero_smul, zero_add, add_zero, sub_self, smul_zero, uStar,
          Matrix.cons_val_zero]; module
      · fin_cases i; simp [F]
    have hclm0 :
        (0 : (EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ) =
          mtaLyapunovSubgradCLM (0 : EuclideanSpace ℝ (Fin 2)) (fun _ : Fin 1 ↦ 0)
            (0 : EuclideanSpace ℝ (Fin 2)) :=
      ContinuousLinearMap.ext fun w ↦ by simp
    rw [hclm0]
    exact mtaLyapunovSubgradCLM_mem_limitingSubdiff hsmooth hsub0
  have hnot_loc : ¬ VariationalAnalysis.HasLocalSubdiffKLAt
      (mtaLyapunovEReal F₀ h F 1 1 θ₁ θ₂)
      ((0 : EuclideanSpace ℝ (Fin 2)), uStar, (0 : EuclideanSpace ℝ (Fin 2))) := by
    rintro ⟨_, _, U, hU, η, ψ, hdes_ψ, hkl⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt
      (lt_min hr (lt_min (half_pos hdes_ψ.eta_pos) (by norm_num : (0 : ℝ) < 1 / 10)))
    let n : ℕ := N + 10
    obtain ⟨c, hc_pos, hc_ub, hφ_pos, hφ_le, hc_deriv0⟩ := klCe_exists_local_min n (by omega)
    let xn : EuclideanSpace ℝ (Fin 2) := c • e0
    let wn : EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 2) := (xn, uStar, xn)
    have hxn_norm : ‖xn‖ = c := by
      dsimp [xn]; rw [norm_smul, Real.norm_of_nonneg hc_pos.le, he0_norm, mul_one]
    have hn_lt : 1 / ((N : ℝ) + 1) < min r (min (η / 2) (1 / 10)) := by
      simpa [one_div] using hN
    have hc_lt_r : c < r := by
      refine hc_ub.trans_lt (lt_of_le_of_lt ?_ (hn_lt.trans_le (min_le_left _ _)))
      rw [one_div_le_one_div (by positivity) (by positivity)]
      have : (N : ℝ) + 1 ≤ (n : ℝ) * 2 := by exact_mod_cast (by omega : N + 1 ≤ n * 2)
      nlinarith [Real.two_le_pi]
    have hwn_U : wn ∈ U := hball (by
      change max (dist xn 0) (max (dist uStar uStar) (dist xn 0)) < r
      rw [dist_self, dist_zero_right, hxn_norm]
      exact max_lt hc_lt_r (max_lt hr hc_lt_r))
    have he0_xn : ⟪e0, xn⟫ = c := by
      dsimp [xn]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he0_norm]; ring
    have he1_xn : ⟪e1, xn⟫ = 0 := by
      dsimp [xn]; rw [real_inner_smul_right, he10, mul_zero]
    have hval0 : mtaLyapunov F₀ h F 1 1 θ₁ θ₂ (0 : EuclideanSpace ℝ (Fin 2)) uStar
        (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
      rw [mtaLyapunov_apply]; simp [F₀, h, F, klCePhi]
    have hval_wn : mtaLyapunov F₀ h F 1 1 θ₁ θ₂ xn uStar xn = klCePhi c := by
      rw [mtaLyapunov_self, primalLagrangian_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      simp [F₀, h, F, he0_xn, he1_xn]
    have hφ_lt_η : klCePhi c < η := by
      refine hφ_le.trans_lt ?_
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        rw [one_div_le_one_div (by positivity) (by positivity)]
        exact_mod_cast (by omega : N + 1 ≤ n + 1)
      linarith [h1.trans_lt (hn_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
        hdes_ψ.eta_pos]
    have hval_mem : (mtaLyapunovEReal F₀ h F 1 1 θ₁ θ₂ wn).toReal ∈
        Set.Ioo
          (mtaLyapunovEReal F₀ h F 1 1 θ₁ θ₂
            ((0 : EuclideanSpace ℝ (Fin 2)), uStar, (0 : EuclideanSpace ℝ (Fin 2)))).toReal
          ((mtaLyapunovEReal F₀ h F 1 1 θ₁ θ₂
            ((0 : EuclideanSpace ℝ (Fin 2)), uStar,
              (0 : EuclideanSpace ℝ (Fin 2)))).toReal + η) := by
      dsimp only [wn]
      simp only [mtaLyapunovEReal_apply, EReal.toReal_coe, hval0, hval_wn, zero_add, Set.mem_Ioo]
      exact ⟨hφ_pos, hφ_lt_η⟩
    have hsub_wn : IsMTALyapunovSubgrad F₀ h F 1 1 θ₁ θ₂ xn uStar xn 0 (fun _ ↦ 0) 0 := by
      refine isMTALyapunovSubgrad_iff.mpr ⟨⟨0, by simp [h], ?_⟩, fun i ↦ ?_, by simp⟩
      · rw [(hF₀_grad xn).gradient, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          (hF0_grad xn).gradient, he0_xn, hc_deriv0]
        simp only [zero_smul, zero_add, add_zero, sub_self, smul_zero, uStar,
          Matrix.cons_val_zero]
        module
      · fin_cases i; simp [F, he1_xn]
    have h0_mem_wn :
        (0 : (EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (mtaLyapunovEReal F₀ h F 1 1 θ₁ θ₂) wn := by
      have hclm0 :
          (0 : (EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ) =
            mtaLyapunovSubgradCLM (0 : EuclideanSpace ℝ (Fin 2)) (fun _ : Fin 1 ↦ 0)
              (0 : EuclideanSpace ℝ (Fin 2)) :=
        ContinuousLinearMap.ext fun w ↦ by simp
      rw [hclm0]
      exact mtaLyapunovSubgradCLM_mem_limitingSubdiff hsmooth hsub_wn
    have h1 := hkl wn hwn_U (by rw [mtaLyapunovEReal_apply]; exact EReal.coe_ne_bot _)
      (by rw [mtaLyapunovEReal_apply]; exact EReal.coe_ne_top _) hval_mem 0 h0_mem_wn
    norm_num at h1
  exact ⟨hzero_sub, hnot_loc,
    fun hfun ↦ hnot_loc (hfun
      ((0 : EuclideanSpace ℝ (Fin 2)), uStar, (0 : EuclideanSpace ℝ (Fin 2))) ⟨0, hzero_sub⟩)⟩

end Remark410Counterexample

end Papers.arxiv_2402_15022
