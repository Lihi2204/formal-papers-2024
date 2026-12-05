module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
José Afonso Barrionuevo, Felipe Gonçalves, José Victor Medeiros, Lucas Oliveira, "On the Uniqueness
of the Norton-Sullivan Quasiconformal extension", arXiv:2409.19805v2 (2026-01-30),
https://arxiv.org/abs/2409.19805v2. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2409.19805/README.md. -/

public import Papers.arxiv_2409_19805.Basic
public import Papers.arxiv_2409_19805.Reduction
public import Papers.arxiv_2409_19805.Variational

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Main Uniqueness Theorems for the Norton–Sullivan Extension (`arxiv-2409.19805`)

Completes Section 4 (Steps 4–5 of Theorem 2) and proves Theorem 1 (`\label{thm1}`), Theorem 2
(`\label{thm2}`), Corollary 1 (`\label{cor1}`), and the conditional link to Conjecture 1
(`\label{conj}`, The Brazilian Dream Problem) of Barrionuevo, Gonçalves, Medeiros, and Oliveira,
*On the Uniqueness of the Norton-Sullivan Quasiconformal extension*
(`FinalBGOM.tex`), in `namespace Papers.«arxiv-2409.19805»`.

## Main declarations

- **Step 4 (`\label{eq:lineareq}`)**: `twoPointLinear`,
  `twoPoint_linear_equations_of_linear_weak_at_I`.
- **Two-point jet interpolation & Step 5**: `exists_testFunction_two_point_jet`,
  `exists_nortonSullivanLinear_at_I_of_two_point`.
- **Theorem 2 (`\label{thm2}`)**: `linear_at_idweak_at_I`, `linear_at_idweak`.
- **Theorem 1 (`\label{thm1}`)**: `linear_at_id`.
- **Corollary 1 (`\label{cor1}`)**: `restrictBLPlus`,
  `isAdmissibleExtension_restrictBLPlus`, `cor1_blip_qc_linear_at_id`,
  `cor1_blip_qc_linear_at_idweak`.
- **Conjecture 1 (`\label{conj}`) & joint non-vacuity witnesses**:
  `brazilianDreamConjecture_implies_qc_uniqueness`, `thm1_joint_witness_nortonSullivanMap`,
  `thm2_joint_witness_nortonSullivanMap`.

## Source correspondence

- `FinalBGOM.tex`:
  - Section 1.2: Theorem 1 (`\label{thm1}`, lines 544–550), Theorem 2 (`\label{thm2}`, lines
    557–567), Corollary 1 (`\label{cor1}`, lines 578–584), Conjecture 1 (`\label{conj}`, lines
    603–609).
  - Section 4: Step 4 (`\label{eq:lineareq}`, lines 836–858) and Step 5 (lines 859–889).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace UpperHalfPlane
open scoped ContDiff Distributions Topology UpperHalfPlane

namespace Papers.arxiv_2409_19805

/-! ### 1. Step 4 of Theorem 2 (`\label{eq:lineareq}`) -/

section Step4

/-- The two-point differential operator `ℰ(f)(z) = z₁ f(x + u y) + z₂ f(x + v y) +
i y z₃ f'(x + u y) + i y z₄ f'(x + v y)` from Step 4 of Section 4 (`FinalBGOM.tex`, line 836). -/
@[expose] def twoPointLinear (u v : ℝ) (z₁ z₂ z₃ z₄ : ℂ) (f : ℝ → ℝ) (z : ℍ) : ℂ :=
  z₁ * (f (z.re + u * z.im) : ℂ) + z₂ * (f (z.re + v * z.im) : ℂ) +
    Complex.I * (z.im : ℂ) * z₃ * ((deriv f (z.re + u * z.im) : ℝ) : ℂ) +
    Complex.I * (z.im : ℂ) * z₄ * ((deriv f (z.re + v * z.im) : ℝ) : ℂ)

lemma twoPointLinear_def (u v : ℝ) (z₁ z₂ z₃ z₄ : ℂ) (f : ℝ → ℝ) (z : ℍ) :
    twoPointLinear u v z₁ z₂ z₃ z₄ f z =
      z₁ * (f (z.re + u * z.im) : ℂ) + z₂ * (f (z.re + v * z.im) : ℂ) +
        Complex.I * (z.im : ℂ) * z₃ * ((deriv f (z.re + u * z.im) : ℝ) : ℂ) +
        Complex.I * (z.im : ℂ) * z₄ * ((deriv f (z.re + v * z.im) : ℝ) : ℂ) := rfl

@[simp, grind =]
lemma twoPointLinear_apply (u v : ℝ) (z₁ z₂ z₃ z₄ : ℂ) (f : ℝ → ℝ) (z : ℍ) :
    twoPointLinear u v z₁ z₂ z₃ z₄ f z =
      z₁ * (f (z.re + u * z.im) : ℂ) + z₂ * (f (z.re + v * z.im) : ℂ) +
        Complex.I * (z.im : ℂ) * z₃ * ((deriv f (z.re + u * z.im) : ℝ) : ℂ) +
        Complex.I * (z.im : ℂ) * z₄ * ((deriv f (z.re + v * z.im) : ℝ) : ℂ) := rfl

private lemma tendstoBLPlus_smul_test_to_affine {ε₀ θ b r : ℝ}
    (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1) (hθ : |θ| < ε₀ / 10)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {φn : ℕ → 𝓓((⊤ : Opens ℝ), ℝ)}
    (hφn : ∀ n : ℕ, IsInTestBall ε₀ (φn n))
    (hbl : TendstoBLPlus
      (fun n ↦ idAddTest (φn n) ((isInTestBall_iff.mp (hφn n)).trans hε₀.2))
      (BiLipschitzC1.affine (1 + θ) b (by linarith [(abs_lt.mp hθ).1, hε₀.1, hε₀.2]))) :
    have hrφn : ∀ n : ℕ, C1VanishingMap.derivNorm (r • φn n) < 1 := fun n ↦ by
      rw [C1VanishingMap.derivNorm_smul, abs_of_pos hr.1]
      nlinarith [hr.1, hr.2, C1VanishingMap.derivNorm_nonneg (φn n),
        isInTestBall_iff.mp (hφn n), hε₀.1, hε₀.2]
    TendstoBLPlus (fun n ↦ idAddTest (r • φn n) (hrφn n))
      (BiLipschitzC1.affine (1 + r * θ) (r * b)
        (by nlinarith [hr.1, hr.2, (abs_lt.mp hθ).1, hε₀.1, hε₀.2])) := by
  intro hrφn
  rw [tendstoBLPlus_iff] at hbl ⊢
  obtain ⟨hunif, hdunif, b₀, B₀, hb₀_pos, hbd₀⟩ := hbl
  refine ⟨fun K hK ↦ Metric.tendstoUniformlyOn_iff.mpr fun δ hδ ↦ ?_,
    fun K hK ↦ Metric.tendstoUniformlyOn_iff.mpr fun δ hδ ↦ ?_,
    min 1 b₀, max 1 B₀, lt_min zero_lt_one hb₀_pos, fun n x ↦ ?_⟩
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hunif K hK) (δ / r) (div_pos hδ hr.1)]
      with n hn x hx
    have h1 := hn x hx
    rw [Real.dist_eq, idAddTest_apply, BiLipschitzC1.affine_apply] at h1
    rw [Real.dist_eq, idAddTest_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      BiLipschitzC1.affine_apply]
    have hdiff : (1 + r * θ) * x + r * b - (x + r * φn n x) =
        r * ((1 + θ) * x + b - (x + φn n x)) := by ring
    rw [hdiff, abs_mul, abs_of_pos hr.1]
    exact (mul_lt_mul_of_pos_left h1 hr.1).trans_eq (mul_div_cancel₀ δ hr.1.ne')
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hdunif K hK) (δ / r) (div_pos hδ hr.1)]
      with n hn x hx
    have h1 := hn x hx
    have haff1 : deriv (BiLipschitzC1.affine (1 + θ) b
        (by linarith [(abs_lt.mp hθ).1, hε₀.1, hε₀.2])) x = 1 + θ := by
      have hfn : (BiLipschitzC1.affine (1 + θ) b
          (by linarith [(abs_lt.mp hθ).1, hε₀.1, hε₀.2]) : ℝ → ℝ) =
          fun t ↦ (1 + θ) * t + b := funext (BiLipschitzC1.affine_apply _ _ _)
      rw [hfn, (by simpa using ((hasDerivAt_id x).const_mul (1 + θ)).add_const b :
        HasDerivAt (fun t : ℝ ↦ (1 + θ) * t + b) (1 + θ) x).deriv]
    have haff2 : deriv (BiLipschitzC1.affine (1 + r * θ) (r * b)
        (by nlinarith [hr.1, hr.2, (abs_lt.mp hθ).1, hε₀.1, hε₀.2])) x = 1 + r * θ := by
      have hfn : (BiLipschitzC1.affine (1 + r * θ) (r * b)
          (by nlinarith [hr.1, hr.2, (abs_lt.mp hθ).1, hε₀.1, hε₀.2]) : ℝ → ℝ) =
          fun t ↦ (1 + r * θ) * t + r * b := funext (BiLipschitzC1.affine_apply _ _ _)
      rw [hfn, (by simpa using ((hasDerivAt_id x).const_mul (1 + r * θ)).add_const (r * b) :
        HasDerivAt (fun t : ℝ ↦ (1 + r * θ) * t + r * b) (1 + r * θ) x).deriv]
    have hsmul_der : deriv ((r • φn n : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) x = r * deriv (φn n) x := by
      have hfn : ((r • φn n : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) = fun t ↦ r * φn n t :=
        funext fun _ ↦ rfl
      rw [hfn, (((φn n).contDiff.differentiable (by simp) x).hasDerivAt.const_mul r).deriv]
    rw [Real.dist_eq, haff1, deriv_idAddTest] at h1
    rw [Real.dist_eq, haff2, deriv_idAddTest, hsmul_der]
    have hdiff : 1 + r * θ - (1 + r * deriv (φn n) x) =
        r * (1 + θ - (1 + deriv (φn n) x)) := by ring
    rw [hdiff, abs_mul, abs_of_pos hr.1]
    exact (mul_lt_mul_of_pos_left h1 hr.1).trans_eq (mul_div_cancel₀ δ hr.1.ne')
  · have hsmul_der : deriv ((r • φn n : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) x = r * deriv (φn n) x := by
      have hfn : ((r • φn n : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) = fun t ↦ r * φn n t :=
        funext fun _ ↦ rfl
      rw [hfn, (((φn n).contDiff.differentiable (by simp) x).hasDerivAt.const_mul r).deriv]
    have hbd := hbd₀ n x
    rw [deriv_idAddTest] at hbd
    rw [deriv_idAddTest, hsmul_der]
    refine ⟨?_, ?_⟩
    · nlinarith [hr.1, hr.2, hbd.1, min_le_left (1 : ℝ) b₀, min_le_right (1 : ℝ) b₀]
    · nlinarith [hr.1, hr.2, hbd.2, le_max_left (1 : ℝ) B₀, le_max_right (1 : ℝ) B₀]

/-- **Step 4 (`\label{eq:lineareq}`)**: the two-point weights `(z₁, z₂, z₃, z₄)` satisfy the
affine invariance equations `z₁ + z₂ = 1` and `z₁ u + z₂ v + i z₃ + i z₄ = i`. -/
theorem twoPoint_linear_equations_of_linear_weak_at_I
    {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)} {ε₀ : ℝ} {R : 𝓓((⊤ : Opens ℝ), ℝ) → ℂ}
    (hE : IsAdmissibleExtension E) (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hR : ∀ c > 0, ∃ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)),
      C1VanishingMap.derivNorm φ < ε → ‖R φ‖ ≤ c * (C1VanishingMap.derivNorm φ) ^ 2)
    {u v : ℝ} {z₁ z₂ z₃ z₄ : ℂ}
    (hE_two : ∀ (z : ℍ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)), C1VanishingMap.derivNorm φ < ε₀ →
      ∀ (hf : IsBiLipschitzC1 (fun x ↦ x + φ x)),
        (E ⟨fun x ↦ x + φ x, hf⟩ z : ℂ) - (z : ℂ) =
          twoPointLinear u v z₁ z₂ z₃ z₄ (φ : ℝ → ℝ) z +
            (z.im : ℂ) * R (C1VanishingMap.rescaleAffine z.re z.im φ)) :
    z₁ + z₂ = 1 ∧
      z₁ * (u : ℂ) + z₂ * (v : ℂ) + Complex.I * z₃ + Complex.I * z₄ = Complex.I := by
  obtain ⟨-, hP2, -, hP4⟩ := isAdmissibleExtension_iff.mp hE
  obtain ⟨ε₁, hε₁, hR₁⟩ := hR 1 zero_lt_one
  have haff_id : ∀ (θ b : ℝ), |θ| < ε₀ / 10 →
      twoPointLinear u v z₁ z₂ z₃ z₄ (fun x ↦ θ * x + b) UpperHalfPlane.I =
        (θ : ℂ) * Complex.I + (b : ℂ) := by
    intro θ b hθ
    let f : BiLipschitzC1 := BiLipschitzC1.affine (1 + θ) b
      (by linarith [(abs_lt.mp hθ).1, hε₀.1, hε₀.2])
    have hf_norm : derivSubOneNorm f < ε₀ / 10 := by
      have hfn : (f : ℝ → ℝ) = fun t ↦ (1 + θ) * t + b := funext (BiLipschitzC1.affine_apply _ _ _)
      have hd : ∀ x : ℝ, deriv f x = 1 + θ := fun x ↦ by
        rw [hfn, (by simpa using ((hasDerivAt_id x).const_mul (1 + θ)).add_const b :
          HasDerivAt (fun t : ℝ ↦ (1 + θ) * t + b) (1 + θ) x).deriv]
      rw [derivSubOneNorm_lt_iff]
      refine ⟨|θ|, hθ, fun x ↦ ?_⟩
      rw [hd x]; simp
    obtain ⟨φn, hφn, hbl⟩ := exists_testBall_tendstoBLPlus hε₀ hf_norm
    have hnorm_zero : ‖twoPointLinear u v z₁ z₂ z₃ z₄ (fun x ↦ θ * x + b) UpperHalfPlane.I -
        ((θ : ℂ) * Complex.I + (b : ℂ))‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      rw [zero_add]
      set r : ℝ := min (min (ε₁ / 2) (1 / 2)) (δ / 2)
      have hr_pos : 0 < r :=
        lt_min (lt_min (half_pos hε₁.1) (by norm_num)) (half_pos hδ)
      have hr_lt1 : r < 1 :=
        (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
      have hr_lt_ε₁ : r < ε₁ :=
        (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε₁.1))
      have hr_le_δ : r ≤ δ := (min_le_right _ _).trans (half_le_self hδ.le)
      have hrφn : ∀ n : ℕ, C1VanishingMap.derivNorm (r • φn n) < ε₁ := fun n ↦ by
        rw [C1VanishingMap.derivNorm_smul, abs_of_pos hr_pos]
        calc r * C1VanishingMap.derivNorm (φn n)
            ≤ r * ε₀ := mul_le_mul_of_nonneg_left (isInTestBall_iff.mp (hφn n)).le hr_pos.le
          _ ≤ r * 1 := mul_le_mul_of_nonneg_left hε₀.2.le hr_pos.le
          _ = r := mul_one r
          _ < ε₁ := hr_lt_ε₁
      let f_aff : BiLipschitzC1 := BiLipschitzC1.affine (1 + r * θ) (r * b)
        (by nlinarith [hr_pos, hr_lt1, (abs_lt.mp hθ).1, hε₀.1, hε₀.2])
      have hbl_r : TendstoBLPlus
          (fun n ↦ idAddTest (r • φn n) ((hrφn n).trans (hε₁.2.trans hε₀.2))) f_aff :=
        tendstoBLPlus_smul_test_to_affine hε₀ hθ ⟨hr_pos, hr_lt1⟩ hφn hbl
      have hlim_E : Tendsto
          (fun n ↦ (((E (idAddTest (r • φn n) ((hrφn n).trans (hε₁.2.trans hε₀.2)))
            UpperHalfPlane.I : ℂ) - Complex.I) / (r : ℂ)))
          atTop (𝓝 ((θ : ℂ) * Complex.I + (b : ℂ))) := by
        have h1 : Tendsto
            (fun n ↦ (E (idAddTest (r • φn n) ((hrφn n).trans (hε₁.2.trans hε₀.2)))
              UpperHalfPlane.I : ℂ))
            atTop (𝓝 ((E f_aff UpperHalfPlane.I : ℂ))) :=
          UpperHalfPlane.continuous_coe.continuousAt.tendsto.comp
            (hP4 _ f_aff hbl_r UpperHalfPlane.I)
        rw [hP2 (1 + r * θ) (r * b) _ UpperHalfPlane.I, UpperHalfPlane.coe_I] at h1
        have h2 := ((h1.sub_const Complex.I).div_const (r : ℂ))
        have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        have hval : (((((1 + r * θ : ℝ) : ℂ) * Complex.I + ((r * b : ℝ) : ℂ)) - Complex.I) /
            (r : ℂ)) = (θ : ℂ) * Complex.I + (b : ℂ) := by
          push_cast; field_simp [hrc]; ring
        rwa [hval] at h2
      have hlim_L : Tendsto
          (fun n ↦ twoPointLinear u v z₁ z₂ z₃ z₄ (φn n : ℝ → ℝ) UpperHalfPlane.I)
          atTop (𝓝 (twoPointLinear u v z₁ z₂ z₃ z₄ (fun x ↦ θ * x + b) UpperHalfPlane.I)) := by
        have hpt : ∀ w : ℝ, Tendsto (fun n ↦ (φn n w : ℂ)) atTop
            (𝓝 ((θ * w + b : ℝ) : ℂ)) := fun w ↦ by
          have h1 := ((tendstoBLPlus_iff.mp hbl).1 {w} isCompact_singleton).tendsto_at
            (mem_singleton w)
          rw [BiLipschitzC1.affine_apply] at h1
          have h2 : Tendsto (fun n ↦ (idAddTest (φn n)
              ((isInTestBall_iff.mp (hφn n)).trans hε₀.2) w - w)) atTop
              (𝓝 ((1 + θ) * w + b - w)) := h1.sub_const w
          have h3 : (fun n ↦ (φn n w : ℂ)) =
              fun n ↦ (((idAddTest (φn n)
                ((isInTestBall_iff.mp (hφn n)).trans hε₀.2) w - w : ℝ) : ℂ)) :=
            funext fun n ↦ by simp [idAddTest_apply]
          rw [h3, show ((θ * w + b : ℝ) : ℂ) = (((1 + θ) * w + b - w : ℝ) : ℂ) by
            congr 1; ring]
          exact Complex.continuous_ofReal.continuousAt.tendsto.comp h2
        have hdpt : ∀ w : ℝ, Tendsto (fun n ↦ ((deriv (φn n) w : ℝ) : ℂ)) atTop
            (𝓝 ((θ : ℝ) : ℂ)) := fun w ↦ by
          have h1 := ((tendstoBLPlus_iff.mp hbl).2.1 {w} isCompact_singleton).tendsto_at
            (mem_singleton w)
          have haffd : deriv f w = 1 + θ := by
            have hfn : (f : ℝ → ℝ) = fun t ↦ (1 + θ) * t + b :=
              funext (BiLipschitzC1.affine_apply _ _ _)
            rw [hfn, (by simpa using ((hasDerivAt_id w).const_mul (1 + θ)).add_const b :
              HasDerivAt (fun t : ℝ ↦ (1 + θ) * t + b) (1 + θ) w).deriv]
          rw [haffd] at h1
          have h2 : Tendsto (fun n ↦ (deriv (idAddTest (φn n)
              ((isInTestBall_iff.mp (hφn n)).trans hε₀.2)) w - 1)) atTop
              (𝓝 (1 + θ - 1)) := h1.sub_const 1
          have h3 : (fun n ↦ ((deriv (φn n) w : ℝ) : ℂ)) =
              fun n ↦ (((deriv (idAddTest (φn n)
                ((isInTestBall_iff.mp (hφn n)).trans hε₀.2)) w - 1 : ℝ) : ℂ)) :=
            funext fun n ↦ by simp [deriv_idAddTest]
          rw [h3, show ((θ : ℝ) : ℂ) = (((1 + θ - 1 : ℝ) : ℂ)) by congr 1; ring]
          exact Complex.continuous_ofReal.continuousAt.tendsto.comp h2
        have hd_aff (w : ℝ) : deriv (fun x : ℝ ↦ θ * x + b) w = θ :=
          (by simpa using ((hasDerivAt_id w).const_mul θ).add_const b :
            HasDerivAt (fun x : ℝ ↦ θ * x + b) θ w).deriv
        simp only [twoPointLinear_apply, hd_aff]
        exact ((((tendsto_const_nhds.mul (hpt (UpperHalfPlane.I.re + u * UpperHalfPlane.I.im))).add
          (tendsto_const_nhds.mul (hpt (UpperHalfPlane.I.re + v * UpperHalfPlane.I.im)))).add
          (tendsto_const_nhds.mul (hdpt (UpperHalfPlane.I.re + u * UpperHalfPlane.I.im)))).add
          (tendsto_const_nhds.mul (hdpt (UpperHalfPlane.I.re + v * UpperHalfPlane.I.im))))
      have hlim_norm : Tendsto
          (fun n ↦ ‖twoPointLinear u v z₁ z₂ z₃ z₄ (φn n : ℝ → ℝ) UpperHalfPlane.I -
            (((E (idAddTest (r • φn n) ((hrφn n).trans (hε₁.2.trans hε₀.2)))
              UpperHalfPlane.I : ℂ) - Complex.I) / (r : ℂ))‖)
          atTop (𝓝 ‖twoPointLinear u v z₁ z₂ z₃ z₄ (fun x ↦ θ * x + b) UpperHalfPlane.I -
            ((θ : ℂ) * Complex.I + (b : ℂ))‖) :=
        (hlim_L.sub hlim_E).norm
      refine le_of_tendsto' hlim_norm fun n ↦ ?_
      have heq_n := hE_two UpperHalfPlane.I (r • φn n) ((hrφn n).trans hε₁.2)
        (idAddTest (r • φn n) ((hrφn n).trans (hε₁.2.trans hε₀.2))).isBiLipschitzC1
      have hres_I : C1VanishingMap.rescaleAffine UpperHalfPlane.I.re UpperHalfPlane.I.im
          (r • φn n) = r • φn n := by
        ext t; simp [C1VanishingMap.rescaleAffine_apply]
      rw [hres_I, UpperHalfPlane.coe_I] at heq_n
      have hid_eq :
          (⟨fun x ↦ x + (r • φn n) x,
            (idAddTest (r • φn n)
              ((hrφn n).trans (hε₁.2.trans hε₀.2))).isBiLipschitzC1⟩ : BiLipschitzC1) =
          idAddTest (r • φn n) ((hrφn n).trans (hε₁.2.trans hε₀.2)) := rfl
      rw [hid_eq] at heq_n
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hlin_scale :
          twoPointLinear u v z₁ z₂ z₃ z₄ ((r • φn n : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ)
            UpperHalfPlane.I =
          (r : ℂ) * twoPointLinear u v z₁ z₂ z₃ z₄ (φn n : ℝ → ℝ) UpperHalfPlane.I := by
        have hpt_s (w : ℝ) :
            ((r • φn n : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) w = r * φn n w := rfl
        have hd_s (w : ℝ) : deriv ((r • φn n : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) w =
            r * deriv (φn n) w := by
          have hfn : ((r • φn n : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) = fun t ↦ r * φn n t :=
            funext fun _ ↦ rfl
          rw [hfn, (((φn n).contDiff.differentiable (by simp) w).hasDerivAt.const_mul r).deriv]
        simp only [twoPointLinear_apply, hpt_s, hd_s]
        push_cast; ring
      have hdiff_eq :
          twoPointLinear u v z₁ z₂ z₃ z₄ (φn n : ℝ → ℝ) UpperHalfPlane.I -
            (((E (idAddTest (r • φn n) ((hrφn n).trans (hε₁.2.trans hε₀.2)))
              UpperHalfPlane.I : ℂ) - Complex.I) / (r : ℂ)) =
          -(R (r • φn n) / (r : ℂ)) := by
        rw [heq_n, hlin_scale]
        simp only [UpperHalfPlane.I_im, Complex.ofReal_one, one_mul]
        field_simp [hrc]; ring
      rw [hdiff_eq, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
      have hRbd := hR₁ (r • φn n) (hrφn n)
      rw [one_mul, C1VanishingMap.derivNorm_smul, abs_of_pos hr_pos] at hRbd
      calc ‖R (r • φn n)‖ / r
          ≤ (r * C1VanishingMap.derivNorm (φn n)) ^ 2 / r :=
            div_le_div_of_nonneg_right hRbd hr_pos.le
        _ = r * (C1VanishingMap.derivNorm (φn n)) ^ 2 := by field_simp [hr_pos.ne']
        _ ≤ r * 1 ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (C1VanishingMap.derivNorm_nonneg _)
              ((isInTestBall_iff.mp (hφn n)).trans hε₀.2).le 2) hr_pos.le
        _ = r := by ring
        _ ≤ δ := hr_le_δ
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  have heq1 := haff_id 0 1 (by simpa using hε₀.1)
  have hderiv_const : ∀ w : ℝ, deriv (fun _ : ℝ ↦ (1 : ℝ)) w = 0 :=
    fun w ↦ deriv_const w (1 : ℝ)
  simp only [twoPointLinear_apply, UpperHalfPlane.I_re, UpperHalfPlane.I_im, zero_mul, add_zero,
    zero_add, hderiv_const, Complex.ofReal_zero, Complex.ofReal_one, mul_one, mul_zero] at heq1
  have hθ₀ : |ε₀ / 20| < ε₀ / 10 := by
    rw [abs_of_pos (by linarith [hε₀.1])]; linarith [hε₀.1]
  have heq2 := haff_id (ε₀ / 20) 0 hθ₀
  have hderiv_lin : ∀ w : ℝ, deriv (fun x : ℝ ↦ (ε₀ / 20) * x) w = ε₀ / 20 := fun w ↦
    (by simpa using (hasDerivAt_id w).const_mul (ε₀ / 20) :
      HasDerivAt (fun x : ℝ ↦ (ε₀ / 20) * x) (ε₀ / 20) w).deriv
  simp only [twoPointLinear_apply, UpperHalfPlane.I_re, UpperHalfPlane.I_im, zero_add, mul_one,
    add_zero, hderiv_lin, Complex.ofReal_zero, Complex.ofReal_mul] at heq2
  have hθc : ((ε₀ / 20 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hε₀.1])
  have heq2' : (z₁ * (u : ℂ) + z₂ * (v : ℂ) + Complex.I * z₃ + Complex.I * z₄) *
      ((ε₀ / 20 : ℝ) : ℂ) = Complex.I * ((ε₀ / 20 : ℝ) : ℂ) := by
    calc (z₁ * (u : ℂ) + z₂ * (v : ℂ) + Complex.I * z₃ + Complex.I * z₄) *
          ((ε₀ / 20 : ℝ) : ℂ)
        = z₁ * (((ε₀ / 20 : ℝ) : ℂ) * (u : ℂ)) + z₂ * (((ε₀ / 20 : ℝ) : ℂ) * (v : ℂ)) +
            Complex.I * 1 * z₃ * ((ε₀ / 20 : ℝ) : ℂ) +
            Complex.I * 1 * z₄ * ((ε₀ / 20 : ℝ) : ℂ) := by ring
      _ = ((ε₀ / 20 : ℝ) : ℂ) * Complex.I := heq2
      _ = Complex.I * ((ε₀ / 20 : ℝ) : ℂ) := mul_comm _ _
  exact ⟨heq1, mul_right_cancel₀ hθc heq2'⟩

end Step4

/-! ### 2. Two-Point Jet Interpolation on `𝓓(⊤, ℝ)` -/

section JetInterpolation

private noncomputable def localizedPolyTest (c d : ℝ) (hd : 0 < d) (p : ℝ → ℝ)
    (hp : ContDiff ℝ ∞ p) : 𝓓((⊤ : Opens ℝ), ℝ) :=
  let b : ContDiffBump (0 : ℝ) := ⟨d / 2, d, half_pos hd, half_lt_self hd⟩
  { toFun := fun t ↦ p (t - c) * b (t - c)
    contDiff' := (hp.comp (contDiff_id.sub contDiff_const)).mul
      (b.contDiff.comp (contDiff_id.sub contDiff_const))
    hasCompactSupport' := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := c - d) (b := c + d)) fun t ht ↦ ?_
      rw [Function.mem_support] at ht
      have hb_ne : b (t - c) ≠ 0 := right_ne_zero_of_mul ht
      have hmem : t - c ∈ Metric.closedBall (0 : ℝ) d := by
        by_contra hnot
        rw [Metric.mem_closedBall, not_le] at hnot
        exact hb_ne (b.zero_of_le_dist hnot.le)
      rw [Real.closedBall_eq_Icc, mem_Icc] at hmem
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    tsupport_subset' := by simp }

private lemma localizedPolyTest_eventuallyEq_near (c : ℝ) {d : ℝ} (hd : 0 < d) (p : ℝ → ℝ)
    (hp : ContDiff ℝ ∞ p) :
    (localizedPolyTest c d hd p hp : ℝ → ℝ) =ᶠ[𝓝 c] fun t ↦ p (t - c) := by
  let b : ContDiffBump (0 : ℝ) := ⟨d / 2, d, half_pos hd, half_lt_self hd⟩
  filter_upwards [isOpen_Ioo.mem_nhds (show c ∈ Ioo (c - d / 2) (c + d / 2) by
    exact ⟨by linarith [half_pos hd], by linarith [half_pos hd]⟩)] with t ht
  have hmem : t - c ∈ Metric.closedBall (0 : ℝ) (d / 2) := by
    rw [Real.closedBall_eq_Icc, mem_Icc]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  change p (t - c) * b (t - c) = p (t - c)
  rw [b.one_of_mem_closedBall hmem, mul_one]

private lemma localizedPolyTest_eventuallyEq_zero_of_far (c : ℝ) {d y : ℝ} (hd : 0 < d)
    (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (hy : d < |y - c|) :
    (localizedPolyTest c d hd p hp : ℝ → ℝ) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
  let b : ContDiffBump (0 : ℝ) := ⟨d / 2, d, half_pos hd, half_lt_self hd⟩
  filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).abs).mem_nhds
    hy] with t ht
  change p (t - c) * b (t - c) = 0
  have hnot : d ≤ dist (t - c) 0 := by simpa [Real.dist_eq] using (show d < |t - c| from ht).le
  rw [b.zero_of_le_dist hnot, mul_zero]

private def quadPoly (a₀ a₁ a₂ s : ℝ) : ℝ := a₀ + a₁ * s + (a₂ / 2) * s ^ 2

private lemma contDiff_quadPoly (a₀ a₁ a₂ : ℝ) : ContDiff ℝ ∞ (quadPoly a₀ a₁ a₂) :=
  (contDiff_const.add (contDiff_const.mul contDiff_id)).add
    (contDiff_const.mul (contDiff_id.pow 2))

private lemma localizedPolyTest_jets (c : ℝ) {d : ℝ} (hd : 0 < d) (a₀ a₁ a₂ : ℝ) :
    let φ := localizedPolyTest c d hd (quadPoly a₀ a₁ a₂) (contDiff_quadPoly a₀ a₁ a₂)
    φ c = a₀ ∧ deriv φ c = a₁ ∧ deriv (deriv (φ : ℝ → ℝ)) c = a₂ ∧
      ∀ y : ℝ, d < |y - c| →
        φ y = 0 ∧ deriv φ y = 0 ∧ deriv (deriv (φ : ℝ → ℝ)) y = 0 := by
  intro φ
  have hev : (φ : ℝ → ℝ) =ᶠ[𝓝 c] fun t ↦ quadPoly a₀ a₁ a₂ (t - c) :=
    localizedPolyTest_eventuallyEq_near c hd (quadPoly a₀ a₁ a₂) (contDiff_quadPoly a₀ a₁ a₂)
  have hd1 : ∀ᶠ t in 𝓝 c, deriv (φ : ℝ → ℝ) t = a₁ + a₂ * (t - c) := by
    filter_upwards [Filter.EventuallyEq.deriv hev] with t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ quadPoly a₀ a₁ a₂ (s - c)) (a₁ + a₂ * (t - c)) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ s - c) 1 t := (hasDerivAt_id t).sub_const c
      have hp' : HasDerivAt (quadPoly a₀ a₁ a₂) (a₁ + a₂ * (t - c)) (t - c) := by
        have hlin : HasDerivAt (fun s : ℝ ↦ a₀ + a₁ * s) a₁ (t - c) := by
          simpa using ((hasDerivAt_id (t - c)).const_mul a₁).const_add a₀
        have hsq : HasDerivAt (fun s : ℝ ↦ (a₂ / 2) * s ^ 2) ((a₂ / 2) * (2 * (t - c))) (t - c) :=
          ((hasDerivAt_pow 2 (t - c)).const_mul (a₂ / 2)).congr_deriv (by ring)
        exact (hlin.add hsq).congr_deriv (by ring)
      exact (hp'.comp t hsub).congr_deriv (mul_one _)
    exact ht.trans h1.deriv
  have hd2 : deriv (deriv (φ : ℝ → ℝ)) c = a₂ := by
    rw [Filter.EventuallyEq.deriv_eq hd1]
    have h1 : HasDerivAt (fun t : ℝ ↦ a₁ + a₂ * (t - c)) a₂ c := by
      simpa using (((hasDerivAt_id c).sub_const c).const_mul a₂).const_add a₁
    exact h1.deriv
  refine ⟨by rw [Filter.EventuallyEq.eq_of_nhds hev]; simp [quadPoly],
    by rw [Filter.EventuallyEq.eq_of_nhds hd1]; simp, hd2, fun y hy ↦ ?_⟩
  have hev0 : (φ : ℝ → ℝ) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
    localizedPolyTest_eventuallyEq_zero_of_far c hd (quadPoly a₀ a₁ a₂)
      (contDiff_quadPoly a₀ a₁ a₂) hy
  have hd1_0 : deriv (φ : ℝ → ℝ) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Filter.EventuallyEq.deriv hev0] with t ht
    exact ht.trans (deriv_const t (0 : ℝ))
  exact ⟨Filter.EventuallyEq.eq_of_nhds hev0, Filter.EventuallyEq.eq_of_nhds hd1_0,
    (Filter.EventuallyEq.deriv_eq hd1_0).trans (deriv_const y (0 : ℝ))⟩

/-- Given distinct points `u ≠ v` in `ℝ`, there exists a smooth compactly supported test function
`φ ∈ 𝓓(⊤, ℝ)` with arbitrarily prescribed values, first derivatives, and second derivatives at
`u` and `v`. -/
theorem exists_testFunction_two_point_jet {u v : ℝ} (huv : u ≠ v)
    (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ∃ φ : 𝓓((⊤ : Opens ℝ), ℝ),
      φ u = a₀ ∧ deriv φ u = a₁ ∧ deriv (deriv (φ : ℝ → ℝ)) u = a₂ ∧
      φ v = b₀ ∧ deriv φ v = b₁ ∧ deriv (deriv (φ : ℝ → ℝ)) v = b₂ := by
  set d : ℝ := |u - v| / 2
  have hd : 0 < d := half_pos (abs_pos.mpr (sub_ne_zero.mpr huv))
  have hvu_far : d < |v - u| := by
    rw [abs_sub_comm]; dsimp [d]; linarith [abs_pos.mpr (sub_ne_zero.mpr huv)]
  have huv_far : d < |u - v| := by
    dsimp [d]; linarith [abs_pos.mpr (sub_ne_zero.mpr huv)]
  obtain ⟨hu0, hu1, hu2, hufar⟩ := localizedPolyTest_jets u hd a₀ a₁ a₂
  obtain ⟨hv0, hv1, hv2, hvfar⟩ := localizedPolyTest_jets v hd b₀ b₁ b₂
  let φu := localizedPolyTest u d hd (quadPoly a₀ a₁ a₂) (contDiff_quadPoly a₀ a₁ a₂)
  let φv := localizedPolyTest v d hd (quadPoly b₀ b₁ b₂) (contDiff_quadPoly b₀ b₁ b₂)
  refine ⟨φu + φv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (φu : ℝ → ℝ) u + (φv : ℝ → ℝ) u = a₀
    dsimp only [φu, φv]; rw [hu0, (hvfar u huv_far).1, add_zero]
  · have hd_u : deriv ((φu + φv : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) u =
        deriv φu u + deriv φv u :=
      deriv_add ((φu.contDiff.differentiable (by simp)) u)
        ((φv.contDiff.differentiable (by simp)) u)
    rw [hd_u, hu1, (hvfar u huv_far).2.1, add_zero]
  · have hd1_eq : deriv ((φu + φv : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) =
        fun t ↦ deriv φu t + deriv φv t := funext fun t ↦
      deriv_add ((φu.contDiff.differentiable (by simp)) t)
        ((φv.contDiff.differentiable (by simp)) t)
    have hd2_u : deriv (deriv ((φu + φv : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ)) u =
        deriv (deriv (φu : ℝ → ℝ)) u + deriv (deriv (φv : ℝ → ℝ)) u := by
      rw [hd1_eq]
      exact deriv_add (((contDiff_infty_iff_deriv.mp φu.contDiff).2.differentiable (by simp)) u)
        (((contDiff_infty_iff_deriv.mp φv.contDiff).2.differentiable (by simp)) u)
    rw [hd2_u, hu2, (hvfar u huv_far).2.2, add_zero]
  · change (φu : ℝ → ℝ) v + (φv : ℝ → ℝ) v = b₀
    dsimp only [φu, φv]; rw [(hufar v hvu_far).1, hv0, zero_add]
  · have hd_v : deriv ((φu + φv : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) v =
        deriv φu v + deriv φv v :=
      deriv_add ((φu.contDiff.differentiable (by simp)) v)
        ((φv.contDiff.differentiable (by simp)) v)
    rw [hd_v, (hufar v hvu_far).2.1, hv1, zero_add]
  · have hd1_eq : deriv ((φu + φv : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) =
        fun t ↦ deriv φu t + deriv φv t := funext fun t ↦
      deriv_add ((φu.contDiff.differentiable (by simp)) t)
        ((φv.contDiff.differentiable (by simp)) t)
    have hd2_v : deriv (deriv ((φu + φv : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ)) v =
        deriv (deriv (φu : ℝ → ℝ)) v + deriv (deriv (φv : ℝ → ℝ)) v := by
      rw [hd1_eq]
      exact deriv_add (((contDiff_infty_iff_deriv.mp φu.contDiff).2.differentiable (by simp)) v)
        (((contDiff_infty_iff_deriv.mp φv.contDiff).2.differentiable (by simp)) v)
    rw [hd2_v, (hufar v hvu_far).2.2, hv2, zero_add]

end JetInterpolation

/-! ### 3. Step 5 and Theorem 2 (`\label{thm2}`) -/

section Step5AndTheorem2

private lemma deriv_derivMulEta (Λ : C1VanishingMap →L[ℝ] ℂ)
    (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) (t : ℝ) :
    deriv (derivMulEta Λ φ ψ) t =
      deriv (deriv (φ : ℝ → ℝ)) t * etaTest Λ ψ t +
        deriv (φ : ℝ → ℝ) t * deriv (etaTest Λ ψ) t := by
  have hd1 : DifferentiableAt ℝ (deriv (φ : ℝ → ℝ)) t :=
    ((contDiff_infty_iff_deriv.mp φ.contDiff).2.differentiable (by simp)) t
  have hd2 : DifferentiableAt ℝ (etaTest Λ ψ) t :=
    (((ψ.contDiff.sub contDiff_const).sub (contDiff_const.mul contDiff_id)).differentiable
      (by simp)) t
  change deriv (fun s ↦ deriv (φ : ℝ → ℝ) s * etaTest Λ ψ s) t = _
  exact (hd1.hasDerivAt.mul hd2.hasDerivAt).deriv

private lemma var_identity_two_point {Λ : C1VanishingMap →L[ℝ] ℂ}
    {u v : ℝ} {z₁ z₂ z₃ z₄ : ℂ}
    (hΛ_two : ∀ f : C1VanishingMap,
      Λ f = z₁ * (f u : ℂ) + z₂ * (f v : ℂ) +
        Complex.I * z₃ * ((deriv f u : ℝ) : ℂ) + Complex.I * z₄ * ((deriv f v : ℝ) : ℂ))
    (hvar : ∀ φ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
      Λ (C1VanishingMap.ofTestFunction (derivMulEta Λ φ ψ)) = 0)
    (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ((deriv (φ : ℝ → ℝ) u : ℝ) : ℂ) *
        (z₁ * (etaTest Λ ψ u : ℂ) + Complex.I * z₃ * ((deriv (etaTest Λ ψ) u : ℝ) : ℂ)) +
      ((deriv (φ : ℝ → ℝ) v : ℝ) : ℂ) *
        (z₂ * (etaTest Λ ψ v : ℂ) + Complex.I * z₄ * ((deriv (etaTest Λ ψ) v : ℝ) : ℂ)) +
      Complex.I * z₃ * ((deriv (deriv (φ : ℝ → ℝ)) u : ℝ) : ℂ) * (etaTest Λ ψ u : ℂ) +
      Complex.I * z₄ * ((deriv (deriv (φ : ℝ → ℝ)) v : ℝ) : ℂ) * (etaTest Λ ψ v : ℂ) = 0 := by
  have h1 := hvar φ ψ
  rw [hΛ_two (C1VanishingMap.ofTestFunction (derivMulEta Λ φ ψ))] at h1
  have hder (t : ℝ) : deriv (C1VanishingMap.ofTestFunction (derivMulEta Λ φ ψ)) t =
      deriv (deriv (φ : ℝ → ℝ)) t * etaTest Λ ψ t +
        deriv (φ : ℝ → ℝ) t * deriv (etaTest Λ ψ) t := by
    rw [C1VanishingMap.coe_ofTestFunction, deriv_derivMulEta]
  simp only [C1VanishingMap.ofTestFunction_apply, derivMulEta_apply, hder,
    Complex.ofReal_add, Complex.ofReal_mul] at h1
  linear_combination h1

private lemma etaTest_two_point_formula {Λ : C1VanishingMap →L[ℝ] ℂ}
    {u v : ℝ} {z₁ z₂ z₃ z₄ : ℂ}
    (hΛ_two : ∀ f : C1VanishingMap,
      Λ f = z₁ * (f u : ℂ) + z₂ * (f v : ℂ) +
        Complex.I * z₃ * ((deriv f u : ℝ) : ℂ) + Complex.I * z₄ * ((deriv f v : ℝ) : ℂ))
    (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) (t : ℝ) :
    etaTest Λ ψ t =
      ψ t + (-z₁.re - z₁.im * t) * ψ u + (-z₂.re - z₂.im * t) * ψ v +
        (z₃.im - z₃.re * t) * deriv (ψ : ℝ → ℝ) u +
        (z₄.im - z₄.re * t) * deriv (ψ : ℝ → ℝ) v := by
  rw [etaTest_apply, hΛ_two (C1VanishingMap.ofTestFunction ψ)]
  simp only [C1VanishingMap.ofTestFunction_apply, C1VanishingMap.coe_ofTestFunction,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **Step 5**: any two-point functional `(u, v, z₁, z₂, z₃, z₄)` satisfying the linear equations
`\eqref{eq:lineareq}` and the variational identity `\eqref{eq:varidentity}` equals
`nortonSullivanLinear a α hα UpperHalfPlane.I` for some `a ∈ ℝ` and `α ≥ 0`. -/
theorem exists_nortonSullivanLinear_at_I_of_two_point
    {Λ : C1VanishingMap →L[ℝ] ℂ} {u v : ℝ} {z₁ z₂ z₃ z₄ : ℂ}
    (hΛ_two : ∀ f : C1VanishingMap,
      Λ f = z₁ * (f u : ℂ) + z₂ * (f v : ℂ) +
        Complex.I * z₃ * ((deriv f u : ℝ) : ℂ) + Complex.I * z₄ * ((deriv f v : ℝ) : ℂ))
    (hlin1 : z₁ + z₂ = 1)
    (hlin2 : z₁ * (u : ℂ) + z₂ * (v : ℂ) + Complex.I * z₃ + Complex.I * z₄ = Complex.I)
    (hvar : ∀ φ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
      Λ (C1VanishingMap.ofTestFunction (derivMulEta Λ φ ψ)) = 0) :
    ∃ (a α : ℝ) (hα : 0 ≤ α), Λ = nortonSullivanLinear a α hα UpperHalfPlane.I := by
  have hsingle : ∀ (w : ℝ) (w₁ w₃ : ℂ),
      (∀ f : C1VanishingMap,
        Λ f = w₁ * (f w : ℂ) + Complex.I * w₃ * ((deriv f w : ℝ) : ℂ)) →
      w₁ = 1 → w₁ * (w : ℂ) + Complex.I * w₃ = Complex.I →
      Λ = nortonSullivanLinear w 0 le_rfl UpperHalfPlane.I := by
    intro w w₁ w₃ hLw hw1 hw2
    ext f
    rw [hLw f, nortonSullivanLinear_apply_zero, hw1, one_mul]
    have hiw3 : Complex.I * w₃ = Complex.I - (w : ℂ) := by
      rw [hw1, one_mul] at hw2; exact eq_sub_of_add_eq' hw2
    rw [hiw3]
    apply Complex.ext
    · simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, zero_add, mul_one, Complex.add_re,
        Complex.ofReal_re, Complex.mul_re, Complex.sub_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.sub_im]; ring
    · simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, zero_add, mul_one, Complex.add_im,
        Complex.ofReal_im, Complex.mul_im, Complex.sub_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.sub_im]; ring
  by_cases huv : u = v
  · subst huv
    refine ⟨u, 0, le_rfl, hsingle u (z₁ + z₂) (z₃ + z₄) (fun f ↦ ?_) hlin1 ?_⟩
    · rw [hΛ_two f]; ring
    · calc (z₁ + z₂) * (u : ℂ) + Complex.I * (z₃ + z₄)
          = z₁ * (u : ℂ) + z₂ * (u : ℂ) + Complex.I * z₃ + Complex.I * z₄ := by ring
        _ = Complex.I := hlin2
  · have hvp := var_identity_two_point hΛ_two hvar
    obtain ⟨φ_d2u, _, hd1u_1, hd2u_1, _, hd1v_1, hd2v_1⟩ :=
      exists_testFunction_two_point_jet huv 0 0 1 0 0 0
    obtain ⟨φ_d2v, _, hd1u_2, hd2u_2, _, hd1v_2, hd2v_2⟩ :=
      exists_testFunction_two_point_jet huv 0 0 0 0 0 1
    obtain ⟨φ_d1u, _, hd1u_3, hd2u_3, _, hd1v_3, hd2v_3⟩ :=
      exists_testFunction_two_point_jet huv 0 1 0 0 0 0
    obtain ⟨φ_d1v, _, hd1u_4, hd2u_4, _, hd1v_4, hd2v_4⟩ :=
      exists_testFunction_two_point_jet huv 0 0 0 0 1 0
    have hz3_eta : ∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ), z₃ * (etaTest Λ ψ u : ℂ) = 0 := fun ψ ↦ by
      have h := hvp φ_d2u ψ
      simp only [hd1u_1, hd2u_1, hd1v_1, hd2v_1, Complex.ofReal_zero, Complex.ofReal_one,
        zero_mul, mul_zero, add_zero, zero_add, mul_one] at h
      rcases mul_eq_zero.mp h with h1 | h2
      · rw [(mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero, zero_mul]
      · exact mul_eq_zero.mpr (Or.inr h2)
    have hz4_eta : ∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ), z₄ * (etaTest Λ ψ v : ℂ) = 0 := fun ψ ↦ by
      have h := hvp φ_d2v ψ
      simp only [hd1u_2, hd2u_2, hd1v_2, hd2v_2, Complex.ofReal_zero, Complex.ofReal_one,
        zero_mul, mul_zero, add_zero, zero_add, mul_one] at h
      rcases mul_eq_zero.mp h with h1 | h2
      · rw [(mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero, zero_mul]
      · exact mul_eq_zero.mpr (Or.inr h2)
    have hz1_eta : ∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
        z₁ * (etaTest Λ ψ u : ℂ) + Complex.I * z₃ * ((deriv (etaTest Λ ψ) u : ℝ) : ℂ) = 0 :=
      fun ψ ↦ by
        have h := hvp φ_d1u ψ
        simp only [hd1u_3, hd2u_3, hd1v_3, hd2v_3, Complex.ofReal_zero, Complex.ofReal_one,
          zero_mul, mul_zero, add_zero, one_mul] at h
        exact h
    have hz2_eta : ∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
        z₂ * (etaTest Λ ψ v : ℂ) + Complex.I * z₄ * ((deriv (etaTest Λ ψ) v : ℝ) : ℂ) = 0 :=
      fun ψ ↦ by
        have h := hvp φ_d1v ψ
        simp only [hd1u_4, hd2u_4, hd1v_4, hd2v_4, Complex.ofReal_zero, Complex.ofReal_one,
          zero_mul, mul_zero, add_zero, zero_add, one_mul] at h
        exact h
    have heta_vanish_imp : ∀ t : ℝ, (t = u ∨ t = v) →
        (∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ), etaTest Λ ψ t = 0) →
        z₃.im - z₃.re * t = 0 ∧ z₄.im - z₄.re * t = 0 := fun t ht_uv ht ↦ by
      obtain ⟨ψ₃, hψ3u, hdψ3u, _, hψ3v, hdψ3v, _⟩ :=
        exists_testFunction_two_point_jet huv 0 1 0 0 0 0
      obtain ⟨ψ₄, hψ4u, hdψ4u, _, hψ4v, hdψ4v, _⟩ :=
        exists_testFunction_two_point_jet huv 0 0 0 0 1 0
      have hψ3t : ψ₃ t = 0 := by rcases ht_uv with rfl | rfl <;> assumption
      have hψ4t : ψ₄ t = 0 := by rcases ht_uv with rfl | rfl <;> assumption
      have h3 := ht ψ₃
      rw [etaTest_two_point_formula hΛ_two, hψ3t, hψ3u, hψ3v, hdψ3u, hdψ3v] at h3
      have h4 := ht ψ₄
      rw [etaTest_two_point_formula hΛ_two, hψ4t, hψ4u, hψ4v, hdψ4u, hdψ4v] at h4
      exact ⟨by linarith, by linarith⟩
    have hz34_zero_of_both : (∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ), etaTest Λ ψ u = 0) →
        (∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ), etaTest Λ ψ v = 0) → z₃ = 0 ∧ z₄ = 0 := fun hu hv ↦ by
      obtain ⟨hu3, hu4⟩ := heta_vanish_imp u (Or.inl rfl) hu
      obtain ⟨hv3, hv4⟩ := heta_vanish_imp v (Or.inr rfl) hv
      have hre3 : z₃.re = 0 := by
        have hdiff : z₃.re * (u - v) = 0 := by linarith
        exact (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr huv)
      have him3 : z₃.im = 0 := by rw [hre3, zero_mul, sub_zero] at hu3; exact hu3
      have hre4 : z₄.re = 0 := by
        have hdiff : z₄.re * (u - v) = 0 := by linarith
        exact (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr huv)
      have him4 : z₄.im = 0 := by rw [hre4, zero_mul, sub_zero] at hu4; exact hu4
      exact ⟨Complex.ext hre3 him3, Complex.ext hre4 him4⟩
    have hcase_z34_zero : z₃ = 0 → z₄ = 0 →
        ∃ (a α : ℝ) (hα : 0 ≤ α), Λ = nortonSullivanLinear a α hα UpperHalfPlane.I := by
      intro hz3 hz4
      rw [hz3, hz4, mul_zero, add_zero, add_zero] at hlin2
      have huvc : ((u : ℂ) - (v : ℂ)) ≠ 0 :=
        sub_ne_zero.mpr (Complex.ofReal_injective.ne huv)
      have hvuc : ((v : ℂ) - (u : ℂ)) ≠ 0 :=
        sub_ne_zero.mpr (Complex.ofReal_injective.ne (Ne.symm huv))
      have hz1_val : z₁ = (Complex.I - (v : ℂ)) / ((u : ℂ) - (v : ℂ)) := by
        apply mul_right_cancel₀ huvc
        rw [div_mul_cancel₀ _ huvc]
        have h1 : z₁ + z₂ = 1 := hlin1
        have h2 : z₁ * (u : ℂ) + z₂ * (v : ℂ) = Complex.I := hlin2
        linear_combination h2 - (v : ℂ) * h1
      have hz2_val : z₂ = ((u : ℂ) - Complex.I) / ((u : ℂ) - (v : ℂ)) := by
        apply mul_right_cancel₀ huvc
        rw [div_mul_cancel₀ _ huvc]
        have h1 : z₁ + z₂ = 1 := hlin1
        have h2 : z₁ * (u : ℂ) + z₂ * (v : ℂ) = Complex.I := hlin2
        linear_combination (u : ℂ) * h1 - h2
      refine ⟨max u v, |u - v|, abs_nonneg _, ?_⟩
      have hα_pos : 0 < |u - v| := abs_pos.mpr (sub_ne_zero.mpr huv)
      have hαc : ((|u - v| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
      ext f
      rw [hΛ_two f, hz3, hz4, mul_zero, zero_mul, add_zero, hz1_val, hz2_val,
        nortonSullivanLinear_apply_of_pos _ hα_pos]
      simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, zero_add, mul_one]
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · have hmax : max u v = v := max_eq_right hlt.le
        have habs : |u - v| = v - u := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
        rw [hmax, habs, show 0 - (v - u - v) = u by ring]
        push_cast; field_simp [huvc, hvuc]; ring
      · have hmax : max u v = u := max_eq_left hgt.le
        have habs : |u - v| = u - v := abs_of_pos (sub_pos.mpr hgt)
        rw [hmax, habs, show 0 - (u - v - u) = v by ring]
        push_cast; field_simp [huvc, hvuc]; ring
    by_cases hz3 : z₃ = 0
    · by_cases hz4 : z₄ = 0
      · exact hcase_z34_zero hz3 hz4
      · have heta_v : ∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ), etaTest Λ ψ v = 0 := fun ψ ↦ by
          have h := hz4_eta ψ
          rcases mul_eq_zero.mp h with h4 | hv0
          · exact absurd h4 hz4
          · exact Complex.ofReal_eq_zero.mp hv0
        by_cases hz1 : z₁ = 0
        · refine ⟨v, 0, le_rfl, hsingle v z₂ z₄ (fun f ↦ ?_) ?_ ?_⟩
          · rw [hΛ_two f, hz1, hz3]; ring
          · rw [hz1, zero_add] at hlin1; exact hlin1
          · rw [hz1, hz3, zero_mul, mul_zero, zero_add, add_zero] at hlin2; exact hlin2
        · have heta_u : ∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ), etaTest Λ ψ u = 0 := fun ψ ↦ by
            have h := hz1_eta ψ
            rw [hz3, mul_zero, zero_mul, add_zero] at h
            rcases mul_eq_zero.mp h with h1 | hu0
            · exact absurd h1 hz1
            · exact Complex.ofReal_eq_zero.mp hu0
          obtain ⟨-, hz4_0⟩ := hz34_zero_of_both heta_u heta_v
          exact absurd hz4_0 hz4
    · have heta_u : ∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ), etaTest Λ ψ u = 0 := fun ψ ↦ by
        have h := hz3_eta ψ
        rcases mul_eq_zero.mp h with h3 | hu0
        · exact absurd h3 hz3
        · exact Complex.ofReal_eq_zero.mp hu0
      by_cases hz4 : z₄ = 0
      · by_cases hz2 : z₂ = 0
        · refine ⟨u, 0, le_rfl, hsingle u z₁ z₃ (fun f ↦ ?_) ?_ ?_⟩
          · rw [hΛ_two f, hz2, hz4]; ring
          · rw [hz2, add_zero] at hlin1; exact hlin1
          · rw [hz2, hz4, zero_mul, mul_zero, add_zero, add_zero] at hlin2; exact hlin2
        · have heta_v : ∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ), etaTest Λ ψ v = 0 := fun ψ ↦ by
            have h := hz2_eta ψ
            rw [hz4, mul_zero, zero_mul, add_zero] at h
            rcases mul_eq_zero.mp h with h2 | hv0
            · exact absurd h2 hz2
            · exact Complex.ofReal_eq_zero.mp hv0
          obtain ⟨hz3_0, -⟩ := hz34_zero_of_both heta_u heta_v
          exact absurd hz3_0 hz3
      · have heta_v : ∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ), etaTest Λ ψ v = 0 := fun ψ ↦ by
          have h := hz4_eta ψ
          rcases mul_eq_zero.mp h with h4 | hv0
          · exact absurd h4 hz4
          · exact Complex.ofReal_eq_zero.mp hv0
        obtain ⟨hz3_0, -⟩ := hz34_zero_of_both heta_u heta_v
        exact absurd hz3_0 hz3

/-- **Theorem 2 at `z₀ = i`**: if `E ∈ 𝒜` is weakly differentiable at `id` at `UpperHalfPlane.I`
with bounded linear derivative `Λ : C¹₀(ℝ) →L[ℝ] ℂ` and `o(‖φ'‖_∞²)` remainder `R`, then
`Λ = nortonSullivanLinear a α hα UpperHalfPlane.I` for some `a ∈ ℝ` and `α ≥ 0`. -/
theorem linear_at_idweak_at_I {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)} {ε₀ : ℝ}
    {Λ : C1VanishingMap →L[ℝ] ℂ} {R : 𝓓((⊤ : Opens ℝ), ℝ) → ℂ}
    (hE : IsAdmissibleExtension E) (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hE_I : ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)), C1VanishingMap.derivNorm φ < ε₀ →
      ∀ (hf : IsBiLipschitzC1 (fun x ↦ x + φ x)),
        (E ⟨fun x ↦ x + φ x, hf⟩ UpperHalfPlane.I : ℂ) =
          Complex.I + Λ (C1VanishingMap.ofTestFunction φ) + R φ)
    (hR : ∀ c > 0, ∃ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)),
      C1VanishingMap.derivNorm φ < ε → ‖R φ‖ ≤ c * (C1VanishingMap.derivNorm φ) ^ 2) :
    ∃ (a α : ℝ) (hα : 0 ≤ α), Λ = nortonSullivanLinear a α hα UpperHalfPlane.I := by
  obtain ⟨u, v, z₁, z₂, z₃, z₄, hΛ_two, hE_two⟩ :=
    exists_two_point_weights_of_linear_weak_at_I hE hε₀ hE_I hR
  obtain ⟨hlin1, hlin2⟩ := twoPoint_linear_equations_of_linear_weak_at_I hE hε₀ hR
    (fun z φ hφ hf ↦ hE_two z φ hφ hf)
  exact exists_nortonSullivanLinear_at_I_of_two_point hΛ_two hlin1 hlin2
    (var_identity_functional hE hε₀ hE_I hR)

/-- **Theorem 2 (`\label{thm2}`)**: let `E ∈ 𝒜`, `z₀ ∈ ℍ`, `ε₀ ∈ (0, 1)`, and let
`Λ : C¹₀(ℝ) →L[ℝ] ℂ` be a bounded linear functional such that
`E(id + φ)(z₀) = z₀ + Λ(φ) + R(φ)` for all `φ ∈ ℬ_∞(ε₀)` with `|R(φ)| ≤ c ‖φ'‖_∞²` on small
balls `ℬ_∞(ε)`. Then `Λ = ℰ_{a, α}(·)(z₀)` (`nortonSullivanLinear a α hα z₀`) for some `a ∈ ℝ`
and `α ≥ 0`. -/
theorem linear_at_idweak {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)} {z₀ : ℍ} {ε₀ : ℝ}
    {Λ : C1VanishingMap →L[ℝ] ℂ} {R : 𝓓((⊤ : Opens ℝ), ℝ) → ℂ}
    (hE : IsAdmissibleExtension E) (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hE_z₀ : ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)), C1VanishingMap.derivNorm φ < ε₀ →
      ∀ (hf : IsBiLipschitzC1 (fun x ↦ x + φ x)),
        (E ⟨fun x ↦ x + φ x, hf⟩ z₀ : ℂ) =
          (z₀ : ℂ) + Λ (C1VanishingMap.ofTestFunction φ) + R φ)
    (hR : ∀ c > 0, ∃ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)),
      C1VanishingMap.derivNorm φ < ε → ‖R φ‖ ≤ c * (C1VanishingMap.derivNorm φ) ^ 2) :
    ∃ (a α : ℝ) (hα : 0 ≤ α), Λ = nortonSullivanLinear a α hα z₀ := by
  have hweak_I := linear_weak_at_I_of_linear_weak_at_pt hE hε₀
    (fun φ hφ ↦ hE_z₀ φ (isInTestBall_iff.mp hφ) _)
    (fun c hc ↦ by
      obtain ⟨ε, hε, hRε⟩ := hR c hc
      exact ⟨ε, hε, fun φ hφ ↦ hRε φ (isInTestBall_iff.mp hφ)⟩)
  obtain ⟨a, α, hα, hshift⟩ := linear_at_idweak_at_I hE hε₀
    (fun φ hφ hf ↦ by
      have h1 := hweak_I.1 φ (isInTestBall_iff.mpr hφ)
      have hid : idAddTest φ (hφ.trans hε₀.2) = ⟨fun x ↦ x + φ x, hf⟩ := rfl
      rwa [hid] at h1)
    (fun c hc ↦ by
      obtain ⟨ε, hε, hRε⟩ := hweak_I.2 c hc
      exact ⟨ε, hε, fun φ hφ ↦ hRε φ (isInTestBall_iff.mpr hφ)⟩)
  exact ⟨a, α, hα, eq_nortonSullivanLinear_of_shiftCLM_eq hshift⟩

end Step5AndTheorem2

/-! ### 4. Theorem 1 (`\label{thm1}`), Corollary 1 (`\label{cor1}`), and Conjecture 1 -/

section Theorem1AndCorollary1

/-- **Theorem 1 (`\label{thm1}`)**: let `E ∈ 𝒜`. Assume there exist `z₀ ∈ ℍ`, `ε₀ ∈ (0, 1)`, and
an `ℝ`-linear functional `Λ : C^∞_c(ℝ) →ₗ[ℝ] ℂ` such that `E(id + φ)(z₀) = z₀ + Λ(φ)` for all
`φ ∈ ℬ_∞(ε₀)`. Then `E = ℰ_{a, α}` (`nortonSullivanMap a α hα`) for some `a ∈ ℝ` and `α ≥ 0`. -/
theorem linear_at_id {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)} {z₀ : ℍ} {ε₀ : ℝ}
    {Λ : 𝓓((⊤ : Opens ℝ), ℝ) →ₗ[ℝ] ℂ}
    (hE : IsAdmissibleExtension E) (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hE_z₀ : ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)), C1VanishingMap.derivNorm φ < ε₀ →
      ∀ (hf : IsBiLipschitzC1 (fun x ↦ x + φ x)),
        (E ⟨fun x ↦ x + φ x, hf⟩ z₀ : ℂ) = (z₀ : ℂ) + Λ φ) :
    ∃ (a α : ℝ) (hα : 0 ≤ α), E = nortonSullivanMap a α hα := by
  obtain ⟨Λ', hΛ'⟩ := linear_at_I_of_linear_at_pt hE hε₀
    (fun φ hφ ↦ hE_z₀ φ (isInTestBall_iff.mp hφ) _)
  obtain ⟨Λtilde, ⟨_, hΛtilde_ext⟩, _⟩ :=
    exists_unique_c1VanishingCLM_of_linear_at_I hE hε₀ hΛ'
  obtain ⟨a, α, hα, hΛtilde_eq⟩ := linear_at_idweak_at_I hE hε₀ (R := fun _ ↦ 0)
    (fun φ hφ hf ↦ by
      have h1 := hΛtilde_ext (C1VanishingMap.ofTestFunction φ)
        (by simpa only [← C1VanishingMap.derivNorm_def] using hφ)
      have hid : idAddC1 (C1VanishingMap.ofTestFunction φ)
          (by simpa only [← C1VanishingMap.derivNorm_def] using hφ.trans hε₀.2) =
          ⟨fun x ↦ x + φ x, hf⟩ := rfl
      rw [hid] at h1; rw [h1, add_zero])
    (fun c _ ↦ ⟨ε₀ / 2, ⟨half_pos hε₀.1, half_lt_self hε₀.1⟩, fun φ _ ↦ by
      rw [norm_zero]; exact mul_nonneg (by positivity) (sq_nonneg _)⟩)
  refine ⟨a, α, hα, eq_nortonSullivanMap_of_thm2_at_I hE hα
    (isAdmissibleExtension_nortonSullivanMap a α hα) hε₀ fun ψ hψ ↦ ?_⟩
  rw [hΛtilde_ext ψ hψ, hΛtilde_eq]

/-- Restriction of an extension `E : BLip(ℝ) → QC(ℍ)` to `BL₊(ℝ) → Hom(ℍ)`. -/
@[expose] noncomputable def restrictBLPlus (E : BiLipschitzHomeo → QCHomeoUHP) (f : BiLipschitzC1) :
    ℍ ≃ₜ ℍ :=
  (E f.toBiLipschitzHomeo).1

lemma restrictBLPlus_def (E : BiLipschitzHomeo → QCHomeoUHP) (f : BiLipschitzC1) :
    restrictBLPlus E f = (E f.toBiLipschitzHomeo).1 := rfl

@[simp, grind =]
lemma restrictBLPlus_apply (E : BiLipschitzHomeo → QCHomeoUHP) (f : BiLipschitzC1) (z : ℍ) :
    restrictBLPlus E f z = (E f.toBiLipschitzHomeo).1 z := rfl

/-- Any extension `E : BLip(ℝ) → QC(ℍ)` satisfying `(P1)`, `(P2)`, `(P3)` on `BLip(ℝ)` and
compact-uniform sequential continuity `(P4)*` restricts to an admissible extension in `𝒜`. -/
theorem isAdmissibleExtension_restrictBLPlus {E : BiLipschitzHomeo → QCHomeoUHP}
    (hP1 : ∀ (f : BiLipschitzHomeo) (K : Set ℝ), IsCompact K →
      ∀ ε > 0, ∃ δ > 0, ∀ y (hy : y ∈ Set.Ioo 0 δ), ∀ x ∈ K,
        ‖(((E f).1 (uhpPt x y hy.1) : ℍ) : ℂ) - (f x : ℂ)‖ < ε)
    (hP2 : ∀ (a b : ℝ) (ha : 0 < a) (z : ℍ),
      ((E (BiLipschitzHomeo.affine a b ha)).1 z : ℂ) = (a : ℂ) * (z : ℂ) + (b : ℂ))
    (hP3 : ∀ f g : BiLipschitzHomeo, ∀ z : ℍ, (E (f * g)).1 z = (E f).1 ((E g).1 z))
    (hP4star : ∀ (fn : ℕ → BiLipschitzHomeo) (f : BiLipschitzHomeo),
      (∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun n x ↦ fn n x) f atTop K) →
      ∀ z : ℍ, Tendsto (fun n ↦ (E (fn n)).1 z) atTop (𝓝 ((E f).1 z))) :
    IsAdmissibleExtension (restrictBLPlus E) := by
  refine ⟨fun f K hK ε hε ↦ hP1 f.toBiLipschitzHomeo K hK ε hε,
    fun a b ha z ↦ hP2 a b ha z,
    fun f g z ↦ hP3 f.toBiLipschitzHomeo g.toBiLipschitzHomeo z,
    fun fn f hfn z ↦ hP4star (fun n ↦ (fn n).toBiLipschitzHomeo) f.toBiLipschitzHomeo
      (tendstoBLPlus_iff.mp hfn).1 z⟩

/-- **Corollary 1 (`\label{cor1}`, Theorem 1 branch)**: if `E : BLip(ℝ) → QC(ℍ)` satisfies
`(P1)`, `(P2)`, `(P3)`, `(P4)*`, and exact linearity `\eqref{linear_at_id}` at `z₀ ∈ ℍ`, then
the restriction of `E` to `BL₊(ℝ)` equals `ℰ_{a, α}` for some `a ∈ ℝ` and `α ≥ 0`. -/
theorem cor1_blip_qc_linear_at_id {E : BiLipschitzHomeo → QCHomeoUHP} {z₀ : ℍ} {ε₀ : ℝ}
    {Λ : 𝓓((⊤ : Opens ℝ), ℝ) →ₗ[ℝ] ℂ}
    (hP1 : ∀ (f : BiLipschitzHomeo) (K : Set ℝ), IsCompact K →
      ∀ ε > 0, ∃ δ > 0, ∀ y (hy : y ∈ Set.Ioo 0 δ), ∀ x ∈ K,
        ‖(((E f).1 (uhpPt x y hy.1) : ℍ) : ℂ) - (f x : ℂ)‖ < ε)
    (hP2 : ∀ (a b : ℝ) (ha : 0 < a) (z : ℍ),
      ((E (BiLipschitzHomeo.affine a b ha)).1 z : ℂ) = (a : ℂ) * (z : ℂ) + (b : ℂ))
    (hP3 : ∀ f g : BiLipschitzHomeo, ∀ z : ℍ, (E (f * g)).1 z = (E f).1 ((E g).1 z))
    (hP4star : ∀ (fn : ℕ → BiLipschitzHomeo) (f : BiLipschitzHomeo),
      (∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun n x ↦ fn n x) f atTop K) →
      ∀ z : ℍ, Tendsto (fun n ↦ (E (fn n)).1 z) atTop (𝓝 ((E f).1 z)))
    (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hE_z₀ : ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)), C1VanishingMap.derivNorm φ < ε₀ →
      ∀ (hf : IsBiLipschitzC1 (fun x ↦ x + φ x)),
        ((E (⟨fun x ↦ x + φ x, hf⟩ : BiLipschitzC1).toBiLipschitzHomeo).1 z₀ : ℂ) =
          (z₀ : ℂ) + Λ φ) :
    ∃ (a α : ℝ) (hα : 0 ≤ α), restrictBLPlus E = nortonSullivanMap a α hα :=
  linear_at_id (isAdmissibleExtension_restrictBLPlus hP1 hP2 hP3 hP4star) hε₀ hE_z₀

/-- **Corollary 1 (`\label{cor1}`, Theorem 2 branch)**: if `E : BLip(ℝ) → QC(ℍ)` satisfies
`(P1)`, `(P2)`, `(P3)`, `(P4)*`, and weak differentiability `\eqref{linear_at_idweak}` at
`z₀ ∈ ℍ`, then `Λ = ℰ_{a, α}(·)(z₀)` for some `a ∈ ℝ` and `α ≥ 0`. -/
theorem cor1_blip_qc_linear_at_idweak {E : BiLipschitzHomeo → QCHomeoUHP} {z₀ : ℍ} {ε₀ : ℝ}
    {Λ : C1VanishingMap →L[ℝ] ℂ} {R : 𝓓((⊤ : Opens ℝ), ℝ) → ℂ}
    (hP1 : ∀ (f : BiLipschitzHomeo) (K : Set ℝ), IsCompact K →
      ∀ ε > 0, ∃ δ > 0, ∀ y (hy : y ∈ Set.Ioo 0 δ), ∀ x ∈ K,
        ‖(((E f).1 (uhpPt x y hy.1) : ℍ) : ℂ) - (f x : ℂ)‖ < ε)
    (hP2 : ∀ (a b : ℝ) (ha : 0 < a) (z : ℍ),
      ((E (BiLipschitzHomeo.affine a b ha)).1 z : ℂ) = (a : ℂ) * (z : ℂ) + (b : ℂ))
    (hP3 : ∀ f g : BiLipschitzHomeo, ∀ z : ℍ, (E (f * g)).1 z = (E f).1 ((E g).1 z))
    (hP4star : ∀ (fn : ℕ → BiLipschitzHomeo) (f : BiLipschitzHomeo),
      (∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun n x ↦ fn n x) f atTop K) →
      ∀ z : ℍ, Tendsto (fun n ↦ (E (fn n)).1 z) atTop (𝓝 ((E f).1 z)))
    (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hE_z₀ : ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)), C1VanishingMap.derivNorm φ < ε₀ →
      ∀ (hf : IsBiLipschitzC1 (fun x ↦ x + φ x)),
        ((E (⟨fun x ↦ x + φ x, hf⟩ : BiLipschitzC1).toBiLipschitzHomeo).1 z₀ : ℂ) =
          (z₀ : ℂ) + Λ (C1VanishingMap.ofTestFunction φ) + R φ)
    (hR : ∀ c > 0, ∃ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)),
      C1VanishingMap.derivNorm φ < ε → ‖R φ‖ ≤ c * (C1VanishingMap.derivNorm φ) ^ 2) :
    ∃ (a α : ℝ) (hα : 0 ≤ α), Λ = nortonSullivanLinear a α hα z₀ :=
  linear_at_idweak (isAdmissibleExtension_restrictBLPlus hP1 hP2 hP3 hP4star) hε₀ hE_z₀ hR

/-- Conditional consequence of **Conjecture 1 (`\label{conj}`, The Brazilian Dream Problem)**:
assuming `BrazilianDreamConjecture`, any `QC(ℍ)`-valued admissible extension
`E : BL₊(ℝ) → QC(ℍ)` belongs to the `α > 0` orbit `{ℰ_{a, α} : a ∈ ℝ, α > 0}` (where every
member is indeed `QC(ℍ)`-valued by `isQuasiconformalUHP_nortonSullivanMap`, whereas `α = 0` is
excluded by `not_isQuasiconformalUHP_nortonSullivan_zero`). -/
theorem brazilianDreamConjecture_implies_qc_uniqueness
    (hconj : BrazilianDreamConjecture)
    {E : BiLipschitzC1 → QCHomeoUHP}
    (hE : IsAdmissibleExtension (fun f ↦ (E f).1)) :
    ∃ (a α : ℝ) (hα : 0 < α), ∀ f : BiLipschitzC1, (E f).1 = nortonSullivanMap a α hα.le f := by
  obtain ⟨a, α, hα, heq⟩ := hconj E hE
  exact ⟨a, α, hα, fun f ↦ DFunLike.ext _ _ fun z ↦ heq f z⟩

/-! ### 5. Intended-Domain Joint Satisfiability Witnesses -/

/-- Joint satisfiability check for **Theorem 1**: for every `a ∈ ℝ` and `α ≥ 0` (including the
Norton–Sullivan extension `(a, α) = (1, 2)` and the limiting case `α = 0`), the hypotheses of
`linear_at_id` hold jointly on `E := nortonSullivanMap a α hα` at `z₀ = i`. -/
theorem thm1_joint_witness_nortonSullivanMap (a α : ℝ) (hα : 0 ≤ α) :
    let E := nortonSullivanMap a α hα
    let Λ : 𝓓((⊤ : Opens ℝ), ℝ) →ₗ[ℝ] ℂ :=
      (nortonSullivanLinear a α hα UpperHalfPlane.I).toLinearMap.comp
        C1VanishingMap.ofTestFunction
    IsAdmissibleExtension E ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)), C1VanishingMap.derivNorm φ < (1 / 2 : ℝ) →
        ∀ (hf : IsBiLipschitzC1 (fun x ↦ x + φ x)),
          (E ⟨fun x ↦ x + φ x, hf⟩ UpperHalfPlane.I : ℂ) =
            (UpperHalfPlane.I : ℂ) + Λ φ := by
  refine ⟨isAdmissibleExtension_nortonSullivanMap a α hα, ⟨by norm_num, by norm_num⟩,
    fun φ hφ hf ↦ ?_⟩
  have hφ' : ‖(C1VanishingMap.ofTestFunction φ).derivC0‖ < 1 := by
    rw [← C1VanishingMap.derivNorm_def]; linarith
  have hid : (⟨fun x ↦ x + φ x, hf⟩ : BiLipschitzC1) =
      idAddC1 (C1VanishingMap.ofTestFunction φ) hφ' := rfl
  rw [hid, coe_nortonSullivanMap_idAddC1]
  rfl

/-- Joint satisfiability check for **Theorem 2**: for every `a ∈ ℝ` and `α ≥ 0`, the hypotheses of
`linear_at_idweak` hold jointly on `E := nortonSullivanMap a α hα` with
`Λ := nortonSullivanLinear a α hα z₀` and zero remainder `R := 0`. -/
theorem thm2_joint_witness_nortonSullivanMap (a α : ℝ) (hα : 0 ≤ α) (z₀ : ℍ) :
    let E := nortonSullivanMap a α hα
    let Λ := nortonSullivanLinear a α hα z₀
    let R : 𝓓((⊤ : Opens ℝ), ℝ) → ℂ := fun _ ↦ 0
    IsAdmissibleExtension E ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)), C1VanishingMap.derivNorm φ < (1 / 2 : ℝ) →
        ∀ (hf : IsBiLipschitzC1 (fun x ↦ x + φ x)),
          (E ⟨fun x ↦ x + φ x, hf⟩ z₀ : ℂ) =
            (z₀ : ℂ) + Λ (C1VanishingMap.ofTestFunction φ) + R φ) ∧
      (∀ c > 0, ∃ ε ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ), ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)),
        C1VanishingMap.derivNorm φ < ε → ‖R φ‖ ≤ c * (C1VanishingMap.derivNorm φ) ^ 2) := by
  refine ⟨isAdmissibleExtension_nortonSullivanMap a α hα, ⟨by norm_num, by norm_num⟩,
    fun φ hφ hf ↦ ?_, fun c _ ↦ ⟨1 / 4, ⟨by norm_num, by norm_num⟩, fun φ _ ↦ by
      rw [norm_zero]; exact mul_nonneg (by positivity) (sq_nonneg _)⟩⟩
  have hφ' : ‖(C1VanishingMap.ofTestFunction φ).derivC0‖ < 1 := by
    rw [← C1VanishingMap.derivNorm_def]; linarith
  have hid : (⟨fun x ↦ x + φ x, hf⟩ : BiLipschitzC1) =
      idAddC1 (C1VanishingMap.ofTestFunction φ) hφ' := rfl
  rw [hid, coe_nortonSullivanMap_idAddC1, add_zero]

end Theorem1AndCorollary1

end Papers.arxiv_2409_19805
