module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-kun Shao, Nan-jing Huang, Donal
   O'Regan, "Blowup time and blowup rate for a pseudo-parabolic equation with singular
   potential", arXiv:2405.11707, https://arxiv.org/abs/2405.11707. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2405_11707.Functionals

import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Hardy–Sobolev Singular Potential Bound on $H_0^1(\Omega)$

This module proves the Hardy–Sobolev weighted $L^2$ inequality on $H_0^1(\Omega)$ for a bounded
open domain $\Omega \subset \mathbb{R}^n$ ($n > 2$) and singular exponent $s \in [0, 2]$:
$$\int_\Omega \frac{\varphi(x)^2}{\|x\|^s}\,dx \le C_{**} \|\nabla\varphi\|_2^2, \quad
\forall \varphi \in H_0^1(\Omega).$$

## Main declarations

* `Papers.«arxiv-2405.11707».exists_hardySobolevConst`: existence of $C_{**} > 0$ bounding
  $\int_\Omega \|x\|^{-s}\varphi(x)^2\,dx$ by $C_{**}\|\nabla\varphi\|_2^2$ on $H_0^1(\Omega)$.

## Source correspondence

* `main.tex`: Section 2 (`\label{C**}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_11707

open MeasureTheory Set TopologicalSpace Filter
open scoped Distributions ENNReal NNReal InnerProductSpace Topology

section HardySobolev

variable {n : ℕ} {Ω : Opens (Space n)} {s : ℝ}

/-- Hardy inequality on compactly supported smooth test functions in $\mathbb{R}^n$ ($n > 2$):
$\int_{\mathbb{R}^n} \frac{\varphi(x)^2}{\|x\|^2}\,dx \le \left(\frac{2}{n-2}\right)^2
\int_{\mathbb{R}^n} \|\nabla\varphi(x)\|^2\,dx$. -/
private theorem hardy_inequality_testFunction (hn : 2 < n) (phi : 𝓓(Ω, ℝ)) :
    Integrable (fun x : Space n ↦ (‖x‖ ^ (2 : ℝ))⁻¹ * (phi x) ^ 2) volume ∧
      ∫ x : Space n, (‖x‖ ^ (2 : ℝ))⁻¹ * (phi x) ^ 2 ≤
        (2 / ((n : ℝ) - 2)) ^ 2 * ∫ x : Space n, ‖fderiv ℝ (phi : Space n → ℝ) x‖ ^ 2 := by
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (2 : ℝ) < (n : ℝ) := Nat.cast_lt.2 hn
    linarith
  have hreg : ∀ ε : ℝ, 0 < ε →
      ∫ x : Space n, (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * (phi x) ^ 2 ≤
        (2 / ((n : ℝ) - 2)) ^ 2 * ∫ x : Space n, ‖fderiv ℝ (phi : Space n → ℝ) x‖ ^ 2 := by
    intro ε hε
    let w : Space n → ℝ := fun x ↦ (‖x‖ ^ 2 + ε ^ 2)⁻¹
    have hw_pos : ∀ x : Space n, 0 < ‖x‖ ^ 2 + ε ^ 2 := fun x ↦
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
    have hw_smooth : ContDiff ℝ ⊤ w := by
      have hnorm : ContDiff ℝ ⊤ (fun x : Space n ↦ ‖x‖ ^ 2) := contDiff_norm_sq ℝ
      exact (hnorm.add contDiff_const).inv fun x ↦ (hw_pos x).ne'
    have hfw : ∀ x v : Space n, fderiv ℝ w x v = -2 * ⟪x, v⟫_ℝ / (‖x‖ ^ 2 + ε ^ 2) ^ 2 := by
      intro x v
      have hden_diff : DifferentiableAt ℝ (fun y : Space n ↦ ‖y‖ ^ 2 + ε ^ 2) x :=
        (((contDiff_norm_sq (n := 1) ℝ).differentiable one_ne_zero) x).add_const (ε ^ 2)
      have hden_fderiv : fderiv ℝ (fun y : Space n ↦ ‖y‖ ^ 2 + ε ^ 2) x v = 2 * ⟪x, v⟫_ℝ := by
        have heq : (fun y : Space n ↦ ‖y‖ ^ 2 + ε ^ 2) = fun y : Space n ↦ ⟪y, y⟫_ℝ + ε ^ 2 := by
          ext y; rw [real_inner_self_eq_norm_sq]
        rw [heq, fderiv_add_const,
          fderiv_inner_apply (𝕜 := ℝ) (f := fun y : Space n ↦ y) (g := fun y : Space n ↦ y)
            differentiableAt_id differentiableAt_id]
        simp only [fderiv_fun_id, ContinuousLinearMap.id_apply]
        rw [real_inner_comm]
        ring
      have hinv := congrArg (fun L : Space n →L[ℝ] ℝ ↦ L v)
        (fderiv_comp x (differentiableAt_inv (hw_pos x).ne') hden_diff)
      change fderiv ℝ (Inv.inv ∘ fun y : Space n ↦ ‖y‖ ^ 2 + ε ^ 2) x v = _
      rw [hinv, fderiv_inv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul, hden_fderiv]
      ring
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    have hcoord_cd : ∀ i : Fin n, ContDiff ℝ 1 (fun y : Space n ↦ y i) := by
      intro i
      let L : Space n →L[ℝ] ℝ := PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin n ↦ ℝ) i
      exact L.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
    have hprod_cd : ∀ i : Fin n, ContDiff ℝ 1 (fun y : Space n ↦ w y * (phi y) ^ 2 * y i) :=
      fun i ↦ ((hw_smooth.of_le le_top).mul
        ((phi.contDiff.pow 2).of_le (WithTop.coe_le_coe.2 le_top))).mul (hcoord_cd i)
    have hibp : ∀ i : Fin n,
        ∫ x : Space n, fderiv ℝ (fun y : Space n ↦ w y * (phi y) ^ 2 * y i) x (b i) = 0 := by
      intro i
      refine TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hprod_cd i) ?_ (b i)
      refine phi.hasCompactSupport.mono fun x hx ↦ ?_
      simp only [Function.mem_support] at hx ⊢
      contrapose hx
      simp [hx]
    have hint_term : ∀ i : Fin n,
        Integrable
          (fun x : Space n ↦ fderiv ℝ (fun y : Space n ↦ w y * (phi y) ^ 2 * y i) x (b i)) := by
      intro i
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · exact ((hprod_cd i).continuous_fderiv one_ne_zero).clm_apply continuous_const
      · have hsupp : HasCompactSupport (fun y : Space n ↦ w y * (phi y) ^ 2 * y i) :=
          phi.hasCompactSupport.mono fun x hx ↦ by
            simp only [Function.mem_support] at hx ⊢; contrapose hx; simp [hx]
        exact hsupp.fderiv_apply (𝕜 := ℝ) (b i)
    have hsum_zero :
        ∫ x : Space n, ∑ i : Fin n,
          fderiv ℝ (fun y : Space n ↦ w y * (phi y) ^ 2 * y i) x (b i) = 0 := by
      have hgen : ∀ s : Finset (Fin n),
          Integrable (fun x : Space n ↦ ∑ i ∈ s,
            fderiv ℝ (fun y : Space n ↦ w y * (phi y) ^ 2 * y i) x (b i)) ∧
          ∫ x : Space n, ∑ i ∈ s,
            fderiv ℝ (fun y : Space n ↦ w y * (phi y) ^ 2 * y i) x (b i) = 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact ⟨(hint_term a).add ih.1,
            by rw [integral_add (hint_term a) ih.1, hibp a, ih.2, add_zero]⟩
      exact (hgen Finset.univ).2
    have hdiv : ∀ x : Space n,
        (∑ i : Fin n, fderiv ℝ (fun y : Space n ↦ w y * (phi y) ^ 2 * y i) x (b i)) =
          (((n : ℝ) - 2) * ‖x‖ ^ 2 + (n : ℝ) * ε ^ 2) / (‖x‖ ^ 2 + ε ^ 2) ^ 2 * (phi x) ^ 2 +
            2 * phi x * w x * fderiv ℝ (phi : Space n → ℝ) x x := by
      intro x
      have hw_diff : DifferentiableAt ℝ w x := (hw_smooth.differentiable (by simp)) x
      have hphi_diff : DifferentiableAt ℝ (phi : Space n → ℝ) x :=
        (phi.contDiff.differentiable (by simp)) x
      have hprod_diff : DifferentiableAt ℝ (fun y : Space n ↦ w y * (phi y) ^ 2) x :=
        hw_diff.mul (hphi_diff.pow 2)
      have hterm : ∀ i : Fin n,
          fderiv ℝ (fun y : Space n ↦ w y * (phi y) ^ 2 * y i) x (b i) =
            (fderiv ℝ w x (b i) * (phi x) ^ 2 +
              w x * (2 * phi x * fderiv ℝ (phi : Space n → ℝ) x (b i))) * x i +
              w x * (phi x) ^ 2 * 1 := by
        intro i
        have hcoord_diff : DifferentiableAt ℝ (fun y : Space n ↦ y i) x :=
          ((hcoord_cd i).differentiable (by simp)) x
        have h1 := congrArg (fun L : Space n →L[ℝ] ℝ ↦ L (b i))
          (fderiv_mul hprod_diff hcoord_diff)
        have h2 := congrArg (fun L : Space n →L[ℝ] ℝ ↦ L (b i))
          (fderiv_mul hw_diff (hphi_diff.pow 2))
        have h3 := congrArg (fun L : Space n →L[ℝ] ℝ ↦ L (b i))
          (hphi_diff.hasFDerivAt.pow 2).fderiv
        have hcoord_val : fderiv ℝ (fun y : Space n ↦ y i) x (b i) = 1 := by
          let L : Space n →L[ℝ] ℝ := PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin n ↦ ℝ) i
          change fderiv ℝ L x (b i) = 1
          rw [ContinuousLinearMap.fderiv]
          simp [L, b, EuclideanSpace.basisFun_apply]
        simp only [add_apply, smul_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one] at h1 h2 h3
        have h1' : (fderiv ℝ (fun y : Space n ↦ w y * phi y ^ 2 * y i) x) (b i) =
            w x * phi x ^ 2 * (fderiv ℝ (fun y : Space n ↦ y i) x) (b i) +
              x i * (fderiv ℝ (fun y : Space n ↦ w y * phi y ^ 2) x) (b i) := h1
        have h2' : (fderiv ℝ (fun y : Space n ↦ w y * phi y ^ 2) x) (b i) =
            w x * (fderiv ℝ (fun y : Space n ↦ phi y ^ 2) x) (b i) +
              phi x ^ 2 * (fderiv ℝ w x) (b i) := h2
        rw [h1', hcoord_val, h2', h3]
        ring
      simp_rw [hterm, hfw, b, EuclideanSpace.basisFun_apply]
      have hinner_bi : ∀ i : Fin n, ⟪x, EuclideanSpace.single i 1⟫_ℝ = x i := by
        intro i
        rw [EuclideanSpace.inner_single_right]
        simp
      have hsum_sq : ∑ i : Fin n, x i * x i = ‖x‖ ^ 2 := by
        simp_rw [← sq]
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
      have hsum_df : ∑ i : Fin n, fderiv ℝ (phi : Space n → ℝ) x (EuclideanSpace.single i 1) * x i =
          fderiv ℝ (phi : Space n → ℝ) x x := by
        have hx_decomp : x = ∑ i : Fin n, x i • EuclideanSpace.single i (1 : ℝ) := by
          ext j
          simp [Finset.sum_apply, Pi.smul_apply, EuclideanSpace.single, Pi.single_apply]
        calc ∑ i : Fin n, fderiv ℝ (phi : Space n → ℝ) x (EuclideanSpace.single i 1) * x i
            = ∑ i : Fin n, fderiv ℝ (phi : Space n → ℝ) x (x i • EuclideanSpace.single i 1) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_smul, smul_eq_mul, mul_comm]
          _ = fderiv ℝ (phi : Space n → ℝ) x (∑ i : Fin n, x i • EuclideanSpace.single i 1) :=
              (map_sum _ _ _).symm
          _ = fderiv ℝ (phi : Space n → ℝ) x x := congrArg _ hx_decomp.symm
      simp_rw [hinner_bi]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hsplit1 : (∑ i : Fin n, (-2 * x i / (‖x‖ ^ 2 + ε ^ 2) ^ 2 * (phi x) ^ 2 +
          w x * (2 * phi x * fderiv ℝ (phi : Space n → ℝ) x (EuclideanSpace.single i 1))) * x i) =
          (-2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 * (phi x) ^ 2) * (∑ i : Fin n, x i * x i) +
            2 * phi x * w x * (∑ i : Fin n,
              fderiv ℝ (phi : Space n → ℝ) x (EuclideanSpace.single i 1) * x i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hsplit1, hsum_sq, hsum_df]
      dsimp [w]
      have hne : ‖x‖ ^ 2 + ε ^ 2 ≠ 0 := (hw_pos x).ne'
      field_simp
      ring
    simp_rw [hdiv] at hsum_zero
    let A : ℝ := ∫ x : Space n, (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * (phi x) ^ 2
    let B : ℝ := ∫ x : Space n, ‖fderiv ℝ (phi : Space n → ℝ) x‖ ^ 2
    have hA_nonneg : 0 ≤ A := integral_nonneg fun x ↦ by positivity
    have hB_nonneg : 0 ≤ B := integral_nonneg fun x ↦ by positivity
    have hsuppA : HasCompactSupport (fun x : Space n ↦
        (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * (phi x) ^ 2) :=
      phi.hasCompactSupport.mono fun x hx ↦ by
        simp only [Function.mem_support] at hx ⊢; contrapose hx; simp [hx]
    have hintA : Integrable (fun x : Space n ↦
        (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * (phi x) ^ 2) :=
      Continuous.integrable_of_hasCompactSupport
        ((((continuous_norm.pow 2).div
          (((continuous_norm.pow 2).add continuous_const).pow 2)
          fun x ↦ (pow_pos (hw_pos x) 2).ne')).mul (phi.continuous.pow 2)) hsuppA
    have hintB : Integrable (fun x : Space n ↦ ‖fderiv ℝ (phi : Space n → ℝ) x‖ ^ 2) :=
      ((phi.contDiff.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport
        (((phi.hasCompactSupport.fderiv ℝ).norm).mono fun x hx ↦ by
          simp only [Function.mem_support] at hx ⊢; contrapose hx; simp [hx])
    have hintCross : Integrable (fun x : Space n ↦
        2 * phi x * w x * fderiv ℝ (phi : Space n → ℝ) x x) := by
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · exact (((continuous_const.mul phi.continuous).mul (hw_smooth.continuous)).mul
          ((phi.contDiff.continuous_fderiv (by simp)).clm_apply continuous_id))
      · exact phi.hasCompactSupport.mono fun x hx ↦ by
          simp only [Function.mem_support] at hx ⊢; contrapose hx; simp [hx]
    have hintFirst : Integrable (fun x : Space n ↦
        (((n : ℝ) - 2) * ‖x‖ ^ 2 + (n : ℝ) * ε ^ 2) / (‖x‖ ^ 2 + ε ^ 2) ^ 2 * (phi x) ^ 2) := by
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · exact (((continuous_const.mul (continuous_norm.pow 2)).add continuous_const).div
          (((continuous_norm.pow 2).add continuous_const).pow 2)
          fun x ↦ (pow_pos (hw_pos x) 2).ne').mul (phi.continuous.pow 2)
      · exact phi.hasCompactSupport.mono fun x hx ↦ by
          simp only [Function.mem_support] at hx ⊢; contrapose hx; simp [hx]
    rw [integral_add hintFirst hintCross] at hsum_zero
    have hlow1 : ((n : ℝ) - 2) * A ≤ ∫ x : Space n,
        (((n : ℝ) - 2) * ‖x‖ ^ 2 + (n : ℝ) * ε ^ 2) / (‖x‖ ^ 2 + ε ^ 2) ^ 2 * (phi x) ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono (hintA.const_mul _) hintFirst fun x ↦ ?_
      have h1 : ((n : ℝ) - 2) * ‖x‖ ^ 2 ≤ ((n : ℝ) - 2) * ‖x‖ ^ 2 + (n : ℝ) * ε ^ 2 := by
        have hpos_term : 0 ≤ (n : ℝ) * ε ^ 2 := by positivity
        linarith
      calc ((n : ℝ) - 2) * ((‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * (phi x) ^ 2)
          = (((n : ℝ) - 2) * ‖x‖ ^ 2) / (‖x‖ ^ 2 + ε ^ 2) ^ 2 * (phi x) ^ 2 := by ring
        _ ≤ (((n : ℝ) - 2) * ‖x‖ ^ 2 + (n : ℝ) * ε ^ 2) / (‖x‖ ^ 2 + ε ^ 2) ^ 2 * (phi x) ^ 2 := by
            gcongr
    change A ≤ (2 / ((n : ℝ) - 2)) ^ 2 * B
    rcases eq_or_lt_of_le hA_nonneg with hA0 | hA_pos
    · rw [← hA0]; positivity
    · have hsqrtA_pos : 0 < Real.sqrt A := Real.sqrt_pos.2 hA_pos
      have hcs : -(∫ x : Space n, 2 * phi x * w x * fderiv ℝ (phi : Space n → ℝ) x x) ≤
          2 * Real.sqrt A * Real.sqrt B := by
        let f1 : Space n → ℝ := fun x ↦ (‖x‖ / (‖x‖ ^ 2 + ε ^ 2)) * |phi x|
        let f2 : Space n → ℝ := fun x ↦ ‖fderiv ℝ (phi : Space n → ℝ) x‖
        have hf1_sq : ∀ x, f1 x ^ 2 = (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * (phi x) ^ 2 := by
          intro x; dsimp [f1]; rw [mul_pow, div_pow, sq_abs]
        have hf2_sq : ∀ x, f2 x ^ 2 = ‖fderiv ℝ (phi : Space n → ℝ) x‖ ^ 2 := fun _ ↦ rfl
        have hpt : ∀ x, -(2 * phi x * w x * fderiv ℝ (phi : Space n → ℝ) x x) ≤
            2 * (f1 x * f2 x) := fun x ↦ by
          have hle1 : -(2 * phi x * w x * fderiv ℝ (phi : Space n → ℝ) x x) ≤
              |2 * phi x * w x * fderiv ℝ (phi : Space n → ℝ) x x| := neg_le_abs _
          have hle2 : |fderiv ℝ (phi : Space n → ℝ) x x| ≤
              ‖fderiv ℝ (phi : Space n → ℝ) x‖ * ‖x‖ :=
            (fderiv ℝ (phi : Space n → ℝ) x).le_opNorm x
          calc -(2 * phi x * w x * fderiv ℝ (phi : Space n → ℝ) x x)
              ≤ |2 * phi x * w x * fderiv ℝ (phi : Space n → ℝ) x x| := hle1
            _ = 2 * |phi x| * (‖x‖ ^ 2 + ε ^ 2)⁻¹ * |fderiv ℝ (phi : Space n → ℝ) x x| := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
                  abs_of_pos (inv_pos.2 (hw_pos x))]
            _ ≤ 2 * |phi x| * (‖x‖ ^ 2 + ε ^ 2)⁻¹ *
                (‖fderiv ℝ (phi : Space n → ℝ) x‖ * ‖x‖) := by gcongr
            _ = 2 * (f1 x * f2 x) := by dsimp [f1, f2, div_eq_mul_inv]; ring
        have hint_f1sq : Integrable (fun x ↦ f1 x ^ 2) := by
          simpa only [hf1_sq] using hintA
        have hint_f2sq : Integrable (fun x ↦ f2 x ^ 2) := hintB
        rcases eq_or_lt_of_le hB_nonneg with hB0 | hB_pos
        · have hae_f2 : (fun x ↦ f2 x ^ 2) =ᵐ[volume] 0 :=
            (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hint_f2sq).1 hB0.symm
          have hae_le : (fun x ↦ -(2 * phi x * w x * fderiv ℝ (phi : Space n → ℝ) x x)) ≤ᵐ[volume]
              fun _ ↦ (0 : ℝ) := by
            filter_upwards [hae_f2] with x hx
            simp only [Pi.zero_apply] at hx
            have hf2_0 : f2 x = 0 := sq_eq_zero_iff.1 hx
            linarith [hpt x, show 2 * (f1 x * f2 x) = 0 by simp [hf2_0]]
          calc -(∫ x : Space n, 2 * phi x * w x * fderiv ℝ (phi : Space n → ℝ) x x)
              = ∫ x : Space n, -(2 * phi x * w x * fderiv ℝ (phi : Space n → ℝ) x x) :=
                  (integral_neg _).symm
            _ ≤ ∫ _ : Space n, (0 : ℝ) :=
                integral_mono_ae hintCross.neg (integrable_zero _ _ _) hae_le
            _ = 0 := integral_zero _ _
            _ = 2 * Real.sqrt A * Real.sqrt B := by simp [← hB0]
        · have hsqrtB_pos : 0 < Real.sqrt B := Real.sqrt_pos.2 hB_pos
          let c : ℝ := Real.sqrt A / Real.sqrt B
          have hc_pos : 0 < c := div_pos hsqrtA_pos hsqrtB_pos
          have hint_amgm : Integrable (fun x ↦ c⁻¹ * f1 x ^ 2 + c * f2 x ^ 2) :=
            (hint_f1sq.const_mul _).add (hint_f2sq.const_mul _)
          have hpt_amgm : ∀ x, -(2 * phi x * w x * fderiv ℝ (phi : Space n → ℝ) x x) ≤
              c⁻¹ * f1 x ^ 2 + c * f2 x ^ 2 := fun x ↦ by
            have hsq : 0 ≤ (f1 x - c * f2 x) ^ 2 := sq_nonneg _
            have hmul : c * (2 * (f1 x * f2 x)) ≤ c * (c⁻¹ * f1 x ^ 2 + c * f2 x ^ 2) := by
              rw [mul_add, mul_inv_cancel_left₀ hc_pos.ne']
              nlinarith
            exact (hpt x).trans (le_of_mul_le_mul_left hmul hc_pos)
          calc -(∫ x : Space n, 2 * phi x * w x * fderiv ℝ (phi : Space n → ℝ) x x)
              = ∫ x : Space n, -(2 * phi x * w x * fderiv ℝ (phi : Space n → ℝ) x x) :=
                  (integral_neg _).symm
            _ ≤ ∫ x : Space n, (c⁻¹ * f1 x ^ 2 + c * f2 x ^ 2) :=
                  integral_mono hintCross.neg hint_amgm hpt_amgm
            _ = c⁻¹ * A + c * B := by
                  rw [integral_add (hint_f1sq.const_mul _) (hint_f2sq.const_mul _),
                    integral_const_mul, integral_const_mul]
                  have hA_eq1 : ∫ x, f1 x ^ 2 = A := by simp only [hf1_sq]; rfl
                  have hB_eq1 : ∫ x, f2 x ^ 2 = B := rfl
                  rw [hA_eq1, hB_eq1]
            _ = 2 * Real.sqrt A * Real.sqrt B := by
                  dsimp [c]
                  rw [inv_div]
                  field_simp [hsqrtA_pos.ne', hsqrtB_pos.ne']
                  rw [Real.sq_sqrt hA_nonneg, Real.sq_sqrt hB_nonneg]
                  ring
      have hAB : ((n : ℝ) - 2) * A ≤ 2 * Real.sqrt A * Real.sqrt B := by linarith
      have hA_eq : A = Real.sqrt A * Real.sqrt A := (Real.mul_self_sqrt hA_nonneg).symm
      rw [hA_eq] at hAB
      have h1 : ((n : ℝ) - 2) * Real.sqrt A ≤ 2 * Real.sqrt B := by nlinarith
      have h2 : Real.sqrt A ≤ 2 / ((n : ℝ) - 2) * Real.sqrt B := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hn2]; linarith
      calc A = Real.sqrt A ^ 2 := (Real.sq_sqrt hA_nonneg).symm
        _ ≤ (2 / ((n : ℝ) - 2) * Real.sqrt B) ^ 2 := by gcongr
        _ = (2 / ((n : ℝ) - 2)) ^ 2 * B := by rw [mul_pow, Real.sq_sqrt hB_nonneg]
  let f : ℕ → Space n → ℝ≥0∞ := fun k x ↦
    ENNReal.ofReal ((‖x‖ ^ 2 / (‖x‖ ^ 2 + ((k : ℝ) + 1)⁻¹ ^ 2) ^ 2) * (phi x) ^ 2)
  let g : Space n → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((‖x‖ ^ (2 : ℝ))⁻¹ * (phi x) ^ 2)
  have hf_meas : ∀ k, Measurable (f k) := by
    intro k
    have hε : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have hpos : ∀ x : Space n, 0 < (‖x‖ ^ 2 + ((k : ℝ) + 1)⁻¹ ^ 2) ^ 2 := fun x ↦
      pow_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)) 2
    have hcont : Continuous
        (fun x : Space n ↦ (‖x‖ ^ 2 / (‖x‖ ^ 2 + ((k : ℝ) + 1)⁻¹ ^ 2) ^ 2) * (phi x) ^ 2) :=
      (((continuous_norm.pow 2).div
        (((continuous_norm.pow 2).add continuous_const).pow 2)
        fun x ↦ (hpos x).ne').mul (phi.continuous.pow 2))
    exact ENNReal.continuous_ofReal.measurable.comp hcont.measurable
  have hf_mono : Monotone f := by
    intro a b hab x
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rcases eq_or_ne ‖x‖ 0 with hx0 | hx_ne
    · simp [hx0]
    · have hb_pos : 0 < (b : ℝ) + 1 := by positivity
      have ha_pos : 0 < (a : ℝ) + 1 := by positivity
      have hinv : ((b : ℝ) + 1)⁻¹ ≤ ((a : ℝ) + 1)⁻¹ :=
        inv_anti₀ ha_pos (by exact_mod_cast Nat.add_le_add_right hab 1)
      have hsq : ((b : ℝ) + 1)⁻¹ ^ 2 ≤ ((a : ℝ) + 1)⁻¹ ^ 2 := by gcongr
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr)
  have hf_tendsto : ∀ x, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x)) := by
    intro x
    rcases eq_or_ne ‖x‖ 0 with hx0 | hx_ne
    · have hx : x = 0 := norm_eq_zero.1 hx0
      simp [f, g, hx]
    · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx_ne)
      refine ENNReal.tendsto_ofReal ?_
      have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 0) := by
        have h0 := (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).pow 2
        simpa using h0
      have h2 : Tendsto (fun k : ℕ ↦ (‖x‖ ^ 2 + ((k : ℝ) + 1)⁻¹ ^ 2) ^ 2) atTop
          (𝓝 ((‖x‖ ^ 2 + 0) ^ 2)) :=
        ((tendsto_const_nhds (x := ‖x‖ ^ 2)).add h1).pow 2
      have h3 :=
        ((tendsto_const_nhds (x := ‖x‖ ^ 2)).div h2 (by positivity)).mul_const ((phi x) ^ 2)
      convert h3 using 2
      rw [add_zero, Real.rpow_two]
      field_simp
  have hlim : Tendsto (fun k ↦ ∫⁻ x, f k x) atTop (𝓝 (∫⁻ x, g x)) :=
    lintegral_tendsto_of_tendsto_of_monotone (fun k ↦ (hf_meas k).aemeasurable)
      (Eventually.of_forall fun x a b hab ↦ hf_mono hab x)
      (Eventually.of_forall hf_tendsto)
  let RHS : ℝ := (2 / ((n : ℝ) - 2)) ^ 2 * ∫ x : Space n, ‖fderiv ℝ (phi : Space n → ℝ) x‖ ^ 2
  have hlint_le : ∀ k, ∫⁻ x, f k x ≤ ENNReal.ofReal RHS := by
    intro k
    have hε : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have hpos : ∀ x : Space n, 0 < (‖x‖ ^ 2 + ((k : ℝ) + 1)⁻¹ ^ 2) ^ 2 := fun x ↦
      pow_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)) 2
    have hint_k : Integrable (fun x : Space n ↦
        (‖x‖ ^ 2 / (‖x‖ ^ 2 + ((k : ℝ) + 1)⁻¹ ^ 2) ^ 2) * (phi x) ^ 2) :=
      Continuous.integrable_of_hasCompactSupport
        ((((continuous_norm.pow 2).div
          (((continuous_norm.pow 2).add continuous_const).pow 2)
          fun x ↦ (hpos x).ne')).mul (phi.continuous.pow 2))
        (phi.hasCompactSupport.mono fun x hx ↦ by
          simp only [Function.mem_support] at hx ⊢; contrapose hx; simp [hx])
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k (Eventually.of_forall fun x ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal (hreg _ hε)
  have hg_le : ∫⁻ x, g x ≤ ENNReal.ofReal RHS := le_of_tendsto' hlim hlint_le
  have hg_meas : AEMeasurable (fun x : Space n ↦ (‖x‖ ^ (2 : ℝ))⁻¹ * (phi x) ^ 2) volume :=
    ((continuous_norm.rpow_const fun _ ↦ Or.inr zero_le_two).measurable.inv.aemeasurable.mul
      (phi.continuous.pow 2).aemeasurable)
  have hg_int : Integrable (fun x : Space n ↦ (‖x‖ ^ (2 : ℝ))⁻¹ * (phi x) ^ 2) volume := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    have heq : (fun x : Space n ↦ ‖(‖x‖ ^ (2 : ℝ))⁻¹ * (phi x) ^ 2‖ₑ) = g := by
      ext x
      rw [Real.eNorm_eq_ofReal (by positivity)]
    change ∫⁻ x, ‖(‖x‖ ^ (2 : ℝ))⁻¹ * (phi x) ^ 2‖ₑ < ∞
    rw [heq]
    exact lt_of_le_of_lt hg_le ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall fun x ↦ by positivity)]
    at hg_le
  exact ⟨hg_int, (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hg_le⟩

private lemma hardy_weight_le (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (x : Space n) :
    (‖x‖ ^ s)⁻¹ ≤ (‖x‖ ^ (2 : ℝ))⁻¹ + 1 := by
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
  · rw [← hx0]
    rcases eq_or_lt_of_le hs0 with hs_eq | hs_pos
    · simp [← hs_eq]
    · simp [Real.zero_rpow hs_pos.ne']
  · rcases le_or_gt ‖x‖ 1 with hx_le1 | hx_gt1
    · have hrpow : ‖x‖ ^ (2 : ℝ) ≤ ‖x‖ ^ s :=
        Real.rpow_le_rpow_of_exponent_ge hx_pos hx_le1 hs2
      have hinv : (‖x‖ ^ s)⁻¹ ≤ (‖x‖ ^ (2 : ℝ))⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos hx_pos 2) hrpow
      linarith
    · have hrpow : (1 : ℝ) ≤ ‖x‖ ^ s := Real.one_le_rpow hx_gt1.le hs0
      have hinv : (‖x‖ ^ s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hrpow
      have hnonneg : 0 ≤ (‖x‖ ^ (2 : ℝ))⁻¹ := by positivity
      linarith

private lemma isClosed_hardySobolevSet (hs0 : 0 ≤ s) (C_ss : ℝ) :
    IsClosed {u : TauCeti.W1p volume Ω 2 |
      ∫⁻ x in Ω, ENNReal.ofReal ((‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value u x) ^ 2) ≤
        ENNReal.ofReal (C_ss * ‖TauCeti.W1p.gradient u‖ ^ 2)} := by
  refine isSeqClosed_iff_isClosed.1 fun u v hu huv ↦ ?_
  have hval : Tendsto (fun k ↦ TauCeti.W1p.value (u k)) atTop (𝓝 (TauCeti.W1p.value v)) := by
    simpa only [TauCeti.W1p.valueL_apply, Function.comp_def] using
      ((map_continuous (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2))).tendsto v).comp
        huv
  have hgrad : Tendsto (fun k ↦ TauCeti.W1p.gradient (u k)) atTop
      (𝓝 (TauCeti.W1p.gradient v)) := by
    simpa only [TauCeti.W1p.gradientL_apply, Function.comp_def] using
      ((map_continuous (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))).tendsto
        v).comp huv
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hval).exists_seq_tendsto_ae
  let fn : ℕ → Space n → ℝ≥0∞ := fun k x ↦
    ENNReal.ofReal ((‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value (u (ns k)) x) ^ 2)
  let f : Space n → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value v x) ^ 2)
  have hfn_meas : ∀ k, AEMeasurable (fn k) (volume.restrict Ω) := fun k ↦
    (((continuous_norm.rpow_const fun _ ↦ Or.inr hs0).measurable.inv.aemeasurable.mul
      ((Lp.aestronglyMeasurable _).pow 2).aemeasurable)).ennreal_ofReal
  have hae_lim : ∀ᵐ x ∂volume.restrict Ω, f x ≤ atTop.liminf fun k ↦ fn k x := by
    filter_upwards [hae] with x hx
    have ht : Tendsto (fun k ↦ fn k x) atTop (𝓝 (f x)) :=
      ENNReal.tendsto_ofReal (tendsto_const_nhds.mul (hx.pow 2))
    exact ht.liminf_eq.ge
  have hfatou : ∫⁻ x in Ω, f x ≤ atTop.liminf fun k ↦ ∫⁻ x in Ω, fn k x :=
    (lintegral_mono_ae hae_lim).trans (lintegral_liminf_le' hfn_meas)
  have hrhs : Tendsto (fun k ↦ ENNReal.ofReal (C_ss * ‖TauCeti.W1p.gradient (u (ns k))‖ ^ 2))
      atTop (𝓝 (ENNReal.ofReal (C_ss * ‖TauCeti.W1p.gradient v‖ ^ 2))) :=
    ENNReal.tendsto_ofReal
      (tendsto_const_nhds.mul (((hgrad.comp hns.tendsto_atTop).norm).pow 2))
  have hbound : atTop.liminf (fun k ↦ ∫⁻ x in Ω, fn k x) ≤
      ENNReal.ofReal (C_ss * ‖TauCeti.W1p.gradient v‖ ^ 2) :=
    (liminf_le_liminf (Eventually.of_forall fun k ↦ hu (ns k))).trans_eq hrhs.liminf_eq
  exact hfatou.trans hbound

private lemma mem_hardySobolevSet_ofTestFunction (hn : 2 < n) {R : ℝ}
    (hΩR : (Ω : Set (Space n)) ⊆ Metric.ball (0 : Space n) R)
    (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (phi : 𝓓(Ω, ℝ)) :
    ∫⁻ x in Ω,
        ENNReal.ofReal
          ((‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 phi) x) ^ 2) ≤
      ENNReal.ofReal (((2 / ((n : ℝ) - 2)) ^ 2 + (2 * R) ^ 2) *
        ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 phi)‖ ^ 2) := by
  cases n with
  | zero => omega
  | succ m =>
    let u₀ : H10 Ω :=
      ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 2 phi,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (mu := volume) (Omega := Ω) (p := 2) phi⟩
    set u : TauCeti.W1p volume Ω 2 := (u₀ : TauCeti.W1p volume Ω 2)
    have hu_ae : TauCeti.W1p.value u =ᵐ[volume.restrict Ω] phi :=
      TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) phi
    obtain ⟨hint2, hhardy2⟩ := hardy_inequality_testFunction hn phi
    have hgrad_sq : ‖TauCeti.W1p.gradient u‖ ^ 2 =
        ∫ x : Space (m + 1), ‖fderiv ℝ (phi : Space (m + 1) → ℝ) x‖ ^ 2 := by
      rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
      have hae_g : ∀ᵐ x ∂volume.restrict Ω,
          ‖TauCeti.W1p.gradient u x‖ ^ 2 = ‖fderiv ℝ (phi : Space (m + 1) → ℝ) x‖ ^ 2 := by
        have hg :=
          TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) (2 : ℝ≥0∞) phi
        have hgu : TauCeti.W1p.gradient u = TauCeti.gradientTestFunctionLp (mu := volume) 2 phi :=
          TauCeti.W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) phi
        rw [hgu]
        filter_upwards [hg] with x hx
        rw [hx, TauCeti.norm_gradient_eq_norm_fderiv]
      rw [integral_congr_ae hae_g, ← integral_indicator Ω.isOpen.measurableSet]
      congr 1
      ext x
      by_cases hx : x ∈ (Ω : Set (Space (m + 1)))
      · simp [hx]
      · simp only [Set.indicator_of_notMem hx]
        have hx_tsupp : x ∉ tsupport (phi : Space (m + 1) → ℝ) :=
          fun h ↦ hx (phi.tsupport_subset h)
        have hphi0 : (phi : Space (m + 1) → ℝ) =ᶠ[𝓝 x] 0 :=
          notMem_tsupport_iff_eventuallyEq.1 hx_tsupp
        rw [hphi0.fderiv_eq]
        simp
    have hval_sq : ∫ x in Ω, (phi x) ^ 2 = ‖TauCeti.W1p.value u‖ ^ 2 := by
      rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
      refine integral_congr_ae ?_
      filter_upwards [hu_ae] with x hx
      rw [hx]
    have hpoinc : ‖TauCeti.W1p.value u‖ ^ 2 ≤ (2 * R) ^ 2 * ‖TauCeti.W1p.gradient u‖ ^ 2 := by
      have hp1 := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hΩR u₀.property
      change ‖TauCeti.W1p.value u‖ ≤ 2 * R * ‖TauCeti.W1p.gradient u‖ at hp1
      calc ‖TauCeti.W1p.value u‖ ^ 2
          ≤ (2 * R * ‖TauCeti.W1p.gradient u‖) ^ 2 := by gcongr
        _ = (2 * R) ^ 2 * ‖TauCeti.W1p.gradient u‖ ^ 2 := by ring
    have hsupp_sq : HasCompactSupport (fun x : Space (m + 1) ↦ (phi x) ^ 2) :=
      phi.hasCompactSupport.mono fun x hx ↦ by
        simp only [Function.mem_support] at hx ⊢; contrapose hx; simp [hx]
    have hint_phi2 : IntegrableOn (fun x : Space (m + 1) ↦ (phi x) ^ 2) Ω volume :=
      ((phi.continuous.pow 2).integrable_of_hasCompactSupport hsupp_sq).integrableOn
    have hint_dom : IntegrableOn (fun x : Space (m + 1) ↦ ((‖x‖ ^ (2 : ℝ))⁻¹ + 1) * (phi x) ^ 2)
        Ω volume := by
      have heq : (fun x : Space (m + 1) ↦ ((‖x‖ ^ (2 : ℝ))⁻¹ + 1) * (phi x) ^ 2) =
          fun x ↦ (‖x‖ ^ (2 : ℝ))⁻¹ * (phi x) ^ 2 + (phi x) ^ 2 := by
        ext x; ring
      rw [heq]
      exact hint2.integrableOn.add hint_phi2
    have hint_s : IntegrableOn (fun x : Space (m + 1) ↦ (‖x‖ ^ s)⁻¹ * (phi x) ^ 2) Ω volume := by
      refine hint_dom.mono'
        (((continuous_norm.rpow_const fun _ ↦ Or.inr hs0).measurable.inv.aemeasurable.mul
          (phi.continuous.pow 2).aemeasurable)).aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (hardy_weight_le hs0 hs2 x) (sq_nonneg _)
    have hint_s_u : IntegrableOn (fun x : Space (m + 1) ↦ (‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value u x) ^ 2)
        Ω volume := by
      refine hint_s.congr_fun_ae ?_
      filter_upwards [hu_ae] with x hx
      rw [hx]
    have hset_le_whole : ∫ x in Ω, (‖x‖ ^ (2 : ℝ))⁻¹ * (phi x) ^ 2 ≤
        ∫ x : Space (m + 1), (‖x‖ ^ (2 : ℝ))⁻¹ * (phi x) ^ 2 :=
      setIntegral_le_integral hint2 (Eventually.of_forall fun x ↦ by positivity)
    have hbound_real : ∫ x in Ω, (‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value u x) ^ 2 ≤
        ((2 / (((m + 1 : ℕ) : ℝ) - 2)) ^ 2 + (2 * R) ^ 2) * ‖TauCeti.W1p.gradient u‖ ^ 2 := by
      have hae_eq : ∫ x in Ω, (‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value u x) ^ 2 =
          ∫ x in Ω, (‖x‖ ^ s)⁻¹ * (phi x) ^ 2 := by
        refine setIntegral_congr_ae Ω.isOpen.measurableSet ?_
        filter_upwards [ae_restrict_iff' Ω.isOpen.measurableSet |>.1 hu_ae] with x hx hmem
        rw [hx hmem]
      rw [hae_eq]
      have hterm1 : ∫ x in Ω, (‖x‖ ^ (2 : ℝ))⁻¹ * (phi x) ^ 2 ≤
          (2 / (((m + 1 : ℕ) : ℝ) - 2)) ^ 2 * ‖TauCeti.W1p.gradient u‖ ^ 2 := by
        calc ∫ x in Ω, (‖x‖ ^ (2 : ℝ))⁻¹ * (phi x) ^ 2
            ≤ ∫ x : Space (m + 1), (‖x‖ ^ (2 : ℝ))⁻¹ * (phi x) ^ 2 := hset_le_whole
          _ ≤ (2 / (((m + 1 : ℕ) : ℝ) - 2)) ^ 2 *
                ∫ x : Space (m + 1), ‖fderiv ℝ (phi : Space (m + 1) → ℝ) x‖ ^ 2 := hhardy2
          _ = (2 / (((m + 1 : ℕ) : ℝ) - 2)) ^ 2 * ‖TauCeti.W1p.gradient u‖ ^ 2 := by
                rw [hgrad_sq]
      calc ∫ x in Ω, (‖x‖ ^ s)⁻¹ * (phi x) ^ 2
          ≤ ∫ x in Ω, ((‖x‖ ^ (2 : ℝ))⁻¹ + 1) * (phi x) ^ 2 :=
            setIntegral_mono_on hint_s hint_dom Ω.isOpen.measurableSet fun x _ ↦
              mul_le_mul_of_nonneg_right (hardy_weight_le hs0 hs2 x) (sq_nonneg _)
        _ = ∫ x in Ω, ((‖x‖ ^ (2 : ℝ))⁻¹ * (phi x) ^ 2 + (phi x) ^ 2) := by
            refine setIntegral_congr_ae Ω.isOpen.measurableSet (Eventually.of_forall fun x _ ↦ ?_)
            ring
        _ = (∫ x in Ω, (‖x‖ ^ (2 : ℝ))⁻¹ * (phi x) ^ 2) + ∫ x in Ω, (phi x) ^ 2 :=
            integral_add hint2.integrableOn hint_phi2
        _ ≤ (2 / (((m + 1 : ℕ) : ℝ) - 2)) ^ 2 * ‖TauCeti.W1p.gradient u‖ ^ 2 +
              (2 * R) ^ 2 * ‖TauCeti.W1p.gradient u‖ ^ 2 := by
            rw [hval_sq]
            linarith [hterm1, hpoinc]
        _ = ((2 / (((m + 1 : ℕ) : ℝ) - 2)) ^ 2 + (2 * R) ^ 2) * ‖TauCeti.W1p.gradient u‖ ^ 2 := by
            ring
    change ∫⁻ x in Ω, ENNReal.ofReal ((‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value u x) ^ 2) ≤
      ENNReal.ofReal
        (((2 / (((m + 1 : ℕ) : ℝ) - 2)) ^ 2 + (2 * R) ^ 2) * ‖TauCeti.W1p.gradient u‖ ^ 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_s_u (Eventually.of_forall fun x ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal hbound_real

/-- There exists a constant $C_{**} > 0$ such that
$\int_\Omega \frac{\varphi(x)^2}{\|x\|^s}\,dx \le C_{**} \|\nabla\varphi\|_2^2$ for all
$\varphi \in H_0^1(\Omega)$ (`\label{C**}`). -/
theorem exists_hardySobolevConst (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    (hs0 : 0 ≤ s) (hs2 : s ≤ 2) :
    ∃ C_ss : ℝ, 0 < C_ss ∧ ∀ φ : H10 Ω, weightedL2Integral s φ ≤ C_ss * gradNorm φ ^ 2 := by
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (2 : ℝ) < (n : ℝ) := Nat.cast_lt.2 hn
    linarith
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_ball (0 : Space n)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hΩR : (Ω : Set (Space n)) ⊆ Metric.ball (0 : Space n) R :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))
  let C_ss : ℝ := (2 / ((n : ℝ) - 2)) ^ 2 + (2 * R) ^ 2
  have hC_pos : 0 < C_ss := by positivity
  refine ⟨C_ss, hC_pos, fun φ ↦ ?_⟩
  have hmemS :
      ∫⁻ x in Ω,
          ENNReal.ofReal
            ((‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x) ^ 2) ≤
        ENNReal.ofReal (C_ss * ‖TauCeti.W1p.gradient (φ : TauCeti.W1p volume Ω 2)‖ ^ 2) :=
    TauCeti.w1p0Submodule_subset_of_isClosed (isClosed_hardySobolevSet hs0 C_ss)
      (mem_hardySobolevSet_ofTestFunction hn hΩR hs0 hs2) φ.property
  have hint_φ : IntegrableOn
      (fun x : Space n ↦ (‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x) ^ 2)
      Ω volume := by
    refine ⟨((continuous_norm.rpow_const fun _ ↦ Or.inr hs0).measurable.inv.aemeasurable.mul
      ((Lp.aestronglyMeasurable _).pow 2).aemeasurable).aestronglyMeasurable, ?_⟩
    change ∫⁻ x in Ω, ‖(‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x) ^ 2‖ₑ < ∞
    have heq : (fun x : Space n ↦
        ‖(‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x) ^ 2‖ₑ) =
        fun x ↦ ENNReal.ofReal
          ((‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x) ^ 2) := by
      ext x; rw [Real.eNorm_eq_ofReal (by positivity)]
    rw [heq]
    exact lt_of_le_of_lt hmemS ENNReal.ofReal_lt_top
  have hlint_φ : ENNReal.ofReal (weightedL2Integral s φ) ≤
      ENNReal.ofReal (C_ss * gradNorm φ ^ 2) := by
    rw [weightedL2Integral, gradNorm,
      ofReal_integral_eq_lintegral_ofReal hint_φ (Eventually.of_forall fun x ↦ by positivity)]
    exact hmemS
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hlint_φ

/-- The singular-weight integrand $\|x\|^{-s}\varphi(x)^2$ is integrable on $\Omega$ for every
$\varphi \in H_0^1(\Omega)$ when $n > 2$, $\Omega$ is bounded, and $s \in [0, 2]$. -/
theorem integrableOn_weightedL2 (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (φ : H10 Ω) :
    IntegrableOn
      (fun x : Space n ↦ (‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x) ^ 2)
      Ω volume := by
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_ball (0 : Space n)
  let R : ℝ := max R₀ 1
  have hΩR : (Ω : Set (Space n)) ⊆ Metric.ball (0 : Space n) R :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))
  let C_ss : ℝ := (2 / ((n : ℝ) - 2)) ^ 2 + (2 * R) ^ 2
  have hmemS :
      ∫⁻ x in Ω,
          ENNReal.ofReal
            ((‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x) ^ 2) ≤
        ENNReal.ofReal (C_ss * ‖TauCeti.W1p.gradient (φ : TauCeti.W1p volume Ω 2)‖ ^ 2) :=
    TauCeti.w1p0Submodule_subset_of_isClosed (isClosed_hardySobolevSet hs0 C_ss)
      (mem_hardySobolevSet_ofTestFunction hn hΩR hs0 hs2) φ.property
  refine ⟨((continuous_norm.rpow_const fun _ ↦ Or.inr hs0).measurable.inv.aemeasurable.mul
    ((Lp.aestronglyMeasurable _).pow 2).aemeasurable).aestronglyMeasurable, ?_⟩
  change ∫⁻ x in Ω, ‖(‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x) ^ 2‖ₑ < ∞
  have heq : (fun x : Space n ↦
      ‖(‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x) ^ 2‖ₑ) =
      fun x ↦ ENNReal.ofReal
        ((‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x) ^ 2) := by
    ext x; rw [Real.eNorm_eq_ofReal (by positivity)]
  rw [heq]
  exact lt_of_le_of_lt hmemS ENNReal.ofReal_lt_top

end HardySobolev

end Papers.arxiv_2405_11707
