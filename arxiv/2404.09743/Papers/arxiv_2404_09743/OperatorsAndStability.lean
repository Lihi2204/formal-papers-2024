module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelilah Karara, Mohamed Rossafi,
   "Continuous bi-g-frames for operators in Hilbert spaces", arXiv:2404.09743,
   https://arxiv.org/abs/2404.09743. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09743.Preliminaries

import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Operators on and Stability of Continuous K-bi-g-Frames

Formalization of Sections 7 and 8 of *Continuous bi-g-frames for operators in Hilbert spaces*
(`arXiv:2404.09743`): operator transformations on continuous `K`-bi-`g`-frames (Proposition 7.1,
Theorem 7.2, Theorem 7.3, and Theorem 7.4) and stability perturbations of continuous
`K`-bi-`g`-frames (Theorem 8.1, Corollary 8.2, Theorem 8.3, and Theorem 8.4), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_09743.isContinuousKBiGFrame_of_range_le`: Proposition 7.1 (`R(T) ≤ R(K)`).
- `Papers.arxiv_2404_09743.theorem7_2_leftMultiplication_counterexample`: counterexample on
  `EuclideanSpace ℂ (Fin 2)` to left multiplication `((1 + T) ∘ Φ_ω, (1 + T) ∘ Ψ_ω)` in
  Theorem 7.2.
- `Papers.arxiv_2404_09743.isContinuousKBiGFrame_comp_one_add_of_nonneg`,
  `Papers.arxiv_2404_09743.isContinuousKBiGFrame_comp_one_add_pow_of_nonneg`: repaired
  right-composition versions of Theorem 7.2 with `1 + T` and `1 + T ^ n`.
- `Papers.arxiv_2404_09743.isContinuousKBiGFrame_comp_adjoint`: Theorem 7.3 (`(Φ_ω ∘ M^*,
  Ψ_ω ∘ M^*)` via the Moore–Penrose pseudoinverse `M⁺`).
- `Papers.arxiv_2404_09743.tight_comp_adjoint_isContinuousKBiGFrame_iff_surjective`: Theorem 7.4
  (characterizing surjectivity of `M` when `(Φ, Ψ)` is tight and `K^*` is surjective).
- `Papers.arxiv_2404_09743.theorem8_1_lowerBound_counterexample`,
  `Papers.arxiv_2404_09743.corollary8_2_lowerBound_counterexample`,
  `Papers.arxiv_2404_09743.theorem8_3_lowerBound_counterexample`,
  `Papers.arxiv_2404_09743.theorem8_4_lowerBound_counterexample`: counterexamples to the claimed
  lower `K`-bi-`g`-frame bounds in Section 8.
- `Papers.arxiv_2404_09743.theorem8_1_upperBessel`, `corollary8_2_upperBessel`,
  `theorem8_3_upperBessel`, `theorem8_4_upperBessel`: unconditional upper continuous bi-`g`-Bessel
  stability bounds from Section 8.
- `Papers.arxiv_2404_09743.theorem8_4_sharp_repair`, `theorem8_1_sharp_repair`,
  `corollary8_2_sharp_repair`, `theorem8_3_sharp_repair`: sharp lower-bound repairs for Section 8.

## Source correspondence & errata

Formalizes `main.tex`, Sections 7 (`\label{s7}`, `main.tex:640-731`)
and 8 (`\label{s8}`, `main.tex:732-855`). See `README.md#formalization-notes` for Theorem 7.2
and Section 8.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_09743

open MeasureTheory Filter Topology
open scoped InnerProductSpace InnerProduct

/-! ### Section 7: Operators on Continuous K-bi-g-Frames -/

section Section7

variable {𝕜 Ω H : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {K : Ω → Type*} [∀ ω, NormedAddCommGroup (K ω)]
  [∀ ω, InnerProductSpace 𝕜 (K ω)] [∀ ω, CompleteSpace (K ω)]

/-- **Proposition 7.1 (`main.tex:642-659`).** If `(Φ, Ψ)` is a continuous `KOp`-bi-`g`-frame for
`H` with bounds `A, B` and `T : H →L[𝕜] H` satisfies `T.range ≤ KOp.range`, then `(Φ, Ψ)` is a
continuous `T`-bi-`g`-frame for `H`. More precisely, for any Douglas constant `α ≥ 0` with
`T ∘L T.adjoint ≤ (α ^ 2 : 𝕜) • (KOp ∘L KOp.adjoint)`, `(Φ, Ψ)` is a continuous `T`-bi-`g`-frame
with lower bound `min (A / (α ^ 2 + 1)) B` and upper bound `B`. -/
theorem isContinuousKBiGFrame_of_range_le
    {μ : Measure Ω} {KOp T : H →L[𝕜] H} {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {A B : ℝ}
    (h : IsContinuousKBiGFrame μ KOp Φ Ψ A B) (hrange : T.range ≤ KOp.range) :
    ∃ A' B' : ℝ, IsContinuousKBiGFrame μ T Φ Ψ A' B' := by
  rcases isContinuousKBiGFrame_iff.mp h with ⟨hA, hAB, hf⟩
  have hB : 0 < B := hA.trans_le hAB
  obtain ⟨α, hα0, hle⟩ := ((douglas_factorization_tfae T KOp).out 1 2).mp hrange
  have hnorm : ∀ f : H, ‖T.adjoint f‖ ≤ α * ‖KOp.adjoint f‖ :=
    ((ContinuousLinearMap.douglas_range_le_tfae T KOp hα0).out 2 1).mp hle
  have hnorm_sq : ∀ f : H, ‖T.adjoint f‖ ^ 2 ≤ (α ^ 2 + 1) * ‖KOp.adjoint f‖ ^ 2 := fun f ↦ by
    have h1 : ‖T.adjoint f‖ ^ 2 ≤ (α * ‖KOp.adjoint f‖) ^ 2 := by gcongr; exact hnorm f
    nlinarith [sq_nonneg ‖KOp.adjoint f‖]
  set A' : ℝ := min (A / (α ^ 2 + 1)) B
  have hden : 0 < α ^ 2 + 1 := by positivity
  refine ⟨A', B, isContinuousKBiGFrame_iff.mpr
    ⟨lt_min (div_pos hA hden) hB, min_le_right _ _, fun f ↦ ?_⟩⟩
  rcases hf f with ⟨hint, him, hlo, hhi⟩
  refine ⟨hint, him, ?_, hhi⟩
  calc A' * ‖T.adjoint f‖ ^ 2
      ≤ (A / (α ^ 2 + 1)) * ‖T.adjoint f‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    _ ≤ (A / (α ^ 2 + 1)) * ((α ^ 2 + 1) * ‖KOp.adjoint f‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hnorm_sq f) (div_pos hA hden).le
    _ = A * ‖KOp.adjoint f‖ ^ 2 := by field_simp [hden.ne']
    _ ≤ RCLike.re (∫ ω, ⟪Φ ω f, Ψ ω f⟫_𝕜 ∂μ) := hlo

private def counterexΦ0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![(10 : ℂ) * x 0, x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }

@[simp]
private lemma counterexΦ0_apply (x : EuclideanSpace ℂ (Fin 2)) :
    counterexΦ0 x = WithLp.toLp 2 ![(10 : ℂ) * x 0, x 1] := rfl

private def counterexT : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0 + x 1, x 0 + x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }

@[simp]
private lemma counterexT_apply (x : EuclideanSpace ℂ (Fin 2)) :
    counterexT x = WithLp.toLp 2 ![x 0 + x 1, x 0 + x 1] := rfl

/-- **Counterexample to Left Multiplication in Theorem 7.2 (`main.tex:661-684`).** On
`H = EuclideanSpace ℂ (Fin 2)` with `Ω = Fin 1` (`Measure.count`), `KOp = 1`,
`Φ 0 = diag(10, 1)`, `Ψ 0 = 1`, and the positive self-adjoint rank-1 operator `T = [[1, 1],
[1, 1]]`, `(Φ, Ψ)` is a continuous `1`-bi-`g`-frame, yet the left-multiplied pair
`((1 + T) ∘ Φ, (1 + T) ∘ Ψ)` is NOT a continuous `1`-bi-`g`-frame (at `f = (1, -2)`, the
quadratic form evaluates to `-18 < 0`). -/
theorem theorem7_2_leftMultiplication_counterexample :
    ∃ (Φ Ψ : Fin 1 → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (KOp T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (A B : ℝ),
      IsContinuousKBiGFrame (Measure.count : Measure (Fin 1)) KOp Φ Ψ A B ∧
        0 ≤ T ∧
        ¬ ∃ A' B' : ℝ, IsContinuousKBiGFrame (Measure.count : Measure (Fin 1)) KOp
          (fun ω ↦ (1 + T) ∘L Φ ω) (fun ω ↦ (1 + T) ∘L Ψ ω) A' B' := by
  let Φ : Fin 1 → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := fun _ ↦ counterexΦ0
  let Ψ : Fin 1 → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := fun _ ↦ 1
  refine ⟨Φ, Ψ, 1, counterexT, 1, 10, ?_, ?_, ?_⟩
  · refine isContinuousKBiGFrame_iff.mpr ⟨by norm_num, by norm_num, fun f ↦ ?_⟩
    have hinner : ∀ x : EuclideanSpace ℂ (Fin 2),
        ⟪Φ 0 x, Ψ 0 x⟫_ℂ = (((10 : ℝ) * ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      simp only [Φ, Ψ, one_apply_eq_self, counterexΦ0_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      have h0 : x 0 * star ((10 : ℂ) * x 0) = (((10 : ℝ) * ‖x 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [star_mul, Complex.star_def, map_ofNat]
        calc x 0 * ((starRingEnd ℂ) (x 0) * 10)
            = (10 : ℂ) * (x 0 * (starRingEnd ℂ) (x 0)) := by ring
          _ = (((10 : ℝ) * ‖x 0‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      have h1 : x 1 * star (x 1) = ((‖x 1‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      change x 0 * star ((10 : ℂ) * x 0) + x 1 * star (x 1) = _
      rw [h0, h1]; push_cast; ring
    have hint_eq : ∫ ω : Fin 1, ⟪Φ ω f, Ψ ω f⟫_ℂ ∂Measure.count =
        (((10 : ℝ) * ‖f 0‖ ^ 2 + ‖f 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [MeasureTheory.integral_fintype Integrable.of_finite]; simp [hinner f]
    have hfnorm : ‖f‖ ^ 2 = ‖f 0‖ ^ 2 + ‖f 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    refine ⟨Integrable.of_finite, ?_, ?_, ?_⟩
    · rw [hint_eq]; simp only [RCLike.im_to_complex, Complex.ofReal_im]
    · rw [hint_eq, ContinuousLinearMap.adjoint_one, one_apply_eq_self, hfnorm]
      change 1 * (‖f 0‖ ^ 2 + ‖f 1‖ ^ 2) ≤ 10 * ‖f 0‖ ^ 2 + ‖f 1‖ ^ 2
      nlinarith [sq_nonneg ‖f 0‖]
    · rw [hint_eq, hfnorm]
      change 10 * ‖f 0‖ ^ 2 + ‖f 1‖ ^ 2 ≤ 10 * (‖f 0‖ ^ 2 + ‖f 1‖ ^ 2)
      nlinarith [sq_nonneg ‖f 1‖]
  · rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp only [ContinuousLinearMap.coe_coe, counterexT_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      change y 0 * star (x 0 + x 1) + y 1 * star (x 0 + x 1) =
        (y 0 + y 1) * star (x 0) + (y 0 + y 1) * star (x 1)
      simp only [star_add]; ring
    · simp only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex,
        counterexT_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]
      have hid : x 0 * star (x 0 + x 1) + x 1 * star (x 0 + x 1) =
          ((‖x 0 + x 1‖ ^ 2 : ℝ) : ℂ) := by
        calc x 0 * star (x 0 + x 1) + x 1 * star (x 0 + x 1)
            = (x 0 + x 1) * star (x 0 + x 1) := by ring
          _ = ((‖x 0 + x 1‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      change 0 ≤ (x 0 * star (x 0 + x 1) + x 1 * star (x 0 + x 1)).re
      rw [hid, Complex.ofReal_re]; positivity
  · rintro ⟨A', B', hframe⟩
    rcases isContinuousKBiGFrame_iff.mp hframe with ⟨hA', _, hf⟩
    let f : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 : ℂ), (-2 : ℂ)]
    have hf_bounds := hf f
    have hquad : ∫ ω : Fin 1, ⟪((1 + counterexT) ∘L Φ ω) f, ((1 + counterexT) ∘L Ψ ω) f⟫_ℂ
        ∂Measure.count = (-18 : ℂ) := by
      rw [MeasureTheory.integral_fintype Integrable.of_finite]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Measure.count_singleton, Measure.real_def, ENNReal.toReal_one, one_smul, Φ, Ψ,
        ContinuousLinearMap.comp_apply, one_apply_eq_self, add_apply, counterexΦ0_apply,
        counterexT_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      change (f 0 + (f 0 + f 1)) * star (10 * f 0 + (10 * f 0 + f 1)) +
          (f 1 + (f 0 + f 1)) * star (f 1 + (10 * f 0 + f 1)) = (-18 : ℂ)
      have hf0 : f 0 = 1 := rfl
      have hf1 : f 1 = -2 := rfl
      rw [hf0, hf1]; norm_num
    have hre_neg : RCLike.re (∫ ω : Fin 1, ⟪((1 + counterexT) ∘L Φ ω) f,
        ((1 + counterexT) ∘L Ψ ω) f⟫_ℂ ∂Measure.count) = -18 := by rw [hquad]; simp
    have hnorm_pos : 0 < ‖(1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint f‖
        ^ 2 := by
      rw [ContinuousLinearMap.adjoint_one, one_apply_eq_self,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hf0 : f 0 = 1 := rfl
      have hf1 : f 1 = -2 := rfl
      rw [hf0, hf1]; norm_num
    have hlo : A' * ‖(1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint f‖ ^ 2
        ≤ -18 := hre_neg ▸ hf_bounds.2.2.1
    nlinarith

end Section7

section Section7Complex

variable {Ω H : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Ω → Type*} [∀ ω, NormedAddCommGroup (K ω)]
  [∀ ω, InnerProductSpace ℂ (K ω)] [∀ ω, CompleteSpace (K ω)]

private lemma nonneg_one_add_norm_sq_le {T : H →L[ℂ] H} (hT : 0 ≤ T) (x : H) :
    ‖x‖ ^ 2 ≤ ‖(1 + T) x‖ ^ 2 := by
  have hpos : T.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hT
  have hre : 0 ≤ RCLike.re ⟪T x, x⟫_ℂ := hpos.re_inner_nonneg_left x
  have hinner_T : ⟪T x, x⟫_ℂ = ⟪x, T x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hpos.isSelfAdjoint.adjoint_eq]
  have hsq : ‖x + T x‖ ^ 2 = ‖x‖ ^ 2 + 2 * RCLike.re ⟪T x, x⟫_ℂ + ‖T x‖ ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_add_left, inner_add_right,
      inner_add_right, ← hinner_T]
    simp only [map_add, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    ring
  have hsum : (1 + T) x = x + T x := by simp
  rw [hsum, hsq]
  nlinarith [sq_nonneg ‖T x‖]

private lemma isPositive_pow_of_nonneg {T : H →L[ℂ] H} (hT : 0 ≤ T) (n : ℕ) :
    0 ≤ T ^ n := by
  have hpos : T.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hT
  have hsa : IsSelfAdjoint T := hpos.isSelfAdjoint
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨hsa.pow n, fun x ↦ ?_⟩
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hpow_eq : T ^ (k + k) = (T ^ k).adjoint ∘L (T ^ k) := by
      rw [(hsa.pow k).adjoint_eq, ← ContinuousLinearMap.mul_def, ← pow_add]
    change 0 ≤ RCLike.re ⟪(T ^ (k + k)) x, x⟫_ℂ
    rw [hpow_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      ← InnerProductSpace.norm_sq_eq_re_inner ((T ^ k) x)]
    positivity
  · have hpow_eq : T ^ (2 * k + 1) = (T ^ k).adjoint ∘L T ∘L (T ^ k) := by
      rw [(hsa.pow k).adjoint_eq, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
        ← pow_succ' T k, ← pow_add, two_mul, add_assoc]
    change 0 ≤ RCLike.re ⟪(T ^ (2 * k + 1)) x, x⟫_ℂ
    rw [hpow_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left]
    exact hpos.re_inner_nonneg_left ((T ^ k) x)

/-- **Repaired Theorem 7.2, Part 1 (`main.tex:661-684`).** Let `(Φ, Ψ)` be a continuous
`KOp`-bi-`g`-frame on a complex Hilbert space `H` with bounds `A, B`, and let `T : H →L[ℂ] H` be a
positive operator (`0 ≤ T`) commuting with `KOp` (`KOp ∘L T = T ∘L KOp`). Then the right-composed
pair `((Φ_ω) ∘ (1 + T), (Ψ_ω) ∘ (1 + T))` is a continuous `KOp`-bi-`g`-frame with bounds
`min A (B * (‖1 + T‖ ^ 2 + 1))` and `B * (‖1 + T‖ ^ 2 + 1)`. -/
theorem isContinuousKBiGFrame_comp_one_add_of_nonneg
    {μ : Measure Ω} {KOp T : H →L[ℂ] H} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousKBiGFrame μ KOp Φ Ψ A B) (hT : 0 ≤ T) (hcomm : KOp ∘L T = T ∘L KOp) :
    IsContinuousKBiGFrame μ KOp
      (fun ω ↦ (Φ ω).comp (1 + T)) (fun ω ↦ (Ψ ω).comp (1 + T))
      (min A (B * (‖1 + T‖ ^ 2 + 1))) (B * (‖1 + T‖ ^ 2 + 1)) := by
  rcases isContinuousKBiGFrame_iff.mp h with ⟨hA, hAB, hf⟩
  have hB : 0 < B := hA.trans_le hAB
  have hB' : 0 < B * (‖1 + T‖ ^ 2 + 1) := by positivity
  refine isContinuousKBiGFrame_iff.mpr ⟨lt_min hA hB', min_le_right _ _, fun f ↦ ?_⟩
  rcases hf ((1 + T) f) with ⟨hint, him, hlo, hhi⟩
  have hcomm_adj : KOp.adjoint ∘L (1 + T) = (1 + T) ∘L KOp.adjoint := by
    have hT_sa : IsSelfAdjoint T := (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).isSelfAdjoint
    have h1T_sa : IsSelfAdjoint (1 + T) := (IsSelfAdjoint.one (H →L[ℂ] H)).add hT_sa
    have hcomp_eq : (1 + T) ∘L KOp = KOp ∘L (1 + T) := by
      ext x
      simp only [ContinuousLinearMap.comp_apply, add_apply, one_apply_eq_self, map_add]
      have hx : KOp (T x) = T (KOp x) := DFunLike.congr_fun hcomm x
      rw [hx]
    have hadj := congrArg ContinuousLinearMap.adjoint hcomp_eq
    rwa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      h1T_sa.adjoint_eq] at hadj
  have hnorm_adj : ‖KOp.adjoint f‖ ^ 2 ≤ ‖KOp.adjoint ((1 + T) f)‖ ^ 2 := by
    have hEq : KOp.adjoint ((1 + T) f) = (1 + T) (KOp.adjoint f) := by
      simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hcomm_adj f
    rw [hEq]; exact nonneg_one_add_norm_sq_le hT (KOp.adjoint f)
  have hint' : Integrable (fun ω ↦ ((Ψ ω).comp (1 + T)).adjoint (((Φ ω).comp (1 + T)) f)) μ := by
    have hfn : (fun ω ↦ ((Ψ ω).comp (1 + T)).adjoint (((Φ ω).comp (1 + T)) f)) =
        fun ω ↦ (1 + T).adjoint ((Ψ ω).adjoint (Φ ω ((1 + T) f))) := by
      funext ω; rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply]
    rw [hfn]; exact (1 + T).adjoint.integrable_comp hint
  refine ⟨hint', him, ?_, ?_⟩
  · calc min A (B * (‖1 + T‖ ^ 2 + 1)) * ‖KOp.adjoint f‖ ^ 2
        ≤ A * ‖KOp.adjoint f‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ ≤ A * ‖KOp.adjoint ((1 + T) f)‖ ^ 2 := mul_le_mul_of_nonneg_left hnorm_adj hA.le
      _ ≤ RCLike.re (∫ ω, ⟪Φ ω ((1 + T) f), Ψ ω ((1 + T) f)⟫_ℂ ∂μ) := hlo
  · have hnorm_op : ‖(1 + T) f‖ ^ 2 ≤ (‖1 + T‖ ^ 2 + 1) * ‖f‖ ^ 2 := by
      have h1 : ‖(1 + T) f‖ ^ 2 ≤ (‖1 + T‖ * ‖f‖) ^ 2 := by gcongr; exact (1 + T).le_opNorm f
      nlinarith [sq_nonneg ‖f‖]
    calc RCLike.re (∫ ω, ⟪Φ ω ((1 + T) f), Ψ ω ((1 + T) f)⟫_ℂ ∂μ)
        ≤ B * ‖(1 + T) f‖ ^ 2 := hhi
      _ ≤ B * ((‖1 + T‖ ^ 2 + 1) * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left hnorm_op hB.le
      _ = B * (‖1 + T‖ ^ 2 + 1) * ‖f‖ ^ 2 := by ring

/-- **Repaired Theorem 7.2, Part 2 (`main.tex:664, 682-684`).** Under the hypotheses of
`isContinuousKBiGFrame_comp_one_add_of_nonneg`, for every `n : ℕ`, the right-composed pair
`((Φ_ω) ∘ (1 + T ^ n), (Ψ_ω) ∘ (1 + T ^ n))` is also a continuous `KOp`-bi-`g`-frame. -/
theorem isContinuousKBiGFrame_comp_one_add_pow_of_nonneg
    {μ : Measure Ω} {KOp T : H →L[ℂ] H} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousKBiGFrame μ KOp Φ Ψ A B) (hT : 0 ≤ T) (hcomm : KOp ∘L T = T ∘L KOp)
    (n : ℕ) :
    IsContinuousKBiGFrame μ KOp
      (fun ω ↦ (Φ ω).comp (1 + T ^ n)) (fun ω ↦ (Ψ ω).comp (1 + T ^ n))
      (min A (B * (‖1 + T ^ n‖ ^ 2 + 1))) (B * (‖1 + T ^ n‖ ^ 2 + 1)) := by
  have hcomm_n : ∀ m : ℕ, KOp ∘L (T ^ m) = (T ^ m) ∘L KOp := fun m ↦ by
    induction m with
    | zero => ext x; simp
    | succ k ih =>
      rw [pow_succ, ContinuousLinearMap.mul_def]
      calc KOp ∘L ((T ^ k) ∘L T) = (KOp ∘L (T ^ k)) ∘L T :=
            (ContinuousLinearMap.comp_assoc _ _ _).symm
        _ = ((T ^ k) ∘L KOp) ∘L T := by rw [ih]
        _ = (T ^ k) ∘L (KOp ∘L T) := ContinuousLinearMap.comp_assoc _ _ _
        _ = (T ^ k) ∘L (T ∘L KOp) := by rw [hcomm]
        _ = ((T ^ k) ∘L T) ∘L KOp := (ContinuousLinearMap.comp_assoc _ _ _).symm
  exact isContinuousKBiGFrame_comp_one_add_of_nonneg h (isPositive_pow_of_nonneg hT n) (hcomm_n n)

end Section7Complex

section Section7Cont

variable {𝕜 Ω H : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {K : Ω → Type*} [∀ ω, NormedAddCommGroup (K ω)]
  [∀ ω, InnerProductSpace 𝕜 (K ω)] [∀ ω, CompleteSpace (K ω)]

/-- **Theorem 7.3 (`main.tex:686-710`).** Let `(Φ, Ψ)` be a continuous `KOp`-bi-`g`-frame for `H`
with bounds `A, B`. Suppose `M : H →L[𝕜] H` has closed range, commutes with `KOp`
(`M ∘L KOp = KOp ∘L M`), and satisfies `KOp.adjoint.range ≤ M.range`. Then
`((Φ_ω) ∘ M.adjoint, (Ψ_ω) ∘ M.adjoint)` is a continuous `KOp`-bi-`g`-frame for `H`. -/
theorem isContinuousKBiGFrame_comp_adjoint
    {μ : Measure Ω} {KOp M : H →L[𝕜] H} {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {A B : ℝ}
    (h : IsContinuousKBiGFrame μ KOp Φ Ψ A B) (hM_closed : IsClosed (M.range : Set H))
    (hcomm : M ∘L KOp = KOp ∘L M) (hrange : KOp.adjoint.range ≤ M.range) :
    IsContinuousKBiGFrame μ KOp
      (fun ω ↦ (Φ ω).comp M.adjoint) (fun ω ↦ (Ψ ω).comp M.adjoint)
      (min (A / (‖(M.moorePenrose hM_closed).adjoint‖ ^ 2 + 1)) (B * (‖M‖ ^ 2 + 1)))
      (B * (‖M‖ ^ 2 + 1)) := by
  rcases isContinuousKBiGFrame_iff.mp h with ⟨hA, hAB, hf⟩
  have hB : 0 < B := hA.trans_le hAB
  let Mplus := M.moorePenrose hM_closed
  set den : ℝ := ‖Mplus.adjoint‖ ^ 2 + 1
  have hden : 0 < den := by positivity
  set B' : ℝ := B * (‖M‖ ^ 2 + 1)
  set A' : ℝ := min (A / den) B'
  refine isContinuousKBiGFrame_iff.mpr
    ⟨lt_min (div_pos hA hden) (by positivity), min_le_right _ _, fun f ↦ ?_⟩
  rcases hf (M.adjoint f) with ⟨hint, him, hlo, hhi⟩
  have hint' : Integrable (fun ω ↦ ((Ψ ω).comp M.adjoint).adjoint
      (((Φ ω).comp M.adjoint) f)) μ := by
    have hfn : (fun ω ↦ ((Ψ ω).comp M.adjoint).adjoint (((Φ ω).comp M.adjoint) f)) =
        fun ω ↦ M ((Ψ ω).adjoint (Φ ω (M.adjoint f))) := by
      funext ω; rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    rw [hfn]; exact M.integrable_comp hint
  have hcomm_adj : KOp.adjoint ∘L M.adjoint = M.adjoint ∘L KOp.adjoint := by
    have hadj := congrArg ContinuousLinearMap.adjoint hcomm
    rwa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp] at hadj
  have hK_eq : KOp.adjoint f = Mplus.adjoint (KOp.adjoint (M.adjoint f)) := by
    have hsym : (M ∘L Mplus).adjoint = M ∘L Mplus := by
      have : CompleteSpace M.range := hM_closed.completeSpace_coe
      rw [M.comp_moorePenrose_eq_starProjection_range hM_closed]
      exact (ContinuousLinearMap.eq_adjoint_iff M.range.starProjection M.range.starProjection).mpr
        M.range.starProjection_isSymmetric |>.symm
    have hcomm_plus : Mplus.adjoint ∘L M.adjoint = M ∘L Mplus := by
      rw [← ContinuousLinearMap.adjoint_comp, hsym]
    have h2 : Mplus.adjoint (M.adjoint (KOp.adjoint f)) = KOp.adjoint f := by
      calc Mplus.adjoint (M.adjoint (KOp.adjoint f))
          = (M ∘L Mplus) (KOp.adjoint f) := by rw [← hcomm_plus]; rfl
        _ = KOp.adjoint f := M.apply_moorePenrose_of_mem_range hM_closed (hrange ⟨f, rfl⟩)
    have h3 : KOp.adjoint (M.adjoint f) = M.adjoint (KOp.adjoint f) := by
      simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hcomm_adj f
    rw [h3, h2]
  refine ⟨hint', him, ?_, ?_⟩
  · calc A' * ‖KOp.adjoint f‖ ^ 2
        ≤ (A / den) * ‖KOp.adjoint f‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ ≤ (A / den) * (den * ‖KOp.adjoint (M.adjoint f)‖ ^ 2) := by
          gcongr
          have hnorm_K : ‖KOp.adjoint f‖ ≤ ‖Mplus.adjoint‖ * ‖KOp.adjoint (M.adjoint f)‖ := by
            conv_lhs => rw [hK_eq]
            exact Mplus.adjoint.le_opNorm _
          have hsq_K : ‖KOp.adjoint f‖ ^ 2 ≤
              (‖Mplus.adjoint‖ * ‖KOp.adjoint (M.adjoint f)‖) ^ 2 := by gcongr
          nlinarith [sq_nonneg ‖KOp.adjoint (M.adjoint f)‖]
      _ = A * ‖KOp.adjoint (M.adjoint f)‖ ^ 2 := by field_simp [hden.ne']
      _ ≤ RCLike.re (∫ ω, ⟪Φ ω (M.adjoint f), Ψ ω (M.adjoint f)⟫_𝕜 ∂μ) := hlo
  · have hM_norm : ‖M.adjoint f‖ ^ 2 ≤ (‖M‖ ^ 2 + 1) * ‖f‖ ^ 2 := by
      have h1 : ‖M.adjoint f‖ ≤ ‖M‖ * ‖f‖ := by
        rw [← ContinuousLinearMap.adjoint.norm_map M]; exact M.adjoint.le_opNorm f
      have h2 : ‖M.adjoint f‖ ^ 2 ≤ (‖M‖ * ‖f‖) ^ 2 := by gcongr
      nlinarith [sq_nonneg ‖f‖]
    calc RCLike.re (∫ ω, ⟪Φ ω (M.adjoint f), Ψ ω (M.adjoint f)⟫_𝕜 ∂μ)
        ≤ B * ‖M.adjoint f‖ ^ 2 := hhi
      _ ≤ B * ((‖M‖ ^ 2 + 1) * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left hM_norm hB.le
      _ = B' * ‖f‖ ^ 2 := by ring

/-- **Theorem 7.4 (`main.tex:711-731`).** Let `(Φ, Ψ)` be a tight continuous `KOp`-bi-`g`-frame
for `H` with bound `δ > 0`. Assume `KOp.adjoint.range = ⊤` (i.e. `KOp.adjoint` is surjective) and
`M ∘L KOp = KOp ∘L M`. Then `((Φ_ω) ∘ M.adjoint, (Ψ_ω) ∘ M.adjoint)` is a continuous
`KOp`-bi-`g`-frame for `H` if and only if `M` is surjective. -/
theorem tight_comp_adjoint_isContinuousKBiGFrame_iff_surjective
    {μ : Measure Ω} {KOp M : H →L[𝕜] H} {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {δ : ℝ}
    (h : IsTightContinuousKBiGFrame μ KOp Φ Ψ δ)
    (hK_surj : KOp.adjoint.range = ⊤) (hcomm : M ∘L KOp = KOp ∘L M) :
    (∃ A B : ℝ, IsContinuousKBiGFrame μ KOp
      (fun ω ↦ (Φ ω).comp M.adjoint) (fun ω ↦ (Ψ ω).comp M.adjoint) A B) ↔
      Function.Surjective M := by
  rcases isTightContinuousKBiGFrame_iff.mp h with ⟨hδ, hf_tight⟩
  have hcomm_adj : KOp.adjoint ∘L M.adjoint = M.adjoint ∘L KOp.adjoint := by
    have hadj := congrArg ContinuousLinearMap.adjoint hcomm
    rwa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp] at hadj
  constructor
  · rintro ⟨A, B, hframe⟩
    rcases isContinuousKBiGFrame_iff.mp hframe with ⟨hA, _, hf_frame⟩
    have hnorm_sq : ∀ x : H, (A / δ) * ‖x‖ ^ 2 ≤ ‖M.adjoint x‖ ^ 2 := fun x ↦ by
      obtain ⟨f, hf_eq⟩ : x ∈ KOp.adjoint.range := hK_surj ▸ Submodule.mem_top
      have hlo := (hf_frame f).2.2.1
      dsimp only [ContinuousLinearMap.comp_apply] at hlo
      have hcomm_f : KOp.adjoint (M.adjoint f) = M.adjoint (KOp.adjoint f) := by
        simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hcomm_adj f
      have hfx : KOp.adjoint f = x := hf_eq
      have hre_eq : RCLike.re (∫ ω, ⟪Φ ω (M.adjoint f), Ψ ω (M.adjoint f)⟫_𝕜 ∂μ) =
          δ * ‖M.adjoint x‖ ^ 2 := by
        rw [(hf_tight (M.adjoint f)).2, hcomm_f, hfx]; simp
      have hlo' : A * ‖x‖ ^ 2 ≤ δ * ‖M.adjoint x‖ ^ 2 := by
        rw [← hfx]; rw [hre_eq, ← hfx] at hlo; exact hlo
      rw [div_mul_eq_mul_div, div_le_iff₀ hδ]; linarith
    have hMadj := (injective_closedRange_iff_norm_sq_le M.adjoint).mpr
      ⟨A / δ, div_pos hA hδ, hnorm_sq⟩
    have hM_closed : IsClosed (M.range : Set H) :=
      (ContinuousLinearMap.isClosed_range_adjoint_iff M).mp hMadj.2
    have hM_ortho : M.rangeᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro y hy
      apply hMadj.1
      rw [map_zero]
      apply ext_inner_right 𝕜
      intro z
      rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
      exact inner_eq_zero_symm.mp (hy (M z) ⟨z, rfl⟩)
    have : CompleteSpace M.range := hM_closed.completeSpace_coe
    exact LinearMap.range_eq_top.mp (Submodule.orthogonal_eq_bot_iff.mp hM_ortho)
  · intro hsurj
    have hM_top : M.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hM_closed : IsClosed (M.range : Set H) := hM_top ▸ isClosed_univ
    have hK_frame : IsContinuousKBiGFrame μ KOp Φ Ψ δ (δ * (‖KOp‖ ^ 2 + 1)) := by
      have hAB : δ ≤ δ * (‖KOp‖ ^ 2 + 1) :=
        le_mul_of_one_le_right hδ.le (by nlinarith [sq_nonneg ‖KOp‖])
      refine isContinuousKBiGFrame_iff.mpr ⟨hδ, hAB, fun f ↦ ?_⟩
      rcases hf_tight f with ⟨hint, heq⟩
      refine ⟨hint, by rw [heq]; simp, by rw [heq]; simp, ?_⟩
      rw [heq]
      have hK_norm : ‖KOp.adjoint f‖ ^ 2 ≤ (‖KOp‖ ^ 2 + 1) * ‖f‖ ^ 2 := by
        have h1 : ‖KOp.adjoint f‖ ≤ ‖KOp‖ * ‖f‖ := by
          rw [← ContinuousLinearMap.adjoint.norm_map KOp]; exact KOp.adjoint.le_opNorm f
        have h2 : ‖KOp.adjoint f‖ ^ 2 ≤ (‖KOp‖ * ‖f‖) ^ 2 := by gcongr
        nlinarith [sq_nonneg ‖f‖]
      calc RCLike.re ((δ * ‖KOp.adjoint f‖ ^ 2 : ℝ) : 𝕜) = δ * ‖KOp.adjoint f‖ ^ 2 := by simp
        _ ≤ δ * ((‖KOp‖ ^ 2 + 1) * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left hK_norm hδ.le
        _ = δ * (‖KOp‖ ^ 2 + 1) * ‖f‖ ^ 2 := by ring
    exact ⟨_, _, isContinuousKBiGFrame_comp_adjoint hK_frame hM_closed hcomm (hM_top ▸ le_top)⟩

end Section7Cont

/-! ### Section 8: Stability of Continuous K-bi-g-Frames -/

section Section8

private lemma integral_finOne_count {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Fin 1 → E) :
    ∫ ω : Fin 1, g ω ∂Measure.count = g 0 := by
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  simp [Measure.real_def]

private lemma adjoint_smul_one_complex (c : ℂ) :
    (c • (1 : ℂ →L[ℂ] ℂ)).adjoint = (starRingEnd ℂ c) • (1 : ℂ →L[ℂ] ℂ) := by
  apply ContinuousLinearMap.ext; intro x; apply ext_inner_left ℂ; intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [smul_apply, one_apply_eq_self, smul_eq_mul, RCLike.inner_apply, map_mul]
  ring

private lemma adjoint_zero_clm : ContinuousLinearMap.adjoint (0 : ℂ →L[ℂ] ℂ) = 0 := by
  apply ContinuousLinearMap.ext; intro x; apply ext_inner_left ℂ; intro y
  rw [ContinuousLinearMap.adjoint_inner_right]; simp

private lemma complex_inner_smul_self (c f : ℂ) :
    ⟪(c • (1 : ℂ →L[ℂ] ℂ)) f, (c • (1 : ℂ →L[ℂ] ℂ)) f⟫_ℂ =
      ((‖c‖ ^ 2 * ‖f‖ ^ 2 : ℝ) : ℂ) := by
  simp only [smul_apply, one_apply_eq_self, smul_eq_mul, RCLike.inner_apply]
  calc (c * f) * (starRingEnd ℂ) (c * f)
      = (c * (starRingEnd ℂ) c) * (f * (starRingEnd ℂ) f) := by rw [map_mul]; ring
    _ = ((‖c‖ ^ 2 * ‖f‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_norm_sq]; push_cast; ring

private lemma not_isContinuousKBiGFrame_zero_of_ne_zero {KOp : ℂ →L[ℂ] ℂ} (hK : KOp ≠ 0) :
    ¬ ∃ A' B' : ℝ, IsContinuousKBiGFrame (Measure.count : Measure (Fin 1)) KOp
      (fun _ ↦ (0 : ℂ →L[ℂ] ℂ)) (fun _ ↦ (0 : ℂ →L[ℂ] ℂ)) A' B' := by
  rintro ⟨A', B', hframe⟩
  rcases isContinuousKBiGFrame_iff.mp hframe with ⟨hA', _, hf⟩
  have hKadj : KOp.adjoint ≠ 0 := fun h0 ↦
    hK (by simpa using congrArg ContinuousLinearMap.adjoint h0)
  obtain ⟨f, hf_ne⟩ := ContinuousLinearMap.exists_ne_zero hKadj
  have hlo := (hf f).2.2.1
  have hzero : ∫ ω : Fin 1, ⟪(0 : ℂ →L[ℂ] ℂ) f, (0 : ℂ →L[ℂ] ℂ) f⟫_ℂ ∂Measure.count = 0 := by simp
  rw [hzero] at hlo
  simp only [RCLike.re_to_complex, Complex.zero_re] at hlo
  have hpos : 0 < A' * ‖KOp.adjoint f‖ ^ 2 := mul_pos hA' (sq_pos_of_pos (norm_pos_iff.mpr hf_ne))
  linarith

private lemma isContinuousGBessel_finOne_half :
    IsContinuousGBessel (Measure.count : Measure (Fin 1))
      (fun _ : Fin 1 ↦ (((1 / 2 : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ))) (1 / 4) := by
  refine isContinuousGBessel_iff.mpr ⟨by norm_num, fun f ↦ ⟨Integrable.of_finite, ?_⟩⟩
  rw [integral_finOne_count]
  have hc : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by simp
  simp only [smul_apply, one_apply_eq_self, smul_eq_mul, norm_mul, hc, mul_pow]
  nlinarith [sq_nonneg ‖f‖]

private lemma integral_inner_finOne_half (f : ℂ) :
    ∫ _ω : Fin 1, ⟪(((1 / 2 : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)) f,
      (((1 / 2 : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)) f⟫_ℂ ∂Measure.count =
      (((1 / 4 : ℝ) * ‖f‖ ^ 2 : ℝ) : ℂ) := by
  rw [integral_finOne_count, complex_inner_smul_self]
  have hc : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by simp
  rw [hc]; norm_num

private lemma isContinuousKBiGFrame_finOne_half
    {KOp : ℂ →L[ℂ] ℂ} {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hlo : ∀ f : ℂ, A * ‖KOp.adjoint f‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖f‖ ^ 2)
    (hhi : ∀ f : ℂ, (1 / 4 : ℝ) * ‖f‖ ^ 2 ≤ B * ‖f‖ ^ 2) :
    IsContinuousKBiGFrame (Measure.count : Measure (Fin 1)) KOp
      (fun _ : Fin 1 ↦ (((1 / 2 : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)))
      (fun _ : Fin 1 ↦ (((1 / 2 : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ))) A B := by
  refine isContinuousKBiGFrame_iff.mpr ⟨hA, hAB, fun f ↦ ⟨Integrable.of_finite, ?_, ?_, ?_⟩⟩
  · rw [integral_inner_finOne_half]; simp only [RCLike.im_to_complex, Complex.ofReal_im]
  · rw [integral_inner_finOne_half]
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hlo f
  · rw [integral_inner_finOne_half]
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hhi f

/-- **Counterexample to the Lower Bound of Theorem 8.1 (`main.tex:733-745`).** On `H = ℂ` with
`Ω = Fin 1` (`Measure.count`), `KOp = 1`, `Φ 0 = (1/2) • 1`, `Ψ 0 = (1/2) • 1`, `Λ = 0`,
`Γ = 0`, `B_Φ = B_Ψ = A = B = 1/4`, `α = β = 0`, and `γ = 1/4`, all hypotheses of Theorem 8.1
hold (and the claimed lower bound `A * (1 - (α + γ)) / (1 + β) = 3/16 > 0`), yet `(Λ, Γ)` is NOT
a continuous `KOp`-bi-`g`-frame. -/
theorem theorem8_1_lowerBound_counterexample :
    ∃ (KOp : ℂ →L[ℂ] ℂ) (Φ Ψ Λ Γ : Fin 1 → ℂ →L[ℂ] ℂ) (B_Φ B_Ψ A B α β γ : ℝ),
      IsClosed (KOp.range : Set ℂ) ∧
      IsContinuousGBessel (Measure.count : Measure (Fin 1)) Φ B_Φ ∧
      IsContinuousGBessel (Measure.count : Measure (Fin 1)) Ψ B_Ψ ∧
      IsContinuousKBiGFrame (Measure.count : Measure (Fin 1)) KOp Φ Ψ A B ∧
      (∀ f : ℂ, Integrable (fun ω ↦ (Γ ω).adjoint (Λ ω f)) Measure.count) ∧
      0 ≤ α ∧ α < 1 ∧ 0 ≤ β ∧ β < 1 ∧ 0 ≤ γ ∧ γ < 1 ∧ max (α + γ) β < 1 ∧
      0 < A * (1 - (α + γ)) / (1 + β) ∧
      (∀ f : ℂ,
        ‖∫ ω, ((Ψ ω).adjoint (Φ ω f) - (Γ ω).adjoint (Λ ω f)) ∂Measure.count‖ ≤
          α * ‖∫ ω, (Ψ ω).adjoint (Φ ω f) ∂Measure.count‖ +
          β * ‖∫ ω, (Γ ω).adjoint (Λ ω f) ∂Measure.count‖ + γ * ‖f‖) ∧
      ¬ ∃ A' B' : ℝ, IsContinuousKBiGFrame (Measure.count : Measure (Fin 1)) KOp Λ Γ A' B' := by
  let c : ℂ := ((1 / 2 : ℝ) : ℂ)
  let Φ : Fin 1 → ℂ →L[ℂ] ℂ := fun _ ↦ c • 1
  let Ψ : Fin 1 → ℂ →L[ℂ] ℂ := fun _ ↦ c • 1
  let Λ : Fin 1 → ℂ →L[ℂ] ℂ := fun _ ↦ 0
  let Γ : Fin 1 → ℂ →L[ℂ] ℂ := fun _ ↦ 0
  have hc : ‖c‖ = 1 / 2 := by simp [c]
  refine ⟨1, Φ, Ψ, Λ, Γ, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 0, 0, 1 / 4,
    Submodule.isClosed_of_finiteDimensional _, isContinuousGBessel_finOne_half,
    isContinuousGBessel_finOne_half,
    isContinuousKBiGFrame_finOne_half (by norm_num) le_rfl
      (fun f ↦ by simp [ContinuousLinearMap.adjoint_one]) (fun _ ↦ le_rfl),
    fun _ ↦ Integrable.of_finite, le_rfl, by norm_num, le_rfl, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_,
    not_isContinuousKBiGFrame_zero_of_ne_zero one_ne_zero⟩
  intro f
  have hc_adj : (c • (1 : ℂ →L[ℂ] ℂ)).adjoint = c • 1 := by
    rw [adjoint_smul_one_complex, Complex.conj_ofReal]
  rw [integral_finOne_count, integral_finOne_count, integral_finOne_count]
  simp only [Φ, Ψ, Λ, Γ, zero_apply, adjoint_zero_clm, sub_zero, hc_adj, smul_apply,
    one_apply_eq_self, smul_eq_mul, norm_mul, hc, norm_zero, mul_zero]
  linarith [norm_nonneg f]

/-- **Counterexample to the Lower Bound of Corollary 8.2 (`main.tex:806-812`).** On `H = ℂ` with
`Ω = Fin 1` (`Measure.count`), `KOp = (1/3) • 1`, `Φ 0 = 1`, `Ψ 0 = 1`, `Λ = 0`, `Γ = 0`,
`B_Φ = B_Ψ = 1`, `A = B = 4`, and `D = 7/2 < A`, all hypotheses of Corollary 8.2 hold (while the
alleged lower bound `A * (1 - D * √(B/A)) = -10 < 0`), yet `(Λ, Γ)` is NOT a continuous
`KOp`-bi-`g`-frame. -/
theorem corollary8_2_lowerBound_counterexample :
    ∃ (KOp : ℂ →L[ℂ] ℂ) (Φ Ψ Λ Γ : Fin 1 → ℂ →L[ℂ] ℂ) (B_Φ B_Ψ A B D : ℝ),
      IsClosed (KOp.range : Set ℂ) ∧
      IsContinuousGBessel (Measure.count : Measure (Fin 1)) Φ B_Φ ∧
      IsContinuousGBessel (Measure.count : Measure (Fin 1)) Ψ B_Ψ ∧
      IsContinuousKBiGFrame (Measure.count : Measure (Fin 1)) KOp Φ Ψ A B ∧
      (∀ f : ℂ, Integrable (fun ω ↦ (Γ ω).adjoint (Λ ω f)) Measure.count) ∧
      0 < D ∧ D < A ∧
      A * (1 - D * Real.sqrt (B / A)) < 0 ∧
      (∀ f : ℂ,
        ‖∫ ω, ((Ψ ω).adjoint (Φ ω f) - (Γ ω).adjoint (Λ ω f)) ∂Measure.count‖ ≤
          D * ‖KOp.adjoint f‖) ∧
      ¬ ∃ A' B' : ℝ, IsContinuousKBiGFrame (Measure.count : Measure (Fin 1)) KOp Λ Γ A' B' := by
  let k : ℂ := ((1 / 3 : ℝ) : ℂ)
  let KOp : ℂ →L[ℂ] ℂ := k • 1
  let Φ : Fin 1 → ℂ →L[ℂ] ℂ := fun _ ↦ 1
  let Ψ : Fin 1 → ℂ →L[ℂ] ℂ := fun _ ↦ 1
  let Λ : Fin 1 → ℂ →L[ℂ] ℂ := fun _ ↦ 0
  let Γ : Fin 1 → ℂ →L[ℂ] ℂ := fun _ ↦ 0
  have hK_ne : KOp ≠ 0 := fun h0 ↦ by
    have h1 := DFunLike.congr_fun h0 1; simp [KOp, k] at h1
  have hk_norm : ‖k‖ = 1 / 3 := by simp [k]
  have hKadj_norm : ∀ f : ℂ, ‖KOp.adjoint f‖ = (1 / 3 : ℝ) * ‖f‖ := fun f ↦ by
    have hadj : KOp.adjoint = k • 1 := by
      simp only [KOp]; rw [adjoint_smul_one_complex, Complex.conj_ofReal]
    rw [hadj, smul_apply, one_apply_eq_self, smul_eq_mul, norm_mul, hk_norm]
  refine ⟨KOp, Φ, Ψ, Λ, Γ, 1, 1, 4, 4, 7 / 2,
    Submodule.isClosed_of_finiteDimensional _, ?_, ?_, ?_, fun _ ↦ Integrable.of_finite,
    by norm_num, by norm_num, by norm_num, ?_, not_isContinuousKBiGFrame_zero_of_ne_zero hK_ne⟩
  · refine isContinuousGBessel_iff.mpr ⟨one_pos, fun f ↦ ⟨Integrable.of_finite, ?_⟩⟩
    rw [integral_finOne_count]; simp [Φ]
  · refine isContinuousGBessel_iff.mpr ⟨one_pos, fun f ↦ ⟨Integrable.of_finite, ?_⟩⟩
    rw [integral_finOne_count]; simp [Ψ]
  · refine isContinuousKBiGFrame_iff.mpr ⟨by norm_num, le_rfl, fun f ↦ ?_⟩
    have hint_eq : ∫ ω : Fin 1, ⟪Φ ω f, Ψ ω f⟫_ℂ ∂Measure.count = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
      rw [integral_finOne_count]
      simp only [Φ, Ψ, one_apply_eq_self, RCLike.inner_apply, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    refine ⟨Integrable.of_finite, ?_, ?_, ?_⟩
    · rw [hint_eq]; simp only [RCLike.im_to_complex, Complex.ofReal_im]
    · rw [hint_eq, hKadj_norm f]; simp only [RCLike.re_to_complex, Complex.ofReal_re]
      nlinarith [sq_nonneg ‖f‖]
    · rw [hint_eq]; simp only [RCLike.re_to_complex, Complex.ofReal_re]
      nlinarith [sq_nonneg ‖f‖]
  · intro f
    rw [integral_finOne_count, hKadj_norm f]
    simp only [Φ, Ψ, Λ, Γ, ContinuousLinearMap.adjoint_one, one_apply_eq_self,
      adjoint_zero_clm, zero_apply, sub_zero]
    linarith [norm_nonneg f]

/-- **Counterexample to the Lower Bound of Theorem 8.3 (`main.tex:824-839`).** On `H = ℂ` with
`Ω = Fin 1` (`Measure.count`), `KOp = (1/2) • 1`, `Φ 0 = (1/2) • 1`, `Ψ 0 = (1/2) • 1`, `Λ = 0`,
`Γ = 0`, `B_Φ = B_Ψ = 1/4`, `A = B = 1`, `α = β = 0`, and `γ = 1/2`, all hypotheses of Theorem 8.3
hold (and `A * (1 - (α + γ * √(B/A))) / (1 + β) = 1/2 > 0`), yet `(Λ, Γ)` is NOT a continuous
`KOp`-bi-`g`-frame. -/
theorem theorem8_3_lowerBound_counterexample :
    ∃ (KOp : ℂ →L[ℂ] ℂ) (Φ Ψ Λ Γ : Fin 1 → ℂ →L[ℂ] ℂ) (B_Φ B_Ψ A B α β γ : ℝ),
      IsClosed (KOp.range : Set ℂ) ∧
      IsContinuousGBessel (Measure.count : Measure (Fin 1)) Φ B_Φ ∧
      IsContinuousGBessel (Measure.count : Measure (Fin 1)) Ψ B_Ψ ∧
      IsContinuousKBiGFrame (Measure.count : Measure (Fin 1)) KOp Φ Ψ A B ∧
      (∀ f : ℂ, Integrable (fun ω ↦ (Γ ω).adjoint (Λ ω f)) Measure.count) ∧
      0 ≤ α ∧ α < 1 ∧ 0 ≤ β ∧ β < 1 ∧ 0 ≤ γ ∧ γ < 1 ∧
      max (α + γ * Real.sqrt (B / A)) β < 1 ∧
      0 < A * (1 - (α + γ * Real.sqrt (B / A))) / (1 + β) ∧
      (∀ f : ℂ,
        ‖∫ ω, ((Ψ ω).adjoint (Φ ω f) - (Γ ω).adjoint (Λ ω f)) ∂Measure.count‖ ≤
          α * ‖∫ ω, (Ψ ω).adjoint (Φ ω f) ∂Measure.count‖ +
          β * ‖∫ ω, (Γ ω).adjoint (Λ ω f) ∂Measure.count‖ + γ * ‖KOp.adjoint f‖) ∧
      ¬ ∃ A' B' : ℝ, IsContinuousKBiGFrame (Measure.count : Measure (Fin 1)) KOp Λ Γ A' B' := by
  let c : ℂ := ((1 / 2 : ℝ) : ℂ)
  let KOp : ℂ →L[ℂ] ℂ := c • 1
  let Φ : Fin 1 → ℂ →L[ℂ] ℂ := fun _ ↦ c • 1
  let Ψ : Fin 1 → ℂ →L[ℂ] ℂ := fun _ ↦ c • 1
  let Λ : Fin 1 → ℂ →L[ℂ] ℂ := fun _ ↦ 0
  let Γ : Fin 1 → ℂ →L[ℂ] ℂ := fun _ ↦ 0
  have hK_ne : KOp ≠ 0 := fun h0 ↦ by
    have h1 := DFunLike.congr_fun h0 1; simp [KOp, c] at h1
  have hc_norm : ‖c‖ = 1 / 2 := by simp [c]
  have hc_adj : (c • (1 : ℂ →L[ℂ] ℂ)).adjoint = c • 1 := by
    rw [adjoint_smul_one_complex, Complex.conj_ofReal]
  have hKadj_norm : ∀ f : ℂ, ‖KOp.adjoint f‖ = (1 / 2 : ℝ) * ‖f‖ := fun f ↦ by
    change ‖(c • (1 : ℂ →L[ℂ] ℂ)).adjoint f‖ = _
    rw [hc_adj, smul_apply, one_apply_eq_self, smul_eq_mul, norm_mul, hc_norm]
  refine ⟨KOp, Φ, Ψ, Λ, Γ, 1 / 4, 1 / 4, 1, 1, 0, 0, 1 / 2,
    Submodule.isClosed_of_finiteDimensional _, isContinuousGBessel_finOne_half,
    isContinuousGBessel_finOne_half,
    isContinuousKBiGFrame_finOne_half one_pos le_rfl
      (fun f ↦ by rw [hKadj_norm f]; nlinarith [sq_nonneg ‖f‖])
      (fun f ↦ by nlinarith [sq_nonneg ‖f‖]),
    fun _ ↦ Integrable.of_finite, le_rfl, by norm_num, le_rfl, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_,
    not_isContinuousKBiGFrame_zero_of_ne_zero hK_ne⟩
  intro f
  rw [integral_finOne_count, integral_finOne_count, integral_finOne_count, hKadj_norm f]
  simp only [Φ, Ψ, Λ, Γ, zero_apply, adjoint_zero_clm, sub_zero, hc_adj, smul_apply,
    one_apply_eq_self, smul_eq_mul, norm_mul, hc_norm, norm_zero, mul_zero]
  linarith [norm_nonneg f]

/-- **Counterexample to the Lower Bound of Theorem 8.4 (`main.tex:840-855`).** On `H = ℂ` with
`Ω = Fin 1` (`Measure.count`), `KOp = (1/2) • 1`, `Φ 0 = (1/2) • 1`, `Ψ 0 = (1/2) • 1`, `Λ = 0`,
`Γ = 0`, `B_Φ = B_Ψ = 1/4`, `A = B = 1`, `α = β = σ = 0`, and `γ = 1/2`, all hypotheses of
Theorem 8.4 hold (and `A * (1 - (α + σ + γ * √(B/A))) / (1 + β) = 1/2 > 0`), yet `(Λ, Γ)` is NOT
a continuous `KOp`-bi-`g`-frame. -/
theorem theorem8_4_lowerBound_counterexample :
    ∃ (KOp : ℂ →L[ℂ] ℂ) (Φ Ψ Λ Γ : Fin 1 → ℂ →L[ℂ] ℂ) (B_Φ B_Ψ A B α β σ γ : ℝ),
      IsClosed (KOp.range : Set ℂ) ∧
      IsContinuousGBessel (Measure.count : Measure (Fin 1)) Φ B_Φ ∧
      IsContinuousGBessel (Measure.count : Measure (Fin 1)) Ψ B_Ψ ∧
      IsContinuousKBiGFrame (Measure.count : Measure (Fin 1)) KOp Φ Ψ A B ∧
      (∀ f : ℂ, Integrable (fun ω ↦ (Γ ω).adjoint (Λ ω f)) Measure.count) ∧
      0 ≤ α ∧ α < 1 ∧ 0 ≤ β ∧ β < 1 ∧ 0 ≤ σ ∧ σ < 1 ∧ 0 ≤ γ ∧ γ < 1 ∧
      max (α + σ + γ * Real.sqrt (B / A)) β < 1 ∧
      0 < A * (1 - (α + σ + γ * Real.sqrt (B / A))) / (1 + β) ∧
      (∀ f : ℂ,
        ‖∫ ω, ((Ψ ω).adjoint (Φ ω f) - (Γ ω).adjoint (Λ ω f)) ∂Measure.count‖ ≤
          α * ‖∫ ω, (Ψ ω).adjoint (Φ ω f) ∂Measure.count‖ +
          β * ‖∫ ω, (Γ ω).adjoint (Λ ω f) ∂Measure.count‖ + σ * ‖f‖ + γ * ‖KOp.adjoint f‖) ∧
      ¬ ∃ A' B' : ℝ, IsContinuousKBiGFrame (Measure.count : Measure (Fin 1)) KOp Λ Γ A' B' := by
  obtain ⟨KOp, Φ, Ψ, Λ, Γ, B_Φ, B_Ψ, A, B, α, β, γ, hclosed, hΦ, hΨ, hK, hint,
    hα0, hα1, hβ0, hβ1, hγ0, hγ1, hmax, hpos, hpert, hnot⟩ :=
    theorem8_3_lowerBound_counterexample
  refine ⟨KOp, Φ, Ψ, Λ, Γ, B_Φ, B_Ψ, A, B, α, β, 0, γ, hclosed, hΦ, hΨ, hK, hint,
    hα0, hα1, hβ0, hβ1, le_rfl, zero_lt_one, hγ0, hγ1,
    by simpa [add_zero] using hmax, by simpa [add_zero] using hpos,
    fun f ↦ by simpa [zero_mul, add_zero] using hpert f, hnot⟩

section UpperBesselAndRepairs

variable {𝕜 Ω H : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {K : Ω → Type*} [∀ ω, NormedAddCommGroup (K ω)]
  [∀ ω, InnerProductSpace 𝕜 (K ω)] [∀ ω, CompleteSpace (K ω)]

private lemma norm_integral_adjoint_le_sqrt_mul [NormedSpace ℝ H]
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {B_Φ B_Ψ : ℝ}
    (hΦ : IsContinuousGBessel μ Φ B_Φ) (hΨ : IsContinuousGBessel μ Ψ B_Ψ)
    (hint : ∀ f : H, Integrable (fun ω ↦ (Ψ ω).adjoint (Φ ω f)) μ) (f : H) :
    ‖∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ‖ ≤ Real.sqrt (B_Φ * B_Ψ) * ‖f‖ := by
  rcases isContinuousGBessel_iff.mp hΦ with ⟨hBΦ, hfΦ⟩
  rcases isContinuousGBessel_iff.mp hΨ with ⟨hBΨ, hfΨ⟩
  set x : H := ∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ
  rcases hfΦ f with ⟨hΦ_int, hΦ_le⟩
  rcases hfΨ x with ⟨hΨ_int, hΨ_le⟩
  by_cases hx : x = 0
  · rw [hx, norm_zero]; positivity
  · have hu_meas : AEStronglyMeasurable (fun ω ↦ ‖Φ ω f‖) μ :=
      (Real.continuous_sqrt.comp_aestronglyMeasurable hΦ_int.aestronglyMeasurable).congr
        (.of_forall fun ω ↦ Real.sqrt_sq (norm_nonneg _))
    have hv_meas : AEStronglyMeasurable (fun ω ↦ ‖Ψ ω x‖) μ :=
      (Real.continuous_sqrt.comp_aestronglyMeasurable hΨ_int.aestronglyMeasurable).congr
        (.of_forall fun ω ↦ Real.sqrt_sq (norm_nonneg _))
    have h2 : (ENNReal.ofReal 2 : ENNReal) = 2 := by norm_num
    have hu_memLp : MemLp (fun ω ↦ ‖Φ ω f‖) (ENNReal.ofReal 2) μ := by
      rwa [h2, memLp_two_iff_integrable_sq hu_meas]
    have hv_memLp : MemLp (fun ω ↦ ‖Ψ ω x‖) (ENNReal.ofReal 2) μ := by
      rwa [h2, memLp_two_iff_integrable_sq hv_meas]
    have huv_int : Integrable (fun ω ↦ ‖Φ ω f‖ * ‖Ψ ω x‖) μ := by
      refine Integrable.mono' ((hΦ_int.add hΨ_int).div_const 2) (hu_meas.mul hv_meas)
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      change ‖Φ ω f‖ * ‖Ψ ω x‖ ≤ (‖Φ ω f‖ ^ 2 + ‖Ψ ω x‖ ^ 2) / 2
      nlinarith [sq_nonneg (‖Φ ω f‖ - ‖Ψ ω x‖)]
    have hcs : ∫ ω, ‖Φ ω f‖ * ‖Ψ ω x‖ ∂μ ≤ (Real.sqrt (B_Φ * B_Ψ) * ‖f‖) * ‖x‖ := by
      calc ∫ ω, ‖Φ ω f‖ * ‖Ψ ω x‖ ∂μ
          ≤ (∫ ω, ‖Φ ω f‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
              (∫ ω, ‖Ψ ω x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
            MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (by constructor <;> norm_num)
              (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun _ ↦ norm_nonneg _)
              hu_memLp hv_memLp
        _ = Real.sqrt (∫ ω, ‖Φ ω f‖ ^ 2 ∂μ) * Real.sqrt (∫ ω, ‖Ψ ω x‖ ^ 2 ∂μ) := by
            simp [Real.sqrt_eq_rpow]
        _ ≤ Real.sqrt (B_Φ * ‖f‖ ^ 2) * Real.sqrt (B_Ψ * ‖x‖ ^ 2) := by gcongr
        _ = (Real.sqrt B_Φ * ‖f‖) * (Real.sqrt B_Ψ * ‖x‖) := by
            rw [Real.sqrt_mul hBΦ.le, Real.sqrt_mul hBΨ.le,
              Real.sqrt_sq (norm_nonneg f), Real.sqrt_sq (norm_nonneg x)]
        _ = (Real.sqrt (B_Φ * B_Ψ) * ‖f‖) * ‖x‖ := by rw [Real.sqrt_mul hBΦ.le]; ring
    have hx_sq : ‖x‖ * ‖x‖ ≤ (Real.sqrt (B_Φ * B_Ψ) * ‖f‖) * ‖x‖ := by
      calc ‖x‖ * ‖x‖ = ‖x‖ ^ 2 := by ring
        _ = RCLike.re ⟪x, x⟫_𝕜 := InnerProductSpace.norm_sq_eq_re_inner x
        _ ≤ ‖⟪x, x⟫_𝕜‖ := RCLike.re_le_norm _
        _ = ‖∫ ω, ⟪Φ ω f, Ψ ω x⟫_𝕜 ∂μ‖ := by rw [inner_integral_adjoint_left (hint f) x]
        _ ≤ ∫ ω, ‖⟪Φ ω f, Ψ ω x⟫_𝕜‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ ω, ‖Φ ω f‖ * ‖Ψ ω x‖ ∂μ :=
            integral_mono (integrable_inner_pair (hint f) x).norm huv_int fun ω ↦
              norm_inner_le_norm (Φ ω f) (Ψ ω x)
        _ ≤ (Real.sqrt (B_Φ * B_Ψ) * ‖f‖) * ‖x‖ := hcs
    exact le_of_mul_le_mul_right hx_sq (norm_pos_iff.mpr hx)

private lemma norm_adjoint_le_sqrt_div_of_kBiGFrame
    {μ : Measure Ω} {KOp : H →L[𝕜] H} {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {A B : ℝ}
    (hK : IsContinuousKBiGFrame μ KOp Φ Ψ A B) (f : H) :
    ‖KOp.adjoint f‖ ≤ Real.sqrt (B / A) * ‖f‖ := by
  rcases isContinuousKBiGFrame_iff.mp hK with ⟨hA, hAB, hf⟩
  rcases hf f with ⟨_, _, hlo, hhi⟩
  have hle : A * ‖KOp.adjoint f‖ ^ 2 ≤ B * ‖f‖ ^ 2 := hlo.trans hhi
  have hdiv : ‖KOp.adjoint f‖ ^ 2 ≤ (B / A) * ‖f‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hA]; linarith
  have hsq : ‖KOp.adjoint f‖ ^ 2 ≤ (Real.sqrt (B / A) * ‖f‖) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt (div_pos (hA.trans_le hAB) hA).le]
  nlinarith [norm_nonneg (KOp.adjoint f), mul_nonneg (Real.sqrt_nonneg (B / A)) (norm_nonneg f)]

private lemma upperBiGBessel_of_general_perturbation [NormedSpace ℝ H]
    {μ : Measure Ω} {KOp : H →L[𝕜] H} {Φ Ψ Λ Γ : ∀ ω : Ω, H →L[𝕜] K ω}
    {B_Φ B_Ψ A B α β σ γ : ℝ}
    (hΦ : IsContinuousGBessel μ Φ B_Φ) (hΨ : IsContinuousGBessel μ Ψ B_Ψ)
    (hK : IsContinuousKBiGFrame μ KOp Φ Ψ A B)
    (hint_ΛΓ : ∀ f : H, Integrable (fun ω ↦ (Γ ω).adjoint (Λ ω f)) μ)
    (hα0 : 0 ≤ α) (_hβ0 : 0 ≤ β) (hβ1 : β < 1) (hσ0 : 0 ≤ σ) (hγ0 : 0 ≤ γ)
    (hpert : ∀ f : H,
      ‖∫ ω, ((Ψ ω).adjoint (Φ ω f) - (Γ ω).adjoint (Λ ω f)) ∂μ‖ ≤
        α * ‖∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ‖ +
        β * ‖∫ ω, (Γ ω).adjoint (Λ ω f) ∂μ‖ + σ * ‖f‖ + γ * ‖KOp.adjoint f‖) :
    IsContinuousBiGBessel μ Λ Γ
      (((1 + α) * Real.sqrt (B_Φ * B_Ψ) + σ + γ * Real.sqrt (B / A)) / (1 - β)) := by
  have hBΦ : 0 < B_Φ := (isContinuousGBessel_iff.mp hΦ).1
  have hBΨ : 0 < B_Ψ := (isContinuousGBessel_iff.mp hΨ).1
  have hA : 0 < A := (isContinuousKBiGFrame_iff.mp hK).1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  set B' : ℝ := ((1 + α) * Real.sqrt (B_Φ * B_Ψ) + σ + γ * Real.sqrt (B / A)) / (1 - β)
  have hB' : 0 < B' := by
    have hsq_pos : 0 < Real.sqrt (B_Φ * B_Ψ) := Real.sqrt_pos.mpr (mul_pos hBΦ hBΨ)
    have hγ_nonneg : 0 ≤ γ * Real.sqrt (B / A) := mul_nonneg hγ0 (Real.sqrt_nonneg _)
    exact div_pos (by nlinarith) h1β
  refine isContinuousBiGBessel_iff.mpr ⟨hB', fun f ↦ ⟨hint_ΛΓ f, ?_⟩⟩
  have hint_ΦΨ := ((isContinuousKBiGFrame_iff.mp hK).2.2 f).1
  set x := ∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ
  set y := ∫ ω, (Γ ω).adjoint (Λ ω f) ∂μ
  have htri : ‖y‖ ≤ ‖∫ ω, ((Ψ ω).adjoint (Φ ω f) - (Γ ω).adjoint (Λ ω f)) ∂μ‖ + ‖x‖ := by
    rw [integral_sub hint_ΦΨ (hint_ΛΓ f)]
    simpa [sub_eq_add_neg, norm_neg, add_comm] using norm_sub_le_norm_sub_add_norm_sub (0 : H) x y
  have hnorm_ΦΨ := norm_integral_adjoint_le_sqrt_mul hΦ hΨ
    (fun g ↦ ((isContinuousKBiGFrame_iff.mp hK).2.2 g).1) f
  have hnorm_K := norm_adjoint_le_sqrt_div_of_kBiGFrame hK f
  have h1 := htri.trans (add_le_add_left (hpert f) _)
  have h2 := mul_le_mul_of_nonneg_left hnorm_ΦΨ (by linarith : 0 ≤ 1 + α)
  have h3 := mul_le_mul_of_nonneg_left hnorm_K hγ0
  have hop_norm : ‖y‖ ≤ B' * ‖f‖ := by
    rw [show B' * ‖f‖ =
        (((1 + α) * Real.sqrt (B_Φ * B_Ψ) + σ + γ * Real.sqrt (B / A)) * ‖f‖) / (1 - β) by
      simp only [B']; ring]
    exact (le_div_iff₀ h1β).mpr (by linarith)
  calc ‖∫ ω, ⟪Λ ω f, Γ ω f⟫_𝕜 ∂μ‖
      = ‖⟪y, f⟫_𝕜‖ := by rw [← inner_integral_adjoint_left (hint_ΛΓ f) f]
    _ ≤ ‖y‖ * ‖f‖ := norm_inner_le_norm _ _
    _ ≤ (B' * ‖f‖) * ‖f‖ := mul_le_mul_of_nonneg_right hop_norm (norm_nonneg f)
    _ = B' * ‖f‖ ^ 2 := by ring

/-- **Unconditional Upper Bessel Bound of Theorem 8.1 (`main.tex:733-745`).** Under the hypotheses
of Theorem 8.1, `(Λ, Γ)` is a continuous bi-`g`-Bessel sequence for `H` with bound
`((1 + α) * √(B_Φ * B_Ψ) + γ) / (1 - β)`. -/
theorem theorem8_1_upperBessel [NormedSpace ℝ H]
    {μ : Measure Ω} {KOp : H →L[𝕜] H} {Φ Ψ Λ Γ : ∀ ω : Ω, H →L[𝕜] K ω} {B_Φ B_Ψ A B α β γ : ℝ}
    (_hK_closed : IsClosed (KOp.range : Set H))
    (hΦ : IsContinuousGBessel μ Φ B_Φ) (hΨ : IsContinuousGBessel μ Ψ B_Ψ)
    (hK : IsContinuousKBiGFrame μ KOp Φ Ψ A B)
    (hint_ΛΓ : ∀ f : H, Integrable (fun ω ↦ (Γ ω).adjoint (Λ ω f)) μ)
    (hα0 : 0 ≤ α) (_hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hγ0 : 0 ≤ γ) (_hγ1 : γ < 1) (_hmax : max (α + γ) β < 1)
    (hpert : ∀ f : H,
      ‖∫ ω, ((Ψ ω).adjoint (Φ ω f) - (Γ ω).adjoint (Λ ω f)) ∂μ‖ ≤
        α * ‖∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ‖ +
        β * ‖∫ ω, (Γ ω).adjoint (Λ ω f) ∂μ‖ + γ * ‖f‖) :
    IsContinuousBiGBessel μ Λ Γ (((1 + α) * Real.sqrt (B_Φ * B_Ψ) + γ) / (1 - β)) := by
  simpa only [zero_mul, add_zero] using
    upperBiGBessel_of_general_perturbation hΦ hΨ hK hint_ΛΓ hα0 hβ0 hβ1 hγ0 le_rfl
      fun f ↦ by simpa only [zero_mul, add_zero] using hpert f

/-- **Unconditional Upper Bessel Bound of Corollary 8.2 (`main.tex:806-823`).** Under the
hypotheses of Corollary 8.2, `(Λ, Γ)` is a continuous bi-`g`-Bessel sequence for `H` with bound
`√(B_Φ * B_Ψ) + D * √(B / A)`. -/
theorem corollary8_2_upperBessel [NormedSpace ℝ H]
    {μ : Measure Ω} {KOp : H →L[𝕜] H} {Φ Ψ Λ Γ : ∀ ω : Ω, H →L[𝕜] K ω} {B_Φ B_Ψ A B D : ℝ}
    (_hK_closed : IsClosed (KOp.range : Set H))
    (hΦ : IsContinuousGBessel μ Φ B_Φ) (hΨ : IsContinuousGBessel μ Ψ B_Ψ)
    (hK : IsContinuousKBiGFrame μ KOp Φ Ψ A B)
    (hint_ΛΓ : ∀ f : H, Integrable (fun ω ↦ (Γ ω).adjoint (Λ ω f)) μ) (hD0 : 0 < D) (_hDA : D < A)
    (hpert : ∀ f : H,
      ‖∫ ω, ((Ψ ω).adjoint (Φ ω f) - (Γ ω).adjoint (Λ ω f)) ∂μ‖ ≤ D * ‖KOp.adjoint f‖) :
    IsContinuousBiGBessel μ Λ Γ (Real.sqrt (B_Φ * B_Ψ) + D * Real.sqrt (B / A)) := by
  simpa only [add_zero, one_mul, sub_zero, div_one] using
    upperBiGBessel_of_general_perturbation hΦ hΨ hK hint_ΛΓ le_rfl le_rfl one_pos le_rfl hD0.le
      fun f ↦ by simpa only [zero_mul, zero_add] using hpert f

/-- **Unconditional Upper Bessel Bound of Theorem 8.3 (`main.tex:824-839`).** Under the hypotheses
of Theorem 8.3, `(Λ, Γ)` is a continuous bi-`g`-Bessel sequence for `H` with bound
`((1 + α) * √(B_Φ * B_Ψ) + γ * √(B / A)) / (1 - β)`. -/
theorem theorem8_3_upperBessel [NormedSpace ℝ H]
    {μ : Measure Ω} {KOp : H →L[𝕜] H} {Φ Ψ Λ Γ : ∀ ω : Ω, H →L[𝕜] K ω} {B_Φ B_Ψ A B α β γ : ℝ}
    (_hK_closed : IsClosed (KOp.range : Set H))
    (hΦ : IsContinuousGBessel μ Φ B_Φ) (hΨ : IsContinuousGBessel μ Ψ B_Ψ)
    (hK : IsContinuousKBiGFrame μ KOp Φ Ψ A B)
    (hint_ΛΓ : ∀ f : H, Integrable (fun ω ↦ (Γ ω).adjoint (Λ ω f)) μ)
    (hα0 : 0 ≤ α) (_hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hγ0 : 0 ≤ γ) (_hγ1 : γ < 1) (_hmax : max (α + γ * Real.sqrt (B / A)) β < 1)
    (hpert : ∀ f : H,
      ‖∫ ω, ((Ψ ω).adjoint (Φ ω f) - (Γ ω).adjoint (Λ ω f)) ∂μ‖ ≤
        α * ‖∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ‖ +
        β * ‖∫ ω, (Γ ω).adjoint (Λ ω f) ∂μ‖ + γ * ‖KOp.adjoint f‖) :
    IsContinuousBiGBessel μ Λ Γ
      (((1 + α) * Real.sqrt (B_Φ * B_Ψ) + γ * Real.sqrt (B / A)) / (1 - β)) := by
  simpa only [add_zero] using
    upperBiGBessel_of_general_perturbation hΦ hΨ hK hint_ΛΓ hα0 hβ0 hβ1 le_rfl hγ0
      fun f ↦ by simpa only [zero_mul, add_zero] using hpert f

/-- **Unconditional Upper Bessel Bound of Theorem 8.4 (`main.tex:840-855`).** Under the hypotheses
of Theorem 8.4, `(Λ, Γ)` is a continuous bi-`g`-Bessel sequence for `H` with bound
`((1 + α) * √(B_Φ * B_Ψ) + σ + γ * √(B / A)) / (1 - β)`. -/
theorem theorem8_4_upperBessel [NormedSpace ℝ H]
    {μ : Measure Ω} {KOp : H →L[𝕜] H} {Φ Ψ Λ Γ : ∀ ω : Ω, H →L[𝕜] K ω} {B_Φ B_Ψ A B α β σ γ : ℝ}
    (_hK_closed : IsClosed (KOp.range : Set H))
    (hΦ : IsContinuousGBessel μ Φ B_Φ) (hΨ : IsContinuousGBessel μ Ψ B_Ψ)
    (hK : IsContinuousKBiGFrame μ KOp Φ Ψ A B)
    (hint_ΛΓ : ∀ f : H, Integrable (fun ω ↦ (Γ ω).adjoint (Λ ω f)) μ)
    (hα0 : 0 ≤ α) (_hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hσ0 : 0 ≤ σ) (_hσ1 : σ < 1) (hγ0 : 0 ≤ γ) (_hγ1 : γ < 1)
    (_hmax : max (α + σ + γ * Real.sqrt (B / A)) β < 1)
    (hpert : ∀ f : H,
      ‖∫ ω, ((Ψ ω).adjoint (Φ ω f) - (Γ ω).adjoint (Λ ω f)) ∂μ‖ ≤
        α * ‖∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ‖ +
        β * ‖∫ ω, (Γ ω).adjoint (Λ ω f) ∂μ‖ + σ * ‖f‖ + γ * ‖KOp.adjoint f‖) :
    IsContinuousBiGBessel μ Λ Γ
      (((1 + α) * Real.sqrt (B_Φ * B_Ψ) + σ + γ * Real.sqrt (B / A)) / (1 - β)) :=
  upperBiGBessel_of_general_perturbation hΦ hΨ hK hint_ΛΓ hα0 hβ0 hβ1 hσ0 hγ0 hpert

/-- **General Lower-Form Repair for Continuous bi-`g`-Bessel Perturbations.** Any continuous
bi-`g`-Bessel sequence `(Λ, Γ)` with bound `B'` whose quadratic form `∫ ω, ⟪Λ_ω f, Γ_ω f⟫_𝕜 ∂μ`
is real-valued and satisfies `c * ‖KOp^* f‖^2 ≤ Re ∫ ω, ⟪Λ_ω f, Γ_ω f⟫_𝕜 ∂μ` (`c > 0`) is a
continuous `KOp`-bi-`g`-frame with bounds `min c B'` and `B'` (and sharp lower bound `c` when
`c ≤ B'`). -/
theorem isContinuousKBiGFrame_of_isContinuousBiGBessel_of_lowerForm
    {μ : Measure Ω} {KOp : H →L[𝕜] H} {Λ Γ : ∀ ω : Ω, H →L[𝕜] K ω} {c B' : ℝ}
    (hbessel : IsContinuousBiGBessel μ Λ Γ B') (hc : 0 < c)
    (hreal : ∀ f : H, RCLike.im (∫ ω, ⟪Λ ω f, Γ ω f⟫_𝕜 ∂μ) = 0)
    (hlower : ∀ f : H, c * ‖KOp.adjoint f‖ ^ 2 ≤ RCLike.re (∫ ω, ⟪Λ ω f, Γ ω f⟫_𝕜 ∂μ)) :
    IsContinuousKBiGFrame μ KOp Λ Γ (min c B') B' := by
  rcases isContinuousBiGBessel_iff.mp hbessel with ⟨hB', hf⟩
  refine isContinuousKBiGFrame_iff.mpr ⟨lt_min hc hB', min_le_right _ _, fun f ↦ ?_⟩
  rcases hf f with ⟨hint, hnorm⟩
  refine ⟨hint, hreal f, ?_, (RCLike.re_le_norm _).trans hnorm⟩
  calc min c B' * ‖KOp.adjoint f‖ ^ 2
      ≤ c * ‖KOp.adjoint f‖ ^ 2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    _ ≤ RCLike.re (∫ ω, ⟪Λ ω f, Γ ω f⟫_𝕜 ∂μ) := hlower f

private lemma lowerForm_of_form_pert
    {μ : Measure Ω} {KOp : H →L[𝕜] H} {Φ Ψ Λ Γ : ∀ ω : Ω, H →L[𝕜] K ω} {A B η : ℝ}
    (hK : IsContinuousKBiGFrame μ KOp Φ Ψ A B)
    (hint_ΛΓ : ∀ f : H, Integrable (fun ω ↦ (Γ ω).adjoint (Λ ω f)) μ)
    (hform_pert : ∀ f : H,
      RCLike.re (∫ ω, (⟪Φ ω f, Ψ ω f⟫_𝕜 - ⟪Λ ω f, Γ ω f⟫_𝕜) ∂μ) ≤
        η * A * ‖KOp.adjoint f‖ ^ 2) (f : H) :
    (1 - η) * A * ‖KOp.adjoint f‖ ^ 2 ≤ RCLike.re (∫ ω, ⟪Λ ω f, Γ ω f⟫_𝕜 ∂μ) := by
  have hint_ΦΨ := integrable_inner_pair ((isContinuousKBiGFrame_iff.mp hK).2.2 f).1 f
  have hsub := integral_sub hint_ΦΨ (integrable_inner_pair (hint_ΛΓ f) f)
  have hfp := hform_pert f
  rw [hsub, map_sub] at hfp
  have hK_lo := ((isContinuousKBiGFrame_iff.mp hK).2.2 f).2.2.1
  linarith

/-- **Sharp Lower-Bound Repair for Section 8 (Theorem 8.4).** Assume the hypotheses of Theorem 8.4
together with real-valuedness of `∫ ω, ⟪Λ_ω f, Γ_ω f⟫_𝕜 ∂μ` and the sharp lower-form
perturbation condition
`RCLike.re (∫ ω, (⟪Φ_ω f, Ψ_ω f⟫_𝕜 - ⟪Λ_ω f, Γ_ω f⟫_𝕜) ∂μ) ≤ η * A * ‖KOp^* f‖ ^ 2`
for some `η ∈ [0, 1)`. Then `(Λ, Γ)` is a continuous `KOp`-bi-`g`-frame with upper bound
`B' = ((1 + α) * √(B_Φ * B_Ψ) + σ + γ * √(B / A)) / (1 - β)`, lower bound `min ((1 - η) * A) B'`,
and sharp lower form bound `(1 - η) * A * ‖KOp^* f‖ ^ 2 ≤ Re (∫ ω, ⟪Λ_ω f, Γ_ω f⟫_𝕜 ∂μ)`. -/
theorem theorem8_4_sharp_repair [NormedSpace ℝ H]
    {μ : Measure Ω} {KOp : H →L[𝕜] H} {Φ Ψ Λ Γ : ∀ ω : Ω, H →L[𝕜] K ω}
    {B_Φ B_Ψ A B α β σ γ η : ℝ}
    (hK_closed : IsClosed (KOp.range : Set H))
    (hΦ : IsContinuousGBessel μ Φ B_Φ) (hΨ : IsContinuousGBessel μ Ψ B_Ψ)
    (hK : IsContinuousKBiGFrame μ KOp Φ Ψ A B)
    (hint_ΛΓ : ∀ f : H, Integrable (fun ω ↦ (Γ ω).adjoint (Λ ω f)) μ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hmax : max (α + σ + γ * Real.sqrt (B / A)) β < 1)
    (hpert : ∀ f : H,
      ‖∫ ω, ((Ψ ω).adjoint (Φ ω f) - (Γ ω).adjoint (Λ ω f)) ∂μ‖ ≤
        α * ‖∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ‖ +
        β * ‖∫ ω, (Γ ω).adjoint (Λ ω f) ∂μ‖ + σ * ‖f‖ + γ * ‖KOp.adjoint f‖)
    (_hη0 : 0 ≤ η) (hη1 : η < 1)
    (hreal : ∀ f : H, RCLike.im (∫ ω, ⟪Λ ω f, Γ ω f⟫_𝕜 ∂μ) = 0)
    (hform_pert : ∀ f : H,
      RCLike.re (∫ ω, (⟪Φ ω f, Ψ ω f⟫_𝕜 - ⟪Λ ω f, Γ ω f⟫_𝕜) ∂μ) ≤
        η * A * ‖KOp.adjoint f‖ ^ 2) :
    IsContinuousKBiGFrame μ KOp Λ Γ
        (min ((1 - η) * A)
          (((1 + α) * Real.sqrt (B_Φ * B_Ψ) + σ + γ * Real.sqrt (B / A)) / (1 - β)))
        (((1 + α) * Real.sqrt (B_Φ * B_Ψ) + σ + γ * Real.sqrt (B / A)) / (1 - β)) ∧
      ∀ f : H,
        (1 - η) * A * ‖KOp.adjoint f‖ ^ 2 ≤ RCLike.re (∫ ω, ⟪Λ ω f, Γ ω f⟫_𝕜 ∂μ) :=
  ⟨isContinuousKBiGFrame_of_isContinuousBiGBessel_of_lowerForm
    (theorem8_4_upperBessel hK_closed hΦ hΨ hK hint_ΛΓ hα0 hα1 hβ0 hβ1 hσ0 hσ1 hγ0 hγ1 hmax hpert)
    (mul_pos (sub_pos.mpr hη1) (isContinuousKBiGFrame_iff.mp hK).1)
    hreal (lowerForm_of_form_pert hK hint_ΛΓ hform_pert),
   lowerForm_of_form_pert hK hint_ΛΓ hform_pert⟩

/-- **Sharp Lower-Bound Repair for Theorem 8.1.** Specialization of `theorem8_4_sharp_repair`
for Theorem 8.1's perturbation bound. -/
theorem theorem8_1_sharp_repair [NormedSpace ℝ H]
    {μ : Measure Ω} {KOp : H →L[𝕜] H} {Φ Ψ Λ Γ : ∀ ω : Ω, H →L[𝕜] K ω}
    {B_Φ B_Ψ A B α β γ η : ℝ}
    (hK_closed : IsClosed (KOp.range : Set H))
    (hΦ : IsContinuousGBessel μ Φ B_Φ) (hΨ : IsContinuousGBessel μ Ψ B_Ψ)
    (hK : IsContinuousKBiGFrame μ KOp Φ Ψ A B)
    (hint_ΛΓ : ∀ f : H, Integrable (fun ω ↦ (Γ ω).adjoint (Λ ω f)) μ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hmax : max (α + γ) β < 1)
    (hpert : ∀ f : H,
      ‖∫ ω, ((Ψ ω).adjoint (Φ ω f) - (Γ ω).adjoint (Λ ω f)) ∂μ‖ ≤
        α * ‖∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ‖ +
        β * ‖∫ ω, (Γ ω).adjoint (Λ ω f) ∂μ‖ + γ * ‖f‖)
    (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hreal : ∀ f : H, RCLike.im (∫ ω, ⟪Λ ω f, Γ ω f⟫_𝕜 ∂μ) = 0)
    (hform_pert : ∀ f : H,
      RCLike.re (∫ ω, (⟪Φ ω f, Ψ ω f⟫_𝕜 - ⟪Λ ω f, Γ ω f⟫_𝕜) ∂μ) ≤
        η * A * ‖KOp.adjoint f‖ ^ 2) :
    IsContinuousKBiGFrame μ KOp Λ Γ
        (min ((1 - η) * A) (((1 + α) * Real.sqrt (B_Φ * B_Ψ) + γ) / (1 - β)))
        (((1 + α) * Real.sqrt (B_Φ * B_Ψ) + γ) / (1 - β)) ∧
      ∀ f : H,
        (1 - η) * A * ‖KOp.adjoint f‖ ^ 2 ≤ RCLike.re (∫ ω, ⟪Λ ω f, Γ ω f⟫_𝕜 ∂μ) := by
  simpa only [zero_mul, add_zero] using
    theorem8_4_sharp_repair hK_closed hΦ hΨ hK hint_ΛΓ hα0 hα1 hβ0 hβ1 hγ0 hγ1
      le_rfl zero_lt_one (by simpa using hmax)
      (fun f ↦ by simpa only [zero_mul, add_zero] using hpert f) hη0 hη1 hreal hform_pert

/-- **Sharp Lower-Bound Repair for Corollary 8.2.** Under Corollary 8.2's hypotheses together with
real-valuedness and the sharp lower-form bound with `η ∈ [0, 1)`, `(Λ, Γ)` is a continuous
`KOp`-bi-`g`-frame with upper bound `√(B_Φ * B_Ψ) + D * √(B / A)`. -/
theorem corollary8_2_sharp_repair [NormedSpace ℝ H]
    {μ : Measure Ω} {KOp : H →L[𝕜] H} {Φ Ψ Λ Γ : ∀ ω : Ω, H →L[𝕜] K ω}
    {B_Φ B_Ψ A B D η : ℝ}
    (hK_closed : IsClosed (KOp.range : Set H))
    (hΦ : IsContinuousGBessel μ Φ B_Φ) (hΨ : IsContinuousGBessel μ Ψ B_Ψ)
    (hK : IsContinuousKBiGFrame μ KOp Φ Ψ A B)
    (hint_ΛΓ : ∀ f : H, Integrable (fun ω ↦ (Γ ω).adjoint (Λ ω f)) μ)
    (hD0 : 0 < D) (hDA : D < A)
    (hpert : ∀ f : H,
      ‖∫ ω, ((Ψ ω).adjoint (Φ ω f) - (Γ ω).adjoint (Λ ω f)) ∂μ‖ ≤ D * ‖KOp.adjoint f‖)
    (_hη0 : 0 ≤ η) (hη1 : η < 1)
    (hreal : ∀ f : H, RCLike.im (∫ ω, ⟪Λ ω f, Γ ω f⟫_𝕜 ∂μ) = 0)
    (hform_pert : ∀ f : H,
      RCLike.re (∫ ω, (⟪Φ ω f, Ψ ω f⟫_𝕜 - ⟪Λ ω f, Γ ω f⟫_𝕜) ∂μ) ≤
        η * A * ‖KOp.adjoint f‖ ^ 2) :
    IsContinuousKBiGFrame μ KOp Λ Γ
        (min ((1 - η) * A) (Real.sqrt (B_Φ * B_Ψ) + D * Real.sqrt (B / A)))
        (Real.sqrt (B_Φ * B_Ψ) + D * Real.sqrt (B / A)) ∧
      ∀ f : H,
        (1 - η) * A * ‖KOp.adjoint f‖ ^ 2 ≤ RCLike.re (∫ ω, ⟪Λ ω f, Γ ω f⟫_𝕜 ∂μ) :=
  ⟨isContinuousKBiGFrame_of_isContinuousBiGBessel_of_lowerForm
    (corollary8_2_upperBessel hK_closed hΦ hΨ hK hint_ΛΓ hD0 hDA hpert)
    (mul_pos (sub_pos.mpr hη1) (isContinuousKBiGFrame_iff.mp hK).1)
    hreal (lowerForm_of_form_pert hK hint_ΛΓ hform_pert),
   lowerForm_of_form_pert hK hint_ΛΓ hform_pert⟩

/-- **Sharp Lower-Bound Repair for Theorem 8.3.** Specialization of `theorem8_4_sharp_repair`
with `σ = 0`. -/
theorem theorem8_3_sharp_repair [NormedSpace ℝ H]
    {μ : Measure Ω} {KOp : H →L[𝕜] H} {Φ Ψ Λ Γ : ∀ ω : Ω, H →L[𝕜] K ω}
    {B_Φ B_Ψ A B α β γ η : ℝ}
    (hK_closed : IsClosed (KOp.range : Set H))
    (hΦ : IsContinuousGBessel μ Φ B_Φ) (hΨ : IsContinuousGBessel μ Ψ B_Ψ)
    (hK : IsContinuousKBiGFrame μ KOp Φ Ψ A B)
    (hint_ΛΓ : ∀ f : H, Integrable (fun ω ↦ (Γ ω).adjoint (Λ ω f)) μ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hmax : max (α + γ * Real.sqrt (B / A)) β < 1)
    (hpert : ∀ f : H,
      ‖∫ ω, ((Ψ ω).adjoint (Φ ω f) - (Γ ω).adjoint (Λ ω f)) ∂μ‖ ≤
        α * ‖∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ‖ +
        β * ‖∫ ω, (Γ ω).adjoint (Λ ω f) ∂μ‖ + γ * ‖KOp.adjoint f‖)
    (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hreal : ∀ f : H, RCLike.im (∫ ω, ⟪Λ ω f, Γ ω f⟫_𝕜 ∂μ) = 0)
    (hform_pert : ∀ f : H,
      RCLike.re (∫ ω, (⟪Φ ω f, Ψ ω f⟫_𝕜 - ⟪Λ ω f, Γ ω f⟫_𝕜) ∂μ) ≤
        η * A * ‖KOp.adjoint f‖ ^ 2) :
    IsContinuousKBiGFrame μ KOp Λ Γ
        (min ((1 - η) * A) (((1 + α) * Real.sqrt (B_Φ * B_Ψ) + γ * Real.sqrt (B / A)) / (1 - β)))
        (((1 + α) * Real.sqrt (B_Φ * B_Ψ) + γ * Real.sqrt (B / A)) / (1 - β)) ∧
      ∀ f : H,
        (1 - η) * A * ‖KOp.adjoint f‖ ^ 2 ≤ RCLike.re (∫ ω, ⟪Λ ω f, Γ ω f⟫_𝕜 ∂μ) := by
  simpa only [add_zero] using
    theorem8_4_sharp_repair hK_closed hΦ hΨ hK hint_ΛΓ hα0 hα1 hβ0 hβ1 le_rfl
      zero_lt_one hγ0 hγ1 (by simpa only [add_zero] using hmax)
      (fun f ↦ by simpa only [zero_mul, add_zero] using hpert f) hη0 hη1 hreal hform_pert

end UpperBesselAndRepairs

end Section8

end Papers.arxiv_2404_09743
