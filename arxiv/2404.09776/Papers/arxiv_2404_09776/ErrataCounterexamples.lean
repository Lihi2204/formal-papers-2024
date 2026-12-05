module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Kangkang Deng, Hui Zhang, "A
   cut-and-project perspective for linearized Bregman iterations", arXiv:2404.09776,
   https://arxiv.org/abs/2404.09776, DOI: https://doi.org/10.1093/imanum/drag022. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09776.RatesAndLinear
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Explicit Counterexamples for Source Discrepancies in `arXiv:2404.09776`

Explicit, zero-`sorry`, genuine-carrier counterexamples for compiled source discrepancies in
`N-LBreI.tex` under standard Lean axioms inside
`namespace Papers.arxiv_2404_09776` (complementary to `exists_dualSol_not_mem_Ioc_div` in
`HalfspaceProjection.lean` and `exists_sublinear_smooth_erratum_counterexample` in
`RatesAndLinear.lean`):

- `exists_l1HalfNorm_erratum_counterexample`: unsquared `ω₀(x) = λ‖x‖₁ + (1/2)‖x‖₂`
  (`N-LBreI.tex:641, 667`) fails strong convexity for all `μ > 0`, has `ω₀*(!₂[2]) = ⊤`, and
  fails `\omega^*(x^*) = (1/2)‖S_λ(x^*)‖^2` (`N-LBreI.tex:658`).
- `exists_softThreshold_min_erratum_counterexample`: printed `min(|u| - λ, 0) * sign(u)`
  (`N-LBreI.tex:110, 648`) disagrees with `Real.softThreshold` at both `u = 2` and `u = 1 / 2`,
  and differs from `∇ω₁*(2)` for `ω₁(x) = |x| + (1/2) x^2`.
- `exists_coro002_unrestricted_bregmanGrowth_counterexample`: Corollary `\ref{coro002}`
  (`N-LBreI.tex:836–862`) holds on `Set.range A.adjoint` (`HasBregmanGrowthOn`) but fails
  globally (`¬ HasBregmanGrowth`) when `x* ∉ R(Aᵀ)`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2404_09776

/-! ### Private Euclidean and Strong-Convexity Helpers -/

section Helpers

private lemma vec1_norm_eq (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg x) (abs_nonneg _)).mp hsq

private lemma vec1_inner (x y : EuclideanSpace ℝ (Fin 1)) : ⟪x, y⟫_ℝ = x 0 * y 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]
  simp [RCLike.inner_apply, mul_comm]

private lemma vec2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma vec2_inner (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

private lemma strongConvexOn_half_norm_sq_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    StrongConvexOn Set.univ (1 : ℝ) (fun x : E ↦ (1 / 2) * ‖x‖ ^ 2) := by
  have hbase := TauCeti.hasLipschitzGrad_half_norm_sq (E := E)
  have heq : (fun x : E ↦ (1 / 2) * ‖x‖ ^ 2) = fun x : E ↦ ‖x‖ ^ 2 / 2 := by
    ext x; ring
  have hgrad : gradient (fun x : E ↦ ‖x‖ ^ 2 / 2) = id :=
    funext fun x ↦ (hasGradientAt_iff_hasFDerivAt.mpr (hbase.hasFDerivAt x)).gradient
  rw [heq]
  refine strongConvexOn_of_forall_add_inner_add_half_le
    (fun x ↦ (hbase.hasFDerivAt x).differentiableAt) fun u v ↦ ?_
  rw [hgrad, id_eq, norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm u v]
  linarith

private lemma toLp2_vec1_zero (a : ℝ) : (!₂[a] : EuclideanSpace ℝ (Fin 1)) 0 = a := rfl

private lemma toLp2_vec2_zero (a b : ℝ) : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 0 = a := rfl

private lemma toLp2_vec2_one (a b : ℝ) : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 1 = b := rfl

private lemma eq_softThreshold_of_mem_bregmanSubdiff_vec2 {lam : ℝ} (hlam : 0 ≤ lam)
    {x xStar : EuclideanSpace ℝ (Fin 2)}
    (hx : xStar ∈ bregmanSubdiff
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ lam * (|z 0| + |z 1|) + (1 / 2) * ‖z‖ ^ 2) x) :
    x = EuclideanSpace.softThreshold lam xStar := by
  rw [mem_bregmanSubdiff_iff] at hx
  refine (EuclideanSpace.proximal_le_forall_iff_eq_softThreshold hlam xStar x).mp fun z ↦ ?_
  have hz := hx z
  have hnx : ‖xStar - x‖ ^ 2 = ‖xStar‖ ^ 2 - 2 * ⟪xStar, x⟫_ℝ + ‖x‖ ^ 2 :=
    norm_sub_sq_real xStar x
  have hnz : ‖xStar - z‖ ^ 2 = ‖xStar‖ ^ 2 - 2 * ⟪xStar, z⟫_ℝ + ‖z‖ ^ 2 :=
    norm_sub_sq_real xStar z
  rw [inner_sub_right] at hz
  simp only [Fin.sum_univ_two]
  linarith

end Helpers

/-! ### 1. Counterexample for Unsquared `(1 / 2) * ‖x‖₂` (`N-LBreI.tex:641, 667`) -/

/-- **Counterexample to unsquared `ω₀(x) = λ‖x‖₁ + (1/2)‖x‖₂` (`N-LBreI.tex:641, 667`)**:
for `λ = 1` on `EuclideanSpace ℝ (Fin 1)`, `ω₀(x) = |x 0| + (1/2)‖x‖` fails `StrongConvexOn`
for every `μ > 0`, has `fenchelConjugate (innerₗ _) (fun z ↦ (ω₀ z : EReal)) (!₂[2]) = ⊤`,
and therefore fails `ω₀*(!₂[2]) = (1/2)‖EuclideanSpace.softThreshold 1 (!₂[2])‖^2 = 1/2`. -/
theorem exists_l1HalfNorm_erratum_counterexample :
    let ω₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ |x 0| + (1 / 2) * ‖x‖
    (∀ μ : ℝ, 0 < μ → ¬ StrongConvexOn Set.univ μ ω₀) ∧
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (fun z ↦ (ω₀ z : EReal)) (!₂[2]) = ⊤ ∧
      fenchelConj ω₀ (!₂[2]) = 0 ∧
      (1 / 2 : ℝ) * ‖EuclideanSpace.softThreshold 1 (!₂[2])‖ ^ 2 = 1 / 2 ∧
      fenchelConj ω₀ (!₂[2]) ≠
        (1 / 2 : ℝ) * ‖EuclideanSpace.softThreshold 1 (!₂[2])‖ ^ 2 := by
  intro ω₀
  have hnot_sc : ∀ μ : ℝ, 0 < μ → ¬ StrongConvexOn Set.univ μ ω₀ := by
    intro μ hμ hsc
    have hseg := hsc.2 (mem_univ (!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)))
      (mem_univ (0 : EuclideanSpace ℝ (Fin 1))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : (1 / 2 : ℝ) • (!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) +
        (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 1)) = !₂[(1 / 2 : ℝ)] := by
      ext i; fin_cases i; simp
    have hdiff : (!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) - 0 = !₂[1] := by
      ext i; fin_cases i; simp
    rw [hmid, hdiff] at hseg
    have h0 : ω₀ 0 = 0 := by simp [ω₀]
    have h1 : ω₀ (!₂[1]) = 3 / 2 := by
      simp [ω₀, vec1_norm_eq]; norm_num
    have hhalf : ω₀ (!₂[1 / 2]) = 3 / 4 := by
      simp [ω₀, vec1_norm_eq]; norm_num
    have hn1 : ‖(!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
      rw [vec1_norm_eq]; simp
    simp only [smul_eq_mul, h0, h1, hhalf, hn1] at hseg
    linarith
  have hge : ∀ r : ℝ, (r : EReal) ≤
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (fun z ↦ (ω₀ z : EReal)) (!₂[2]) := fun r ↦ by
    let t : ℝ := max (2 * r) 0
    have ht_nn : 0 ≤ t := le_max_right _ _
    have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (fun z ↦ (ω₀ z : EReal)) (!₂[t]) (!₂[2])
    have hsub : ((innerₗ (EuclideanSpace ℝ (Fin 1)) (!₂[t]) (!₂[2]) : ℝ) : EReal) -
        (ω₀ (!₂[t]) : EReal) = ((1 / 2 * t : ℝ) : EReal) := by
      rw [← EReal.coe_sub]
      congr 1
      rw [innerₗ_apply_apply, vec1_inner]
      simp only [ω₀, vec1_norm_eq]
      simp [abs_of_nonneg ht_nn]
      ring
    rw [hsub] at hfy
    exact (EReal.coe_le_coe_iff.mpr (by linarith [le_max_left (2 * r) 0])).trans hfy
  have htop : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (fun z ↦ (ω₀ z : EReal)) (!₂[2]) = ⊤ := by
    generalize hv : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (fun z ↦ (ω₀ z : EReal)) (!₂[2]) = v at hge
    induction v with
    | bot => exact absurd (hge 0) (by simp)
    | top => rfl
    | coe r =>
      have hr : r + 1 ≤ r := EReal.coe_le_coe_iff.mp (hge (r + 1))
      linarith
  have hfenchel0 : fenchelConj ω₀ (!₂[2]) = 0 := by
    rw [fenchelConj_apply, htop, EReal.toReal_top]
  have hsoft : (1 / 2 : ℝ) * ‖EuclideanSpace.softThreshold 1 (!₂[2])‖ ^ 2 = 1 / 2 := by
    have hs0 :
        (EuclideanSpace.softThreshold 1 (!₂[(2 : ℝ)] : EuclideanSpace ℝ (Fin 1))) 0 = 1 := by
      rw [EuclideanSpace.softThreshold_apply, toLp2_vec1_zero,
        Real.softThreshold_of_ge zero_le_one (by norm_num)]
      norm_num
    rw [sq, ← sq, vec1_norm_eq, hs0]
    norm_num
  refine ⟨hnot_sc, htop, hfenchel0, hsoft, ?_⟩
  rw [hfenchel0, hsoft]
  norm_num

/-! ### 2. Counterexample for `min(|u| - λ, 0) * sign(u)` (`N-LBreI.tex:110, 648`) -/

/-- **Counterexample to the printed soft-shrinkage formula `min(|u| - λ, 0) * sign(u)`
(`N-LBreI.tex:110, 648`)**: at `λ = 1`, `sBad 2 = 0 ≠ 1 = Real.softThreshold 1 2` and
`sBad (1/2) = -1/2 ≠ 0 = Real.softThreshold 1 (1/2)`, while `ω₁(x) = |x| + (1/2) x^2` is
`1`-strongly convex on `ℝ` with `gradient (fenchelConj ω₁) 2 = 1 ≠ sBad 2`. -/
theorem exists_softThreshold_min_erratum_counterexample :
    let sBad : ℝ → ℝ := fun u ↦
      min (|u| - 1) 0 * (if 0 < u then 1 else if u < 0 then -1 else 0)
    let ω₁ : ℝ → ℝ := fun x ↦ |x| + (1 / 2) * x ^ 2
    sBad 2 = 0 ∧ Real.softThreshold 1 2 = 1 ∧ sBad 2 ≠ Real.softThreshold 1 2 ∧
      sBad (1 / 2) = -(1 / 2) ∧ Real.softThreshold 1 (1 / 2) = 0 ∧
      sBad (1 / 2) ≠ Real.softThreshold 1 (1 / 2) ∧
      StrongConvexOn Set.univ 1 ω₁ ∧ gradient (fenchelConj ω₁) 2 = 1 ∧
      gradient (fenchelConj ω₁) 2 ≠ sBad 2 := by
  intro sBad ω₁
  have hs2 : sBad 2 = 0 := by norm_num [sBad]
  have hst2 : Real.softThreshold 1 2 = 1 := by
    rw [Real.softThreshold_of_ge zero_le_one (by norm_num)]; norm_num
  have hsh : sBad (1 / 2) = -(1 / 2) := by norm_num [sBad]
  have hsth : Real.softThreshold 1 (1 / 2) = 0 :=
    Real.softThreshold_of_abs_le (by norm_num)
  have hω₁_sc : StrongConvexOn Set.univ 1 ω₁ := by
    have hq := (strongConvexOn_half_norm_sq_univ (E := ℝ)).2
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hq_uv := hq (mem_univ u) (mem_univ v) ha hb hab
    have habs : |a * u + b * v| ≤ a * |u| + b * |v| := by
      calc |a * u + b * v| ≤ |a * u| + |b * v| := abs_add_le _ _
        _ = a * |u| + b * |v| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    simp only [ω₁, smul_eq_mul, Real.norm_eq_abs, sq_abs] at hq_uv ⊢
    linarith
  have hsub : (2 : ℝ) ∈ bregmanSubdiff ω₁ 1 := mem_bregmanSubdiff_iff.mpr fun v ↦ by
    simp only [ω₁, RCLike.inner_apply, conj_trivial]
    have hv := le_abs_self v
    nlinarith [sq_nonneg (v - 1)]
  have hgrad : gradient (fenchelConj ω₁) 2 = 1 :=
    (eq_gradient_fenchelConj_of_mem_bregmanSubdiff zero_lt_one hω₁_sc hsub).symm
  refine ⟨hs2, hst2, by rw [hs2, hst2]; norm_num, hsh, hsth, by rw [hsh, hsth]; norm_num,
    hω₁_sc, hgrad, by rw [hgrad, hs2]; norm_num⟩

/-! ### 3. Counterexample to Unrestricted `coro002` (`N-LBreI.tex:836–862`) -/

private lemma coro002_adjoint_eq
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
    (hA : ∀ x : EuclideanSpace ℝ (Fin 2), A x = !₂[x 0 + 10 * x 1])
    (y : EuclideanSpace ℝ (Fin 1)) :
    A.adjoint y = !₂[y 0, 10 * y 0] := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  have hdiff : ∀ x : EuclideanSpace ℝ (Fin 2),
      ⟪A.adjoint y - !₂[y 0, 10 * y 0], x⟫_ℝ = 0 := fun x ↦ by
    rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, hA x, vec1_inner, vec2_inner,
      toLp2_vec1_zero, toLp2_vec2_zero, toLp2_vec2_one]
    ring
  exact hdiff (A.adjoint y - !₂[y 0, 10 * y 0])

private lemma coro002_B_adjoint
    (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hB_eq : ∀ x : EuclideanSpace ℝ (Fin 2), B x = (x 0 + 10 * x 1) • !₂[1, 10]) :
    B.adjoint = B := by
  ext v i
  have hinner : ∀ u : EuclideanSpace ℝ (Fin 2), ⟪B.adjoint v - B v, u⟫_ℝ = 0 := fun u ↦ by
    rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, hB_eq u, hB_eq v,
      real_inner_smul_right, real_inner_smul_left, vec2_inner, vec2_inner,
      toLp2_vec2_zero, toLp2_vec2_one]
    ring
  have h0 := hinner (B.adjoint v - B v)
  rw [inner_self_eq_zero, sub_eq_zero] at h0
  rw [h0]

private lemma coro002_hasGradientAt_f
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
    (hA : ∀ x : EuclideanSpace ℝ (Fin 2), A x = !₂[x 0 + 10 * x 1])
    (b : EuclideanSpace ℝ (Fin 1)) (hb : b = !₂[20])
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun z ↦ (1 / 2 : ℝ) * ‖A z - b‖ ^ 2)
      ((x 0 + 10 * x 1 - 20) • !₂[1, 10]) x := by
  have hf_eq : (fun z ↦ (1 / 2 : ℝ) * ‖A z - b‖ ^ 2) =
      (fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w‖ ^ 2 / 2) ∘ (⇑A - fun _ ↦ b) := by
    ext z; simp only [Function.comp_apply, Pi.sub_apply]; ring
  have hg_hd : ∀ w : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2 / 2) (innerSL ℝ w) w :=
    TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt
  have hsub := A.hasFDerivAt.sub (hasFDerivAt_const b x)
  have hcomp := (hg_hd (A x - b)).comp x hsub
  rw [sub_zero, ContinuousLinearMap.innerSL_apply_comp, ← hf_eq] at hcomp
  have hgrad_eq : A.adjoint (A x - b) = (x 0 + 10 * x 1 - 20) • !₂[1, 10] := by
    rw [coro002_adjoint_eq A hA, hA x, hb]
    ext i; fin_cases i <;> simp [mul_comm]
  rw [hgrad_eq] at hcomp
  exact hasGradientAt_iff_hasFDerivAt.mpr hcomp

private lemma coro002_lemmore1_bound
    (ω : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hω_eq : ω = fun x ↦ 10 * (|x 0| + |x 1|) + (1 / 2) * ‖x‖ ^ 2)
    (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hB_eq : ∀ x : EuclideanSpace ℝ (Fin 2), B x = (x 0 + 10 * x 1) • !₂[1, 10])
    (c : EuclideanSpace ℝ (Fin 2)) (hc_eq : c = (20 : ℝ) • !₂[1, 10])
    (x xStar : EuclideanSpace ℝ (Fin 2)) (hx : xStar ∈ bregmanSubdiff ω x)
    (hxB : xStar ∈ Set.range B.adjoint) :
    bregmanDist ω xStar (!₂[0, 2]) x ≤ (21 / 20200 : ℝ) * ‖B x - c‖ ^ 2 := by
  have hB_self : B.adjoint = B := coro002_B_adjoint B hB_eq
  obtain ⟨y, hy⟩ := hxB
  rw [hB_self, hB_eq y] at hy
  set t : ℝ := y 0 + 10 * y 1
  have hxStar_eq : xStar = t • !₂[1, 10] := hy.symm
  have hx_soft : x = EuclideanSpace.softThreshold 10 xStar := by
    subst hω_eq
    exact eq_softThreshold_of_mem_bregmanSubdiff_vec2 (by norm_num) hx
  have hxStar0 : xStar 0 = t := by
    rw [hxStar_eq]; simp
  have hxStar1 : xStar 1 = 10 * t := by
    rw [hxStar_eq]; simp; ring
  have hx0_eval : x 0 = Real.softThreshold 10 t := by
    rw [hx_soft, EuclideanSpace.softThreshold_apply, hxStar0]
  have hx1_eval : x 1 = Real.softThreshold 10 (10 * t) := by
    rw [hx_soft, EuclideanSpace.softThreshold_apply, hxStar1]
  have hω_target : ω (!₂[0, 2]) = 22 := by
    rw [hω_eq]; dsimp only
    rw [vec2_norm_sq, toLp2_vec2_zero, toLp2_vec2_one]; norm_num
  have hB_norm : ‖B x - c‖ ^ 2 = 101 * (x 0 + 10 * x 1 - 20) ^ 2 := by
    have hsub : B x - c = (x 0 + 10 * x 1 - 20) • !₂[1, 10] := by
      rw [hB_eq x, hc_eq, ← sub_smul]
    rw [hsub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, vec2_norm_sq,
      toLp2_vec2_zero, toLp2_vec2_one]
    ring
  have hD_form : bregmanDist ω xStar (!₂[0, 2]) x =
      22 - 20 * t - (10 * (|x 0| + |x 1|) + (1 / 2) * ((x 0) ^ 2 + (x 1) ^ 2) -
        (t * x 0 + 10 * t * x 1)) := by
    rw [bregmanDist_apply, hω_target, hω_eq]; dsimp only
    rw [vec2_norm_sq, vec2_inner, hxStar0, hxStar1]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hD_form, hB_norm]
  rcases lt_or_ge t (-10) with ht1 | ht1
  · have hx0 : x 0 = t + 10 := by
      rw [hx0_eval, Real.softThreshold_of_le_neg (by norm_num) (by linarith)]
    have hx1 : x 1 = 10 * t + 10 := by
      rw [hx1_eval, Real.softThreshold_of_le_neg (by norm_num) (by linarith)]
    rw [hx0, hx1, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    have hs : 0 < -10 - t := by linarith
    have hpos : 0 ≤ (204121 * (-10 - t) ^ 2 + 3718640 * (-10 - t) + 16920000) / 200 := by
      positivity
    linarith
  · rcases le_or_gt t (-1) with ht2 | ht2
    · have hx0 : x 0 = 0 := by
        rw [hx0_eval, Real.softThreshold_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)]
      have hx1 : x 1 = 10 * t + 10 := by
        rw [hx1_eval, Real.softThreshold_of_le_neg (by norm_num) (by linarith)]
      rw [hx0, hx1, abs_zero, abs_of_nonpos (by linarith)]
      have hmul : 0 ≤ 200 * (t + 1) * (5 * t + 3) := by
        have h1 : t + 1 ≤ 0 := by linarith
        have h2 : 5 * t + 3 ≤ 0 := by linarith
        nlinarith
      linarith
    · rcases le_or_gt t 1 with ht3 | ht3
      · have hx0 : x 0 = 0 := by
          rw [hx0_eval, Real.softThreshold_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)]
        have hx1 : x 1 = 0 := by
          rw [hx1_eval, Real.softThreshold_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)]
        rw [hx0, hx1, abs_zero]
        linarith
      · rcases le_or_gt t 10 with ht4 | ht4
        · have hx0 : x 0 = 0 := by
            rw [hx0_eval, Real.softThreshold_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)]
          have hx1 : x 1 = 10 * t - 10 := by
            rw [hx1_eval, Real.softThreshold_of_ge (by norm_num) (by linarith)]
          rw [hx0, hx1, abs_zero, abs_of_nonneg (by linarith)]
          have hsq : 0 ≤ 40 * (5 * t - 6) ^ 2 := by positivity
          linarith
        · have hx0 : x 0 = t - 10 := by
            rw [hx0_eval, Real.softThreshold_of_ge (by norm_num) (by linarith)]
          have hx1 : x 1 = 10 * t - 10 := by
            rw [hx1_eval, Real.softThreshold_of_ge (by norm_num) (by linarith)]
          rw [hx0, hx1, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          have hs : 0 < t - 10 := by linarith
          have hpos : 0 ≤ (204121 * (t - 10) ^ 2 + 3556960 * (t - 10) + 15488000) / 200 := by
            positivity
          linarith

/-- **Counterexample to unrestricted `HasBregmanGrowth` in Corollary `\ref{coro002}`
(`N-LBreI.tex:836–862`)**: on `EuclideanSpace ℝ (Fin 2)` with `A x = !₂[x 0 + 10 * x 1]`,
`b = !₂[20]`, `ω(x) = 10‖x‖₁ + (1/2)‖x‖^2` (`μ = 1`), `f(x) = (1/2)‖Ax - b‖^2` (`L = η = 101`),
and `τ = 21 / 20200`, all hypotheses of `lemmore1` (on `B = AᵀA`, `c = Aᵀb`) and `coro002`
hold together with range-restricted `HasBregmanGrowthOn ω f (Set.range A.adjoint) (100 / 21)`,
yet unrestricted `HasBregmanGrowth ω f (100 / 21)` fails at `x = !₂[10, 0]`, `x* = !₂[20, -10]`
(`100 / 21 * (1850 / 101) > 50 = f(x) - f̄`). -/
theorem exists_coro002_unrestricted_bregmanGrowth_counterexample :
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      ContinuousLinearMap.smulRight
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
          (10 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))
        (!₂[1] : EuclideanSpace ℝ (Fin 1))
    let b : EuclideanSpace ℝ (Fin 1) := !₂[20]
    let ω : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 10 * (|x 0| + |x 1|) + (1 / 2) * ‖x‖ ^ 2
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2) * ‖A x - b‖ ^ 2
    let μ : ℝ := 1
    let L : ℝ := 101
    let η : ℝ := 101
    let τ : ℝ := 21 / 20200
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := A.adjoint.comp A
    let c : EuclideanSpace ℝ (Fin 2) := A.adjoint b
    StrongConvexOn Set.univ μ ω ∧ ConvexOn ℝ Set.univ f ∧ IsGradientLipschitz L f ∧
      ‖A.comp A.adjoint‖ = L ∧ A ≠ 0 ∧ A.adjoint b ≠ 0 ∧
      HasQuadraticGrowth f η ∧ optVal f = 0 ∧
      optSet f = {z : EuclideanSpace ℝ (Fin 2) | z 0 + 10 * z 1 = 20} ∧
      bilevelSol ω f = !₂[0, 2] ∧
      (∃ x₀ : EuclideanSpace ℝ (Fin 2), B x₀ = c) ∧
      {z : EuclideanSpace ℝ (Fin 2) | B z = c} = optSet f ∧
      (∀ x xStar : EuclideanSpace ℝ (Fin 2),
        xStar ∈ bregmanSubdiff ω x → xStar ∈ Set.range B.adjoint →
          bregmanDist ω xStar (bilevelSol ω f) x ≤ τ * ‖B x - c‖ ^ 2) ∧
      HasBregmanGrowthOn ω f (Set.range A.adjoint) (η / (2 * τ * L ^ 2)) ∧
      ¬ HasBregmanGrowth ω f (η / (2 * τ * L ^ 2)) := by
  intro A b ω f μ L η τ B c
  have hA : ∀ x : EuclideanSpace ℝ (Fin 2), A x = !₂[x 0 + 10 * x 1] := fun x ↦ by
    ext i; fin_cases i; simp [A]
  have hf_form : ∀ x : EuclideanSpace ℝ (Fin 2),
      f x = (1 / 2 : ℝ) * (x 0 + 10 * x 1 - 20) ^ 2 := fun x ↦ by
    simp only [f, hA x, b]
    have hsub : (!₂[x 0 + 10 * x 1] : EuclideanSpace ℝ (Fin 1)) - (!₂[20] :
        EuclideanSpace ℝ (Fin 1)) = !₂[x 0 + 10 * x 1 - 20] := by
      ext i; fin_cases i; simp
    rw [hsub, sq, ← sq, vec1_norm_eq, sq_abs]; rfl
  have hω_sc : StrongConvexOn Set.univ μ ω := by
    have hq := (strongConvexOn_half_norm_sq_univ (E := EuclideanSpace ℝ (Fin 2))).2
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hq_uv := hq (mem_univ u) (mem_univ v) ha hb hab
    have habs (j : Fin 2) : |a * u j + b * v j| ≤ a * |u j| + b * |v j| := by
      calc |a * u j + b * v j| ≤ |a * u j| + |b * v j| := abs_add_le _ _
        _ = a * |u j| + b * |v j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have h0 := habs 0; have h1 := habs 1
    simp only [ω, μ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hq_uv ⊢
    linarith
  have hf_conv : ConvexOn ℝ Set.univ f := by
    have hq := (strongConvexOn_half_norm_sq_univ (E := EuclideanSpace ℝ (Fin 1))).convexOn
      (fun _ ↦ by positivity)
    refine ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ ?_⟩
    have h := hq.2 (mem_univ (A u - b)) (mem_univ (A v - b)) hs ht hst
    have hcomb : s • (A u - b) + t • (A v - b) = A (s • u + t • v) - b := by
      rw [map_add, map_smul, map_smul, smul_sub, smul_sub, sub_add_sub_comm, ← add_smul,
        hst, one_smul]
    simpa only [f, smul_eq_mul, hcomb] using h
  have hf_grad : ∀ x : EuclideanSpace ℝ (Fin 2),
      gradient f x = (x 0 + 10 * x 1 - 20) • !₂[1, 10] :=
    fun x ↦ (coro002_hasGradientAt_f A hA b rfl x).gradient
  have hf_lip : IsGradientLipschitz L f := by
    have hdiff : Differentiable ℝ f :=
      fun x ↦ (coro002_hasGradientAt_f A hA b rfl x).differentiableAt
    refine isGradientLipschitz_of_differentiable (by norm_num [L]) hdiff fun u v ↦ ?_
    rw [hf_grad u, hf_grad v, ← sub_smul, norm_smul, Real.norm_eq_abs]
    have hlin : u 0 + 10 * u 1 - 20 - (v 0 + 10 * v 1 - 20) = ⟪!₂[1, 10], u - v⟫_ℝ := by
      rw [vec2_inner, toLp2_vec2_zero, toLp2_vec2_one]; simp; ring
    have hcs : |⟪!₂[1, 10], u - v⟫_ℝ| ≤ ‖(!₂[1, 10] : EuclideanSpace ℝ (Fin 2))‖ * ‖u - v‖ :=
      abs_real_inner_le_norm _ _
    have hn : ‖(!₂[1, 10] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 101 := by
      rw [vec2_norm_sq, toLp2_vec2_zero, toLp2_vec2_one]; norm_num
    rw [hlin]
    calc |⟪!₂[1, 10], u - v⟫_ℝ| * ‖(!₂[1, 10] : EuclideanSpace ℝ (Fin 2))‖
        ≤ (‖(!₂[1, 10] : EuclideanSpace ℝ (Fin 2))‖ * ‖u - v‖) *
            ‖(!₂[1, 10] : EuclideanSpace ℝ (Fin 2))‖ :=
          mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
      _ = ‖(!₂[1, 10] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 * ‖u - v‖ := by ring
      _ = L * ‖u - v‖ := by rw [hn]
  have hAAt_eq : A.comp A.adjoint = (101 : ℝ) • ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ (Fin 1)) := by
    ext y i; fin_cases i
    rw [ContinuousLinearMap.comp_apply, coro002_adjoint_eq A hA y, hA]
    simp; ring
  have hAAt_norm : ‖A.comp A.adjoint‖ = L := by
    rw [hAAt_eq, norm_smul, ContinuousLinearMap.norm_id, Real.norm_of_nonneg (by norm_num)]
    norm_num [L]
  have hAne : A ≠ 0 := fun h0 ↦ by
    have h1 := congr_arg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) ↦
      (T (!₂[1, 0])) 0) h0
    rw [hA] at h1
    simp at h1
  have hAtb_ne : A.adjoint b ≠ 0 := fun h0 ↦ by
    rw [coro002_adjoint_eq A hA b] at h0
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [b] at h1
  have hopt_set : optSet f = {z : EuclideanSpace ℝ (Fin 2) | z 0 + 10 * z 1 = 20} := by
    ext z; simp only [mem_optSet_iff, mem_ofPred_eq]
    constructor
    · intro hz
      have h02 := hz (!₂[0, 2])
      rw [hf_form z, hf_form (!₂[0, 2]), toLp2_vec2_zero, toLp2_vec2_one] at h02
      have hsq : (z 0 + 10 * z 1 - 20) ^ 2 ≤ 0 := by linarith
      linarith [sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))]
    · intro hz y
      rw [hf_form z, hf_form y, hz]
      norm_num; positivity
  have h02_mem : (!₂[0, 2] : EuclideanSpace ℝ (Fin 2)) ∈ optSet f := by
    rw [hopt_set]; simp; norm_num
  have hopt_val : optVal f = 0 := by
    rw [optVal_eq_of_mem_optSet h02_mem, hf_form]
    simp; norm_num
  have hqg : HasQuadraticGrowth f η := by
    refine ⟨by norm_num [η], fun x ↦ ?_⟩
    let r : ℝ := x 0 + 10 * x 1 - 20
    let p : EuclideanSpace ℝ (Fin 2) := x - (r / 101) • !₂[1, 10]
    have hp_mem : p ∈ optSet f := by
      rw [hopt_set]; change p 0 + 10 * p 1 = 20
      dsimp only [p, r]; simp; ring
    have hdist_le : Metric.infDist x (optSet f) ≤ ‖x - p‖ :=
      (Metric.infDist_le_dist_of_mem hp_mem).trans_eq (dist_eq_norm x p)
    have hxp_sq : ‖x - p‖ ^ 2 = r ^ 2 / 101 := by
      have hdiff : x - p = (r / 101) • !₂[1, 10] := by dsimp only [p]; abel
      rw [hdiff, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, vec2_norm_sq,
        toLp2_vec2_zero, toLp2_vec2_one]
      ring
    have hinf_sq : Metric.infDist x (optSet f) ^ 2 ≤ ‖x - p‖ ^ 2 :=
      pow_le_pow_left₀ Metric.infDist_nonneg hdist_le 2
    rw [hxp_sq] at hinf_sq
    rw [hopt_val, sub_zero, hf_form x]
    have hmul := mul_le_mul_of_nonneg_left hinf_sq (by norm_num [η] : 0 ≤ η / 2)
    dsimp only [η, r] at hmul ⊢
    linarith
  have hbi_spec : IsBilevelSol ω f (!₂[0, 2]) := by
    refine ⟨h02_mem, fun z hz ↦ ?_⟩
    rw [hopt_set] at hz
    have hsub02 : (!₂[6 / 5, 12] : EuclideanSpace ℝ (Fin 2)) ∈ bregmanSubdiff ω (!₂[0, 2]) :=
      mem_bregmanSubdiff_iff.mpr fun v ↦ by
        simp only [ω, vec2_norm_sq, vec2_inner, PiLp.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        norm_num
        have hv0 : 6 / 5 * v 0 ≤ 10 * |v 0| := by
          rcases le_total 0 (v 0) with h | h <;>
            [rw [abs_of_nonneg h]; rw [abs_of_nonpos h]] <;> linarith
        have hv1 : v 1 ≤ |v 1| := le_abs_self _
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1 - 2)]
    have hinner0 : ⟪(!₂[6 / 5, 12] : EuclideanSpace ℝ (Fin 2)), z - !₂[0, 2]⟫_ℝ = 0 := by
      rw [vec2_inner, toLp2_vec2_zero, toLp2_vec2_one]
      have hz' : z 0 + 10 * z 1 = 20 := hz
      simp; linarith
    have hsub := mem_bregmanSubdiff_iff.mp hsub02 z
    rw [hinner0, add_zero] at hsub
    exact hsub
  have hbi : bilevelSol ω f = !₂[0, 2] :=
    ((eq_bilevelSol_iff zero_lt_one hω_sc hf_conv ⟨!₂[0, 2], h02_mem⟩).mpr hbi_spec).symm
  have hB_eq : ∀ x : EuclideanSpace ℝ (Fin 2), B x = (x 0 + 10 * x 1) • !₂[1, 10] := fun x ↦ by
    rw [ContinuousLinearMap.comp_apply, coro002_adjoint_eq A hA, hA x]
    ext i; fin_cases i <;> simp; ring
  have hc_eq : c = (20 : ℝ) • !₂[1, 10] := by
    rw [show c = A.adjoint b from rfl, coro002_adjoint_eq A hA b]
    ext i; fin_cases i <;> simp [b]; norm_num
  have hcons : ∃ x₀ : EuclideanSpace ℝ (Fin 2), B x₀ = c :=
    ⟨!₂[0, 2], by rw [hB_eq, hc_eq]; simp; norm_num⟩
  have hB_sol : {z : EuclideanSpace ℝ (Fin 2) | B z = c} = optSet f := by
    rw [hopt_set]; ext z
    simp only [mem_ofPred_eq]
    constructor
    · intro hz
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hz
      rw [hB_eq, hc_eq] at h0
      simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one] at h0
      exact h0
    · intro hz
      rw [hB_eq, hc_eq, hz]
  have hlemmore : ∀ x xStar : EuclideanSpace ℝ (Fin 2),
      xStar ∈ bregmanSubdiff ω x → xStar ∈ Set.range B.adjoint →
        bregmanDist ω xStar (bilevelSol ω f) x ≤ τ * ‖B x - c‖ ^ 2 := fun x xStar hx hxB ↦ by
    rw [hbi]
    exact coro002_lemmore1_bound ω rfl B hB_eq c hc_eq x xStar hx hxB
  have hrange_eq : Set.range A.adjoint ⊆ Set.range B.adjoint := by
    rintro xStar ⟨y, rfl⟩
    refine ⟨!₂[y 0, 0], ?_⟩
    rw [coro002_B_adjoint B hB_eq, hB_eq, coro002_adjoint_eq A hA]
    ext i; fin_cases i <;> simp; ring
  have hbg_on : HasBregmanGrowthOn ω f (Set.range A.adjoint) (η / (2 * τ * L ^ 2)) := by
    refine ⟨by positivity, fun x xStar hx hxA ↦ ?_⟩
    have hinf : infBregmanDist ω (optSet f) x xStar ≤ bregmanDist ω xStar (bilevelSol ω f) x :=
      infBregmanDist_le ω hx (hbi ▸ h02_mem)
    have hlem := hlemmore x xStar hx (hrange_eq hxA)
    have hB_norm : ‖B x - c‖ ^ 2 = 2 * L * (f x - optVal f) := by
      have hsub : B x - c = (x 0 + 10 * x 1 - 20) • !₂[1, 10] := by
        rw [hB_eq x, hc_eq, ← sub_smul]
      rw [hsub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, vec2_norm_sq, hopt_val, sub_zero,
        hf_form x, toLp2_vec2_zero, toLp2_vec2_one]
      dsimp only [L]; ring
    rw [hB_norm] at hlem
    have hγ_eq : η / (2 * τ * L ^ 2) = 100 / 21 := by norm_num [η, τ, L]
    have hτ_eq : τ * (2 * L * (f x - optVal f)) = (21 / 100) * (f x - optVal f) := by
      dsimp only [τ, L]; ring
    rw [hτ_eq] at hlem
    rw [hγ_eq]
    linarith [mul_le_mul_of_nonneg_left (hinf.trans hlem) (by norm_num : (0 : ℝ) ≤ 100 / 21)]
  have hnot_bg : ¬ HasBregmanGrowth ω f (η / (2 * τ * L ^ 2)) := by
    intro hbg
    let xBad : EuclideanSpace ℝ (Fin 2) := !₂[10, 0]
    let xStarBad : EuclideanSpace ℝ (Fin 2) := !₂[20, -10]
    have hxBad_sub : xStarBad ∈ bregmanSubdiff ω xBad := mem_bregmanSubdiff_iff.mpr fun z ↦ by
      simp only [ω, vec2_norm_sq, vec2_inner, xBad, xStarBad, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hz0 : z 0 ≤ |z 0| := le_abs_self _
      have hz1 : -z 1 ≤ |z 1| := neg_le_abs _
      nlinarith [sq_nonneg (z 0 - 10), sq_nonneg (z 1)]
    have hdist_lb : (1850 / 101 : ℝ) ≤ infBregmanDist ω (optSet f) xBad xStarBad := by
      refine le_infBregmanDist ω ⟨!₂[0, 2], h02_mem⟩ fun z hz ↦ ?_
      rw [hopt_set] at hz
      have hz0 : z 0 = 20 - 10 * z 1 := by linarith [show z 0 + 10 * z 1 = 20 from hz]
      have hD : bregmanDist ω xStarBad z xBad =
          10 * |20 - 10 * z 1| + 10 * |z 1| + (101 / 2) * (z 1) ^ 2 + 10 * z 1 - 150 := by
        rw [bregmanDist_apply]
        simp only [ω, vec2_norm_sq, vec2_inner, xBad, xStarBad, PiLp.sub_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hz0]; norm_num; ring
      rw [hD]
      have h20 : 20 - 10 * z 1 ≤ |20 - 10 * z 1| := le_abs_self _
      rcases le_total 0 (z 1) with hz1 | hz1
      · have hz1_abs : |z 1| = z 1 := abs_of_nonneg hz1
        rw [hz1_abs]
        have hpoly : (101 / 2 : ℝ) * (z 1) ^ 2 - 80 * z 1 + 50 =
            (101 / 2 : ℝ) * (z 1 - 80 / 101) ^ 2 + 1850 / 101 := by ring
        have hsq : 0 ≤ (101 / 2 : ℝ) * (z 1 - 80 / 101) ^ 2 := by positivity
        linarith
      · have hz1_abs : |z 1| = -z 1 := abs_of_nonpos hz1
        rw [hz1_abs]
        have hsq : 0 ≤ (101 / 2 : ℝ) * (z 1) ^ 2 := by positivity
        linarith
    have hbound := hbg.bound hxBad_sub
    have hf_bad : f xBad - optVal f = 50 := by
      rw [hopt_val, sub_zero, hf_form xBad]
      simp only [xBad]; norm_num
    have hγ_eq : η / (2 * τ * L ^ 2) = 100 / 21 := by norm_num [η, τ, L]
    rw [hf_bad, hγ_eq] at hbound
    linarith
  exact ⟨hω_sc, hf_conv, hf_lip, hAAt_norm, hAne, hAtb_ne, hqg, hopt_val, hopt_set, hbi,
    hcons, hB_sol, hlemmore, hbg_on, hnot_bg⟩

end Papers.arxiv_2404_09776
