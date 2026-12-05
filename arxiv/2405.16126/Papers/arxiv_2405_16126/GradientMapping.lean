module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, Haishan Ye, Luo Luo,
   "Near-Optimal Distributed Minimax Optimization under the Second-Order Similarity",
   arXiv:2405.16126, https://arxiv.org/abs/2405.16126. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16126.Basic
public import Papers.arxiv_2405_16126.ComplexityBounds

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Making the Gradient Mapping Small (Section 4.3, Appendix G, and Table 3)

Formalization of Section 4.3, Appendix G, and
Table 3 for achieving $\mathbb{E}[\|\mathscr{F}_\tau(z^K)\|^2] \le
\varepsilon$.

## Main declarations

- `Papers.arxiv_2405_16126.regObj`, `Papers.arxiv_2405_16126.regOp`: quadratic saddle
  regularization $\hat{f}(x, y) = f(x, y) + \frac{\lambda}{2}\|x - x^0\|^2 -
  \frac{\lambda}{2}\|y - y^0\|^2$ and regularized operator $\hat{F}(z) = F(z) + \lambda(z - z^0)$,
  preserving smoothness ($L + \lambda$), inducing $\lambda$-strong-convexity-concavity, and
  leaving `avgDiffOp`, `IsMeanSquaredSimilar`, and `IsSecondOrderSimilar` invariant.
- `Papers.arxiv_2405_16126.gradientMapping_norm_le_of_viSol`,
  `Papers.arxiv_2405_16126.gradientMapping_univ_norm_le_of_viSol`,
  `Papers.arxiv_2405_16126.gradientMapping_norm_le_of_reg_viSol`,
  `Papers.arxiv_2405_16126.gradientMapping_norm_sq_le_of_reg_viSol`,
  `Papers.arxiv_2405_16126.gradientMapping_univ_norm_le_of_reg_viSol`: deterministic
  gradient-mapping bounds for nonempty complete convex $Z$ ($\tau > 0$, $L$-smooth $F$) around a
  VI solution of $\mathrm{VI}(Z, \hat{F})$ or $\mathrm{VI}(Z, F)$, tightening when
  $Z = \mathrm{univ}$.
- `Papers.arxiv_2405_16126.svogs_gradientMapping_cc`,
  `Papers.arxiv_2405_16126.svogs_gradientMapping_scsc`: gradient-mapping complexity bounds for
  regularized SVOGS ($\lambda = \sqrt{\varepsilon}/(2 D)$ under $\varepsilon \le 4\delta^2 D^2$)
  and rescaled SCSC SVOGS (accuracy $\varepsilon/(2/\tau + L)^2$).
- `Papers.arxiv_2405_16126.cor_gradientMapping_cc_eg`,
  `Papers.arxiv_2405_16126.cor_gradientMapping_scsc_eg`,
  `Papers.arxiv_2405_16126.cor_gradientMapping_cc_of_secondOrderSimilar`,
  `Papers.arxiv_2405_16126.cor_gradientMapping_scsc_of_secondOrderSimilar`: constructive
  $T_{\mathrm{sub}}$-step Extragradient instantiations and direct Assumption-6
  (`IsSecondOrderSimilar`) wrappers for convex-concave and strongly-convex-strongly-concave
  gradient-mapping complexity.

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.16126`):
- Table 3 (`\label{table:ccg}`, lines 296–314), Section 4.3 (`\label{prob:regularized}`,
  lines 526–538), and Appendix G (`\label{appx:gds}`, lines 1814–1848).

## Formalization notes

In Appendix G (`main.tex` lines 1831–1833), the derivation writes $\|\hat{F}(z^K)\| =
\|\hat{F}(z^K) - \hat{F}(\hat{z}^*)\| \le L\|z^K - \hat{z}^*\|$. On a constrained domain
$Z \ne \mathrm{univ}$, $\hat{\mathscr{F}}_\tau(\hat{z}^*) = 0$ gives
$\mathcal{P}_Z(\hat{z}^* - \tau\hat{F}(\hat{z}^*)) = \hat{z}^*$ rather than $\hat{F}(\hat{z}^*)
= 0$, and $\hat{F}$ is $(L + \lambda)$-smooth rather than $L$-smooth. Comparing
$\mathscr{F}_\tau(z)$ against $\hat{\mathscr{F}}_\tau(\hat{z}^*) = 0$ via projection
non-expansiveness yields the factor $2/\tau + L + \lambda$ ($L + \lambda$ when unconstrained),
preserving the asymptotic complexity of Table 3 and Appendix G. See
`Papers/arxiv_2405_16126/README.md` (`## Formalization Notes`, Note 3) for further details.
-/

@[expose] public section

open Filter Set Topology Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16126

/-! ### Regularized Saddle Objective and Operator (Equation `prob:regularized`) -/

section RegularizationBasic

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- Quadratically regularized minimax objective
$\hat{f}(x, y) := f(x, y) + \frac{\lambda}{2}\|x - x^0\|^2 - \frac{\lambda}{2}\|y - y^0\|^2$
(equation `\label{prob:regularized}`). -/
noncomputable def regObj (f : SaddleSpace X Y → ℝ) (z₀ : SaddleSpace X Y)
    (lam : ℝ) (z : SaddleSpace X Y) : ℝ :=
  f z + (lam / 2) * ‖z.fst - z₀.fst‖ ^ 2 - (lam / 2) * ‖z.snd - z₀.snd‖ ^ 2

/-- Definitional unfolding of `regObj`. -/
@[simp, grind =]
theorem regObj_def (f : SaddleSpace X Y → ℝ) (z₀ : SaddleSpace X Y)
    (lam : ℝ) (z : SaddleSpace X Y) :
    regObj f z₀ lam z =
      f z + (lam / 2) * ‖z.fst - z₀.fst‖ ^ 2 - (lam / 2) * ‖z.snd - z₀.snd‖ ^ 2 := rfl

variable [NormedSpace ℝ X] [NormedSpace ℝ Y]

/-- Regularized saddle operator $\hat{F}(z) := F(z) + \lambda(z - z^0)$. -/
def regOp (F : SaddleSpace X Y → SaddleSpace X Y) (z₀ : SaddleSpace X Y)
    (lam : ℝ) (z : SaddleSpace X Y) : SaddleSpace X Y :=
  F z + lam • (z - z₀)

/-- Definitional unfolding of `regOp`. -/
@[simp, grind =]
theorem regOp_def (F : SaddleSpace X Y → SaddleSpace X Y) (z₀ : SaddleSpace X Y)
    (lam : ℝ) (z : SaddleSpace X Y) :
    regOp F z₀ lam z = F z + lam • (z - z₀) := rfl

/-- Regularization preserves smoothness with modulus $L + \lambda$ for $\lambda \ge 0$. -/
theorem regOp_isSmoothOp {F : SaddleSpace X Y → SaddleSpace X Y} {L lam : ℝ}
    (hF : IsSmoothOp F L) (hlam : 0 ≤ lam) (z₀ : SaddleSpace X Y) :
    IsSmoothOp (regOp F z₀ lam) (L + lam) := by
  intro z₁ z₂
  rw [show regOp F z₀ lam z₁ - regOp F z₀ lam z₂ = (F z₁ - F z₂) + lam • (z₁ - z₂) by
    simp only [regOp_def, smul_sub]; abel]
  calc ‖(F z₁ - F z₂) + lam • (z₁ - z₂)‖
      ≤ ‖F z₁ - F z₂‖ + ‖lam • (z₁ - z₂)‖ := norm_add_le _ _
    _ = ‖F z₁ - F z₂‖ + lam * ‖z₁ - z₂‖ := by rw [norm_smul, Real.norm_of_nonneg hlam]
    _ ≤ L * ‖z₁ - z₂‖ + lam * ‖z₁ - z₂‖ := by gcongr; exact hF z₁ z₂
    _ = (L + lam) * ‖z₁ - z₂‖ := by ring

/-- Averaging commutes with quadratic regularization for $n \ge 1$. -/
theorem regOp_avgOp {n : ℕ} (hn : 0 < n)
    (F : Fin n → SaddleSpace X Y → SaddleSpace X Y) (z₀ : SaddleSpace X Y) (lam : ℝ) :
    avgOp (fun i ↦ regOp (F i) z₀ lam) = regOp (avgOp F) z₀ lam := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  funext z
  rw [avgOp_def, regOp_def, avgOp_def]
  simp only [regOp_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul]
  rw [← mul_assoc, inv_mul_cancel₀ hnR.ne', one_mul]

/-- Regularization leaves mean-squared second-order similarity invariant. -/
theorem regOp_isMeanSquaredSimilar {n : ℕ}
    {F : Fin n → SaddleSpace X Y → SaddleSpace X Y} {δ : ℝ}
    (hsim : IsMeanSquaredSimilar F δ) (z₀ : SaddleSpace X Y) (lam : ℝ) :
    IsMeanSquaredSimilar (fun i ↦ regOp (F i) z₀ lam) δ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro z₁ z₂
    simp only [CharP.cast_eq_zero, inv_zero, univ_eq_empty, sum_empty, mul_zero]
    exact mul_nonneg (sq_nonneg δ) (sq_nonneg _)
  · intro z₁ z₂
    have hpt : ∀ i : Fin n, ∀ z : SaddleSpace X Y,
        regOp (F i) z₀ lam z - avgOp (fun j ↦ regOp (F j) z₀ lam) z = F i z - avgOp F z := by
      intro i z; rw [regOp_avgOp hn, regOp_def, regOp_def]; abel
    simpa only [hpt] using hsim z₁ z₂

end RegularizationBasic

section RegularizationHilbert

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Regularization leaves the server difference operator `avgDiffOp` invariant. -/
theorem regOp_avgDiffOp {n : ℕ} (hn : 0 < n)
    (F : Fin n → SaddleSpace X Y → SaddleSpace X Y) (z₀ : SaddleSpace X Y) (lam : ℝ) :
    avgDiffOp hn (fun i ↦ regOp (F i) z₀ lam) = avgDiffOp hn F := by
  funext z
  rw [avgDiffOp_def, avgDiffOp_def, regOp_avgOp hn, regOp_def, regOp_def]
  abel

/-- Regularization by $\lambda \ge 0$ preserves operator monotonicity on $Z$. -/
theorem regOp_isMonotoneOperatorOn {Z : Set (SaddleSpace X Y)}
    {F : SaddleSpace X Y → SaddleSpace X Y} {lam : ℝ} (hlam : 0 ≤ lam)
    (hmono : GameTheory.IsMonotoneOperatorOn Z F) (z₀ : SaddleSpace X Y) :
    GameTheory.IsMonotoneOperatorOn Z (regOp F z₀ lam) := by
  intro z₁ hz₁ z₂ hz₂
  rw [show regOp F z₀ lam z₁ - regOp F z₀ lam z₂ = (F z₁ - F z₂) + lam • (z₁ - z₂) by
    simp only [regOp_def, smul_sub]; abel,
    inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [conj_trivial]
  have h1 := hmono z₁ hz₁ z₂ hz₂
  have h2 : 0 ≤ lam * ‖z₁ - z₂‖ ^ 2 := by positivity
  linarith

/-- Regularizing a convex-concave pair $(f, F)$ by $\lambda$ yields a
$\lambda$-strongly-convex-$\lambda$-strongly-concave pair `(regObj f z₀ lam, regOp F z₀ lam)`. -/
theorem regOp_isStronglyConvexConcave {f : SaddleSpace X Y → ℝ}
    {F : SaddleSpace X Y → SaddleSpace X Y} (hcc : IsConvexConcave f F)
    (z₀ : SaddleSpace X Y) (lam : ℝ) :
    IsStronglyConvexConcave (regObj f z₀ lam) (regOp F z₀ lam) lam := by
  refine ⟨fun x x' y ↦ ?_, fun x y y' ↦ ?_⟩
  · have h1 := hcc.1 x x' y
    have hq : ‖x - z₀.fst‖ ^ 2 - ‖x' - z₀.fst‖ ^ 2 =
        ‖x - x'‖ ^ 2 + 2 * inner ℝ (x' - z₀.fst) (x - x') := by
      have hna := norm_add_sq_real (x - x') (x' - z₀.fst)
      rw [show (x - x') + (x' - z₀.fst) = x - z₀.fst by abel, real_inner_comm] at hna; linarith
    have hfst : (regOp F z₀ lam (mkZ x' y)).fst = (F (mkZ x' y)).fst + lam • (x' - z₀.fst) := rfl
    rw [regObj_def, regObj_def, hfst, inner_add_left, inner_smul_left]
    simp only [conj_trivial, mkZ_fst, mkZ_snd]
    have hmul := congrArg (fun t ↦ (lam / 2) * t) hq
    linarith
  · have h2 := hcc.2 x y y'
    have hq : ‖y - z₀.snd‖ ^ 2 - ‖y' - z₀.snd‖ ^ 2 =
        ‖y - y'‖ ^ 2 + 2 * inner ℝ (y' - z₀.snd) (y - y') := by
      have hna := norm_add_sq_real (y - y') (y' - z₀.snd)
      rw [show (y - y') + (y' - z₀.snd) = y - z₀.snd by abel, real_inner_comm] at hna; linarith
    have hsnd : (regOp F z₀ lam (mkZ x y')).snd = (F (mkZ x y')).snd + lam • (y' - z₀.snd) := rfl
    rw [regObj_def, regObj_def, hsnd, inner_add_left, inner_smul_left]
    simp only [conj_trivial, mkZ_fst, mkZ_snd]
    have hmul := congrArg (fun t ↦ (lam / 2) * t) hq
    linarith

private def projFst : SaddleSpace X Y →L[ℝ] X where
  toFun z := z.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_fst.comp (WithLp.prod_continuous_ofLp 2 X Y)

private def projSnd : SaddleSpace X Y →L[ℝ] Y where
  toFun z := z.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_snd.comp (WithLp.prod_continuous_ofLp 2 X Y)

private lemma hasGradientAt_regQuad [CompleteSpace X] [CompleteSpace Y]
    (z₀ : SaddleSpace X Y) (lam : ℝ) (z : SaddleSpace X Y) :
    HasGradientAt
      (fun w : SaddleSpace X Y ↦
        (lam / 2) * ‖w.fst - z₀.fst‖ ^ 2 - (lam / 2) * ‖w.snd - z₀.snd‖ ^ 2)
      (lam • signFlip X Y (z - z₀)) z := by
  have h1 := ((projFst.hasFDerivAt (x := z)).sub_const z₀.fst).norm_sq.const_mul (lam / 2)
  have h2 := ((projSnd.hasFDerivAt (x := z)).sub_const z₀.snd).norm_sq.const_mul (lam / 2)
  have hsub : HasFDerivAt
      (fun w : SaddleSpace X Y ↦
        (lam / 2) * ‖w.fst - z₀.fst‖ ^ 2 - (lam / 2) * ‖w.snd - z₀.snd‖ ^ 2)
      ((lam / 2) • (2 • (innerSL ℝ (z.fst - z₀.fst)).comp projFst) -
        (lam / 2) • (2 • (innerSL ℝ (z.snd - z₀.snd)).comp projSnd)) z := h1.fun_sub h2
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hsub using 1
  ext h
  simp only [InnerProductSpace.toDual_apply_apply, sub_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [inner_smul_left, inner_eq, signFlip_apply_fst, signFlip_apply_snd, inner_neg_left]
  simp only [conj_trivial]
  change lam * (inner ℝ (z.fst - z₀.fst) h.fst + -inner ℝ (z.snd - z₀.snd) h.snd) =
    lam / 2 * (2 * inner ℝ (z.fst - z₀.fst) h.fst) -
      lam / 2 * (2 * inner ℝ (z.snd - z₀.snd) h.snd)
  ring

private lemma hasGradientAt_regObj [CompleteSpace X] [CompleteSpace Y]
    {f : SaddleSpace X Y → ℝ} (hf : Differentiable ℝ f)
    (z₀ : SaddleSpace X Y) (lam : ℝ) (z : SaddleSpace X Y) :
    HasGradientAt (regObj f z₀ lam) (gradient f z + lam • signFlip X Y (z - z₀)) z := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  have h1 := (hf z).hasGradientAt.hasFDerivAt.fun_add
    (hasGradientAt_regQuad z₀ lam z).hasFDerivAt
  have heq : (fun w ↦ f w + ((lam / 2) * ‖w.fst - z₀.fst‖ ^ 2 -
      (lam / 2) * ‖w.snd - z₀.snd‖ ^ 2)) = regObj f z₀ lam := by
    funext w; simp only [regObj_def]; ring
  rwa [heq] at h1

/-- The canonical saddle operator of `regObj f z₀ lam` equals `regOp (canonicalSaddleOp f) z₀ lam`.
-/
theorem canonicalSaddleOp_regObj [CompleteSpace X] [CompleteSpace Y]
    {f : SaddleSpace X Y → ℝ} (hf : Differentiable ℝ f)
    (z₀ : SaddleSpace X Y) (lam : ℝ) (z : SaddleSpace X Y) :
    canonicalSaddleOp (regObj f z₀ lam) z = regOp (canonicalSaddleOp f) z₀ lam z := by
  rw [canonicalSaddleOp_def, (hasGradientAt_regObj hf z₀ lam z).gradient, map_add, map_smul,
    ← canonicalSaddleOp_def, regOp_def]
  congr 2
  exact saddleSpace_ext (by simp [signFlip_def]) (by simp [signFlip_def])

/-- Regularization leaves componentwise $\delta$-second-order similarity (Assumption 6) invariant.
-/
theorem regObj_isSecondOrderSimilar [CompleteSpace X] [CompleteSpace Y]
    {n : ℕ} {f : Fin n → SaddleSpace X Y → ℝ} {δ : ℝ}
    (hss : IsSecondOrderSimilar f δ) (z₀ : SaddleSpace X Y) (lam : ℝ) :
    IsSecondOrderSimilar (fun i ↦ regObj (f i) z₀ lam) δ := by
  obtain ⟨hf, hgrad, hhess⟩ := hss
  have hgrad_reg : ∀ g : SaddleSpace X Y → ℝ, Differentiable ℝ g →
      gradient (regObj g z₀ lam) = fun w ↦ gradient g w + lam • signFlip X Y (w - z₀) :=
    fun g hg ↦ funext fun w ↦ (hasGradientAt_regObj hg z₀ lam w).gradient
  have haff : ∀ w : SaddleSpace X Y,
      HasFDerivAt (fun u : SaddleSpace X Y ↦ lam • signFlip X Y (u - z₀))
        (lam • signFlip X Y) w := fun w ↦ by
    have h1 : HasFDerivAt (fun u : SaddleSpace X Y ↦ (lam • signFlip X Y) (u - z₀))
        ((lam • signFlip X Y).comp (ContinuousLinearMap.id ℝ _)) w :=
      ((lam • signFlip X Y).hasFDerivAt).comp w ((hasFDerivAt_id w).sub_const z₀)
    simpa only [ContinuousLinearMap.comp_id, FunLike.coe_smul, Pi.smul_apply] using h1
  refine ⟨fun i w ↦ (hasGradientAt_regObj (hf i) z₀ lam w).differentiableAt,
    fun i w ↦ by rw [hgrad_reg (f i) (hf i)]; exact (hgrad i w).add (haff w).differentiableAt,
    fun i z ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 i
  · have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have havg_eq : avgObjective (fun j ↦ regObj (f j) z₀ lam) =
        regObj (avgObjective f) z₀ lam := by
      funext w
      simp only [avgObjective_def, regObj_def, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hnR.ne']
    have hdiff_avg : Differentiable ℝ (avgObjective f) := fun w ↦ by
      change DifferentiableAt ℝ (fun u ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, f j u) w
      exact (DifferentiableAt.fun_sum fun j _ ↦ hf j w).const_mul (n : ℝ)⁻¹
    have hdiff_gavg : Differentiable ℝ (gradient (avgObjective f)) := by
      rw [show gradient (avgObjective f) = fun w ↦ ((n : ℝ)⁻¹) • ∑ j : Fin n, gradient (f j) w
        from funext (gradient_avgObjective hf)]
      exact (Differentiable.fun_sum fun j _ ↦ hgrad j).const_smul (n : ℝ)⁻¹
    have hhi : hessianOp (regObj (f i) z₀ lam) z = hessianOp (f i) z + lam • signFlip X Y := by
      rw [hessianOp_def, hgrad_reg (f i) (hf i)]
      exact ((hgrad i z).hasFDerivAt.add (haff z)).fderiv
    have hha : hessianOp (avgObjective (fun j ↦ regObj (f j) z₀ lam)) z =
        hessianOp (avgObjective f) z + lam • signFlip X Y := by
      rw [havg_eq, hessianOp_def, hgrad_reg (avgObjective f) hdiff_avg]
      exact ((hdiff_gavg z).hasFDerivAt.add (haff z)).fderiv
    rw [hhi, hha, add_sub_add_right_eq_sub]
    exact hhess i z

end RegularizationHilbert

/-! ### Repaired Deterministic Gradient-Mapping Bounds (Appendix G) -/

section DeterministicGradientMapping

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Direct constrained gradient-mapping bound around a variational inequality solution $z^*$ of
$\mathrm{VI}(Z, F)$: $\|\mathscr{F}_\tau(z)\| \le (2/\tau + L)\|z - z^*\|$. -/
theorem gradientMapping_norm_le_of_viSol {Z : Set (SaddleSpace X Y)}
    (hne : Z.Nonempty) (hcomp : IsComplete Z) (hconv : Convex ℝ Z)
    {F : SaddleSpace X Y → SaddleSpace X Y} {L τ : ℝ} (hτ : 0 < τ)
    (hsmooth : IsSmoothOp F L)
    {zStar : SaddleSpace X Y} (hzStar : GameTheory.IsVariationalInequalitySol Z F zStar)
    (z : SaddleSpace X Y) :
    ‖gradientMapping Z hne hcomp hconv F τ z‖ ≤ (2 / τ + L) * ‖z - zStar‖ := by
  have hfix : GameTheory.hilbertProjection Z hne hcomp hconv (zStar - τ • F zStar) = zStar :=
    (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hne hcomp hconv hτ).mp hzStar
  rw [gradientMapping_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
  have hlipP : ‖GameTheory.hilbertProjection Z hne hcomp hconv (z - τ • F z) -
      GameTheory.hilbertProjection Z hne hcomp hconv (zStar - τ • F zStar)‖ ≤
      ‖(z - zStar) - τ • (F z - F zStar)‖ := by
    have h := (GameTheory.lipschitzWith_one_hilbertProjection Z hne hcomp hconv).norm_sub_le
      (z - τ • F z) (zStar - τ • F zStar)
    rw [show (z - τ • F z) - (zStar - τ • F zStar) = (z - zStar) - τ • (F z - F zStar) by
      rw [smul_sub]; abel] at h
    simpa using h
  have hinner : ‖z - GameTheory.hilbertProjection Z hne hcomp hconv (z - τ • F z)‖ ≤
      (2 + τ * L) * ‖z - zStar‖ := by
    rw [show z - GameTheory.hilbertProjection Z hne hcomp hconv (z - τ • F z) =
      (z - zStar) - (GameTheory.hilbertProjection Z hne hcomp hconv (z - τ • F z) -
        GameTheory.hilbertProjection Z hne hcomp hconv (zStar - τ • F zStar)) by rw [hfix]; abel]
    calc ‖(z - zStar) - (GameTheory.hilbertProjection Z hne hcomp hconv (z - τ • F z) -
            GameTheory.hilbertProjection Z hne hcomp hconv (zStar - τ • F zStar))‖
        ≤ ‖z - zStar‖ + ‖(z - zStar) - τ • (F z - F zStar)‖ :=
            le_trans (norm_sub_le _ _) (by gcongr)
      _ ≤ ‖z - zStar‖ + (‖z - zStar‖ + ‖τ • (F z - F zStar)‖) := by gcongr; exact norm_sub_le _ _
      _ = 2 * ‖z - zStar‖ + τ * ‖F z - F zStar‖ := by
            rw [norm_smul, Real.norm_of_nonneg hτ.le]; ring
      _ ≤ 2 * ‖z - zStar‖ + τ * (L * ‖z - zStar‖) := by gcongr; exact hsmooth z zStar
      _ = (2 + τ * L) * ‖z - zStar‖ := by ring
  calc τ⁻¹ * ‖z - GameTheory.hilbertProjection Z hne hcomp hconv (z - τ • F z)‖
      ≤ τ⁻¹ * ((2 + τ * L) * ‖z - zStar‖) := mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hτ.le)
    _ = (2 / τ + L) * ‖z - zStar‖ := by field_simp [hτ.ne']

/-- Direct unconstrained gradient-mapping bound: $\|\mathscr{F}_\tau(z)\| \le L\|z - z^*\|$. -/
theorem gradientMapping_univ_norm_le_of_viSol [CompleteSpace X] [CompleteSpace Y]
    {F : SaddleSpace X Y → SaddleSpace X Y} {L τ : ℝ} (hτ : 0 < τ)
    (hsmooth : IsSmoothOp F L)
    {zStar : SaddleSpace X Y} (hzStar : GameTheory.IsVariationalInequalitySol Set.univ F zStar)
    (z : SaddleSpace X Y) :
    ‖gradientMapping Set.univ Set.univ_nonempty isComplete_univ convex_univ F τ z‖ ≤
      L * ‖z - zStar‖ := by
  rw [gradientMapping_univ F hτ.ne']
  have hzero : F zStar = 0 := by
    have hgm := (gradientMapping_eq_zero_iff_viSol Set.univ_nonempty isComplete_univ
      convex_univ hτ).mpr hzStar
    rwa [gradientMapping_univ F hτ.ne'] at hgm
  simpa only [hzero, sub_zero] using hsmooth z zStar

/-- **Repaired Appendix G constrained gradient-mapping bound**: if $\hat{z}^* \in Z$ solves
$\mathrm{VI}(Z, \mathrm{regOp}\ F\ z_0\ \lambda)$ with $\lambda \ge 0$ and $F$ is $L$-smooth, then
$\|\mathscr{F}_\tau(z)\| \le (2/\tau + L + \lambda)\|z - \hat{z}^*\| + \lambda\|z - z_0\|$. -/
theorem gradientMapping_norm_le_of_reg_viSol {Z : Set (SaddleSpace X Y)}
    (hne : Z.Nonempty) (hcomp : IsComplete Z) (hconv : Convex ℝ Z)
    {F : SaddleSpace X Y → SaddleSpace X Y} {L τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 ≤ lam)
    (hsmooth : IsSmoothOp F L) (z₀ : SaddleSpace X Y)
    {zHat : SaddleSpace X Y}
    (hzHat : GameTheory.IsVariationalInequalitySol Z (regOp F z₀ lam) zHat)
    (z : SaddleSpace X Y) :
    ‖gradientMapping Z hne hcomp hconv F τ z‖ ≤
      (2 / τ + L + lam) * ‖z - zHat‖ + lam * ‖z - z₀‖ := by
  set Fhat := regOp F z₀ lam
  have hfix : GameTheory.hilbertProjection Z hne hcomp hconv (zHat - τ • Fhat zHat) = zHat :=
    (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hne hcomp hconv hτ).mp hzHat
  rw [gradientMapping_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
  have hlipP : ‖GameTheory.hilbertProjection Z hne hcomp hconv (z - τ • F z) -
      GameTheory.hilbertProjection Z hne hcomp hconv (zHat - τ • Fhat zHat)‖ ≤
      ‖((z - zHat) - τ • (Fhat z - Fhat zHat)) + τ • (lam • (z - z₀))‖ := by
    have h := (GameTheory.lipschitzWith_one_hilbertProjection Z hne hcomp hconv).norm_sub_le
      (z - τ • F z) (zHat - τ • Fhat zHat)
    have hdiff : (z - τ • F z) - (zHat - τ • Fhat zHat) =
        ((z - zHat) - τ • (Fhat z - Fhat zHat)) + τ • (lam • (z - z₀)) := by
      have hF_eq : F z = Fhat z - lam • (z - z₀) := by simp only [Fhat, regOp_def]; abel
      rw [hF_eq]; module
    rw [hdiff] at h; simpa using h
  have hinner : ‖z - GameTheory.hilbertProjection Z hne hcomp hconv (z - τ • F z)‖ ≤
      (2 + τ * (L + lam)) * ‖z - zHat‖ + τ * lam * ‖z - z₀‖ := by
    rw [show z - GameTheory.hilbertProjection Z hne hcomp hconv (z - τ • F z) =
      (z - zHat) - (GameTheory.hilbertProjection Z hne hcomp hconv (z - τ • F z) -
        GameTheory.hilbertProjection Z hne hcomp hconv (zHat - τ • Fhat zHat)) by
      rw [hfix]; abel]
    calc ‖(z - zHat) - (GameTheory.hilbertProjection Z hne hcomp hconv (z - τ • F z) -
            GameTheory.hilbertProjection Z hne hcomp hconv (zHat - τ • Fhat zHat))‖
        ≤ ‖z - zHat‖ + ‖((z - zHat) - τ • (Fhat z - Fhat zHat)) + τ • (lam • (z - z₀))‖ :=
            le_trans (norm_sub_le _ _) (by gcongr)
      _ ≤ ‖z - zHat‖ + ((‖z - zHat‖ + ‖τ • (Fhat z - Fhat zHat)‖) +
            ‖τ • (lam • (z - z₀))‖) := by
            gcongr; exact le_trans (norm_add_le _ _) (by gcongr; exact norm_sub_le _ _)
      _ = 2 * ‖z - zHat‖ + τ * ‖Fhat z - Fhat zHat‖ + τ * lam * ‖z - z₀‖ := by
            rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hτ.le,
              Real.norm_of_nonneg hlam]; ring
      _ ≤ 2 * ‖z - zHat‖ + τ * ((L + lam) * ‖z - zHat‖) + τ * lam * ‖z - z₀‖ := by
            gcongr; exact regOp_isSmoothOp hsmooth hlam z₀ z zHat
      _ = (2 + τ * (L + lam)) * ‖z - zHat‖ + τ * lam * ‖z - z₀‖ := by ring
  calc τ⁻¹ * ‖z - GameTheory.hilbertProjection Z hne hcomp hconv (z - τ • F z)‖
      ≤ τ⁻¹ * ((2 + τ * (L + lam)) * ‖z - zHat‖ + τ * lam * ‖z - z₀‖) :=
          mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hτ.le)
    _ = (2 / τ + L + lam) * ‖z - zHat‖ + lam * ‖z - z₀‖ := by field_simp [hτ.ne']; ring

/-- Squared version of the repaired Appendix G constrained gradient-mapping bound. -/
theorem gradientMapping_norm_sq_le_of_reg_viSol {Z : Set (SaddleSpace X Y)}
    (hne : Z.Nonempty) (hcomp : IsComplete Z) (hconv : Convex ℝ Z)
    {F : SaddleSpace X Y → SaddleSpace X Y} {L τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 ≤ lam)
    (hsmooth : IsSmoothOp F L) (z₀ : SaddleSpace X Y)
    {zHat : SaddleSpace X Y}
    (hzHat : GameTheory.IsVariationalInequalitySol Z (regOp F z₀ lam) zHat)
    (z : SaddleSpace X Y) :
    ‖gradientMapping Z hne hcomp hconv F τ z‖ ^ 2 ≤
      2 * (2 / τ + L + lam) ^ 2 * ‖z - zHat‖ ^ 2 + 2 * lam ^ 2 * ‖z - z₀‖ ^ 2 := by
  have h1 := gradientMapping_norm_le_of_reg_viSol hne hcomp hconv hτ hlam hsmooth z₀ hzHat z
  set a := (2 / τ + L + lam) * ‖z - zHat‖
  set b := lam * ‖z - z₀‖
  have hsq : ‖gradientMapping Z hne hcomp hconv F τ z‖ ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    nlinarith [norm_nonneg (gradientMapping Z hne hcomp hconv F τ z), sq_nonneg (a - b)]
  have hrhs : 2 * a ^ 2 + 2 * b ^ 2 =
      2 * (2 / τ + L + lam) ^ 2 * ‖z - zHat‖ ^ 2 + 2 * lam ^ 2 * ‖z - z₀‖ ^ 2 := by
    simp only [a, b]; ring
  linarith

/-- **Repaired Appendix G unconstrained gradient-mapping bound**:
$\|\mathscr{F}_\tau(z)\| \le (L + \lambda)\|z - \hat{z}^*\| + \lambda\|z - z_0\|$. -/
theorem gradientMapping_univ_norm_le_of_reg_viSol [CompleteSpace X] [CompleteSpace Y]
    {F : SaddleSpace X Y → SaddleSpace X Y} {L τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 ≤ lam)
    (hsmooth : IsSmoothOp F L) (z₀ : SaddleSpace X Y)
    {zHat : SaddleSpace X Y}
    (hzHat : GameTheory.IsVariationalInequalitySol Set.univ (regOp F z₀ lam) zHat)
    (z : SaddleSpace X Y) :
    ‖gradientMapping Set.univ Set.univ_nonempty isComplete_univ convex_univ F τ z‖ ≤
      (L + lam) * ‖z - zHat‖ + lam * ‖z - z₀‖ := by
  rw [gradientMapping_univ F hτ.ne']
  have hzero : regOp F z₀ lam zHat = 0 := by
    have hgm := (gradientMapping_eq_zero_iff_viSol Set.univ_nonempty isComplete_univ
      convex_univ hτ).mpr hzHat
    rwa [gradientMapping_univ (regOp F z₀ lam) hτ.ne'] at hgm
  rw [show F z = (regOp F z₀ lam z - regOp F z₀ lam zHat) - lam • (z - z₀) by
    rw [hzero, sub_zero, regOp_def]; abel]
  calc ‖(regOp F z₀ lam z - regOp F z₀ lam zHat) - lam • (z - z₀)‖
      ≤ ‖regOp F z₀ lam z - regOp F z₀ lam zHat‖ + ‖lam • (z - z₀)‖ := norm_sub_le _ _
    _ = ‖regOp F z₀ lam z - regOp F z₀ lam zHat‖ + lam * ‖z - z₀‖ := by
        rw [norm_smul, Real.norm_of_nonneg hlam]
    _ ≤ (L + lam) * ‖z - zHat‖ + lam * ‖z - z₀‖ := by
        gcongr; exact regOp_isSmoothOp hsmooth hlam z₀ z zHat

end DeterministicGradientMapping

/-! ### Section 4.3 / Appendix G / Table 3 Complexity Theorems -/

section GradientMappingComplexity

private lemma svogsTraj_zCurr_mem {X Y : Type*} {n b K : ℕ} {Z : Set (SaddleSpace X Y)}
    {z₀ : SaddleSpace X Y} (hz₀ : z₀ ∈ Z)
    {solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y}
    (hsol : ∀ st S, solver st S ∈ Z)
    (ω : SVOGSOutcome n b K) (k : ℕ) (hk : k ≤ K) :
    (svogsTraj z₀ solver ω k hk).zCurr ∈ Z := by
  cases k with
  | zero => exact hz₀
  | succ _ => exact hsol _ _

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- **Section 4.3 / Appendix G / Table 3 (Convex-Concave Gradient Mapping Complexity)**:
applying Corollary 2 to the $\lambda$-regularized problem with $\lambda = \sqrt{\varepsilon} /
(2 D)$ (under $\varepsilon \le 4\delta^2 D^2$) achieves
$\mathbb{E}[\|\mathscr{F}_\tau(z^K)\|^2] \le \varepsilon$ with
$\mathcal{O}((\delta D/\sqrt{\varepsilon})\log((2/\tau + L + \lambda) D / \sqrt{\varepsilon}))$
rounds, $\mathcal{O}((n + \sqrt{n}\delta D/\sqrt{\varepsilon})\log(\cdots))$ communication, and
$\widetilde{\mathcal{O}}((n + (\sqrt{n}\delta + L) D/\sqrt{\varepsilon})\log(\cdots))$ local
gradient calls. -/
theorem svogs_gradientMapping_cc
    {n : ℕ} (hn : 0 < n)
    {Z : Set (SaddleSpace X Y)} (hZ_ne : Z.Nonempty) (hZ_comp : IsComplete Z) (hZ_conv : Convex ℝ Z)
    {F : Fin n → SaddleSpace X Y → SaddleSpace X Y} {f : SaddleSpace X Y → ℝ}
    {L δ D τ ε : ℝ} (hδ : 0 < δ) (hδL : δ ≤ L) (hD : 0 < D) (hτ : 0 < τ)
    (hε : 0 < ε) (hε_small : ε ≤ 4 * δ ^ 2 * D ^ 2)
    (hdiam : HasDiameterBound Z D) (hsmooth : ∀ i, IsSmoothOp (F i) L)
    (hcc : IsConvexConcave f (avgOp F)) (hsim : IsMeanSquaredSimilar F δ)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (z₀ : SaddleSpace X Y) (hz₀_mem : z₀ ∈ Z) (zHat : SaddleSpace X Y)
    (hzHat_vi : GameTheory.IsVariationalInequalitySol Z
      (regOp (avgOp F) z₀ (Real.sqrt ε / (2 * D))) zHat) :
    let lam : ℝ := Real.sqrt ε / (2 * D)
    let Fhat := fun i ↦ regOp (F i) z₀ lam
    let Lhat : ℝ := L + lam
    let C : ℝ := 2 / τ + L + lam
    let εDist : ℝ := ε / (4 * C ^ 2)
    let m : ℝ := min (Real.sqrt n) (δ / lam)
    let b : ℕ := Nat.ceil m
    let γ : ℝ := (m + 8)⁻¹
    let p : ℝ := γ
    let η : ℝ := min (Real.sqrt ((7 / 8 : ℝ) * γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    let α : ℝ := max (1 - η * lam / 6) (1 - p * η * lam / (2 * γ + η * lam))
    let Φ₀ : ℝ := stateLyapunovAligned (avgDiffOp hn Fhat) η lam γ p zHat (SVOGSState.init z₀)
    let K : ℕ := if 2 * η * Φ₀ ≤ εDist then 0
      else Nat.ceil (192 * (δ / lam) * Real.log (2 * η * Φ₀ / εDist))
    let Tsub : ℕ := Nat.ceil (4 * (1 + η * Lhat) * Real.log (scscErrorConst η lam δ γ))
    let Llog : ℝ := max 0 (Real.log (20 * C ^ 2 * D ^ 2 / ε))
    ∀ (exactSol solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y),
      (∀ st S, exactSol st S ∈ Z) → (∀ st S, solver st S ∈ Z) →
      (∀ st S, 0 ≤ inner ℝ
        (η • Fhat ⟨0, hn⟩ (exactSol st S) + exactSol st S -
          (((1 - γ) • st.zCurr + γ • st.wCurr) -
            η • svogsDelta hn Fhat α st.zCurr st.zPrev st.wPrev S))
        (zHat - exactSol st S)) →
      (∀ st S, ‖solver st S - exactSol st S‖ ^ 2 ≤
        (scscErrorConst η lam δ γ)⁻¹ * ‖exactSol st S - st.zCurr‖ ^ 2) →
      svogsExp p (fun ω : SVOGSOutcome n b K ↦
        ‖gradientMapping Z hZ_ne hZ_comp hZ_conv (avgOp F) τ
          (svogsTraj z₀ solver ω K le_rfl).zCurr‖ ^ 2) ≤ ε ∧
      (K : ℝ) ≤ 384 * (δ * D / Real.sqrt ε) * Llog + 1 ∧
      (n : ℝ) + (K : ℝ) * ((b : ℝ) * (1 - p) + (n : ℝ) * p) ≤
        (2 * (n : ℝ) + 2 * Real.sqrt n + 1) +
        (192 * (n : ℝ) + (768 * Real.sqrt n + 384) * (δ * D / Real.sqrt ε)) * Llog ∧
      (n : ℝ) + (K : ℝ) * (((b : ℝ) * (1 - p) + (n : ℝ) * p) + 2 * (Tsub : ℝ)) ≤
        (2 * (n : ℝ) + 2 * Real.sqrt n + 3 +
          (8 + Lhat / (4 * δ)) * Real.log (16570 * (δ * D / Real.sqrt ε))) +
        (192 * (n : ℝ) + (768 * Real.sqrt n + 1152) * (δ * D / Real.sqrt ε) +
          (3072 * δ + 96 * Lhat) * (D / Real.sqrt ε) *
            Real.log (16570 * (δ * D / Real.sqrt ε))) * Llog := by
  intro lam Fhat Lhat C εDist m b γ p η α Φ₀ K Tsub Llog exactSol solver hex_mem hsol_mem hopt herr
  have hL : 0 < L := lt_of_lt_of_le hδ hδL
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hlam_pos : 0 < lam := div_pos hsqrt_pos (by positivity)
  have hlam_le_δ : lam ≤ δ := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * D)]
    have hsq : Real.sqrt ε ≤ Real.sqrt ((2 * δ * D) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rw [Real.sqrt_sq (by positivity)] at hsq; linarith
  have hδ_le_Lhat : δ ≤ Lhat := by linarith
  have hC_pos : 0 < C := by positivity
  have hεDist_pos : 0 < εDist := by positivity
  have hFhat_avg : avgOp Fhat = regOp (avgOp F) z₀ lam := regOp_avgOp hn F z₀ lam
  have hFhat_sc : IsStronglyConvexConcave (regObj f z₀ lam) (avgOp Fhat) lam := by
    rw [hFhat_avg]; exact regOp_isStronglyConvexConcave hcc z₀ lam
  have hFhat_sim : IsMeanSquaredSimilar Fhat δ := regOp_isMeanSquaredSimilar hsim z₀ lam
  have hFhat_G : ∀ z₁ z₂, ‖avgDiffOp hn Fhat z₁ - avgDiffOp hn Fhat z₂‖ ≤ δ * ‖z₁ - z₂‖ := by
    rw [regOp_avgDiffOp hn]; exact hG
  have hvi_hat : ∀ st S, 0 ≤ inner ℝ (avgOp Fhat zHat) (exactSol st S - zHat) := fun st S ↦ by
    rw [hFhat_avg]; exact hzHat_vi.inner_nonneg (hex_mem st S)
  obtain ⟨hdist, hK_raw, hcomm_raw, hgrad_raw⟩ :=
    cor_complexity_svogs_scsc hn hlam_pos hlam_le_δ hδ_le_Lhat hεDist_pos
      hFhat_sc hFhat_sim hFhat_G zHat z₀ exactSol solver hopt hvi_hat herr
  obtain ⟨_, _, hγ8, hp0, hp1, hη_pos, _⟩ := svogs_scsc_params_valid hn hlam_pos hlam_le_δ
  have hprob1 := svogsExp_const_one (n := n) (b := b) (K := K) hn p
  have hgm_le : svogsExp p (fun ω : SVOGSOutcome n b K ↦
      ‖gradientMapping Z hZ_ne hZ_comp hZ_conv (avgOp F) τ
        (svogsTraj z₀ solver ω K le_rfl).zCurr‖ ^ 2) ≤ ε := by
    have hlam_sq : 2 * lam ^ 2 * D ^ 2 = ε / 2 := by
      simp only [lam]; rw [div_pow, Real.sq_sqrt hε.le]; field_simp [hD.ne']
    have hpt : ∀ ω : SVOGSOutcome n b K,
        ‖gradientMapping Z hZ_ne hZ_comp hZ_conv (avgOp F) τ
          (svogsTraj z₀ solver ω K le_rfl).zCurr‖ ^ 2 ≤
        2 * C ^ 2 * ‖(svogsTraj z₀ solver ω K le_rfl).zCurr - zHat‖ ^ 2 + ε / 2 := fun ω ↦ by
      have h1 := gradientMapping_norm_sq_le_of_reg_viSol hZ_ne hZ_comp hZ_conv hτ hlam_pos.le
        (isSmoothOp_avgOp hn hsmooth) z₀ hzHat_vi (svogsTraj z₀ solver ω K le_rfl).zCurr
      have hdz : ‖(svogsTraj z₀ solver ω K le_rfl).zCurr - z₀‖ ^ 2 ≤ D ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (hdiam _ (svogsTraj_zCurr_mem hz₀_mem hsol_mem ω K le_rfl) z₀ hz₀_mem) 2
      have h2 := mul_le_mul_of_nonneg_left hdz (by positivity : 0 ≤ 2 * lam ^ 2)
      linarith only [h1, h2, hlam_sq]
    have hsum : svogsExp p (fun ω : SVOGSOutcome n b K ↦
        ‖gradientMapping Z hZ_ne hZ_comp hZ_conv (avgOp F) τ
          (svogsTraj z₀ solver ω K le_rfl).zCurr‖ ^ 2) ≤
        svogsExp p (fun ω : SVOGSOutcome n b K ↦
          2 * C ^ 2 * ‖(svogsTraj z₀ solver ω K le_rfl).zCurr - zHat‖ ^ 2 + ε / 2) := by
      rw [svogsExp_def, svogsExp_def]
      exact Finset.sum_le_sum fun ω _ ↦
        mul_le_mul_of_nonneg_left (hpt ω) (svogsOutcomeProb_nonneg hp0.le hp1 ω)
    have hsplit : svogsExp p (fun ω : SVOGSOutcome n b K ↦
          2 * C ^ 2 * ‖(svogsTraj z₀ solver ω K le_rfl).zCurr - zHat‖ ^ 2 + ε / 2) =
        2 * C ^ 2 * svogsExp p (fun ω : SVOGSOutcome n b K ↦
          ‖(svogsTraj z₀ solver ω K le_rfl).zCurr - zHat‖ ^ 2) +
        (ε / 2) * svogsExp p (fun _ : SVOGSOutcome n b K ↦ (1 : ℝ)) := by
      simp only [svogsExp_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, hprob1, mul_one] at hsum
    have hmul := mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 2 * C ^ 2)
    have hsimp : 2 * C ^ 2 * εDist = ε / 2 := by simp only [εDist]; field_simp [hC_pos.ne']; ring
    linarith only [hsum, hmul, hsimp]
  have hΦ₀_nn : 0 ≤ 2 * η * Φ₀ := by
    have hΦ_eq : Φ₀ = ((1 - γ) / η + lam / 2 + (2 * γ + η * lam) / (2 * p * η)) *
        ‖z₀ - zHat‖ ^ 2 := stateLyapunovAligned_init _ _ _ _ _ _ _
    rw [hΦ_eq]
    have : 0 ≤ 1 - γ := by linarith only [hγ8]
    positivity
  have hΦ₀_le : 2 * η * Φ₀ ≤ 5 * D ^ 2 := by
    have h1 : 2 * η * Φ₀ ≤ 5 * ‖z₀ - zHat‖ ^ 2 :=
      svogs_scsc_two_eta_init_le hn Fhat hlam_pos hlam_le_δ zHat z₀
    have h2 : ‖z₀ - zHat‖ ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hdiam z₀ hz₀_mem zHat hzHat_vi.mem) 2
    linarith only [h1, h2]
  have hlog_le : max 0 (Real.log (2 * η * Φ₀ / εDist)) ≤ Llog := by
    refine max_le (le_max_left _ _) ?_
    rcases eq_or_lt_of_le hΦ₀_nn with hzero | hpos
    · rw [← hzero, zero_div, Real.log_zero]; exact le_max_left _ _
    · refine le_trans ?_ (le_max_right _ _)
      apply Real.log_le_log (div_pos hpos hεDist_pos)
      have hdiv := div_le_div_of_nonneg_right hΦ₀_le hεDist_pos.le
      have heq : 5 * D ^ 2 / εDist = 20 * C ^ 2 * D ^ 2 / ε := by
        simp only [εDist]; field_simp [hC_pos.ne', hε.ne']; ring
      linarith only [hdiv, heq]
  have hδ_lam : δ / lam = 2 * (δ * D / Real.sqrt ε) := by
    simp only [lam]; field_simp [hD.ne', hsqrt_pos.ne']
  have hK_le : (K : ℝ) ≤ 384 * (δ * D / Real.sqrt ε) * Llog + 1 := by
    have hK' : (K : ℝ) ≤ 192 * (δ / lam) * max 0 (Real.log (2 * η * Φ₀ / εDist)) + 1 := hK_raw
    have h1 := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 192 * (δ / lam))
    rw [hδ_lam] at hK' h1; linarith only [hK', h1]
  have hcomm_le : (n : ℝ) + (K : ℝ) * ((b : ℝ) * (1 - p) + (n : ℝ) * p) ≤
      (2 * (n : ℝ) + 2 * Real.sqrt n + 1) +
      (192 * (n : ℝ) + (768 * Real.sqrt n + 384) * (δ * D / Real.sqrt ε)) * Llog := by
    have hc' : (n : ℝ) + (K : ℝ) * ((b : ℝ) * (1 - p) + (n : ℝ) * p) ≤
        (2 * (n : ℝ) + 2 * Real.sqrt n + 1) +
        (192 * (n : ℝ) + (384 * Real.sqrt n + 192) * (δ / lam)) *
          max 0 (Real.log (2 * η * Φ₀ / εDist)) := hcomm_raw
    have h1 := mul_le_mul_of_nonneg_left hlog_le
      (by positivity : 0 ≤ 192 * (n : ℝ) + (384 * Real.sqrt n + 192) * (δ / lam))
    rw [hδ_lam] at hc' h1
    have halg : (384 * Real.sqrt n + 192) * (2 * (δ * D / Real.sqrt ε)) =
        (768 * Real.sqrt n + 384) * (δ * D / Real.sqrt ε) := by ring
    rw [halg] at hc' h1; linarith only [hc', h1]
  have hgrad_le : (n : ℝ) + (K : ℝ) * (((b : ℝ) * (1 - p) + (n : ℝ) * p) + 2 * (Tsub : ℝ)) ≤
      (2 * (n : ℝ) + 2 * Real.sqrt n + 3 +
        (8 + Lhat / (4 * δ)) * Real.log (16570 * (δ * D / Real.sqrt ε))) +
      (192 * (n : ℝ) + (768 * Real.sqrt n + 1152) * (δ * D / Real.sqrt ε) +
        (3072 * δ + 96 * Lhat) * (D / Real.sqrt ε) *
          Real.log (16570 * (δ * D / Real.sqrt ε))) * Llog := by
    have hg' : (n : ℝ) + (K : ℝ) * (((b : ℝ) * (1 - p) + (n : ℝ) * p) + 2 * (Tsub : ℝ)) ≤
        (2 * (n : ℝ) + 2 * Real.sqrt n + 3 +
          (8 + Lhat / (4 * δ)) * Real.log (8285 * (δ / lam))) +
        (192 * (n : ℝ) + (384 * Real.sqrt n + 576) * (δ / lam) +
          (1536 * δ + 48 * Lhat) / lam * Real.log (8285 * (δ / lam))) *
          max 0 (Real.log (2 * η * Φ₀ / εDist)) := hgrad_raw
    have h8285 : 8285 * (δ / lam) = 16570 * (δ * D / Real.sqrt ε) := by rw [hδ_lam]; ring
    have hlog8285_nn : 0 ≤ Real.log (16570 * (δ * D / Real.sqrt ε)) := by
      rw [← h8285]; exact Real.log_nonneg (by linarith [(one_le_div hlam_pos).mpr hlam_le_δ])
    have halg1 : (384 * Real.sqrt n + 576) * (δ / lam) =
        (768 * Real.sqrt n + 1152) * (δ * D / Real.sqrt ε) := by rw [hδ_lam]; ring
    have halg2 : (1536 * δ + 48 * Lhat) / lam = (3072 * δ + 96 * Lhat) * (D / Real.sqrt ε) := by
      simp only [lam]; field_simp [hD.ne', hsqrt_pos.ne']; ring
    rw [h8285, halg1, halg2] at hg'
    have h1 := mul_le_mul_of_nonneg_left hlog_le
      (by positivity : 0 ≤ 192 * (n : ℝ) + (768 * Real.sqrt n + 1152) * (δ * D / Real.sqrt ε) +
        (3072 * δ + 96 * Lhat) * (D / Real.sqrt ε) * Real.log (16570 * (δ * D / Real.sqrt ε)))
    linarith only [hg', h1]
  exact ⟨hgm_le, hK_le, hcomm_le, hgrad_le⟩

/-- **Section 4.3 / Appendix G (Strongly-Convex-Strongly-Concave Gradient Mapping Complexity)**:
applying Corollary 2 with rescaled accuracy $\varepsilon / (2/\tau + L)^2$ achieves
$\mathbb{E}[\|\mathscr{F}_\tau(z^K)\|^2] \le \varepsilon$ with matching SCSC complexity. -/
theorem svogs_gradientMapping_scsc
    {n : ℕ} (hn : 0 < n)
    {Z : Set (SaddleSpace X Y)} (hZ_ne : Z.Nonempty) (hZ_comp : IsComplete Z) (hZ_conv : Convex ℝ Z)
    {F : Fin n → SaddleSpace X Y → SaddleSpace X Y} {f : SaddleSpace X Y → ℝ}
    {L μ δ τ ε : ℝ} (hμ : 0 < μ) (hμδ : μ ≤ δ) (hδL : δ ≤ L) (hτ : 0 < τ) (hε : 0 < ε)
    (hsmooth : IsSmoothOp (avgOp F) L) (hsc : IsStronglyConvexConcave f (avgOp F) μ)
    (hsim : IsMeanSquaredSimilar F δ)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar z₀ : SaddleSpace X Y)
    (hzStar_vi : GameTheory.IsVariationalInequalitySol Z (avgOp F) zStar) :
    let C : ℝ := 2 / τ + L
    let εDist : ℝ := ε / C ^ 2
    let m : ℝ := min (Real.sqrt n) (δ / μ)
    let b : ℕ := Nat.ceil m
    let γ : ℝ := (m + 8)⁻¹
    let p : ℝ := γ
    let η : ℝ := min (Real.sqrt ((7 / 8 : ℝ) * γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    let α : ℝ := max (1 - η * μ / 6) (1 - p * η * μ / (2 * γ + η * μ))
    let Φ₀ : ℝ := stateLyapunovAligned (avgDiffOp hn F) η μ γ p zStar (SVOGSState.init z₀)
    let K : ℕ := if 2 * η * Φ₀ ≤ εDist then 0
      else Nat.ceil (192 * (δ / μ) * Real.log (2 * η * Φ₀ / εDist))
    let Tsub : ℕ := Nat.ceil (4 * (1 + η * L) * Real.log (scscErrorConst η μ δ γ))
    let Llog : ℝ := max 0 (Real.log (2 * η * Φ₀ * C ^ 2 / ε))
    ∀ (exactSol solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y),
      (∀ st S, exactSol st S ∈ Z) →
      (∀ st S, 0 ≤ inner ℝ
        (η • F ⟨0, hn⟩ (exactSol st S) + exactSol st S -
          (((1 - γ) • st.zCurr + γ • st.wCurr) -
            η • svogsDelta hn F α st.zCurr st.zPrev st.wPrev S))
        (zStar - exactSol st S)) →
      (∀ st S, ‖solver st S - exactSol st S‖ ^ 2 ≤
        (scscErrorConst η μ δ γ)⁻¹ * ‖exactSol st S - st.zCurr‖ ^ 2) →
      svogsExp p (fun ω : SVOGSOutcome n b K ↦
        ‖gradientMapping Z hZ_ne hZ_comp hZ_conv (avgOp F) τ
          (svogsTraj z₀ solver ω K le_rfl).zCurr‖ ^ 2) ≤ ε ∧
      (K : ℝ) ≤ 192 * (δ / μ) * Llog + 1 ∧
      (n : ℝ) + (K : ℝ) * ((b : ℝ) * (1 - p) + (n : ℝ) * p) ≤
        (2 * (n : ℝ) + 2 * Real.sqrt n + 1) +
        (192 * (n : ℝ) + (384 * Real.sqrt n + 192) * (δ / μ)) * Llog ∧
      (n : ℝ) + (K : ℝ) * (((b : ℝ) * (1 - p) + (n : ℝ) * p) + 2 * (Tsub : ℝ)) ≤
        (2 * (n : ℝ) + 2 * Real.sqrt n + 3 +
          (8 + L / (4 * δ)) * Real.log (8285 * (δ / μ))) +
        (192 * (n : ℝ) + (384 * Real.sqrt n + 576) * (δ / μ) +
          (1536 * δ + 48 * L) / μ * Real.log (8285 * (δ / μ))) * Llog := by
  intro C εDist m b γ p η α Φ₀ K Tsub Llog exactSol solver hex_mem hopt herr
  have hδ : 0 < δ := lt_of_lt_of_le hμ hμδ
  have hL : 0 < L := lt_of_lt_of_le hδ hδL
  have hC_pos : 0 < C := by positivity
  have hεDist_pos : 0 < εDist := by positivity
  have hvi : ∀ st S, 0 ≤ inner ℝ (avgOp F zStar) (exactSol st S - zStar) := fun st S ↦
    hzStar_vi.inner_nonneg (hex_mem st S)
  obtain ⟨hdist, hK_raw, hcomm_raw, hgrad_raw⟩ :=
    cor_complexity_svogs_scsc hn hμ hμδ hδL hεDist_pos hsc hsim hG zStar z₀ exactSol solver
      hopt hvi herr
  obtain ⟨_, _, _, hp0, hp1, _⟩ := svogs_scsc_params_valid hn hμ hμδ
  have hlog_eq : max 0 (Real.log (2 * η * Φ₀ / εDist)) = Llog := by
    simp only [Llog, εDist]; congr 2; field_simp [hC_pos.ne', hε.ne']
  have hK : (K : ℝ) ≤ 192 * (δ / μ) * Llog + 1 := by
    have h' : (K : ℝ) ≤ 192 * (δ / μ) * max 0 (Real.log (2 * η * Φ₀ / εDist)) + 1 := hK_raw
    rwa [hlog_eq] at h'
  have hcomm : (n : ℝ) + (K : ℝ) * ((b : ℝ) * (1 - p) + (n : ℝ) * p) ≤
      (2 * (n : ℝ) + 2 * Real.sqrt n + 1) +
      (192 * (n : ℝ) + (384 * Real.sqrt n + 192) * (δ / μ)) * Llog := by
    have h' : (n : ℝ) + (K : ℝ) * ((b : ℝ) * (1 - p) + (n : ℝ) * p) ≤
        (2 * (n : ℝ) + 2 * Real.sqrt n + 1) +
        (192 * (n : ℝ) + (384 * Real.sqrt n + 192) * (δ / μ)) *
          max 0 (Real.log (2 * η * Φ₀ / εDist)) := hcomm_raw
    rwa [hlog_eq] at h'
  have hgrad : (n : ℝ) + (K : ℝ) * (((b : ℝ) * (1 - p) + (n : ℝ) * p) + 2 * (Tsub : ℝ)) ≤
      (2 * (n : ℝ) + 2 * Real.sqrt n + 3 +
        (8 + L / (4 * δ)) * Real.log (8285 * (δ / μ))) +
      (192 * (n : ℝ) + (384 * Real.sqrt n + 576) * (δ / μ) +
        (1536 * δ + 48 * L) / μ * Real.log (8285 * (δ / μ))) * Llog := by
    have h' : (n : ℝ) + (K : ℝ) * (((b : ℝ) * (1 - p) + (n : ℝ) * p) + 2 * (Tsub : ℝ)) ≤
        (2 * (n : ℝ) + 2 * Real.sqrt n + 3 +
          (8 + L / (4 * δ)) * Real.log (8285 * (δ / μ))) +
        (192 * (n : ℝ) + (384 * Real.sqrt n + 576) * (δ / μ) +
          (1536 * δ + 48 * L) / μ * Real.log (8285 * (δ / μ))) *
          max 0 (Real.log (2 * η * Φ₀ / εDist)) := hgrad_raw
    rwa [hlog_eq] at h'
  refine ⟨?_, hK, hcomm, hgrad⟩
  have hpt : ∀ ω : SVOGSOutcome n b K,
      ‖gradientMapping Z hZ_ne hZ_comp hZ_conv (avgOp F) τ
        (svogsTraj z₀ solver ω K le_rfl).zCurr‖ ^ 2 ≤
      C ^ 2 * ‖(svogsTraj z₀ solver ω K le_rfl).zCurr - zStar‖ ^ 2 := fun ω ↦ by
    have h1 := gradientMapping_norm_le_of_viSol hZ_ne hZ_comp hZ_conv hτ hsmooth hzStar_vi
      (svogsTraj z₀ solver ω K le_rfl).zCurr
    have hnn := norm_nonneg (gradientMapping Z hZ_ne hZ_comp hZ_conv (avgOp F) τ
      (svogsTraj z₀ solver ω K le_rfl).zCurr)
    have hsq : ‖gradientMapping Z hZ_ne hZ_comp hZ_conv (avgOp F) τ
        (svogsTraj z₀ solver ω K le_rfl).zCurr‖ ^ 2 ≤
        (C * ‖(svogsTraj z₀ solver ω K le_rfl).zCurr - zStar‖) ^ 2 := by nlinarith
    linarith [mul_pow C ‖(svogsTraj z₀ solver ω K le_rfl).zCurr - zStar‖ 2]
  have hexp : svogsExp p (fun ω : SVOGSOutcome n b K ↦
      ‖gradientMapping Z hZ_ne hZ_comp hZ_conv (avgOp F) τ
        (svogsTraj z₀ solver ω K le_rfl).zCurr‖ ^ 2) ≤
      C ^ 2 * svogsExp p (fun ω : SVOGSOutcome n b K ↦
        ‖(svogsTraj z₀ solver ω K le_rfl).zCurr - zStar‖ ^ 2) := by
    rw [svogsExp_def, svogsExp_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (hpt ω) (svogsOutcomeProb_nonneg hp0.le hp1 ω)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdist (sq_nonneg C)
  have hsimp : C ^ 2 * εDist = ε := by simp only [εDist]; field_simp [hC_pos.ne']
  linarith only [hexp, hmul, hsimp]

/-- **Section 4.3 / Appendix G / Table 3 (Constructive Extragradient Convex-Concave Gradient
Mapping Complexity)**: instantiates `svogs_gradientMapping_cc` directly with `Tsub` iterations of
projected Extragradient (`egIter`) starting from $\mathcal{P}_Z(z^k)$ on the $\lambda$-regularized
server subproblem ($\lambda = \sqrt{\varepsilon}/(2 D)$), achieving
$\mathbb{E}[\|\mathscr{F}_\tau(z^K)\|^2] \le \varepsilon$ with exact $2 T_{\mathrm{sub}}$ server
gradient calls per round. -/
theorem cor_gradientMapping_cc_eg
    {n : ℕ} (hn : 0 < n)
    {Z : Set (SaddleSpace X Y)} (hZ_ne : Z.Nonempty) (hZ_comp : IsComplete Z) (hZ_conv : Convex ℝ Z)
    {F : Fin n → SaddleSpace X Y → SaddleSpace X Y} {f : SaddleSpace X Y → ℝ}
    {L δ D τ ε : ℝ} (hδ : 0 < δ) (hδL : δ ≤ L) (hD : 0 < D) (hτ : 0 < τ)
    (hε : 0 < ε) (hε_small : ε ≤ 4 * δ ^ 2 * D ^ 2)
    (hdiam : HasDiameterBound Z D) (hsmooth : ∀ i, IsSmoothOp (F i) L)
    (hF0_mono : GameTheory.IsMonotoneOperatorOn Z (F ⟨0, hn⟩))
    (hcc : IsConvexConcave f (avgOp F)) (hsim : IsMeanSquaredSimilar F δ)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (z₀ : SaddleSpace X Y) (hz₀_mem : z₀ ∈ Z) (zHat : SaddleSpace X Y)
    (hzHat_vi : GameTheory.IsVariationalInequalitySol Z
      (regOp (avgOp F) z₀ (Real.sqrt ε / (2 * D))) zHat) :
    let lam : ℝ := Real.sqrt ε / (2 * D)
    let Fhat := fun i ↦ regOp (F i) z₀ lam
    let Lhat : ℝ := L + lam
    let C : ℝ := 2 / τ + L + lam
    let εDist : ℝ := ε / (4 * C ^ 2)
    let m : ℝ := min (Real.sqrt n) (δ / lam)
    let b : ℕ := Nat.ceil m
    let γ : ℝ := (m + 8)⁻¹
    let p : ℝ := γ
    let η : ℝ := min (Real.sqrt ((7 / 8 : ℝ) * γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    let α : ℝ := max (1 - η * lam / 6) (1 - p * η * lam / (2 * γ + η * lam))
    let Φ₀ : ℝ := stateLyapunovAligned (avgDiffOp hn Fhat) η lam γ p zHat (SVOGSState.init z₀)
    let K : ℕ := if 2 * η * Φ₀ ≤ εDist then 0
      else Nat.ceil (192 * (δ / lam) * Real.log (2 * η * Φ₀ / εDist))
    let Tsub : ℕ := Nat.ceil (4 * (1 + η * Lhat) * Real.log (scscErrorConst η lam δ γ))
    let Llog : ℝ := max 0 (Real.log (20 * C ^ 2 * D ^ 2 / ε))
    let egSolver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y := fun st S ↦
      egIter Z hZ_ne hZ_comp hZ_conv (2 * (Lhat + η⁻¹))⁻¹
        (svogsSubproblemOp (Fhat ⟨0, hn⟩) η (((1 - γ) • st.zCurr + γ • st.wCurr) -
          η • svogsDelta hn Fhat α st.zCurr st.zPrev st.wPrev S))
        (GameTheory.hilbertProjection Z hZ_ne hZ_comp hZ_conv st.zCurr) Tsub
    svogsExp p (fun ω : SVOGSOutcome n b K ↦
        ‖gradientMapping Z hZ_ne hZ_comp hZ_conv (avgOp F) τ
          (svogsTraj z₀ egSolver ω K le_rfl).zCurr‖ ^ 2) ≤ ε ∧
      (K : ℝ) ≤ 384 * (δ * D / Real.sqrt ε) * Llog + 1 ∧
      (n : ℝ) + (K : ℝ) * ((b : ℝ) * (1 - p) + (n : ℝ) * p) ≤
        (2 * (n : ℝ) + 2 * Real.sqrt n + 1) +
        (192 * (n : ℝ) + (768 * Real.sqrt n + 384) * (δ * D / Real.sqrt ε)) * Llog ∧
      (n : ℝ) + (K : ℝ) * (((b : ℝ) * (1 - p) + (n : ℝ) * p) + 2 * (Tsub : ℝ)) ≤
        (2 * (n : ℝ) + 2 * Real.sqrt n + 3 +
          (8 + Lhat / (4 * δ)) * Real.log (16570 * (δ * D / Real.sqrt ε))) +
        (192 * (n : ℝ) + (768 * Real.sqrt n + 1152) * (δ * D / Real.sqrt ε) +
          (3072 * δ + 96 * Lhat) * (D / Real.sqrt ε) *
            Real.log (16570 * (δ * D / Real.sqrt ε))) * Llog := by
  intro lam Fhat Lhat C εDist m b γ p η α Φ₀ K Tsub Llog egSolver
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hlam_pos : 0 < lam := div_pos hsqrt_pos (by positivity)
  have hlam_le_δ : lam ≤ δ := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * D)]
    have hsq : Real.sqrt ε ≤ Real.sqrt ((2 * δ * D) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rw [Real.sqrt_sq (by positivity)] at hsq; linarith
  have hLhat_pos : 0 < Lhat := by linarith [lt_of_lt_of_le hδ hδL]
  have hη_eq : η = (32 * δ)⁻¹ := svogs_scsc_eta_eq hn hlam_pos hlam_le_δ
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have hc_ge1 : 1 ≤ scscErrorConst η lam δ γ :=
    le_trans (by norm_num) (svogs_scsc_errorConst_bounds hn hlam_pos hlam_le_δ).1
  have hFhat0_sm : IsSmoothOp (Fhat ⟨0, hn⟩) Lhat :=
    regOp_isSmoothOp (hsmooth ⟨0, hn⟩) hlam_pos.le z₀
  have hFhat0_mono : GameTheory.IsMonotoneOperatorOn Z (Fhat ⟨0, hn⟩) :=
    regOp_isMonotoneOperatorOn hlam_pos.le hF0_mono z₀
  have hex : ∀ (st : SVOGSState X Y) (S : Fin b → Fin n),
      ∃! uHat, GameTheory.IsVariationalInequalitySol Z
        (svogsSubproblemOp (Fhat ⟨0, hn⟩) η (((1 - γ) • st.zCurr + γ • st.wCurr) -
          η • svogsDelta hn Fhat α st.zCurr st.zPrev st.wPrev S)) uHat := fun st S ↦
    existsUnique_svogsSubproblemOp hZ_ne hZ_comp hZ_conv hLhat_pos.le hη_pos hFhat0_sm
      hFhat0_mono _
  let exactSol : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y := fun st S ↦ (hex st S).choose
  have hex_spec : ∀ st S, GameTheory.IsVariationalInequalitySol Z
      (svogsSubproblemOp (Fhat ⟨0, hn⟩) η (((1 - γ) • st.zCurr + γ • st.wCurr) -
        η • svogsDelta hn Fhat α st.zCurr st.zPrev st.wPrev S)) (exactSol st S) :=
    fun st S ↦ (hex st S).choose_spec.1
  have hex_mem : ∀ st S, exactSol st S ∈ Z := fun st S ↦ (hex_spec st S).mem
  have hsol_mem : ∀ st S, egSolver st S ∈ Z := fun st S ↦
    egIter_mem Z hZ_ne hZ_comp hZ_conv _ _
      (GameTheory.hilbertProjection_mem Z hZ_ne hZ_comp hZ_conv st.zCurr) Tsub
  have hopt : ∀ st S, 0 ≤ inner ℝ
      (η • Fhat ⟨0, hn⟩ (exactSol st S) + exactSol st S -
        (((1 - γ) • st.zCurr + γ • st.wCurr) -
          η • svogsDelta hn Fhat α st.zCurr st.zPrev st.wPrev S))
      (zHat - exactSol st S) := fun st S ↦
    ((isVariationalInequalitySol_svogsSubproblemOp_iff hη_pos).mp (hex_spec st S)).2 zHat
      hzHat_vi.mem
  have herr : ∀ st S, ‖egSolver st S - exactSol st S‖ ^ 2 ≤
      (scscErrorConst η lam δ γ)⁻¹ * ‖exactSol st S - st.zCurr‖ ^ 2 := fun st S ↦ by
    have hrel := (eg_subproblem_relative_complexity hZ_ne hZ_comp hZ_conv hLhat_pos.le hη_pos
      hc_ge1 hFhat0_sm hFhat0_mono (hex_spec st S)
      (GameTheory.hilbertProjection Z hZ_ne hZ_comp hZ_conv st.zCurr)).1
    have hproj_dist : ‖GameTheory.hilbertProjection Z hZ_ne hZ_comp hZ_conv st.zCurr -
        exactSol st S‖ ≤ ‖exactSol st S - st.zCurr‖ := by
      have hlip :=
        (GameTheory.lipschitzWith_one_hilbertProjection Z hZ_ne hZ_comp hZ_conv).norm_sub_le
          st.zCurr (exactSol st S)
      rw [GameTheory.hilbertProjection_eq_self hZ_ne hZ_comp hZ_conv (hex_mem st S),
        norm_sub_rev st.zCurr (exactSol st S)] at hlip
      simpa using hlip
    have hproj_sq : ‖GameTheory.hilbertProjection Z hZ_ne hZ_comp hZ_conv st.zCurr -
        exactSol st S‖ ^ 2 ≤ ‖exactSol st S - st.zCurr‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hproj_dist 2
    exact le_trans hrel (mul_le_mul_of_nonneg_left hproj_sq (by positivity))
  exact svogs_gradientMapping_cc hn hZ_ne hZ_comp hZ_conv hδ hδL hD hτ hε hε_small hdiam
    hsmooth hcc hsim hG z₀ hz₀_mem zHat hzHat_vi exactSol egSolver hex_mem hsol_mem hopt herr

/-- **Section 4.3 / Appendix G (Constructive Extragradient Strongly-Convex-Strongly-Concave
Gradient Mapping Complexity)**: instantiates `svogs_gradientMapping_scsc` directly with `Tsub`
iterations of projected Extragradient (`egIter`) starting from $\mathcal{P}_Z(z^k)$ on the
server subproblem, achieving $\mathbb{E}[\|\mathscr{F}_\tau(z^K)\|^2] \le \varepsilon$ with
exact $2 T_{\mathrm{sub}}$ server gradient calls per round. -/
theorem cor_gradientMapping_scsc_eg
    {n : ℕ} (hn : 0 < n)
    {Z : Set (SaddleSpace X Y)} (hZ_ne : Z.Nonempty) (hZ_comp : IsComplete Z) (hZ_conv : Convex ℝ Z)
    {F : Fin n → SaddleSpace X Y → SaddleSpace X Y} {f : SaddleSpace X Y → ℝ}
    {L μ δ τ ε : ℝ} (hμ : 0 < μ) (hμδ : μ ≤ δ) (hδL : δ ≤ L) (hτ : 0 < τ) (hε : 0 < ε)
    (hsmooth : IsSmoothOp (avgOp F) L) (hsmooth0 : IsSmoothOp (F ⟨0, hn⟩) L)
    (hF0_mono : GameTheory.IsMonotoneOperatorOn Z (F ⟨0, hn⟩))
    (hsc : IsStronglyConvexConcave f (avgOp F) μ) (hsim : IsMeanSquaredSimilar F δ)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar z₀ : SaddleSpace X Y)
    (hzStar_vi : GameTheory.IsVariationalInequalitySol Z (avgOp F) zStar) :
    let C : ℝ := 2 / τ + L
    let εDist : ℝ := ε / C ^ 2
    let m : ℝ := min (Real.sqrt n) (δ / μ)
    let b : ℕ := Nat.ceil m
    let γ : ℝ := (m + 8)⁻¹
    let p : ℝ := γ
    let η : ℝ := min (Real.sqrt ((7 / 8 : ℝ) * γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    let α : ℝ := max (1 - η * μ / 6) (1 - p * η * μ / (2 * γ + η * μ))
    let Φ₀ : ℝ := stateLyapunovAligned (avgDiffOp hn F) η μ γ p zStar (SVOGSState.init z₀)
    let K : ℕ := if 2 * η * Φ₀ ≤ εDist then 0
      else Nat.ceil (192 * (δ / μ) * Real.log (2 * η * Φ₀ / εDist))
    let Tsub : ℕ := Nat.ceil (4 * (1 + η * L) * Real.log (scscErrorConst η μ δ γ))
    let Llog : ℝ := max 0 (Real.log (2 * η * Φ₀ * C ^ 2 / ε))
    let egSolver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y := fun st S ↦
      egIter Z hZ_ne hZ_comp hZ_conv (2 * (L + η⁻¹))⁻¹
        (svogsSubproblemOp (F ⟨0, hn⟩) η (((1 - γ) • st.zCurr + γ • st.wCurr) -
          η • svogsDelta hn F α st.zCurr st.zPrev st.wPrev S))
        (GameTheory.hilbertProjection Z hZ_ne hZ_comp hZ_conv st.zCurr) Tsub
    svogsExp p (fun ω : SVOGSOutcome n b K ↦
        ‖gradientMapping Z hZ_ne hZ_comp hZ_conv (avgOp F) τ
          (svogsTraj z₀ egSolver ω K le_rfl).zCurr‖ ^ 2) ≤ ε ∧
      (K : ℝ) ≤ 192 * (δ / μ) * Llog + 1 ∧
      (n : ℝ) + (K : ℝ) * ((b : ℝ) * (1 - p) + (n : ℝ) * p) ≤
        (2 * (n : ℝ) + 2 * Real.sqrt n + 1) +
        (192 * (n : ℝ) + (384 * Real.sqrt n + 192) * (δ / μ)) * Llog ∧
      (n : ℝ) + (K : ℝ) * (((b : ℝ) * (1 - p) + (n : ℝ) * p) + 2 * (Tsub : ℝ)) ≤
        (2 * (n : ℝ) + 2 * Real.sqrt n + 3 +
          (8 + L / (4 * δ)) * Real.log (8285 * (δ / μ))) +
        (192 * (n : ℝ) + (384 * Real.sqrt n + 576) * (δ / μ) +
          (1536 * δ + 48 * L) / μ * Real.log (8285 * (δ / μ))) * Llog := by
  intro C εDist m b γ p η α Φ₀ K Tsub Llog egSolver
  have hδ : 0 < δ := lt_of_lt_of_le hμ hμδ
  have hL : 0 < L := lt_of_lt_of_le hδ hδL
  have hη_eq : η = (32 * δ)⁻¹ := svogs_scsc_eta_eq hn hμ hμδ
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have hc_ge1 : 1 ≤ scscErrorConst η μ δ γ :=
    le_trans (by norm_num) (svogs_scsc_errorConst_bounds hn hμ hμδ).1
  have hex : ∀ (st : SVOGSState X Y) (S : Fin b → Fin n),
      ∃! uHat, GameTheory.IsVariationalInequalitySol Z
        (svogsSubproblemOp (F ⟨0, hn⟩) η (((1 - γ) • st.zCurr + γ • st.wCurr) -
          η • svogsDelta hn F α st.zCurr st.zPrev st.wPrev S)) uHat := fun st S ↦
    existsUnique_svogsSubproblemOp hZ_ne hZ_comp hZ_conv hL.le hη_pos hsmooth0 hF0_mono _
  let exactSol : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y := fun st S ↦ (hex st S).choose
  have hex_spec : ∀ st S, GameTheory.IsVariationalInequalitySol Z
      (svogsSubproblemOp (F ⟨0, hn⟩) η (((1 - γ) • st.zCurr + γ • st.wCurr) -
        η • svogsDelta hn F α st.zCurr st.zPrev st.wPrev S)) (exactSol st S) :=
    fun st S ↦ (hex st S).choose_spec.1
  have hex_mem : ∀ st S, exactSol st S ∈ Z := fun st S ↦ (hex_spec st S).mem
  have hopt : ∀ st S, 0 ≤ inner ℝ
      (η • F ⟨0, hn⟩ (exactSol st S) + exactSol st S -
        (((1 - γ) • st.zCurr + γ • st.wCurr) -
          η • svogsDelta hn F α st.zCurr st.zPrev st.wPrev S))
      (zStar - exactSol st S) := fun st S ↦
    ((isVariationalInequalitySol_svogsSubproblemOp_iff hη_pos).mp (hex_spec st S)).2 zStar
      hzStar_vi.mem
  have herr : ∀ st S, ‖egSolver st S - exactSol st S‖ ^ 2 ≤
      (scscErrorConst η μ δ γ)⁻¹ * ‖exactSol st S - st.zCurr‖ ^ 2 := fun st S ↦ by
    have hrel := (eg_subproblem_relative_complexity hZ_ne hZ_comp hZ_conv hL.le hη_pos hc_ge1
      hsmooth0 hF0_mono (hex_spec st S)
      (GameTheory.hilbertProjection Z hZ_ne hZ_comp hZ_conv st.zCurr)).1
    have hproj_dist : ‖GameTheory.hilbertProjection Z hZ_ne hZ_comp hZ_conv st.zCurr -
        exactSol st S‖ ≤ ‖exactSol st S - st.zCurr‖ := by
      have hlip :=
        (GameTheory.lipschitzWith_one_hilbertProjection Z hZ_ne hZ_comp hZ_conv).norm_sub_le
          st.zCurr (exactSol st S)
      rw [GameTheory.hilbertProjection_eq_self hZ_ne hZ_comp hZ_conv (hex_mem st S),
        norm_sub_rev st.zCurr (exactSol st S)] at hlip
      simpa using hlip
    have hproj_sq : ‖GameTheory.hilbertProjection Z hZ_ne hZ_comp hZ_conv st.zCurr -
        exactSol st S‖ ^ 2 ≤ ‖exactSol st S - st.zCurr‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hproj_dist 2
    exact le_trans hrel (mul_le_mul_of_nonneg_left hproj_sq (by positivity))
  exact svogs_gradientMapping_scsc hn hZ_ne hZ_comp hZ_conv hμ hμδ hδL hτ hε hsmooth hsc hsim
    hG zStar z₀ hzStar_vi exactSol egSolver hex_mem hopt herr

/-- **Section 4.3 / Appendix G / Table 3 directly under $\delta$-second-order similarity
(Assumption 6)**: instantiates `cor_gradientMapping_cc_eg` with
$F_i = \mathrm{canonicalSaddleOp}\ f_i$, deriving monotonicity of $F_0$, average convex-concavity,
mean-squared similarity, and Lipschitz continuity of `avgDiffOp` from `h_cc` and `hss`. -/
theorem cor_gradientMapping_cc_of_secondOrderSimilar [CompleteSpace X] [CompleteSpace Y]
    {n : ℕ} (hn : 0 < n)
    {Z : Set (SaddleSpace X Y)} (hZ_ne : Z.Nonempty) (hZ_comp : IsComplete Z) (hZ_conv : Convex ℝ Z)
    {f_i : Fin n → SaddleSpace X Y → ℝ} {L δ D τ ε : ℝ}
    (hδ : 0 < δ) (hδL : δ ≤ L) (hD : 0 < D) (hτ : 0 < τ)
    (hε : 0 < ε) (hε_small : ε ≤ 4 * δ ^ 2 * D ^ 2)
    (hdiam : HasDiameterBound Z D)
    (hsmooth : ∀ i, IsSmoothOp (canonicalSaddleOp (f_i i)) L)
    (h_cc : ∀ i, IsConvexConcave (f_i i) (canonicalSaddleOp (f_i i)))
    (hss : IsSecondOrderSimilar f_i δ)
    (z₀ : SaddleSpace X Y) (hz₀_mem : z₀ ∈ Z) (zHat : SaddleSpace X Y)
    (hzHat_vi : GameTheory.IsVariationalInequalitySol Z
      (regOp (avgOp (fun i ↦ canonicalSaddleOp (f_i i))) z₀ (Real.sqrt ε / (2 * D))) zHat) :
    let F := fun i ↦ canonicalSaddleOp (f_i i)
    let lam : ℝ := Real.sqrt ε / (2 * D); let Fhat := fun i ↦ regOp (F i) z₀ lam
    let Lhat : ℝ := L + lam; let C : ℝ := 2 / τ + L + lam; let εDist : ℝ := ε / (4 * C ^ 2)
    let m : ℝ := min (Real.sqrt n) (δ / lam); let b : ℕ := Nat.ceil m
    let γ : ℝ := (m + 8)⁻¹; let p : ℝ := γ
    let η : ℝ := min (Real.sqrt ((7 / 8 : ℝ) * γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    let α : ℝ := max (1 - η * lam / 6) (1 - p * η * lam / (2 * γ + η * lam))
    let Φ₀ : ℝ := stateLyapunovAligned (avgDiffOp hn Fhat) η lam γ p zHat (SVOGSState.init z₀)
    let Tsub : ℕ := Nat.ceil (4 * (1 + η * Lhat) * Real.log (scscErrorConst η lam δ γ))
    let K : ℕ := if 2 * η * Φ₀ ≤ εDist then 0
      else Nat.ceil (192 * (δ / lam) * Real.log (2 * η * Φ₀ / εDist))
    let Llog : ℝ := max 0 (Real.log (20 * C ^ 2 * D ^ 2 / ε))
    let egSolver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y := fun st S ↦
      egIter Z hZ_ne hZ_comp hZ_conv (2 * (Lhat + η⁻¹))⁻¹
        (svogsSubproblemOp (Fhat ⟨0, hn⟩) η (((1 - γ) • st.zCurr + γ • st.wCurr) -
          η • svogsDelta hn Fhat α st.zCurr st.zPrev st.wPrev S))
        (GameTheory.hilbertProjection Z hZ_ne hZ_comp hZ_conv st.zCurr) Tsub
    let commRound : ℝ := (b : ℝ) * (1 - p) + (n : ℝ) * p
    let gradRound : ℝ := commRound + 2 * (Tsub : ℝ)
    svogsExp p (fun ω : SVOGSOutcome n b K ↦
        ‖gradientMapping Z hZ_ne hZ_comp hZ_conv (avgOp F) τ
          (svogsTraj z₀ egSolver ω K le_rfl).zCurr‖ ^ 2) ≤ ε ∧
      (K : ℝ) ≤ 384 * (δ * D / Real.sqrt ε) * Llog + 1 ∧
      (n : ℝ) + (K : ℝ) * commRound ≤
        (2 * (n : ℝ) + 2 * Real.sqrt n + 1) +
        (192 * (n : ℝ) + (768 * Real.sqrt n + 384) * (δ * D / Real.sqrt ε)) * Llog ∧
      (n : ℝ) + (K : ℝ) * gradRound ≤
        (2 * (n : ℝ) + 2 * Real.sqrt n + 3 +
          (8 + Lhat / (4 * δ)) * Real.log (16570 * (δ * D / Real.sqrt ε))) +
        (192 * (n : ℝ) + (768 * Real.sqrt n + 1152) * (δ * D / Real.sqrt ε) +
          (3072 * δ + 96 * Lhat) * (D / Real.sqrt ε) *
            Real.log (16570 * (δ * D / Real.sqrt ε))) * Llog :=
  cor_gradientMapping_cc_eg (F := fun i ↦ canonicalSaddleOp (f_i i))
    hn hZ_ne hZ_comp hZ_conv hδ hδL hD hτ hε hε_small hdiam hsmooth
    (fun z₁ _ z₂ _ ↦ inner_saddleOp_sub_nonneg_of_convexConcave (h_cc ⟨0, hn⟩) z₁ z₂)
    (isConvexConcave_avgObjective h_cc)
    (isMeanSquaredSimilar_of_secondOrderSimilar hn hss)
    (lipschitz_avgDiffOp_of_secondOrderSimilar hn hss)
    z₀ hz₀_mem zHat hzHat_vi

/-- **Section 4.3 / Appendix G (Strongly-Convex-Strongly-Concave Gradient Mapping Complexity)
directly under $\delta$-second-order similarity (Assumption 6)**: instantiates
`cor_gradientMapping_scsc_eg` with $F_i = \mathrm{canonicalSaddleOp}\ f_i$, deriving average
smoothness, monotonicity of $F_0$, mean-squared similarity, and Lipschitz continuity of `avgDiffOp`
from `hsmooth`, `h_cc`, and `hss`. -/
theorem cor_gradientMapping_scsc_of_secondOrderSimilar [CompleteSpace X] [CompleteSpace Y]
    {n : ℕ} (hn : 0 < n)
    {Z : Set (SaddleSpace X Y)} (hZ_ne : Z.Nonempty) (hZ_comp : IsComplete Z) (hZ_conv : Convex ℝ Z)
    {f_i : Fin n → SaddleSpace X Y → ℝ} {L μ δ τ ε : ℝ}
    (hμ : 0 < μ) (hμδ : μ ≤ δ) (hδL : δ ≤ L) (hτ : 0 < τ) (hε : 0 < ε)
    (hsmooth : ∀ i, IsSmoothOp (canonicalSaddleOp (f_i i)) L)
    (h_cc : ∀ i, IsConvexConcave (f_i i) (canonicalSaddleOp (f_i i)))
    (hsc : IsStronglyConvexConcave (avgObjective f_i)
      (avgOp (fun i ↦ canonicalSaddleOp (f_i i))) μ)
    (hss : IsSecondOrderSimilar f_i δ)
    (zStar z₀ : SaddleSpace X Y)
    (hzStar_vi : GameTheory.IsVariationalInequalitySol Z
      (avgOp (fun i ↦ canonicalSaddleOp (f_i i))) zStar) :
    let F := fun i ↦ canonicalSaddleOp (f_i i)
    let C : ℝ := 2 / τ + L; let εDist : ℝ := ε / C ^ 2
    let m : ℝ := min (Real.sqrt n) (δ / μ); let b : ℕ := Nat.ceil m
    let γ : ℝ := (m + 8)⁻¹; let p : ℝ := γ
    let η : ℝ := min (Real.sqrt ((7 / 8 : ℝ) * γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    let α : ℝ := max (1 - η * μ / 6) (1 - p * η * μ / (2 * γ + η * μ))
    let Φ₀ : ℝ := stateLyapunovAligned (avgDiffOp hn F) η μ γ p zStar (SVOGSState.init z₀)
    let Tsub : ℕ := Nat.ceil (4 * (1 + η * L) * Real.log (scscErrorConst η μ δ γ))
    let K : ℕ := if 2 * η * Φ₀ ≤ εDist then 0
      else Nat.ceil (192 * (δ / μ) * Real.log (2 * η * Φ₀ / εDist))
    let Llog : ℝ := max 0 (Real.log (2 * η * Φ₀ * C ^ 2 / ε))
    let egSolver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y := fun st S ↦
      egIter Z hZ_ne hZ_comp hZ_conv (2 * (L + η⁻¹))⁻¹
        (svogsSubproblemOp (F ⟨0, hn⟩) η (((1 - γ) • st.zCurr + γ • st.wCurr) -
          η • svogsDelta hn F α st.zCurr st.zPrev st.wPrev S))
        (GameTheory.hilbertProjection Z hZ_ne hZ_comp hZ_conv st.zCurr) Tsub
    let commRound : ℝ := (b : ℝ) * (1 - p) + (n : ℝ) * p
    let gradRound : ℝ := commRound + 2 * (Tsub : ℝ)
    svogsExp p (fun ω : SVOGSOutcome n b K ↦
        ‖gradientMapping Z hZ_ne hZ_comp hZ_conv (avgOp F) τ
          (svogsTraj z₀ egSolver ω K le_rfl).zCurr‖ ^ 2) ≤ ε ∧
      (K : ℝ) ≤ 192 * (δ / μ) * Llog + 1 ∧
      (n : ℝ) + (K : ℝ) * commRound ≤
        (2 * (n : ℝ) + 2 * Real.sqrt n + 1) +
        (192 * (n : ℝ) + (384 * Real.sqrt n + 192) * (δ / μ)) * Llog ∧
      (n : ℝ) + (K : ℝ) * gradRound ≤
        (2 * (n : ℝ) + 2 * Real.sqrt n + 3 +
          (8 + L / (4 * δ)) * Real.log (8285 * (δ / μ))) +
        (192 * (n : ℝ) + (384 * Real.sqrt n + 576) * (δ / μ) +
          (1536 * δ + 48 * L) / μ * Real.log (8285 * (δ / μ))) * Llog :=
  cor_gradientMapping_scsc_eg (F := fun i ↦ canonicalSaddleOp (f_i i))
    hn hZ_ne hZ_comp hZ_conv hμ hμδ hδL hτ hε
    (isSmoothOp_avgOp hn hsmooth) (hsmooth ⟨0, hn⟩)
    (fun z₁ _ z₂ _ ↦ inner_saddleOp_sub_nonneg_of_convexConcave (h_cc ⟨0, hn⟩) z₁ z₂) hsc
    (isMeanSquaredSimilar_of_secondOrderSimilar hn hss)
    (lipschitz_avgDiffOp_of_secondOrderSimilar hn hss)
    zStar z₀ hzStar_vi

end GradientMappingComplexity

end Papers.arxiv_2405_16126
