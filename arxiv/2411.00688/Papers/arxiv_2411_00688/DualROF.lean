module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelos Papoutsellis, Zeljko Kereta, and
   Kostas Papafitsoros, "Why do we regularise in every iteration for imaging inverse problems?",
   arXiv:2411.00688 (staged 2024-11-01), https://arxiv.org/abs/2411.00688. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
   algorithms, and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2411_00688.DiscreteTotalVariation
public import Papers.arxiv_2411_00688.InverseProblem
public import Papers.arxiv_2411_00688.ProxSkip
import PaperLib.Analysis.Convex.ConjugateSmoothness
import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Dual-ROF, Dual-Huber-ROF, Projected Gradient, AProjGD, and ProxSkip Instantiations

Formalization of Sections 2.1 and 2.2 of Evangelos Papoutsellis, Zeljko Kereta, and Kostas
Papafitsoros, *Why do we regularise in every iteration for imaging inverse problems?*
(`arXiv:2411.00688`).

## Main declarations

- **Primal ROF and Dual-ROF (Section 2.1)**:
  `ImagingInverse.primalROF`, `ImagingInverse.dualROFObj`, `ImagingInverse.dualROFGrad`,
  `ImagingInverse.convexOn_dualROFObj`, `ImagingInverse.strongConvexOn_primalROF`,
  `ImagingInverse.not_strongConvexOn_dualROFObj`,
  `ImagingInverse.hasLipschitzGrad_dualROFObj_opNorm`,
  `ImagingInverse.hasLipschitzGrad_dualROFObj_eight`,
  `ImagingInverse.existsUnique_isMinOn_primalROF`, `ImagingInverse.exists_isMinOn_dualROFObj`,
  `ImagingInverse.dualROF_strong_duality`, `ImagingInverse.exists_dualROF_strong_duality`,
  `ImagingInverse.primalROF_duality_gap_bound`,
  `ImagingInverse.half_norm_add_div_sub_le_dualROFObj_sub`.
- **ProjGD and ProxSkip on Dual-ROF**:
  `ImagingInverse.projGDStepDualROF`, `ImagingInverse.projGDStepDualROF_eq_pgdStep`,
  `ImagingInverse.iterate_projGDStepDualROF_eq_pgdIter`,
  `ImagingInverse.dualROFObj_projGD_sub_le`,
  `ImagingInverse.dualROFObj_projGD_sub_le_one_div_eight`,
  `ImagingInverse.tendsto_projGD_dualROF_of_mul_lt_two`,
  `ImagingInverse.tendsto_projGD_dualROF_of_lt_two_div`,
  `ImagingInverse.tendsto_projGD_dualROF_of_le_one_div_four`,
  `ImagingInverse.tendsto_projGD_dualROF_one_div_eight`,
  `ImagingInverse.dualROF_proxSkip_ae_eq_projGD`.
- **Huber-TV and Dual-Huber-ROF (Section 2.2)**:
  `ImagingInverse.huberScalar`, `ImagingInverse.huberTV`, `ImagingInverse.primalHuberROF`,
  `ImagingInverse.dualHuberROFObj`, `ImagingInverse.dualHuberROFGrad`,
  `ImagingInverse.strongConvexOn_dualHuberROFObj`,
  `ImagingInverse.hasLipschitzGrad_dualHuberROFObj_opNorm`,
  `ImagingInverse.hasLipschitzGrad_dualHuberROFObj_eight`,
  `ImagingInverse.existsUnique_isMinOn_dualHuberROFObj`,
  `ImagingInverse.existsUnique_isMinOn_primalHuberROF`,
  `ImagingInverse.dualHuberROF_strong_duality`.
- **ProxSkip and AProjGD Instantiations on Dual-Huber-ROF**:
  `ImagingInverse.dualHuberROF_proxSkip_linear_rate`,
  `ImagingInverse.dualHuberROF_proxSkip_optimal_prob_rate`,
  `ImagingInverse.dualHuberROF_proxSkip_ae_tendsto`,
  `ImagingInverse.dualHuberROF_fista_sub_le_div_sq`,
  `ImagingInverse.dualHuberROF_apg_linear_rate`,
  `ImagingInverse.section22_paper_params_optimal_prob`.

## Source correspondence

Corresponds to `arxiv_version.tex` (`arXiv:2411.00688`):

- `\label{sec:dualTV}` and `\label{eq:dual_TV}` (lines 273–289, 327):
  `ImagingInverse.primalROF`, `ImagingInverse.dualROFObj`, `ImagingInverse.dualROFGrad`,
  `ImagingInverse.not_strongConvexOn_dualROFObj`,
  `ImagingInverse.dualROF_strong_duality`, `ImagingInverse.primalROF_duality_gap_bound`,
  `ImagingInverse.projGDStepDualROF`, `ImagingInverse.dualROFObj_projGD_sub_le`,
  `ImagingInverse.tendsto_projGD_dualROF_of_mul_lt_two`,
  `ImagingInverse.tendsto_projGD_dualROF_of_lt_two_div`,
  `ImagingInverse.tendsto_projGD_dualROF_of_le_one_div_four`.
- Line 360 (`p = 1` ProxSkip–ProjGD equivalence):
  `ImagingInverse.dualROF_proxSkip_ae_eq_projGD`.
- `\label{sec:huber}` and `\label{eq:dual_huber_rof}` (lines 373–400):
  `ImagingInverse.huberScalar`, `ImagingInverse.huberTV`, `ImagingInverse.primalHuberROF`,
  `ImagingInverse.dualHuberROFObj`, `ImagingInverse.dualHuberROFGrad`,
  `ImagingInverse.dualHuberROF_strong_duality`,
  `ImagingInverse.dualHuberROF_proxSkip_linear_rate`,
  `ImagingInverse.dualHuberROF_proxSkip_optimal_prob_rate`,
  `ImagingInverse.dualHuberROF_proxSkip_ae_tendsto`,
  `ImagingInverse.dualHuberROF_fista_sub_le_div_sq`,
  `ImagingInverse.dualHuberROF_apg_linear_rate`,
  `ImagingInverse.section22_paper_params_optimal_prob`.

## Formalization Notes

Line 283 of `arxiv_version.tex` states that ProjGD for Dual-ROF is
globally convergent under $\gamma \le 2 / \|\mathbf{D}\|^2$. At the endpoint
$\gamma = 2 / \|\mathbf{D}\|^2$, global convergence fails (a 2-cycle counterexample is formalized in
`Papers.arxiv_2411_00688.Errata`); strict $\gamma < 2 / \|\mathbf{D}\|^2$ (and every
$0 < \gamma \le 1 / 4$, since $\|\mathbf{D}\|^2 < 8$) guarantees global iterate convergence.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ImagingInverse

/-! ### 1. Primal ROF and Dual-ROF objectives, regularity, and strong duality -/

section ROFDefs

/-- Primal Rudin–Osher–Fatemi (ROF) total variation denoising objective
`u ↦ 1 / 2 * ‖u - b‖ ^ 2 + α * isoTV m n u`. -/
def primalROF {m n : ℕ} (b : ImageSpace m n) (α : ℝ) (u : ImageSpace m n) : ℝ :=
  1 / 2 * ‖u - b‖ ^ 2 + α * isoTV m n u

/-- Defining formula for `ImagingInverse.primalROF`. -/
theorem primalROF_def {m n : ℕ} (b : ImageSpace m n) (α : ℝ) (u : ImageSpace m n) :
    primalROF b α u = 1 / 2 * ‖u - b‖ ^ 2 + α * isoTV m n u := rfl

/-- Nonnegativity of `primalROF b α u` for `0 ≤ α`. -/
theorem primalROF_nonneg {m n : ℕ} (b : ImageSpace m n) {α : ℝ} (hα : 0 ≤ α)
    (u : ImageSpace m n) : 0 ≤ primalROF b α u := by
  rw [primalROF_def]
  exact add_nonneg (by positivity) (mul_nonneg hα (isoTV_nonneg u))

/-- Dual-ROF minimization objective
`q ↦ 1 / 2 * ‖divNeumann m n q + b‖ ^ 2 + 1 / 2 * ‖b‖ ^ 2`. -/
def dualROFObj {m n : ℕ} (b : ImageSpace m n) (q : DualFieldSpace m n) : ℝ :=
  1 / 2 * ‖divNeumann m n q + b‖ ^ 2 + 1 / 2 * ‖b‖ ^ 2

/-- Defining formula for `ImagingInverse.dualROFObj`. -/
theorem dualROFObj_def {m n : ℕ} (b : ImageSpace m n) (q : DualFieldSpace m n) :
    dualROFObj b q = 1 / 2 * ‖divNeumann m n q + b‖ ^ 2 + 1 / 2 * ‖b‖ ^ 2 := rfl

/-- Nonnegativity of `dualROFObj b q`. -/
theorem dualROFObj_nonneg {m n : ℕ} (b : ImageSpace m n) (q : DualFieldSpace m n) :
    0 ≤ dualROFObj b q := by
  rw [dualROFObj_def]; positivity

/-- Gradient of `dualROFObj b`: `q ↦ -gradNeumann m n (divNeumann m n q + b)`. -/
def dualROFGrad {m n : ℕ} (b : ImageSpace m n) (q : DualFieldSpace m n) : DualFieldSpace m n :=
  -gradNeumann m n (divNeumann m n q + b)

/-- Defining formula for `ImagingInverse.dualROFGrad`. -/
theorem dualROFGrad_def {m n : ℕ} (b : ImageSpace m n) (q : DualFieldSpace m n) :
    dualROFGrad b q = -gradNeumann m n (divNeumann m n q + b) := rfl

end ROFDefs

section ROFRegularity

private lemma strongConvexOn_half_norm_sq_sub {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (b : X) :
    StrongConvexOn Set.univ 1 (fun u : X ↦ 1 / 2 * ‖u - b‖ ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ a c ha hc hac ↦ ?_⟩
  have hbase := (TauCeti.strongConvexOn_half_mul_norm_sq (E := X) 1).2
    (Set.mem_univ (u - b)) (Set.mem_univ (v - b)) ha hc hac
  have hshift : (a • u + c • v) - b = a • (u - b) + c • (v - b) := by
    calc (a • u + c • v) - b = (a • u + c • v) - (a + c) • b := by rw [hac, one_smul]
      _ = a • (u - b) + c • (v - b) := by module
  have hdiff : (u - b) - (v - b) = u - v := by abel
  simpa only [hshift, hdiff, smul_eq_mul] using hbase

private lemma strongConvexOn_add_convexOn {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {s : Set X} {m : ℝ} {f g : X → ℝ}
    (hf : StrongConvexOn s m f) (hg : ConvexOn ℝ s g) :
    StrongConvexOn s m (fun x ↦ f x + g x) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hf.2 hx hy ha hb hab
  have h2 := hg.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  linarith

/-- Fréchet differentiability of `dualROFObj b` with Hilbert gradient `dualROFGrad b`. -/
theorem hasFDerivAt_dualROFObj {m n : ℕ} (b : ImageSpace m n) (q : DualFieldSpace m n) :
    HasFDerivAt (dualROFObj b) (innerSL ℝ (dualROFGrad b q)) q := by
  have hlin : HasFDerivAt (fun r : DualFieldSpace m n ↦ divNeumann m n r + b)
      (divNeumann m n) q := (divNeumann m n).hasFDerivAt.add_const b
  have hsq : HasFDerivAt (fun y : ImageSpace m n ↦ ‖y‖ ^ 2)
      (2 • innerSL ℝ (divNeumann m n q + b)) (divNeumann m n q + b) :=
    (hasStrictFDerivAt_norm_sq (divNeumann m n q + b)).hasFDerivAt
  have hcomp := ((hsq.comp q hlin).const_mul (1 / 2 : ℝ)).add_const (1 / 2 * ‖b‖ ^ 2)
  have hfun : (fun x ↦ 1 / 2 * ((fun y : ImageSpace m n ↦ ‖y‖ ^ 2) ∘
      fun r : DualFieldSpace m n ↦ divNeumann m n r + b) x + 1 / 2 * ‖b‖ ^ 2) =
      dualROFObj b := funext fun r ↦ (dualROFObj_def b r).symm
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul,
    smul_eq_mul, dualROFGrad_def, inner_neg_left, Nat.cast_ofNat]
  rw [real_inner_comm (divNeumann m n v) (divNeumann m n q + b),
    inner_divNeumann_eq_neg_inner_gradNeumann, real_inner_comm]
  ring

/-- Global convexity of `dualROFObj b`. -/
theorem convexOn_dualROFObj {m n : ℕ} (b : ImageSpace m n) :
    ConvexOn ℝ Set.univ (dualROFObj b) := by
  refine TauCeti.convexOn_univ_of_forall_add_inner_le (g := dualROFGrad b) fun q₁ q₂ ↦ ?_
  have hlin : divNeumann m n q₂ + b = (divNeumann m n q₁ + b) + divNeumann m n (q₂ - q₁) := by
    rw [map_sub]; abel
  have hsq : ‖divNeumann m n q₂ + b‖ ^ 2 =
      ‖divNeumann m n q₁ + b‖ ^ 2 +
        2 * ⟪divNeumann m n q₁ + b, divNeumann m n (q₂ - q₁)⟫ +
        ‖divNeumann m n (q₂ - q₁)‖ ^ 2 := by
    rw [hlin, norm_add_sq_real]
  have hin : ⟪dualROFGrad b q₁, q₂ - q₁⟫ =
      ⟪divNeumann m n q₁ + b, divNeumann m n (q₂ - q₁)⟫ := by
    rw [dualROFGrad_def, inner_neg_left, inner_gradNeumann_eq_neg_inner_divNeumann, neg_neg,
      real_inner_comm]
  rw [dualROFObj_def, dualROFObj_def, hsq, hin]
  linarith [sq_nonneg ‖divNeumann m n (q₂ - q₁)‖]

/-- For `0 ≤ α`, `primalROF b α` is `1`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_primalROF {m n : ℕ} (b : ImageSpace m n) {α : ℝ} (hα : 0 ≤ α) :
    StrongConvexOn Set.univ 1 (primalROF b α) := by
  have htv : ConvexOn ℝ Set.univ (fun u : ImageSpace m n ↦ α * isoTV m n u) :=
    (convexOn_isoTV m n).smul hα
  have hsum := strongConvexOn_add_convexOn (strongConvexOn_half_norm_sq_sub b) htv
  refine ⟨convex_univ, fun u _ v _ a c ha hc hac ↦ ?_⟩
  simpa only [primalROF_def] using hsum.2 (Set.mem_univ u) (Set.mem_univ v) ha hc hac

/-- Sharp operator-norm smoothness: `dualROFObj b` has `‖gradNeumann m n‖ ^ 2`-Lipschitz
gradient `dualROFGrad b`. -/
theorem hasLipschitzGrad_dualROFObj_opNorm {m n : ℕ} (b : ImageSpace m n) :
    TauCeti.HasLipschitzGrad (‖gradNeumann m n‖ ^ 2) (dualROFObj b) (dualROFGrad b) := by
  refine (TauCeti.hasLipschitzGrad_iff).2 ⟨sq_nonneg _, hasFDerivAt_dualROFObj b, fun q₁ q₂ ↦ ?_⟩
  have hdiff : dualROFGrad b q₁ - dualROFGrad b q₂ =
      gradNeumann m n (divNeumann m n (q₂ - q₁)) := by
    rw [dualROFGrad_def, dualROFGrad_def, sub_neg_eq_add, neg_add_eq_sub, ← map_sub]
    congr 1
    rw [map_sub]
    abel
  have hdiv_norm : ‖divNeumann m n‖ = ‖gradNeumann m n‖ := by
    rw [divNeumann_def, norm_neg, LinearIsometryEquiv.norm_map]
  rw [hdiff]
  calc ‖gradNeumann m n (divNeumann m n (q₂ - q₁))‖
      ≤ ‖gradNeumann m n‖ * ‖divNeumann m n (q₂ - q₁)‖ := (gradNeumann m n).le_opNorm _
    _ ≤ ‖gradNeumann m n‖ * (‖divNeumann m n‖ * ‖q₂ - q₁‖) :=
        mul_le_mul_of_nonneg_left ((divNeumann m n).le_opNorm _) (norm_nonneg _)
    _ = ‖gradNeumann m n‖ ^ 2 * ‖q₁ - q₂‖ := by rw [hdiv_norm, norm_sub_rev q₂ q₁]; ring

/-- Explicit smoothness constant `L = 8` for `dualROFObj b`. -/
theorem hasLipschitzGrad_dualROFObj_eight {m n : ℕ} (b : ImageSpace m n) :
    TauCeti.HasLipschitzGrad 8 (dualROFObj b) (dualROFGrad b) :=
  (hasLipschitzGrad_dualROFObj_opNorm b).mono (norm_gradNeumann_sq_le_eight m n)

/-- **Non-strong-convexity of Dual-ROF:** on every nonempty grid (`0 < m`, `0 < n`),
`divNeumann m n` has a nontrivial kernel (`dim DualFieldSpace m n > dim ImageSpace m n`), so
`dualROFObj b` is not `μ`-strongly convex for any `μ > 0`. -/
theorem not_strongConvexOn_dualROFObj {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (b : ImageSpace m n)
    {μ : ℝ} (hμ : 0 < μ) : ¬ StrongConvexOn Set.univ μ (dualROFObj b) := by
  classical
  let p₀ : Fin m × Fin n := (⟨m - 1, Nat.sub_lt hm one_pos⟩, ⟨0, hn⟩)
  let q₀ : DualFieldSpace m n :=
    WithLp.toLp 2 fun p : Fin m × Fin n ↦ if p = p₀ then WithLp.toLp 2 ![(1 : ℝ), 0] else 0
  have hdiv : divNeumann m n q₀ = 0 := by
    ext ⟨i, j⟩
    rw [divNeumann_apply, PiLp.zero_apply]
    have hq0 (a : Fin m) (ha : a.1 < m - 1) : q₀ (a, j) 0 = 0 := by
      have hne : (a, j) ≠ p₀ := fun h ↦ by
        have := congrArg (fun r : Fin m × Fin n ↦ r.1.1) h; dsimp only [p₀] at this; omega
      simp [q₀, hne]
    have hq_dx (q' : Fin m × Fin n) : q₀ q' 1 = 0 := by by_cases hq : q' = p₀ <;> simp [q₀, hq]
    have h1 : (if i.1 + 1 < m then q₀ (i, j) 0 else 0) = 0 := by
      split_ifs with hi
      · exact hq0 i (by omega)
      · rfl
    have h2 : (if 0 < i.1 then
        q₀ (⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩, j) 0 else 0) = 0 := by
      split_ifs with hi
      · exact hq0 _ (by have := i.isLt; dsimp; omega)
      · rfl
    rw [h1, h2, sub_zero]; split_ifs <;> simp [hq_dx]
  have hq₀_pos : 0 < ‖q₀‖ := norm_pos_iff.2 fun h ↦ by
    have hval := congrArg (fun q : DualFieldSpace m n ↦ q p₀ 0) h; simp [q₀] at hval
  intro hsc
  have hineq := hsc.2 (Set.mem_univ (0 : DualFieldSpace m n)) (Set.mem_univ q₀)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hobj_smul (t : ℝ) : dualROFObj b (t • q₀) = dualROFObj b 0 := by
    rw [dualROFObj_def, dualROFObj_def, map_smul, hdiv, smul_zero, map_zero]
  have hobj_q0 : dualROFObj b q₀ = dualROFObj b 0 := by simpa using hobj_smul 1
  simp only [smul_zero, zero_add, smul_eq_mul, hobj_smul (1 / 2), hobj_q0, zero_sub,
    norm_neg] at hineq
  nlinarith [mul_pos hμ (sq_pos_of_pos hq₀_pos)]

end ROFRegularity

section ROFDuality

private lemma dualROF_weak_identity {m n : ℕ} (b : ImageSpace m n) (u : ImageSpace m n)
    (q : DualFieldSpace m n) :
    1 / 2 * ‖u - (b + divNeumann m n q)‖ ^ 2 =
      1 / 2 * ‖u - b‖ ^ 2 + ⟪gradNeumann m n u, q⟫ + dualROFObj b q - ‖b‖ ^ 2 := by
  have hexp : ‖u - (b + divNeumann m n q)‖ ^ 2 =
      ‖u - b‖ ^ 2 - 2 * ⟪u - b, divNeumann m n q⟫ + ‖divNeumann m n q‖ ^ 2 := by
    rw [show u - (b + divNeumann m n q) = (u - b) - divNeumann m n q by abel, norm_sub_sq_real]
  have hdivb : ‖divNeumann m n q + b‖ ^ 2 =
      ‖divNeumann m n q‖ ^ 2 + 2 * ⟪b, divNeumann m n q⟫ + ‖b‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_comm (divNeumann m n q) b]
  rw [dualROFObj_def, hexp, hdivb, inner_gradNeumann_eq_neg_inner_divNeumann, inner_sub_left]
  ring

/-- Weak duality inequality for Dual-ROF: for any `u : ImageSpace m n` and
`q ∈ dualBall m n α`, `1 / 2 * ‖u - (b + divNeumann m n q)‖ ^ 2 ≤
primalROF b α u + dualROFObj b q - ‖b‖ ^ 2`. -/
theorem dualROF_weak_duality_le {m n : ℕ} (b : ImageSpace m n) (α : ℝ) (u : ImageSpace m n)
    {q : DualFieldSpace m n} (hq : q ∈ dualBall m n α) :
    1 / 2 * ‖u - (b + divNeumann m n q)‖ ^ 2 ≤ primalROF b α u + dualROFObj b q - ‖b‖ ^ 2 := by
  rw [dualROF_weak_identity b u q, primalROF_def]
  linarith [inner_gradNeumann_le_mul_isoTV u hq]

/-- Existence and uniqueness of the global minimizer of `primalROF b α` for `0 ≤ α`. -/
theorem existsUnique_isMinOn_primalROF {m n : ℕ} (b : ImageSpace m n) {α : ℝ} (hα : 0 ≤ α) :
    ∃! uStar : ImageSpace m n, IsMinOn (primalROF b α) Set.univ uStar :=
  PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn zero_lt_one
    (strongConvexOn_primalROF b hα)

/-- Existence of a dual minimizer of `dualROFObj b` on `dualBall m n α` for `0 ≤ α`. -/
theorem exists_isMinOn_dualROFObj {m n : ℕ} (b : ImageSpace m n) {α : ℝ} (hα : 0 ≤ α) :
    ∃ qStar ∈ dualBall m n α, IsMinOn (dualROFObj b) (dualBall m n α) qStar :=
  (isCompact_dualBall m n α).exists_isMinOn ⟨0, zero_mem_dualBall hα⟩
    (hasLipschitzGrad_dualROFObj_eight b).continuous.continuousOn

/-- **Strong duality and primal–dual link for ROF / Dual-ROF:** for `0 ≤ α`,
any global minimizer `uStar` of `primalROF b α` and any constrained minimizer
`qStar ∈ dualBall m n α` of `dualROFObj b` satisfy `uStar = b + divNeumann m n qStar` and
`primalROF b α uStar + dualROFObj b qStar = ‖b‖ ^ 2`. -/
theorem dualROF_strong_duality {m n : ℕ} {b : ImageSpace m n} {α : ℝ} (hα : 0 ≤ α)
    {uStar : ImageSpace m n} (hu : IsMinOn (primalROF b α) Set.univ uStar)
    {qStar : DualFieldSpace m n} (hq_mem : qStar ∈ dualBall m n α)
    (hq : IsMinOn (dualROFObj b) (dualBall m n α) qStar) :
    uStar = b + divNeumann m n qStar ∧ primalROF b α uStar + dualROFObj b qStar = ‖b‖ ^ 2 := by
  let uHat : ImageSpace m n := b + divNeumann m n qStar
  have hvar := (TauCeti.isMinOn_iff_forall_inner_grad_nonneg (convex_dualBall m n α)
    (convexOn_dualROFObj b) hq_mem (hasFDerivAt_dualROFObj b qStar)).1 hq
  obtain ⟨q₁, hq₁_mem, hq₁_eq⟩ := exists_mem_dualBall_inner_gradNeumann_eq_mul_isoTV hα uHat
  have hle₁ : ⟪gradNeumann m n uHat, q₁⟫ ≤ ⟪gradNeumann m n uHat, qStar⟫ := by
    have hv := hvar q₁ hq₁_mem
    rw [dualROFGrad_def, inner_neg_left, inner_sub_right,
      show divNeumann m n qStar + b = uHat by dsimp [uHat]; abel] at hv
    linarith
  have hdual_attain : ⟪gradNeumann m n uHat, qStar⟫ = α * isoTV m n uHat :=
    le_antisymm (inner_gradNeumann_le_mul_isoTV uHat hq_mem) (hq₁_eq ▸ hle₁)
  have hgap_zero : primalROF b α uHat + dualROFObj b qStar = ‖b‖ ^ 2 := by
    have hid := dualROF_weak_identity b uHat qStar
    rw [show uHat - (b + divNeumann m n qStar) = 0 by simp [uHat], norm_zero, zero_pow two_ne_zero,
      mul_zero, hdual_attain] at hid
    rw [primalROF_def]; linarith
  have huHat_min : IsMinOn (primalROF b α) Set.univ uHat := fun u _ ↦ by
    have hw := dualROF_weak_duality_le b α u hq_mem
    have hnn : 0 ≤ 1 / 2 * ‖u - (b + divNeumann m n qStar)‖ ^ 2 := by positivity
    change primalROF b α uHat ≤ primalROF b α u; linarith
  obtain ⟨u₀, _, hu₀_uniq⟩ := existsUnique_isMinOn_primalROF b hα
  have hu_eq : uStar = uHat := (hu₀_uniq uStar hu).trans (hu₀_uniq uHat huHat_min).symm
  exact ⟨hu_eq, hu_eq ▸ hgap_zero⟩

/-- Existence form of ROF strong duality: given `0 ≤ α` and a primal minimizer `uStar`, there
exists `qStar ∈ dualBall m n α` minimizing `dualROFObj b` with `uStar = b + divNeumann m n qStar`
and `primalROF b α uStar + dualROFObj b qStar = ‖b‖ ^ 2`. -/
theorem exists_dualROF_strong_duality {m n : ℕ} {b : ImageSpace m n} {α : ℝ} (hα : 0 ≤ α)
    {uStar : ImageSpace m n} (hu : IsMinOn (primalROF b α) Set.univ uStar) :
    ∃ qStar ∈ dualBall m n α, IsMinOn (dualROFObj b) (dualBall m n α) qStar ∧
      uStar = b + divNeumann m n qStar ∧ primalROF b α uStar + dualROFObj b qStar = ‖b‖ ^ 2 := by
  obtain ⟨qStar, hq_mem, hq_min⟩ := exists_isMinOn_dualROFObj b hα
  obtain ⟨hu_eq, hgap⟩ := dualROF_strong_duality hα hu hq_mem hq_min
  exact ⟨qStar, hq_mem, hq_min, hu_eq, hgap⟩

/-- Primal quadratic error bound by the primal–dual gap: for `0 ≤ α`, primal minimizer `uStar`,
arbitrary `u`, and dual feasible `q ∈ dualBall m n α`,
`1 / 2 * ‖u - uStar‖ ^ 2 ≤ primalROF b α u + dualROFObj b q - ‖b‖ ^ 2`. -/
theorem primalROF_duality_gap_bound {m n : ℕ} {b : ImageSpace m n} {α : ℝ} (hα : 0 ≤ α)
    {uStar : ImageSpace m n} (hu : IsMinOn (primalROF b α) Set.univ uStar)
    (u : ImageSpace m n) {q : DualFieldSpace m n} (hq : q ∈ dualBall m n α) :
    1 / 2 * ‖u - uStar‖ ^ 2 ≤ primalROF b α u + dualROFObj b q - ‖b‖ ^ 2 := by
  obtain ⟨qStar, _, hqStar_min, _, hgap⟩ := exists_dualROF_strong_duality hα hu
  have hqg := (strongConvexOn_primalROF b hα).half_mul_norm_sub_sq_le_of_isMin hu u
  have hdual_le : dualROFObj b qStar ≤ dualROFObj b q := hqStar_min hq
  linarith

/-- Dual-to-primal quadratic error bound on `dualBall m n α`: for any `q ∈ dualBall m n α`,
`1 / 2 * ‖(b + divNeumann m n q) - uStar‖ ^ 2 ≤ dualROFObj b q - dualROFObj b qStar`. -/
theorem half_norm_add_div_sub_le_dualROFObj_sub {m n : ℕ} {b : ImageSpace m n} {α : ℝ}
    (hα : 0 ≤ α) {uStar : ImageSpace m n} (hu : IsMinOn (primalROF b α) Set.univ uStar)
    {qStar : DualFieldSpace m n} (hqStar_mem : qStar ∈ dualBall m n α)
    (hqStar : IsMinOn (dualROFObj b) (dualBall m n α) qStar)
    {q : DualFieldSpace m n} (hq : q ∈ dualBall m n α) :
    1 / 2 * ‖(b + divNeumann m n q) - uStar‖ ^ 2 ≤ dualROFObj b q - dualROFObj b qStar := by
  obtain ⟨hu_eq, _⟩ := dualROF_strong_duality hα hu hqStar_mem hqStar
  have hvar : 0 ≤ ⟪dualROFGrad b qStar, q - qStar⟫ :=
    (TauCeti.isMinOn_iff_forall_inner_grad_nonneg (convex_dualBall m n α)
      (convexOn_dualROFObj b) hqStar_mem (hasFDerivAt_dualROFObj b qStar)).1 hqStar q hq
  have hlin : divNeumann m n q + b =
      (divNeumann m n qStar + b) + ((b + divNeumann m n q) - uStar) := by
    rw [hu_eq]; abel
  have hsq : ‖divNeumann m n q + b‖ ^ 2 =
      ‖divNeumann m n qStar + b‖ ^ 2 +
        2 * ⟪divNeumann m n qStar + b, (b + divNeumann m n q) - uStar⟫ +
        ‖(b + divNeumann m n q) - uStar‖ ^ 2 := by
    rw [hlin, norm_add_sq_real]
  have hin : ⟪dualROFGrad b qStar, q - qStar⟫ =
      ⟪divNeumann m n qStar + b, (b + divNeumann m n q) - uStar⟫ := by
    rw [hu_eq, show (b + divNeumann m n q) - (b + divNeumann m n qStar) =
        divNeumann m n (q - qStar) by rw [map_sub]; abel,
      dualROFGrad_def, inner_neg_left, inner_gradNeumann_eq_neg_inner_divNeumann, neg_neg,
      real_inner_comm]
  rw [dualROFObj_def, dualROFObj_def, hsq]
  linarith

end ROFDuality

/-! ### 2. ProjGD and ProxSkip on Dual-ROF -/

section DualROFProjGD

private lemma isCompositeMinimizer_erealIndicator_iff {X : Type*} {C : Set X} (hC : C.Nonempty)
    {f : X → ℝ} {x : X} :
    IsCompositeMinimizer f (TauCeti.erealIndicator C) x ↔ x ∈ C ∧ IsMinOn f C x := by
  rw [isCompositeMinimizer_iff]
  constructor
  · intro hmin; obtain ⟨w₀, hw₀⟩ := hC
    have hx : x ∈ C := by
      by_contra hnot; have h0 := hmin w₀
      rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def,
        TauCeti.erealIndicator_of_notMem hnot, TauCeti.erealIndicator_of_mem hw₀,
        EReal.coe_add_top, add_zero, top_le_iff] at h0
      exact EReal.coe_ne_top _ h0
    refine ⟨hx, isMinOn_iff.2 fun y hy ↦ ?_⟩
    simpa [TauCeti.erealCompositeObj_def, TauCeti.erealIndicator_of_mem hx,
      TauCeti.erealIndicator_of_mem hy] using hmin y
  · rintro ⟨hx, hmin⟩ z; by_cases hz : z ∈ C
    · simpa [TauCeti.erealCompositeObj_def, TauCeti.erealIndicator_of_mem hx,
        TauCeti.erealIndicator_of_mem hz] using hmin hz
    · rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def,
        TauCeti.erealIndicator_of_notMem hz, EReal.coe_add_top]; exact le_top

private lemma compositeObj_erealIndicator_eq {X : Type*} (C : Set X) (f : X → ℝ) (x : X) :
    TauCeti.compositeObj f (TauCeti.erealIndicator C) x = f x := by
  rw [TauCeti.compositeObj_def]; by_cases hx : x ∈ C
  · rw [TauCeti.erealIndicator_of_mem hx, EReal.toReal_zero, add_zero]
  · rw [TauCeti.erealIndicator_of_notMem hx, EReal.toReal_top, add_zero]

/-- Single dual projected gradient descent step for Dual-ROF:
`projL2InfBall α (q + γ • gradNeumann m n (divNeumann m n q + b))`. -/
def projGDStepDualROF {m n : ℕ} (b : ImageSpace m n) (α γ : ℝ)
    (q : DualFieldSpace m n) : DualFieldSpace m n :=
  projL2InfBall α (q + γ • gradNeumann m n (divNeumann m n q + b))

/-- Defining formula for `ImagingInverse.projGDStepDualROF`. -/
theorem projGDStepDualROF_def {m n : ℕ} (b : ImageSpace m n) (α γ : ℝ)
    (q : DualFieldSpace m n) :
    projGDStepDualROF b α γ q =
      projL2InfBall α (q + γ • gradNeumann m n (divNeumann m n q + b)) := rfl

/-- For `0 ≤ α`, `projGDStepDualROF b α γ q` always lies in `dualBall m n α`. -/
theorem projGDStepDualROF_mem {m n : ℕ} (b : ImageSpace m n) {α : ℝ} (hα : 0 ≤ α) (γ : ℝ)
    (q : DualFieldSpace m n) : projGDStepDualROF b α γ q ∈ dualBall m n α :=
  mem_dualBall_projL2InfBall hα _

/-- Identification of `projGDStepDualROF` with proximal gradient descent `pgdStep` applied to
`dualROFGrad b` and the dual-ball indicator `TauCeti.erealIndicator (dualBall m n α)`. -/
theorem projGDStepDualROF_eq_pgdStep {m n : ℕ} (b : ImageSpace m n) {α γ : ℝ} (hα : 0 ≤ α)
    (hγ : 0 < γ) (q : DualFieldSpace m n) :
    projGDStepDualROF b α γ q =
      pgdStep (dualROFGrad b) (TauCeti.erealIndicator (dualBall m n α)) γ q := by
  rw [pgdStep_def, proximalMap_erealIndicator_dualBall_eq_projL2InfBall hα
    (Real.toNNReal_pos.2 hγ), dualROFGrad_def, smul_neg, sub_neg_eq_add, projGDStepDualROF_def]

/-- Iteration of `projGDStepDualROF` coincides with `pgdIter` for `0 ≤ α` and `0 < γ`. -/
theorem iterate_projGDStepDualROF_eq_pgdIter {m n : ℕ} (b : ImageSpace m n) {α γ : ℝ}
    (hα : 0 ≤ α) (hγ : 0 < γ) (q₀ : DualFieldSpace m n) (k : ℕ) :
    (projGDStepDualROF b α γ)^[k] q₀ =
      pgdIter (dualROFGrad b) (TauCeti.erealIndicator (dualBall m n α)) γ q₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', pgdIter_succ, ih, projGDStepDualROF_eq_pgdStep b hα hγ]

/-- Every positive-index PGD iterate on Dual-ROF lies in `dualBall m n α`. -/
theorem pgdIter_dualROF_mem {m n : ℕ} (b : ImageSpace m n) {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 < γ)
    (q₀ : DualFieldSpace m n) {k : ℕ} (hk : 1 ≤ k) :
    pgdIter (dualROFGrad b) (TauCeti.erealIndicator (dualBall m n α)) γ q₀ k ∈
      dualBall m n α := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pgdIter_succ, ← projGDStepDualROF_eq_pgdStep b hα hγ]
  exact projGDStepDualROF_mem b hα γ _

/-- **Sublinear `O(1 / k)` objective convergence and primal error bound for ProjGD on Dual-ROF:**
for `0 ≤ α`, `0 < γ ≤ 1 / 8`, primal minimizer `uStar`, dual minimizer
`qStar ∈ dualBall m n α`, and `1 ≤ k`, the iterate
`q_k = pgdIter (dualROFGrad b) (TauCeti.erealIndicator (dualBall m n α)) γ q₀ k`
belongs to `dualBall m n α` and satisfies
`dualROFObj b q_k - dualROFObj b qStar ≤ ‖q₀ - qStar‖ ^ 2 / (2 * γ * k)` and
`1 / 2 * ‖(b + divNeumann m n q_k) - uStar‖ ^ 2 ≤ dualROFObj b q_k - dualROFObj b qStar`. -/
theorem dualROFObj_projGD_sub_le {m n : ℕ} {b : ImageSpace m n} {α γ : ℝ} (hα : 0 ≤ α)
    (hγ : 0 < γ) (hγ_le : γ ≤ 1 / 8) {uStar : ImageSpace m n}
    (hu : IsMinOn (primalROF b α) Set.univ uStar) {qStar : DualFieldSpace m n}
    (hqStar_mem : qStar ∈ dualBall m n α)
    (hqStar : IsMinOn (dualROFObj b) (dualBall m n α) qStar)
    (q₀ : DualFieldSpace m n) {k : ℕ} (hk : 1 ≤ k) :
    let q_k := pgdIter (dualROFGrad b) (TauCeti.erealIndicator (dualBall m n α)) γ q₀ k
    q_k ∈ dualBall m n α ∧
      dualROFObj b q_k - dualROFObj b qStar ≤ ‖q₀ - qStar‖ ^ 2 / (2 * γ * k) ∧
      1 / 2 * ‖(b + divNeumann m n q_k) - uStar‖ ^ 2 ≤ dualROFObj b q_k - dualROFObj b qStar := by
  intro q_k
  have hmem : q_k ∈ dualBall m n α := pgdIter_dualROF_mem b hα hγ q₀ hk
  have hrate := compositeObj_pgdIter_sub_le (isProper_erealIndicator_dualBall hα)
    (lowerSemicontinuous_erealIndicator_dualBall m n α)
    (convex_epigraph_erealIndicator_dualBall m n α) (convexOn_dualROFObj b)
    (hasLipschitzGrad_dualROFObj_eight b) hγ (by linarith : γ * 8 ≤ 1) q₀
    (by rw [TauCeti.erealIndicator_of_mem hqStar_mem]; exact EReal.zero_ne_top) hk
  rw [compositeObj_erealIndicator_eq, compositeObj_erealIndicator_eq] at hrate
  exact ⟨hmem, hrate, half_norm_add_div_sub_le_dualROFObj_sub hα hu hqStar_mem hqStar hmem⟩

/-- Canonical `γ = 1 / 8` specialization of `dualROFObj_projGD_sub_le`. -/
theorem dualROFObj_projGD_sub_le_one_div_eight {m n : ℕ} {b : ImageSpace m n} {α : ℝ} (hα : 0 ≤ α)
    {uStar : ImageSpace m n} (hu : IsMinOn (primalROF b α) Set.univ uStar)
    {qStar : DualFieldSpace m n} (hqStar_mem : qStar ∈ dualBall m n α)
    (hqStar : IsMinOn (dualROFObj b) (dualBall m n α) qStar)
    (q₀ : DualFieldSpace m n) {k : ℕ} (hk : 1 ≤ k) :
    let q_k := pgdIter (dualROFGrad b) (TauCeti.erealIndicator (dualBall m n α)) (1 / 8) q₀ k
    1 / 2 * ‖(b + divNeumann m n q_k) - uStar‖ ^ 2 ≤ 4 * ‖q₀ - qStar‖ ^ 2 / k := by
  have h := dualROFObj_projGD_sub_le hα (by norm_num : (0 : ℝ) < 1 / 8) le_rfl hu hqStar_mem hqStar
    q₀ hk
  refine h.2.2.trans (h.2.1.trans_eq ?_)
  ring

private lemma tendsto_zero_of_norm_sq {E : Type*} [NormedAddCommGroup E] {x : ℕ → E}
    (hx : Tendsto (fun k ↦ ‖x k‖ ^ 2) atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hx

private lemma sum_range_le_of_add_succ_le {a f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hstep : ∀ k, f (k + 1) + a k ≤ f k) (N : ℕ) :
    ∑ k ∈ Finset.range N, a k ≤ f 0 := by
  have htel : ∀ M : ℕ, (∑ k ∈ Finset.range M, a k) + f M ≤ f 0 := fun M ↦ by
    induction M with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ]; linarith [hstep k]
  linarith [htel N, hf N]

private lemma continuous_projGDStepDualROF {m n : ℕ} (b : ImageSpace m n) {α : ℝ} (hα : 0 ≤ α)
    (γ : ℝ) : Continuous (projGDStepDualROF b α γ) := by
  rw [show projGDStepDualROF b α γ = fun q ↦
      projL2InfBall α (q + γ • gradNeumann m n (divNeumann m n q + b)) from
    funext (projGDStepDualROF_def b α γ)]
  exact (continuous_projL2InfBall hα).comp (by fun_prop)

private lemma projGDStepDualROF_fejer_step {m n : ℕ} (b : ImageSpace m n) {α γ : ℝ} (hα : 0 ≤ α)
    (hγ : 0 < γ) (hD : 0 < ‖gradNeumann m n‖ ^ 2) (hγ_lt : γ * ‖gradNeumann m n‖ ^ 2 < 2)
    {qStar : DualFieldSpace m n} (hqStar_mem : qStar ∈ dualBall m n α)
    (hqStar : IsMinOn (dualROFObj b) (dualBall m n α) qStar) (q : DualFieldSpace m n) :
    let T := projGDStepDualROF b α γ
    let c₁ := γ * (2 - γ * ‖gradNeumann m n‖ ^ 2) / ‖gradNeumann m n‖ ^ 2
    ‖T q - qStar‖ ^ 2 +
        ‖(q - T q) - γ • (dualROFGrad b q - dualROFGrad b qStar)‖ ^ 2 +
        c₁ * ‖dualROFGrad b q - dualROFGrad b qStar‖ ^ 2 ≤
      ‖q - qStar‖ ^ 2 := by
  intro T c₁
  have hfix : T qStar = qStar := by
    dsimp only [T]; rw [projGDStepDualROF_eq_pgdStep b hα hγ]
    exact (pgdStep_eq_self_iff_isCompositeMinimizer (isProper_erealIndicator_dualBall hα)
      (lowerSemicontinuous_erealIndicator_dualBall m n α)
      (convex_epigraph_erealIndicator_dualBall m n α) (convexOn_dualROFObj b)
      (hasLipschitzGrad_dualROFObj_opNorm b) hγ qStar).2
      ((isCompositeMinimizer_erealIndicator_iff ⟨0, zero_mem_dualBall hα⟩).2 ⟨hqStar_mem, hqStar⟩)
  have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hD (convexOn_dualROFObj b)
    (hasFDerivAt_dualROFObj b)
    (fun u v ↦ (hasLipschitzGrad_dualROFObj_opNorm b).apply_le_add_inner_add_div_norm_sq u v)
    q qStar
  let u := q - γ • dualROFGrad b q
  let uStar := qStar - γ • dualROFGrad b qStar
  have hTq : T q = TauCeti.proximalMap (TauCeti.erealIndicator (dualBall m n α))
      (Real.toNNReal γ) u := by
    dsimp only [T]; rw [projGDStepDualROF_eq_pgdStep b hα hγ, pgdStep_def]
  have hTqStar : qStar = TauCeti.proximalMap (TauCeti.erealIndicator (dualBall m n α))
      (Real.toNNReal γ) uStar := by
    dsimp only [T] at hfix ⊢; rw [← hfix, projGDStepDualROF_eq_pgdStep b hα hγ, pgdStep_def]
  have hfirm := TauCeti.norm_proximalMap_sub_sq_add_norm_sub_sq_le
    (isProper_erealIndicator_dualBall hα) (convex_epigraph_erealIndicator_dualBall m n α)
    (lowerSemicontinuous_erealIndicator_dualBall m n α) (Real.toNNReal_pos.2 hγ) u uStar
  have hres : (u - T q) - (uStar - qStar) =
      (q - T q) - γ • (dualROFGrad b q - dualROFGrad b qStar) := by
    dsimp only [u, uStar]; rw [smul_sub]; abel
  have hu_norm : ‖u - uStar‖ ^ 2 = ‖q - qStar‖ ^ 2 -
      2 * γ * ⟪dualROFGrad b q - dualROFGrad b qStar, q - qStar⟫ +
      γ ^ 2 * ‖dualROFGrad b q - dualROFGrad b qStar‖ ^ 2 := by
    rw [show u - uStar = (q - qStar) - γ • (dualROFGrad b q - dualROFGrad b qStar) by
        dsimp only [u, uStar]; rw [smul_sub]; abel,
      norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow, real_inner_smul_right,
      real_inner_comm]
    ring
  rw [← hTq, ← hTqStar, hres, hu_norm] at hfirm
  have hc₁_eq : c₁ * ‖dualROFGrad b q - dualROFGrad b qStar‖ ^ 2 ≤
      2 * γ * ⟪dualROFGrad b q - dualROFGrad b qStar, q - qStar⟫ -
        γ ^ 2 * ‖dualROFGrad b q - dualROFGrad b qStar‖ ^ 2 := by
    have hDn : ‖gradNeumann m n‖ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero] at hD; exact hD.false
    have hmul := mul_le_mul_of_nonneg_left hbh (by positivity : 0 ≤ 2 * γ / ‖gradNeumann m n‖ ^ 2)
    have hid : 2 * γ / ‖gradNeumann m n‖ ^ 2 *
          (‖gradNeumann m n‖ ^ 2 * ⟪dualROFGrad b q - dualROFGrad b qStar, q - qStar⟫) =
        2 * γ * ⟪dualROFGrad b q - dualROFGrad b qStar, q - qStar⟫ := by field_simp [hDn]
    have hid2 : 2 * γ / ‖gradNeumann m n‖ ^ 2 * ‖dualROFGrad b q - dualROFGrad b qStar‖ ^ 2 -
          γ ^ 2 * ‖dualROFGrad b q - dualROFGrad b qStar‖ ^ 2 =
        c₁ * ‖dualROFGrad b q - dualROFGrad b qStar‖ ^ 2 := by
      dsimp only [c₁]; field_simp [hDn]
    linarith
  linarith

/-- **Global iterate convergence of Dual-ROF ProjGD under `0 < γ` and `γ * ‖D‖ ^ 2 < 2`:**
from any initial dual field `q₀`, `(projGDStepDualROF b α γ)^[k] q₀` converges to a constrained
minimizer `qHat ∈ dualBall m n α` of `dualROFObj b`, and the primal reconstructions
`b + divNeumann m n ((projGDStepDualROF b α γ)^[k] q₀)` converge to the unique primal ROF
minimizer `uStar`. -/
theorem tendsto_projGD_dualROF_of_mul_lt_two {m n : ℕ} (b : ImageSpace m n) {α γ : ℝ}
    (hα : 0 ≤ α) (hγ : 0 < γ) (hγ_lt : γ * ‖gradNeumann m n‖ ^ 2 < 2)
    (q₀ : DualFieldSpace m n) :
    ∃ qHat ∈ dualBall m n α, IsMinOn (dualROFObj b) (dualBall m n α) qHat ∧
      Tendsto (fun k ↦ (projGDStepDualROF b α γ)^[k] q₀) atTop (𝓝 qHat) ∧
      ∀ uStar : ImageSpace m n, IsMinOn (primalROF b α) Set.univ uStar →
        Tendsto (fun k ↦ b + divNeumann m n ((projGDStepDualROF b α γ)^[k] q₀))
          atTop (𝓝 uStar) := by
  let T := projGDStepDualROF b α γ
  let q : ℕ → DualFieldSpace m n := fun k ↦ T^[k] q₀
  by_cases hD0 : ‖gradNeumann m n‖ ^ 2 = 0
  · have hgn0 : gradNeumann m n = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hD0)
    have hdiv0 : divNeumann m n = 0 := by rw [divNeumann_def, hgn0, map_zero, neg_zero]
    have hdiv_app (r : DualFieldSpace m n) : divNeumann m n r = 0 := by rw [hdiv0]; rfl
    have hstep_eq (r : DualFieldSpace m n) : T r = projL2InfBall α r := by
      dsimp only [T]; rw [projGDStepDualROF_def, hgn0]; simp
    have hconst : ∀ k : ℕ, q (k + 1) = projL2InfBall α q₀ := fun k ↦ by
      induction k with
      | zero => simp [q, hstep_eq]
      | succ k ih =>
        rw [show q (k + 1 + 1) = T (q (k + 1)) from Function.iterate_succ_apply' T (k + 1) q₀,
          ih, hstep_eq, projL2InfBall_idempotent hα]
    refine ⟨projL2InfBall α q₀, mem_dualBall_projL2InfBall hα q₀,
      fun r _ ↦ by simp [dualROFObj_def, hdiv_app],
      (tendsto_add_atTop_iff_nat 1).1 (tendsto_const_nhds.congr fun k ↦ (hconst k).symm),
      fun uStar hu ↦ ?_⟩
    have hu_eq := (dualROF_strong_duality hα hu (mem_dualBall_projL2InfBall hα q₀)
      (fun r _ ↦ by simp [dualROFObj_def, hdiv_app])).1
    simp only [hdiv_app, add_zero] at hu_eq ⊢
    rw [hu_eq]; exact tendsto_const_nhds
  · have hD : 0 < ‖gradNeumann m n‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hD0)
    obtain ⟨q₀Star, hq₀Star_mem, hq₀Star_min⟩ := exists_isMinOn_dualROFObj b hα
    let c₁ : ℝ := γ * (2 - γ * ‖gradNeumann m n‖ ^ 2) / ‖gradNeumann m n‖ ^ 2
    have hc₁_pos : 0 < c₁ := div_pos (mul_pos hγ (by linarith)) hD
    have hstep_all : ∀ k,
        ‖q (k + 1) - q₀Star‖ ^ 2 +
          ‖(q k - q (k + 1)) - γ • (dualROFGrad b (q k) - dualROFGrad b q₀Star)‖ ^ 2 +
          c₁ * ‖dualROFGrad b (q k) - dualROFGrad b q₀Star‖ ^ 2 ≤ ‖q k - q₀Star‖ ^ 2 := fun k ↦ by
      simpa only [q, Function.iterate_succ_apply'] using
        projGDStepDualROF_fejer_step b hα hγ hD hγ_lt hq₀Star_mem hq₀Star_min (q k)
    have hsum_bd (a : ℕ → ℝ) (ha_nn : ∀ k, 0 ≤ a k)
        (ha_le : ∀ k, ‖q (k + 1) - q₀Star‖ ^ 2 + a k ≤ ‖q k - q₀Star‖ ^ 2) :
        Tendsto a atTop (𝓝 0) :=
      (summable_of_sum_range_le ha_nn
        (sum_range_le_of_add_succ_le (f := fun k ↦ ‖q k - q₀Star‖ ^ 2) (fun _ ↦ sq_nonneg _)
          ha_le)).tendsto_atTop_zero
    have hres_lim : Tendsto (fun k ↦
        (q k - q (k + 1)) - γ • (dualROFGrad b (q k) - dualROFGrad b q₀Star)) atTop (𝓝 0) :=
      tendsto_zero_of_norm_sq <| hsum_bd _ (fun _ ↦ sq_nonneg _) fun k ↦ by
        have := hstep_all k
        have : 0 ≤ c₁ * ‖dualROFGrad b (q k) - dualROFGrad b q₀Star‖ ^ 2 := by positivity
        linarith
    have hgrad_lim : Tendsto (fun k ↦ γ • (dualROFGrad b (q k) - dualROFGrad b q₀Star))
        atTop (𝓝 0) := by
      have hgrad_sq_lim : Tendsto (fun k ↦ c₁ * ‖dualROFGrad b (q k) - dualROFGrad b q₀Star‖ ^ 2)
          atTop (𝓝 0) := hsum_bd _ (fun _ ↦ by positivity) fun k ↦ by
        have := hstep_all k
        have : 0 ≤ ‖(q k - q (k + 1)) -
            γ • (dualROFGrad b (q k) - dualROFGrad b q₀Star)‖ ^ 2 := sq_nonneg _
        linarith
      have hsq : Tendsto (fun k ↦ ‖dualROFGrad b (q k) - dualROFGrad b q₀Star‖ ^ 2)
          atTop (𝓝 0) := by
        simpa only [← mul_assoc, inv_mul_cancel₀ hc₁_pos.ne', one_mul, mul_zero] using
          hgrad_sq_lim.const_mul c₁⁻¹
      simpa only [smul_zero] using (tendsto_zero_of_norm_sq hsq).const_smul γ
    have hstep_diff : Tendsto (fun k ↦ q k - q (k + 1)) atTop (𝓝 0) := by
      simpa only [sub_add_cancel, add_zero] using hres_lim.add hgrad_lim
    have hmem_succ : ∀ j : ℕ, q (j + 1) ∈ dualBall m n α := fun j ↦ by
      rw [show q (j + 1) = T (q j) from Function.iterate_succ_apply' T j q₀]
      exact projGDStepDualROF_mem b hα γ _
    obtain ⟨qHat, hqHat_mem, κ, hκ_mono, hκ_lim⟩ :=
      (isCompact_dualBall m n α).tendsto_subseq hmem_succ
    have hκ_succ : Tendsto (fun j ↦ q (κ j + 1 + 1)) atTop (𝓝 qHat) := by
      simpa only [Function.comp_def, sub_zero, sub_sub_cancel] using
        hκ_lim.sub (hstep_diff.comp (hκ_mono.add_const 1).tendsto_atTop)
    have hT_fix : T qHat = qHat :=
      tendsto_nhds_unique (((continuous_projGDStepDualROF b hα γ).tendsto qHat).comp hκ_lim) (by
        simpa only [Function.comp_def, q, T,
          ← Function.iterate_succ_apply' (projGDStepDualROF b α γ)] using hκ_succ)
    have hqHat_min : IsMinOn (dualROFObj b) (dualBall m n α) qHat := by
      have hcomp := (pgdStep_eq_self_iff_isCompositeMinimizer (isProper_erealIndicator_dualBall hα)
        (lowerSemicontinuous_erealIndicator_dualBall m n α)
        (convex_epigraph_erealIndicator_dualBall m n α) (convexOn_dualROFObj b)
        (hasLipschitzGrad_dualROFObj_opNorm b) hγ qHat).1
        (by rw [← projGDStepDualROF_eq_pgdStep b hα hγ]; exact hT_fix)
      exact ((isCompositeMinimizer_erealIndicator_iff ⟨0, zero_mem_dualBall hα⟩).1 hcomp).2
    have hant : Antitone (fun k ↦ ‖q k - qHat‖ ^ 2) := antitone_nat_of_succ_le fun k ↦ by
      have hf := projGDStepDualROF_fejer_step b hα hγ hD hγ_lt hqHat_mem hqHat_min (q k)
      have hnn : 0 ≤ ‖(q k - T (q k)) - γ • (dualROFGrad b (q k) - dualROFGrad b qHat)‖ ^ 2 +
          c₁ * ‖dualROFGrad b (q k) - dualROFGrad b qHat‖ ^ 2 := by positivity
      rw [show q (k + 1) = T (q k) from Function.iterate_succ_apply' T k q₀]; linarith
    have hci : Tendsto (fun k ↦ ‖q k - qHat‖ ^ 2) atTop (𝓝 (⨅ k, ‖q k - qHat‖ ^ 2)) :=
      tendsto_atTop_ciInf hant ⟨0, by rintro _ ⟨k, rfl⟩; exact sq_nonneg _⟩
    have hsub_zero : Tendsto (fun j ↦ ‖q (κ j + 1) - qHat‖ ^ 2) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self, norm_zero, zero_pow two_ne_zero] using
        ((hκ_lim.sub_const qHat).norm.pow 2)
    rw [tendsto_nhds_unique (hci.comp (hκ_mono.add_const 1).tendsto_atTop) hsub_zero] at hci
    have hq_lim : Tendsto q atTop (𝓝 qHat) := by
      simpa only [sub_add_cancel, zero_add] using (tendsto_zero_of_norm_sq hci).add_const qHat
    refine ⟨qHat, hqHat_mem, hqHat_min, hq_lim, fun uStar hu ↦ ?_⟩
    rw [(dualROF_strong_duality hα hu hqHat_mem hqHat_min).1]
    exact ((continuous_const.add (divNeumann m n).continuous).tendsto qHat).comp hq_lim

/-- **Global iterate convergence of Dual-ROF ProjGD under `0 < γ < 2 / ‖D‖ ^ 2`** (repaired
strict stepsize condition corresponding to `arxiv_version.tex:283`). -/
theorem tendsto_projGD_dualROF_of_lt_two_div {m n : ℕ} (b : ImageSpace m n) {α γ : ℝ}
    (hα : 0 ≤ α) (hγ : 0 < γ) (hγ_lt : γ < 2 / ‖gradNeumann m n‖ ^ 2)
    (q₀ : DualFieldSpace m n) :
    ∃ qHat ∈ dualBall m n α, IsMinOn (dualROFObj b) (dualBall m n α) qHat ∧
      Tendsto (fun k ↦ (projGDStepDualROF b α γ)^[k] q₀) atTop (𝓝 qHat) ∧
      ∀ uStar : ImageSpace m n, IsMinOn (primalROF b α) Set.univ uStar →
        Tendsto (fun k ↦ b + divNeumann m n ((projGDStepDualROF b α γ)^[k] q₀))
          atTop (𝓝 uStar) := by
  have hD : 0 < ‖gradNeumann m n‖ ^ 2 := by
    by_contra hle
    have h0 : ‖gradNeumann m n‖ ^ 2 = 0 := le_antisymm (not_lt.1 hle) (sq_nonneg _)
    rw [h0, div_zero] at hγ_lt; linarith
  exact tendsto_projGD_dualROF_of_mul_lt_two b hα hγ ((lt_div_iff₀ hD).1 hγ_lt) q₀

/-- **Global iterate convergence of Dual-ROF ProjGD for `0 < γ ≤ 1 / 4`:** since
`‖gradNeumann m n‖ ^ 2 < 8` strictly (`norm_gradNeumann_sq_lt_eight`), every fixed stepsize
`0 < γ ≤ 1 / 4` satisfies `γ * ‖gradNeumann m n‖ ^ 2 < 2` and converges globally. -/
theorem tendsto_projGD_dualROF_of_le_one_div_four {m n : ℕ} (b : ImageSpace m n) {α γ : ℝ}
    (hα : 0 ≤ α) (hγ : 0 < γ) (hγ_le : γ ≤ 1 / 4) (q₀ : DualFieldSpace m n) :
    ∃ qHat ∈ dualBall m n α, IsMinOn (dualROFObj b) (dualBall m n α) qHat ∧
      Tendsto (fun k ↦ (projGDStepDualROF b α γ)^[k] q₀) atTop (𝓝 qHat) ∧
      ∀ uStar : ImageSpace m n, IsMinOn (primalROF b α) Set.univ uStar →
        Tendsto (fun k ↦ b + divNeumann m n ((projGDStepDualROF b α γ)^[k] q₀))
          atTop (𝓝 uStar) :=
  tendsto_projGD_dualROF_of_mul_lt_two b hα hγ (by nlinarith [norm_gradNeumann_sq_lt_eight m n]) q₀

/-- Canonical Section 2.1 (`γ = 1 / 8`) global iterate convergence specialization for ProjGD. -/
theorem tendsto_projGD_dualROF_one_div_eight {m n : ℕ} (b : ImageSpace m n) {α : ℝ}
    (hα : 0 ≤ α) (q₀ : DualFieldSpace m n) :
    ∃ qHat ∈ dualBall m n α, IsMinOn (dualROFObj b) (dualBall m n α) qHat ∧
      Tendsto (fun k ↦ (projGDStepDualROF b α (1 / 8))^[k] q₀) atTop (𝓝 qHat) ∧
      ∀ uStar : ImageSpace m n, IsMinOn (primalROF b α) Set.univ uStar →
        Tendsto (fun k ↦ b + divNeumann m n ((projGDStepDualROF b α (1 / 8))^[k] q₀))
          atTop (𝓝 uStar) :=
  tendsto_projGD_dualROF_of_le_one_div_four b hα (by norm_num) (by norm_num) q₀

/-- **Exact `p = 1` ProxSkip–ProjGD equivalence on Dual-ROF:** when `p = 1`, the
ProxSkip primal iterate sequence coincides almost surely with deterministic `pgdIter` (ProjGD)
from `R.x₀`. -/
theorem dualROF_proxSkip_ae_eq_projGD {m n : ℕ} {b : ImageSpace m n} {α γ : ℝ}
    {Ω₀ : Type*} [mΩ₀ : MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsFiniteMeasure μ₀]
    (R : ProxSkipTrajectory (dualROFGrad b) (TauCeti.erealIndicator (dualBall m n α)) γ 1 μ₀) :
    ∀ᵐ ω ∂μ₀, ∀ k,
      R.x k ω = pgdIter (dualROFGrad b) (TauCeti.erealIndicator (dualBall m n α)) γ R.x₀ k := by
  filter_upwards [R.ae_eq_proxGradIter_of_p_eq_one rfl] with ω hω k
  rw [hω k, pgdIter_eq_proxGradIter _ _ R.γ_pos.le]

end DualROFProjGD

/-! ### 3. Huber-TV and Dual-Huber-ROF (Section 2.2) -/

section HuberDefs

/-- Scalar Huber loss with smoothing threshold `ε > 0`:
`t ^ 2 / (2 * ε)` for `t ≤ ε` and `t - ε / 2` for `ε < t`. -/
def huberScalar (ε t : ℝ) : ℝ :=
  if t ≤ ε then t ^ 2 / (2 * ε) else t - ε / 2

/-- Defining formula for `ImagingInverse.huberScalar`. -/
theorem huberScalar_def (ε t : ℝ) :
    huberScalar ε t = if t ≤ ε then t ^ 2 / (2 * ε) else t - ε / 2 := rfl

/-- Evaluation of `huberScalar ε t` in the quadratic regime `t ≤ ε`. -/
theorem huberScalar_of_le {ε t : ℝ} (ht : t ≤ ε) : huberScalar ε t = t ^ 2 / (2 * ε) := by
  rw [huberScalar_def, ite_eq_left ht]

/-- Evaluation of `huberScalar ε t` in the linear regime `ε < t`. -/
theorem huberScalar_of_gt {ε t : ℝ} (ht : ε < t) : huberScalar ε t = t - ε / 2 := by
  rw [huberScalar_def, ite_eq_right (not_le.2 ht)]

/-- For `0 ≤ ε`, `huberScalar ε 0 = 0`. -/
@[simp, grind =]
theorem huberScalar_zero {ε : ℝ} (hε : 0 ≤ ε) : huberScalar ε 0 = 0 := by
  rw [huberScalar_of_le hε, zero_pow two_ne_zero, zero_div]

/-- For `0 ≤ ε`, `huberScalar ε t` is everywhere nonnegative. -/
theorem huberScalar_nonneg {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) : 0 ≤ huberScalar ε t := by
  by_cases hle : t ≤ ε
  · rw [huberScalar_of_le hle]; positivity
  · have hgt : ε < t := not_le.1 hle
    rw [huberScalar_of_gt hgt]; linarith

private lemma huberScalar_tangent_le {ε : ℝ} (hε : 0 < ε) (s t : ℝ) :
    huberScalar ε s + (if s ≤ ε then s / ε else 1) * (t - s) ≤ huberScalar ε t := by
  by_cases hs : s ≤ ε <;> by_cases ht : t ≤ ε
  · rw [huberScalar_of_le hs, huberScalar_of_le ht, ite_eq_left hs]
    have hnn : 0 ≤ (t - s) ^ 2 / (2 * ε) := by positivity
    linarith [(by field_simp [hε.ne']; ring :
      t ^ 2 / (2 * ε) - (s ^ 2 / (2 * ε) + s / ε * (t - s)) = (t - s) ^ 2 / (2 * ε))]
  · have hgt : ε < t := not_le.1 ht
    rw [huberScalar_of_le hs, huberScalar_of_gt hgt, ite_eq_left hs]
    have hnn : 0 ≤ (ε - s) * (2 * (t - ε) + (ε - s)) / (2 * ε) :=
      div_nonneg (mul_nonneg (sub_nonneg.2 hs) (by linarith)) (by positivity)
    linarith [(by field_simp [hε.ne']; ring : (t - ε / 2) - (s ^ 2 / (2 * ε) + s / ε * (t - s)) =
      (ε - s) * (2 * (t - ε) + (ε - s)) / (2 * ε))]
  · rw [huberScalar_of_gt (not_le.1 hs), huberScalar_of_le ht, ite_eq_right hs]
    have hnn : 0 ≤ (t - ε) ^ 2 / (2 * ε) := by positivity
    linarith [(by field_simp [hε.ne']; ring :
      t ^ 2 / (2 * ε) - (s - ε / 2 + 1 * (t - s)) = (t - ε) ^ 2 / (2 * ε))]
  · rw [huberScalar_of_gt (not_le.1 hs), huberScalar_of_gt (not_le.1 ht), ite_eq_right hs]; linarith

/-- For `0 < ε`, `huberScalar ε` is globally convex on `ℝ`. -/
theorem convexOn_huberScalar {ε : ℝ} (hε : 0 < ε) : ConvexOn ℝ Set.univ (huberScalar ε) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let s : ℝ := a * x + b * y; let d : ℝ := if s ≤ ε then s / ε else 1
  have hx := mul_le_mul_of_nonneg_left (huberScalar_tangent_le hε s x) ha
  have hy := mul_le_mul_of_nonneg_left (huberScalar_tangent_le hε s y) hb
  have h1 : a * huberScalar ε s + b * huberScalar ε s = huberScalar ε s := by
    rw [← add_mul, hab, one_mul]
  have h2 : a * (x - s) + b * (y - s) = 0 := by
    have hs1 : a * s + b * s = s := by rw [← add_mul, hab, one_mul]
    dsimp only [s] at hs1 ⊢; linarith
  simp only [smul_eq_mul]
  calc huberScalar ε (a * x + b * y)
      = a * (huberScalar ε s + d * (x - s)) + b * (huberScalar ε s + d * (y - s)) := by
          linear_combination -h1 - d * h2
    _ ≤ a * huberScalar ε x + b * huberScalar ε y := add_le_add hx hy

/-- For `0 < ε`, `huberScalar ε` is monotone on `[0, ∞)`. -/
theorem monotoneOn_huberScalar {ε : ℝ} (hε : 0 < ε) : MonotoneOn (huberScalar ε) (Set.Ici 0) := by
  intro x hx y _ hxy
  have hd : 0 ≤ (if x ≤ ε then x / ε else 1) := by
    split_ifs
    · exact div_nonneg hx hε.le
    · norm_num
  linarith [huberScalar_tangent_le hε x y, mul_nonneg hd (sub_nonneg.2 hxy)]

/-- Continuity of `huberScalar ε` for `0 < ε`. -/
theorem continuous_huberScalar {ε : ℝ} (hε : 0 < ε) : Continuous (huberScalar ε) := by
  have heq : huberScalar ε = fun t ↦ t ^ 2 / (2 * ε) - (max (t - ε) 0) ^ 2 / (2 * ε) := by
    ext t; by_cases hle : t ≤ ε
    · rw [huberScalar_of_le hle, max_eq_right (sub_nonpos.2 hle), zero_pow two_ne_zero, zero_div,
        sub_zero]
    · have hgt : ε < t := not_le.1 hle
      rw [huberScalar_of_gt hgt, max_eq_left (sub_nonneg.2 hgt.le)]; field_simp [hε.ne']; ring
  rw [heq]; fun_prop

/-- Huber-smoothed discrete isotropic total variation:
`huberTV ε u = ∑ p : Fin m × Fin n, huberScalar ε ‖gradNeumann m n u p‖`. -/
def huberTV {m n : ℕ} (ε : ℝ) (u : ImageSpace m n) : ℝ :=
  ∑ p : Fin m × Fin n, huberScalar ε ‖gradNeumann m n u p‖

/-- Defining formula for `ImagingInverse.huberTV`. -/
theorem huberTV_def {m n : ℕ} (ε : ℝ) (u : ImageSpace m n) :
    huberTV ε u = ∑ p : Fin m × Fin n, huberScalar ε ‖gradNeumann m n u p‖ := rfl

/-- Nonnegativity of `huberTV ε u` for `0 ≤ ε`. -/
theorem huberTV_nonneg {m n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (u : ImageSpace m n) :
    0 ≤ huberTV ε u := by
  rw [huberTV_def]
  exact Finset.sum_nonneg fun p _ ↦ huberScalar_nonneg hε _

/-- For `0 ≤ ε`, `huberTV ε 0 = 0`. -/
@[simp, grind =]
theorem huberTV_zero {m n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    huberTV ε (0 : ImageSpace m n) = 0 := by
  simp [huberTV_def, hε]

/-- Continuity of `huberTV ε` for `0 < ε`. -/
@[continuity, fun_prop]
theorem continuous_huberTV {m n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Continuous (huberTV (m := m) (n := n) ε) := by
  rw [show (huberTV (m := m) (n := n) ε) =
      fun u ↦ ∑ p : Fin m × Fin n, huberScalar ε ‖gradNeumann m n u p‖ from
    funext (huberTV_def ε)]
  have hterm : ∀ p : Fin m × Fin n,
      Continuous (fun u : ImageSpace m n ↦ huberScalar ε ‖gradNeumann m n u p‖) := fun p ↦
    (continuous_huberScalar hε).comp
      (continuous_norm.comp ((continuous_apply p).comp
        ((PiLp.continuous_ofLp 2 _).comp (gradNeumann m n).continuous)))
  fun_prop

/-- Convexity of `huberTV ε` on `Set.univ` for `0 < ε`. -/
theorem convexOn_huberTV {m n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ConvexOn ℝ Set.univ (huberTV (m := m) (n := n) ε) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [huberTV_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hlin : gradNeumann m n (a • u + b • v) p =
      a • gradNeumann m n u p + b • gradNeumann m n v p := by
    rw [map_add, map_smul, map_smul]; rfl
  have htri : ‖gradNeumann m n (a • u + b • v) p‖ ≤
      a * ‖gradNeumann m n u p‖ + b * ‖gradNeumann m n v p‖ := by
    rw [hlin]
    calc ‖a • gradNeumann m n u p + b • gradNeumann m n v p‖
        ≤ ‖a • gradNeumann m n u p‖ + ‖b • gradNeumann m n v p‖ := norm_add_le _ _
      _ = a * ‖gradNeumann m n u p‖ + b * ‖gradNeumann m n v p‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hmono := monotoneOn_huberScalar hε (Set.mem_Ici.2 (norm_nonneg _))
    (Set.mem_Ici.2 (add_nonneg (mul_nonneg ha (norm_nonneg _)) (mul_nonneg hb (norm_nonneg _))))
    htri
  have hconv := (convexOn_huberScalar hε).2 (Set.mem_univ ‖gradNeumann m n u p‖)
    (Set.mem_univ ‖gradNeumann m n v p‖) ha hb hab
  simpa only [smul_eq_mul] using hmono.trans hconv

/-- Primal Huber-TV ROF denoising objective:
`u ↦ 1 / 2 * ‖u - b‖ ^ 2 + α * huberTV ε u`. -/
def primalHuberROF {m n : ℕ} (b : ImageSpace m n) (α ε : ℝ) (u : ImageSpace m n) : ℝ :=
  1 / 2 * ‖u - b‖ ^ 2 + α * huberTV ε u

/-- Defining formula for `ImagingInverse.primalHuberROF`. -/
theorem primalHuberROF_def {m n : ℕ} (b : ImageSpace m n) (α ε : ℝ) (u : ImageSpace m n) :
    primalHuberROF b α ε u = 1 / 2 * ‖u - b‖ ^ 2 + α * huberTV ε u := rfl

/-- Dual-Huber-ROF objective:
`q ↦ 1 / 2 * ‖divNeumann m n q + b‖ ^ 2 + 1 / 2 * ‖b‖ ^ 2 + ε / (2 * α) * ‖q‖ ^ 2`. -/
def dualHuberROFObj {m n : ℕ} (b : ImageSpace m n) (α ε : ℝ) (q : DualFieldSpace m n) : ℝ :=
  1 / 2 * ‖divNeumann m n q + b‖ ^ 2 + 1 / 2 * ‖b‖ ^ 2 + ε / (2 * α) * ‖q‖ ^ 2

/-- Defining formula for `ImagingInverse.dualHuberROFObj`. -/
theorem dualHuberROFObj_def {m n : ℕ} (b : ImageSpace m n) (α ε : ℝ) (q : DualFieldSpace m n) :
    dualHuberROFObj b α ε q =
      1 / 2 * ‖divNeumann m n q + b‖ ^ 2 + 1 / 2 * ‖b‖ ^ 2 + ε / (2 * α) * ‖q‖ ^ 2 := rfl

/-- Gradient of `dualHuberROFObj b α ε`:
`q ↦ -gradNeumann m n (divNeumann m n q + b) + (ε / α) • q`. -/
def dualHuberROFGrad {m n : ℕ} (b : ImageSpace m n) (α ε : ℝ) (q : DualFieldSpace m n) :
    DualFieldSpace m n :=
  -gradNeumann m n (divNeumann m n q + b) + (ε / α) • q

/-- Defining formula for `ImagingInverse.dualHuberROFGrad`. -/
theorem dualHuberROFGrad_def {m n : ℕ} (b : ImageSpace m n) (α ε : ℝ) (q : DualFieldSpace m n) :
    dualHuberROFGrad b α ε q = -gradNeumann m n (divNeumann m n q + b) + (ε / α) • q := rfl

end HuberDefs

section HuberRegularityAndDuality

/-- For `0 ≤ α` and `0 < ε`, `primalHuberROF b α ε` is `1`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_primalHuberROF {m n : ℕ} (b : ImageSpace m n) {α ε : ℝ} (hα : 0 ≤ α)
    (hε : 0 < ε) : StrongConvexOn Set.univ 1 (primalHuberROF b α ε) := by
  have hsum := strongConvexOn_add_convexOn (strongConvexOn_half_norm_sq_sub b)
    ((convexOn_huberTV hε).smul hα)
  refine ⟨convex_univ, fun u _ v _ a c ha hc hac ↦ ?_⟩
  simpa only [primalHuberROF_def, smul_eq_mul] using
    hsum.2 (Set.mem_univ u) (Set.mem_univ v) ha hc hac

/-- Fréchet differentiability of `dualHuberROFObj b α ε` with Hilbert gradient
`dualHuberROFGrad b α ε`. -/
theorem hasFDerivAt_dualHuberROFObj {m n : ℕ} (b : ImageSpace m n) (α ε : ℝ)
    (q : DualFieldSpace m n) :
    HasFDerivAt (dualHuberROFObj b α ε) (innerSL ℝ (dualHuberROFGrad b α ε q)) q := by
  have h1 := hasFDerivAt_dualROFObj b q
  have h2 : HasFDerivAt (fun x : DualFieldSpace m n ↦ ε / (2 * α) * ‖x‖ ^ 2)
      ((ε / (2 * α)) • (2 • innerSL ℝ q)) q :=
    (hasStrictFDerivAt_norm_sq q).hasFDerivAt.const_mul (ε / (2 * α))
  have hsum := h1.add h2
  have hfun : (dualROFObj b + fun x ↦ ε / (2 * α) * ‖x‖ ^ 2) = dualHuberROFObj b α ε := by
    ext x; simp only [Pi.add_apply, dualROFObj_def, dualHuberROFObj_def]
  rw [hfun] at hsum
  refine hsum.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul,
    dualROFGrad_def, dualHuberROFGrad_def, inner_add_left, real_inner_smul_left, Nat.cast_ofNat]
  rw [show ε / (2 * α) * (2 * ⟪q, v⟫) = (ε / α) * ⟪q, v⟫ by
    by_cases hα0 : α = 0
    · simp [hα0]
    · field_simp]

/-- `dualHuberROFObj b α ε` is `(ε / α)`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_dualHuberROFObj {m n : ℕ} (b : ImageSpace m n) (α ε : ℝ) :
    StrongConvexOn Set.univ (ε / α) (dualHuberROFObj b α ε) := by
  have hsc : StrongConvexOn Set.univ (ε / α)
      (fun q : DualFieldSpace m n ↦ (ε / α) / 2 * ‖q‖ ^ 2) :=
    TauCeti.strongConvexOn_half_mul_norm_sq (ε / α)
  have hsum := strongConvexOn_add_convexOn hsc (convexOn_dualROFObj b)
  refine ⟨convex_univ, fun q₁ _ q₂ _ a c ha hc hac ↦ ?_⟩
  have hq := hsum.2 (Set.mem_univ q₁) (Set.mem_univ q₂) ha hc hac
  have heq (x : DualFieldSpace m n) : (ε / α) / 2 * ‖x‖ ^ 2 + dualROFObj b x =
      dualHuberROFObj b α ε x := by
    rw [dualHuberROFObj_def, dualROFObj_def]; ring
  simpa only [heq] using hq

private lemma convexOn_dualHuberROFObj {m n : ℕ} (b : ImageSpace m n) {α ε : ℝ} (hα : 0 < α)
    (hε : 0 < ε) : ConvexOn ℝ Set.univ (dualHuberROFObj b α ε) :=
  strongConvexOn_zero.1 ((strongConvexOn_dualHuberROFObj b α ε).mono (div_pos hε hα).le)

/-- Sharp operator-norm smoothness: `dualHuberROFObj b α ε` has
`(‖gradNeumann m n‖ ^ 2 + ε / α)`-Lipschitz gradient `dualHuberROFGrad b α ε`. -/
theorem hasLipschitzGrad_dualHuberROFObj_opNorm {m n : ℕ} (b : ImageSpace m n) {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) :
    TauCeti.HasLipschitzGrad (‖gradNeumann m n‖ ^ 2 + ε / α)
      (dualHuberROFObj b α ε) (dualHuberROFGrad b α ε) := by
  have hbase := hasLipschitzGrad_dualROFObj_opNorm b
  have hμ_nonneg : 0 ≤ ε / α := div_nonneg hε.le hα.le
  refine (TauCeti.hasLipschitzGrad_iff).2
    ⟨by positivity, hasFDerivAt_dualHuberROFObj b α ε, fun q₁ q₂ ↦ ?_⟩
  have hsplit : dualHuberROFGrad b α ε q₁ - dualHuberROFGrad b α ε q₂ =
      (dualROFGrad b q₁ - dualROFGrad b q₂) + (ε / α) • (q₁ - q₂) := by
    simp only [dualHuberROFGrad_def, dualROFGrad_def, smul_sub]
    abel
  rw [hsplit]
  calc ‖(dualROFGrad b q₁ - dualROFGrad b q₂) + (ε / α) • (q₁ - q₂)‖
      ≤ ‖dualROFGrad b q₁ - dualROFGrad b q₂‖ + ‖(ε / α) • (q₁ - q₂)‖ := norm_add_le _ _
    _ ≤ ‖gradNeumann m n‖ ^ 2 * ‖q₁ - q₂‖ + (ε / α) * ‖q₁ - q₂‖ :=
        add_le_add (hbase.lipschitz q₁ q₂)
          (by rw [norm_smul, Real.norm_of_nonneg hμ_nonneg])
    _ = (‖gradNeumann m n‖ ^ 2 + ε / α) * ‖q₁ - q₂‖ := by ring

/-- Explicit smoothness constant `L = 8 + ε / α` for `dualHuberROFObj b α ε`. -/
theorem hasLipschitzGrad_dualHuberROFObj_eight {m n : ℕ} (b : ImageSpace m n) {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) :
    TauCeti.HasLipschitzGrad (8 + ε / α) (dualHuberROFObj b α ε) (dualHuberROFGrad b α ε) :=
  (hasLipschitzGrad_dualHuberROFObj_opNorm b hα hε).mono
    (by linarith [norm_gradNeumann_sq_le_eight m n])

/-- Existence and uniqueness of the constrained minimizer of `dualHuberROFObj b α ε` on
`dualBall m n α` for `0 < α`, `0 < ε`. -/
theorem existsUnique_isMinOn_dualHuberROFObj {m n : ℕ} (b : ImageSpace m n) {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) :
    ∃! qStarε : DualFieldSpace m n,
      qStarε ∈ dualBall m n α ∧ IsMinOn (dualHuberROFObj b α ε) (dualBall m n α) qStarε := by
  obtain ⟨qStarε, hq_mem, hq_min⟩ := (isCompact_dualBall m n α).exists_isMinOn
    ⟨0, zero_mem_dualBall hα.le⟩
    (hasLipschitzGrad_dualHuberROFObj_eight b hα hε).continuous.continuousOn
  have hsc : StrongConvexOn (dualBall m n α) (ε / α) (dualHuberROFObj b α ε) :=
    ⟨convex_dualBall m n α, fun x _ y _ a c ha hc hac ↦
      (strongConvexOn_dualHuberROFObj b α ε).2 (Set.mem_univ x) (Set.mem_univ y) ha hc hac⟩
  refine ⟨qStarε, ⟨hq_mem, hq_min⟩, fun q ⟨hq'_mem, hq'_min⟩ ↦ ?_⟩
  exact hsc.eq_of_isMinOn (div_pos hε hα) hq'_mem hq_mem hq'_min hq_min

/-- Existence and uniqueness of the global minimizer of `primalHuberROF b α ε` for `0 ≤ α`,
`0 < ε`. -/
theorem existsUnique_isMinOn_primalHuberROF {m n : ℕ} (b : ImageSpace m n) {α ε : ℝ} (hα : 0 ≤ α)
    (hε : 0 < ε) :
    ∃! uStarε : ImageSpace m n, IsMinOn (primalHuberROF b α ε) Set.univ uStarε :=
  PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn zero_lt_one
    (strongConvexOn_primalHuberROF b hα hε)

private lemma huber_fenchel_young {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (w y : EuclideanSpace ℝ (Fin 2)) (hy : ‖y‖ ≤ α) :
    ⟪w, y⟫ ≤ α * huberScalar ε ‖w‖ + ε / (2 * α) * ‖y‖ ^ 2 := by
  have hcs : ⟪w, y⟫ ≤ ‖w‖ * ‖y‖ := real_inner_le_norm w y
  by_cases hw : ‖w‖ ≤ ε
  · rw [huberScalar_of_le hw]
    have hsq : 0 ≤ ε / (2 * α) * (‖y‖ - α * ‖w‖ / ε) ^ 2 := by positivity
    have hid : α * (‖w‖ ^ 2 / (2 * ε)) - (‖w‖ * ‖y‖ - ε / (2 * α) * ‖y‖ ^ 2) =
        ε / (2 * α) * (‖y‖ - α * ‖w‖ / ε) ^ 2 := by field_simp [hα.ne', hε.ne']; ring
    linarith
  · have hw_gt : ε < ‖w‖ := not_le.1 hw
    rw [huberScalar_of_gt hw_gt]
    have havg : ε * (α + ‖y‖) / (2 * α) ≤ ε := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * α)]; nlinarith
    have hprod : 0 ≤ (α - ‖y‖) * (‖w‖ - ε * (α + ‖y‖) / (2 * α)) :=
      mul_nonneg (sub_nonneg.2 hy) (by linarith)
    have hid : α * (‖w‖ - ε / 2) - (‖w‖ * ‖y‖ - ε / (2 * α) * ‖y‖ ^ 2) =
        (α - ‖y‖) * (‖w‖ - ε * (α + ‖y‖) / (2 * α)) := by field_simp [hα.ne']; ring
    linarith

private lemma huber_weak_identity {m n : ℕ} (b : ImageSpace m n) (α ε : ℝ)
    (u : ImageSpace m n) (q : DualFieldSpace m n) :
    1 / 2 * ‖u - (b + divNeumann m n q)‖ ^ 2 = 1 / 2 * ‖u - b‖ ^ 2 + ⟪gradNeumann m n u, q⟫ +
      dualHuberROFObj b α ε q - ε / (2 * α) * ‖q‖ ^ 2 - ‖b‖ ^ 2 := by
  have hid := dualROF_weak_identity b u q; rw [dualHuberROFObj_def, ← dualROFObj_def]; linarith

private lemma huber_weak_duality_le {m n : ℕ} (b : ImageSpace m n) {α ε : ℝ} (hα : 0 < α)
    (hε : 0 < ε) (u : ImageSpace m n) {q : DualFieldSpace m n} (hq : q ∈ dualBall m n α) :
    1 / 2 * ‖u - (b + divNeumann m n q)‖ ^ 2 ≤
      primalHuberROF b α ε u + dualHuberROFObj b α ε q - ‖b‖ ^ 2 := by
  have hin : ⟪gradNeumann m n u, q⟫ = ∑ p : Fin m × Fin n, ⟪gradNeumann m n u p, q p⟫ :=
    PiLp.inner_apply _ _
  have hqn : ‖q‖ ^ 2 = ∑ p : Fin m × Fin n, ‖q p‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
  have hsum : ∑ p : Fin m × Fin n, ⟪gradNeumann m n u p, q p⟫ ≤
      ∑ p : Fin m × Fin n, (α * huberScalar ε ‖gradNeumann m n u p‖ +
        ε / (2 * α) * ‖q p‖ ^ 2) :=
    Finset.sum_le_sum fun p _ ↦ huber_fenchel_young hα hε (gradNeumann m n u p) (q p) (hq p)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hin, ← huberTV_def, ← hqn]
    at hsum
  rw [huber_weak_identity b α ε u q, primalHuberROF_def]; linarith

private lemma eq_projClosedBall_of_inner_nonpos {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {α : ℝ} (hα : 0 ≤ α) {z p : X}
    (hp : p ∈ Metric.closedBall (0 : X) α)
    (hvi : ∀ y ∈ Metric.closedBall (0 : X) α, ⟪z - p, y - p⟫ ≤ 0) :
    p = TauCeti.projClosedBall 0 α z := by
  let r := TauCeti.projClosedBall 0 α z
  have h1 : ⟪z - p, r - p⟫ ≤ 0 := hvi r (TauCeti.mem_closedBall_projClosedBall hα z)
  have h2 : ⟪z - r, -(r - p)⟫ ≤ 0 := by
    simpa only [neg_sub] using TauCeti.inner_sub_projClosedBall_nonpos 0 α z hp
  rw [inner_neg_right] at h2
  have hsub : ⟪(z - p) - (z - r), r - p⟫ ≤ 0 := by rw [inner_sub_left]; linarith
  rw [show (z - p) - (z - r) = r - p by abel, real_inner_self_eq_norm_sq] at hsub
  exact (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsub (sq_nonneg _))))).symm

/-- **Strong duality for Huber-TV and Dual-Huber-ROF:** for `0 < α` and `0 < ε`, the unique
primal minimizer
`uStarε` of `primalHuberROF b α ε` and the unique constrained dual minimizer
`qStarε ∈ dualBall m n α` of `dualHuberROFObj b α ε` satisfy
`uStarε = b + divNeumann m n qStarε` and
`primalHuberROF b α ε uStarε + dualHuberROFObj b α ε qStarε = ‖b‖ ^ 2`. -/
theorem dualHuberROF_strong_duality {m n : ℕ} {b : ImageSpace m n} {α ε : ℝ} (hα : 0 < α)
    (hε : 0 < ε) {uStarε : ImageSpace m n} (hu : IsMinOn (primalHuberROF b α ε) Set.univ uStarε)
    {qStarε : DualFieldSpace m n} (hq_mem : qStarε ∈ dualBall m n α)
    (hq : IsMinOn (dualHuberROFObj b α ε) (dualBall m n α) qStarε) :
    uStarε = b + divNeumann m n qStarε ∧
      primalHuberROF b α ε uStarε + dualHuberROFObj b α ε qStarε = ‖b‖ ^ 2 := by
  classical
  let uHat : ImageSpace m n := b + divNeumann m n qStarε
  have hvar := (TauCeti.isMinOn_iff_forall_inner_grad_nonneg (convex_dualBall m n α)
    (convexOn_dualHuberROFObj b hα hε) hq_mem (hasFDerivAt_dualHuberROFObj b α ε qStarε)).1 hq
  have hpixel_eq : ∀ p : Fin m × Fin n, ⟪gradNeumann m n uHat p, qStarε p⟫ =
      α * huberScalar ε ‖gradNeumann m n uHat p‖ + ε / (2 * α) * ‖qStarε p‖ ^ 2 := fun p ↦ by
    let w := gradNeumann m n uHat p
    have hvi_p : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) α,
        ⟪(α / ε) • w - qStarε p, y - qStarε p⟫ ≤ 0 := fun y hy ↦ by
      let q : DualFieldSpace m n := WithLp.toLp 2 (Function.update (fun r ↦ qStarε r) p y)
      have hq_mem' : q ∈ dualBall m n α := fun r ↦ by
        by_cases hr : r = p
        · subst hr; simpa [q] using mem_closedBall_zero_iff.1 hy
        · simpa [q, Function.update_of_ne hr] using hq_mem r
      have h0 := hvar q hq_mem'
      rw [PiLp.inner_apply,
        Finset.sum_eq_single p (fun r _ hr ↦ by simp [q, Function.update_of_ne hr])
          (fun hp_mem ↦ absurd (Finset.mem_univ p) hp_mem)] at h0
      simp only [q, WithLp.ofLp_sub, Pi.sub_apply, Function.update_self, dualHuberROFGrad_def,
        WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_neg, Pi.add_apply, Pi.smul_apply,
        Pi.neg_apply, show divNeumann m n qStarε + b = uHat by dsimp [uHat]; abel] at h0
      have hscale : (α / ε) • (-w + (ε / α) • qStarε p) = -((α / ε) • w - qStarε p) := by
        rw [smul_add, smul_neg, smul_smul,
          show α / ε * (ε / α) = 1 by field_simp [hα.ne', hε.ne'], one_smul]; abel
      have hmul := mul_nonneg (div_pos hα hε).le h0
      rw [← real_inner_smul_left, hscale, inner_neg_left] at hmul; linarith
    have hproj := eq_projClosedBall_of_inner_nonpos hα.le
      (mem_closedBall_zero_iff.2 (hq_mem p)) hvi_p
    have hnorm_smul : ‖(α / ε) • w - 0‖ = (α / ε) * ‖w‖ := by
      rw [sub_zero, norm_smul, Real.norm_of_nonneg (div_pos hα hε).le]
    by_cases hw : ‖w‖ ≤ ε
    · have hq_val : qStarε p = (α / ε) • w := hproj.trans (TauCeti.projClosedBall_of_norm_sub_le
        (by rw [hnorm_smul, div_mul_eq_mul_div, div_le_iff₀ hε]
            exact mul_le_mul_of_nonneg_left hw hα.le))
      rw [hq_val, huberScalar_of_le hw, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (div_pos hα hε).le, mul_pow]; field_simp [hα.ne', hε.ne']; ring
    · have hw_gt : ε < ‖w‖ := not_le.1 hw
      have hw_pos : 0 < ‖w‖ := hε.trans hw_gt
      have hq_val : qStarε p = (α / ‖w‖) • w := by
        rw [hproj, TauCeti.projClosedBall_of_lt_norm_sub (by
            rw [hnorm_smul, div_mul_eq_mul_div, lt_div_iff₀ hε]
            exact mul_lt_mul_of_pos_left hw_gt hα), hnorm_smul, sub_zero, zero_add, smul_smul]
        congr 1; field_simp [hα.ne', hε.ne', hw_pos.ne']
      rw [hq_val, huberScalar_of_gt hw_gt, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (div_nonneg hα.le hw_pos.le)]; field_simp [hα.ne', hw_pos.ne']; ring
  have hsum_eq : ⟪gradNeumann m n uHat, qStarε⟫ =
      α * huberTV ε uHat + ε / (2 * α) * ‖qStarε‖ ^ 2 := by
    rw [PiLp.inner_apply, huberTV_def, PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ ↦ hpixel_eq p
  have hgap_zero : primalHuberROF b α ε uHat + dualHuberROFObj b α ε qStarε = ‖b‖ ^ 2 := by
    have hid := huber_weak_identity b α ε uHat qStarε
    rw [show uHat - (b + divNeumann m n qStarε) = 0 by simp [uHat], norm_zero, zero_pow two_ne_zero,
      mul_zero, hsum_eq] at hid; rw [primalHuberROF_def]; linarith
  have huHat_min : IsMinOn (primalHuberROF b α ε) Set.univ uHat := fun u _ ↦ by
    have hw := huber_weak_duality_le b hα hε u hq_mem
    have : 0 ≤ 1 / 2 * ‖u - (b + divNeumann m n qStarε)‖ ^ 2 := by positivity
    change primalHuberROF b α ε uHat ≤ primalHuberROF b α ε u; linarith
  obtain ⟨u₀, _, hu₀_uniq⟩ := existsUnique_isMinOn_primalHuberROF b hα.le hε
  have hu_eq : uStarε = uHat := (hu₀_uniq uStarε hu).trans (hu₀_uniq uHat huHat_min).symm
  exact ⟨hu_eq, hu_eq ▸ hgap_zero⟩

/-- Dual-to-primal quadratic error bound for Dual-Huber-ROF on `dualBall m n α`:
for any `q ∈ dualBall m n α`,
`1 / 2 * ‖(b + divNeumann m n q) - uStarε‖ ^ 2 + ε / (2 * α) * ‖q - qStarε‖ ^ 2 ≤
dualHuberROFObj b α ε q - dualHuberROFObj b α ε qStarε`. -/
theorem half_norm_add_div_sub_le_dualHuberROFObj_sub {m n : ℕ} {b : ImageSpace m n} {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) {uStarε : ImageSpace m n}
    (hu : IsMinOn (primalHuberROF b α ε) Set.univ uStarε) {qStarε : DualFieldSpace m n}
    (hqStar_mem : qStarε ∈ dualBall m n α)
    (hqStar : IsMinOn (dualHuberROFObj b α ε) (dualBall m n α) qStarε)
    {q : DualFieldSpace m n} (hq : q ∈ dualBall m n α) :
    1 / 2 * ‖(b + divNeumann m n q) - uStarε‖ ^ 2 + ε / (2 * α) * ‖q - qStarε‖ ^ 2 ≤
      dualHuberROFObj b α ε q - dualHuberROFObj b α ε qStarε := by
  obtain ⟨hu_eq, _⟩ := dualHuberROF_strong_duality hα hε hu hqStar_mem hqStar
  have hvar : 0 ≤ ⟪dualHuberROFGrad b α ε qStarε, q - qStarε⟫ :=
    (TauCeti.isMinOn_iff_forall_inner_grad_nonneg (convex_dualBall m n α)
      (convexOn_dualHuberROFObj b hα hε) hqStar_mem
      (hasFDerivAt_dualHuberROFObj b α ε qStarε)).1 hqStar q hq
  have hlin : divNeumann m n q + b =
      (divNeumann m n qStarε + b) + ((b + divNeumann m n q) - uStarε) := by
    rw [hu_eq]; abel
  have hsq1 : ‖divNeumann m n q + b‖ ^ 2 =
      ‖divNeumann m n qStarε + b‖ ^ 2 +
        2 * ⟪divNeumann m n qStarε + b, (b + divNeumann m n q) - uStarε⟫ +
        ‖(b + divNeumann m n q) - uStarε‖ ^ 2 := by
    rw [hlin, norm_add_sq_real]
  have hsq2 : ‖q‖ ^ 2 = ‖qStarε‖ ^ 2 + 2 * ⟪qStarε, q - qStarε⟫ + ‖q - qStarε‖ ^ 2 := by
    simpa only [add_sub_cancel] using norm_add_sq_real qStarε (q - qStarε)
  have hin : ⟪dualHuberROFGrad b α ε qStarε, q - qStarε⟫ =
      ⟪divNeumann m n qStarε + b, (b + divNeumann m n q) - uStarε⟫ +
        (ε / α) * ⟪qStarε, q - qStarε⟫ := by
    rw [dualHuberROFGrad_def, inner_add_left, inner_neg_left, real_inner_smul_left,
      hu_eq, show (b + divNeumann m n q) - (b + divNeumann m n qStarε) =
        divNeumann m n (q - qStarε) by rw [map_sub]; abel,
      inner_gradNeumann_eq_neg_inner_divNeumann, neg_neg, real_inner_comm]
  rw [dualHuberROFObj_def, dualHuberROFObj_def, hsq1, hsq2]
  have hmul : ε / (2 * α) * (2 * ⟪qStarε, q - qStarε⟫) = (ε / α) * ⟪qStarε, q - qStarε⟫ := by
    field_simp [hα.ne']
  linarith

end HuberRegularityAndDuality

/-! ### 4. Direct ProxSkip and AProjGD instantiations on Dual-Huber-ROF -/

section DualHuberROFAlgorithms

private lemma dualHuberROF_proxSkip_setup {m n : ℕ} (b : ImageSpace m n) {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) {qStarε : DualFieldSpace m n} (hqStar_mem : qStarε ∈ dualBall m n α)
    (hqStar : IsMinOn (dualHuberROFObj b α ε) (dualBall m n α) qStarε) :
    0 < ε / α ∧ 0 < 8 + ε / α ∧
      IsMinOn (TauCeti.erealCompositeObj (dualHuberROFObj b α ε)
        (TauCeti.erealIndicator (dualBall m n α))) Set.univ qStarε := by
  have hμ : 0 < ε / α := div_pos hε hα
  exact ⟨hμ, by linarith,
    (isCompositeMinimizer_erealIndicator_iff ⟨0, zero_mem_dualBall hα.le⟩).2 ⟨hqStar_mem, hqStar⟩⟩

/-- **ProxSkip linear convergence on Dual-Huber-ROF:**
direct instantiation of `ProxSkipTrajectory.integral_proxSkipLyapunov_le` with `μ = ε / α` and
`L = 8 + ε / α` for any `γ ≤ 2 / (μ + L)`. -/
theorem dualHuberROF_proxSkip_linear_rate {m n : ℕ} {b : ImageSpace m n} {α ε γ p : ℝ}
    (hα : 0 < α) (hε : 0 < ε)
    {Ω₀ : Type*} [mΩ₀ : MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    (R : ProxSkipTrajectory (dualHuberROFGrad b α ε)
      (TauCeti.erealIndicator (dualBall m n α)) γ p μ₀)
    {qStarε : DualFieldSpace m n} (hqStar_mem : qStarε ∈ dualBall m n α)
    (hqStar : IsMinOn (dualHuberROFObj b α ε) (dualBall m n α) qStarε)
    (hγ : γ ≤ 2 / (ε / α + (8 + ε / α))) (k : ℕ) :
    ∫ ω, proxSkipLyapunov γ p qStarε (dualHuberROFGrad b α ε qStarε) (R.x k ω) (R.h k ω) ∂μ₀ ≤
      (max ((1 - γ * (ε / α)) ^ 2) (1 - p ^ 2)) ^ k *
        proxSkipLyapunov γ p qStarε (dualHuberROFGrad b α ε qStarε) R.x₀ R.h₀ := by
  obtain ⟨hμ, hL, hcomp_min⟩ := dualHuberROF_proxSkip_setup b hα hε hqStar_mem hqStar
  exact R.integral_proxSkipLyapunov_le hμ hL (strongConvexOn_dualHuberROFObj b α ε)
    (hasLipschitzGrad_dualHuberROFObj_eight b hα hε) (isProper_erealIndicator_dualBall hα.le)
    (convex_epigraph_erealIndicator_dualBall m n α)
    (lowerSemicontinuous_erealIndicator_dualBall m n α) hcomp_min hγ k

/-- **ProxSkip optimal-probability linear convergence on Dual-Huber-ROF:**
direct instantiation of `ProxSkipTrajectory.integral_proxSkipLyapunov_le_optimal_prob` at
`γ = 1 / (8 + ε / α)` and `p ≥ √((ε / α) / (8 + ε / α))`. -/
theorem dualHuberROF_proxSkip_optimal_prob_rate {m n : ℕ} {b : ImageSpace m n} {α ε γ p : ℝ}
    (hα : 0 < α) (hε : 0 < ε)
    {Ω₀ : Type*} [mΩ₀ : MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    (R : ProxSkipTrajectory (dualHuberROFGrad b α ε)
      (TauCeti.erealIndicator (dualBall m n α)) γ p μ₀)
    {qStarε : DualFieldSpace m n} (hqStar_mem : qStarε ∈ dualBall m n α)
    (hqStar : IsMinOn (dualHuberROFObj b α ε) (dualBall m n α) qStarε)
    (hγ_eq : γ = 1 / (8 + ε / α))
    (hp_opt : Real.sqrt ((ε / α) / (8 + ε / α)) ≤ p) (k : ℕ) :
    ∫ ω, proxSkipLyapunov γ p qStarε (dualHuberROFGrad b α ε qStarε) (R.x k ω) (R.h k ω) ∂μ₀ ≤
      (1 - (ε / α) / (8 + ε / α)) ^ k *
        proxSkipLyapunov γ p qStarε (dualHuberROFGrad b α ε qStarε) R.x₀ R.h₀ := by
  obtain ⟨hμ, hL, hcomp_min⟩ := dualHuberROF_proxSkip_setup b hα hε hqStar_mem hqStar
  exact R.integral_proxSkipLyapunov_le_optimal_prob hμ hL (by linarith)
    (strongConvexOn_dualHuberROFObj b α ε) (hasLipschitzGrad_dualHuberROFObj_eight b hα hε)
    (isProper_erealIndicator_dualBall hα.le) (convex_epigraph_erealIndicator_dualBall m n α)
    (lowerSemicontinuous_erealIndicator_dualBall m n α) hcomp_min hγ_eq hp_opt k

/-- **Almost-sure dual and primal convergence of ProxSkip on Dual-Huber-ROF**:
`R.x k ω → qStarε` and `b + divNeumann m n (R.x k ω) → uStarε` almost surely. -/
theorem dualHuberROF_proxSkip_ae_tendsto {m n : ℕ} {b : ImageSpace m n} {α ε γ p : ℝ}
    (hα : 0 < α) (hε : 0 < ε)
    {Ω₀ : Type*} [mΩ₀ : MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    (R : ProxSkipTrajectory (dualHuberROFGrad b α ε)
      (TauCeti.erealIndicator (dualBall m n α)) γ p μ₀)
    {uStarε : ImageSpace m n} (hu : IsMinOn (primalHuberROF b α ε) Set.univ uStarε)
    {qStarε : DualFieldSpace m n} (hqStar_mem : qStarε ∈ dualBall m n α)
    (hqStar : IsMinOn (dualHuberROFObj b α ε) (dualBall m n α) qStarε)
    (hγ : γ ≤ 2 / (ε / α + (8 + ε / α))) :
    ∀ᵐ ω ∂μ₀, Tendsto (fun k ↦ R.x k ω) atTop (𝓝 qStarε) ∧
      Tendsto (fun k ↦ b + divNeumann m n (R.x k ω)) atTop (𝓝 uStarε) := by
  obtain ⟨hμ, hL, hcomp_min⟩ := dualHuberROF_proxSkip_setup b hα hε hqStar_mem hqStar
  obtain ⟨hu_eq, _⟩ := dualHuberROF_strong_duality hα hε hu hqStar_mem hqStar
  have hae := R.ae_tendsto_x_proxSkip hμ hL (strongConvexOn_dualHuberROFObj b α ε)
    (hasLipschitzGrad_dualHuberROFObj_eight b hα hε) (isProper_erealIndicator_dualBall hα.le)
    (convex_epigraph_erealIndicator_dualBall m n α)
    (lowerSemicontinuous_erealIndicator_dualBall m n α) hcomp_min hγ
  filter_upwards [hae] with ω hω
  exact ⟨hω, hu_eq ▸ ((continuous_const.add (divNeumann m n).continuous).tendsto qStarε).comp hω⟩

/-- **FISTA `O(1 / k^2)` convergence rate on Dual-Huber-ROF:**
for `0 < α`, `0 < ε`, `0 < γ` with `γ * (8 + ε / α) ≤ 1`, and `1 ≤ k`, the FISTA iterate `q_k`
lies in `dualBall m n α` and satisfies
`dualHuberROFObj b α ε q_k - dualHuberROFObj b α ε qStarε ≤
  2 * ‖q₀ - qStarε‖ ^ 2 / (γ * (k + 1) ^ 2)`. -/
theorem dualHuberROF_fista_sub_le_div_sq {m n : ℕ} {b : ImageSpace m n} {α ε γ : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hγ : 0 < γ) (hγL : γ * (8 + ε / α) ≤ 1)
    {uStarε : ImageSpace m n} (hu : IsMinOn (primalHuberROF b α ε) Set.univ uStarε)
    {qStarε : DualFieldSpace m n} (hqStar_mem : qStarε ∈ dualBall m n α)
    (hqStar : IsMinOn (dualHuberROFObj b α ε) (dualBall m n α) qStarε)
    (q₀ : DualFieldSpace m n) {k : ℕ} (hk : 1 ≤ k) :
    let q_k := fistaIterX (dualHuberROFGrad b α ε) (TauCeti.erealIndicator (dualBall m n α)) γ q₀ k
    q_k ∈ dualBall m n α ∧
      dualHuberROFObj b α ε q_k - dualHuberROFObj b α ε qStarε ≤
        2 * ‖q₀ - qStarε‖ ^ 2 / (γ * ((k : ℝ) + 1) ^ 2) ∧
      1 / 2 * ‖(b + divNeumann m n q_k) - uStarε‖ ^ 2 ≤
        dualHuberROFObj b α ε q_k - dualHuberROFObj b α ε qStarε := by
  intro q_k
  have hcomp_min : IsCompositeMinimizer (dualHuberROFObj b α ε)
      (TauCeti.erealIndicator (dualBall m n α)) qStarε :=
    (isCompositeMinimizer_erealIndicator_iff ⟨0, zero_mem_dualBall hα.le⟩).2 ⟨hqStar_mem, hqStar⟩
  have hmem : q_k ∈ dualBall m n α := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk; dsimp only [q_k]
    rw [fistaIterX_succ _ _ hγ.le, pgdStep_def,
      proximalMap_erealIndicator_dualBall_eq_projL2InfBall hα.le (Real.toNNReal_pos.2 hγ)]
    exact mem_dualBall_projL2InfBall hα.le _
  have hrate := fistaIter_sub_le_div_sq (isProper_erealIndicator_dualBall hα.le)
    (lowerSemicontinuous_erealIndicator_dualBall m n α)
    (convex_epigraph_erealIndicator_dualBall m n α) (convexOn_dualHuberROFObj b hα hε)
    (hasLipschitzGrad_dualHuberROFObj_eight b hα hε) hγ hγL hcomp_min q₀ hk
  rw [compositeObj_erealIndicator_eq, compositeObj_erealIndicator_eq] at hrate
  exact ⟨hmem, hrate, (le_add_of_nonneg_right (by positivity)).trans
    (half_norm_add_div_sub_le_dualHuberROFObj_sub hα hε hu hqStar_mem hqStar hmem)⟩

/-- **Strongly convex AProjGD geometric convergence rate `(1 - √(μ / L)) ^ k` on Dual-Huber-ROF:**
with `μ = ε / α` and `L = 8 + ε / α`, the `k`-th AProjGD iterate
`q_k = apgLinearIter (dualHuberROFGrad b α ε) (TauCeti.erealIndicator (dualBall m n α)) L μ q₀ k`
lies in `dualBall m n α` and satisfies linear decay of objective suboptimality, dual squared
distance, and primal reconstruction error. -/
theorem dualHuberROF_apg_linear_rate {m n : ℕ} {b : ImageSpace m n} {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) {uStarε : ImageSpace m n}
    (hu : IsMinOn (primalHuberROF b α ε) Set.univ uStarε) {qStarε : DualFieldSpace m n}
    (hqStar_mem : qStarε ∈ dualBall m n α)
    (hqStar : IsMinOn (dualHuberROFObj b α ε) (dualBall m n α) qStarε)
    (q₀ : DualFieldSpace m n) (k : ℕ) :
    let μ := ε / α
    let L := 8 + ε / α
    let q_k := apgLinearIter (dualHuberROFGrad b α ε)
      (TauCeti.erealIndicator (dualBall m n α)) L μ q₀ k
    q_k ∈ dualBall m n α ∧
      dualHuberROFObj b α ε q_k - dualHuberROFObj b α ε qStarε ≤
        (1 - Real.sqrt (μ / L)) ^ k * (4 * ‖q₀ - qStarε‖ ^ 2) ∧
      ‖q_k - qStarε‖ ^ 2 ≤ (1 - Real.sqrt (μ / L)) ^ k * ((8 / μ) * ‖q₀ - qStarε‖ ^ 2) ∧
      1 / 2 * ‖(b + divNeumann m n q_k) - uStarε‖ ^ 2 ≤
        dualHuberROFObj b α ε q_k - dualHuberROFObj b α ε qStarε := by
  intro μ L q_k
  have hμ : 0 < μ := div_pos hε hα
  have hμL : μ ≤ L := by dsimp [μ, L]; linarith
  have hL : 0 < L := hμ.trans_le hμL
  have hpr := isProper_erealIndicator_dualBall (m := m) (n := n) hα.le
  have hlsc := lowerSemicontinuous_erealIndicator_dualBall m n α
  have hconv := convex_epigraph_erealIndicator_dualBall m n α
  have hsc := strongConvexOn_dualHuberROFObj b α ε
  have hsm := hasLipschitzGrad_dualHuberROFObj_eight b hα hε
  have hcomp_min : IsCompositeMinimizer (dualHuberROFObj b α ε)
      (TauCeti.erealIndicator (dualBall m n α)) qStarε :=
    (isCompositeMinimizer_erealIndicator_iff ⟨0, zero_mem_dualBall hα.le⟩).2 ⟨hqStar_mem, hqStar⟩
  have hmem : q_k ∈ dualBall m n α := by
    have hstep (y : DualFieldSpace m n) : TauCeti.proxGradStep (dualHuberROFGrad b α ε)
        (TauCeti.erealIndicator (dualBall m n α)) (Real.toNNReal L⁻¹) y ∈ dualBall m n α := by
      rw [TauCeti.proxGradStep_def, proximalMap_erealIndicator_dualBall_eq_projL2InfBall hα.le
        (Real.toNNReal_pos.2 (inv_pos.2 hL))]
      exact mem_dualBall_projL2InfBall hα.le _
    cases k with
    | zero => dsimp only [q_k]; rw [apgLinearIter_zero]; exact hstep _
    | succ _ => dsimp only [q_k]; rw [apgLinearIter_succ]; exact hstep _
  have hobj := scApgIter_rate hpr hlsc hconv hμ hμL hsc hsm hcomp_min q₀ k
  have hnorm := norm_apgLinearIter_sub_sq_le hpr hlsc hconv hμ hμL hsc hsm hcomp_min q₀ k
  rw [compositeObj_erealIndicator_eq, compositeObj_erealIndicator_eq] at hobj
  rw [show (L - μ) / 2 = 4 by dsimp [L, μ]; ring] at hobj
  rw [show (L - μ) / μ = 8 / μ by dsimp [L, μ]; ring] at hnorm
  exact ⟨hmem, hobj, hnorm, (le_add_of_nonneg_right (by positivity)).trans
    (half_norm_add_div_sub_le_dualHuberROFObj_sub hα hε hu hqStar_mem hqStar hmem)⟩

end DualHuberROFAlgorithms

/-! ### 5. Section 2.2 paper parameter verification and non-vacuity on `benchmarkImage2x2` -/

section BenchmarkWitness

/-- **Huber-ROF parameter check and non-vacuity witness on `benchmarkImage2x2`:**
for `α = 0.55`, `ε = 0.01`, `μ = ε / α = 1 / 55`,
`L = 8 + ε / α = 441 / 55`, `p = 0.04767`, we verify `√(μ / L) = 1 / 21 ≤ p ≤ 1`,
construct a genuine probability space and `ProxSkipTrajectory` on `benchmarkImage2x2` achieving
both the optimal-probability geometric decay and a.s. primal/dual convergence to non-trivial
minimizers `qStarε ≠ 0` and `uStarε ≠ benchmarkImage2x2`, as well as AProjGD linear convergence. -/
theorem section22_paper_params_optimal_prob :
    let α : ℝ := 0.55
    let ε : ℝ := 0.01
    let μ : ℝ := ε / α
    let L : ℝ := 8 + ε / α
    let p : ℝ := 0.04767
    Real.sqrt (μ / L) = 1 / 21 ∧
      Real.sqrt (μ / L) ≤ p ∧ p ≤ 1 ∧
      ∃ (uStarε : ImageSpace 2 2) (qStarε : DualFieldSpace 2 2),
        IsMinOn (primalHuberROF benchmarkImage2x2 α ε) Set.univ uStarε ∧
        qStarε ∈ dualBall 2 2 α ∧
        IsMinOn (dualHuberROFObj benchmarkImage2x2 α ε) (dualBall 2 2 α) qStarε ∧
        qStarε ≠ 0 ∧ uStarε ≠ benchmarkImage2x2 ∧
        uStarε = benchmarkImage2x2 + divNeumann 2 2 qStarε ∧
        primalHuberROF benchmarkImage2x2 α ε uStarε +
          dualHuberROFObj benchmarkImage2x2 α ε qStarε = ‖benchmarkImage2x2‖ ^ 2 ∧
        (∃ (Ω₀ : Type) (mΩ₀ : MeasurableSpace Ω₀) (μ₀ : @Measure Ω₀ mΩ₀),
          @IsProbabilityMeasure Ω₀ mΩ₀ μ₀ ∧
          ∃ R : @ProxSkipTrajectory (DualFieldSpace 2 2) _ _ _ Ω₀ mΩ₀
              (dualHuberROFGrad benchmarkImage2x2 α ε)
              (TauCeti.erealIndicator (dualBall 2 2 α)) (1 / L) p μ₀,
            R.x₀ = 0 ∧ R.h₀ = 0 ∧
            (∀ k : ℕ,
              ∫ ω, proxSkipLyapunov (1 / L) p qStarε
                  (dualHuberROFGrad benchmarkImage2x2 α ε qStarε) (R.x k ω) (R.h k ω) ∂μ₀ ≤
                (1 - μ / L) ^ k *
                  proxSkipLyapunov (1 / L) p qStarε
                    (dualHuberROFGrad benchmarkImage2x2 α ε qStarε) 0 0) ∧
            (∀ᵐ ω ∂μ₀, Tendsto (fun k ↦ R.x k ω) atTop (𝓝 qStarε) ∧
              Tendsto (fun k ↦ benchmarkImage2x2 + divNeumann 2 2 (R.x k ω))
                atTop (𝓝 uStarε)) ∧
            ∫ ω, (∑ k ∈ Finset.range 5000, if R.θ k ω then (1 : ℝ) else 0) ∂μ₀ =
              (5000 : ℕ) * p) ∧
        (∀ k : ℕ,
          dualHuberROFObj benchmarkImage2x2 α ε
              (apgLinearIter (dualHuberROFGrad benchmarkImage2x2 α ε)
                (TauCeti.erealIndicator (dualBall 2 2 α)) L μ 0 k) -
              dualHuberROFObj benchmarkImage2x2 α ε qStarε ≤
            (1 - Real.sqrt (μ / L)) ^ k * (4 * ‖(0 : DualFieldSpace 2 2) - qStarε‖ ^ 2)) := by
  dsimp only
  let α : ℝ := 0.55; let ε : ℝ := 0.01; let μ : ℝ := ε / α; let L : ℝ := 8 + ε / α
  let p : ℝ := 0.04767
  have hα : 0 < α := by norm_num [α]
  have hε : 0 < ε := by norm_num [ε]
  have hsqrt : Real.sqrt (μ / L) = 1 / 21 := by
    rw [show μ / L = (1 / 21 : ℝ) ^ 2 by norm_num [μ, L, α, ε], Real.sqrt_sq (by norm_num)]
  have hopt_le : Real.sqrt (μ / L) ≤ p := by rw [hsqrt]; norm_num [p]
  have hp_le : p ≤ 1 := by norm_num [p]
  obtain ⟨uStarε, hu_min, -⟩ := existsUnique_isMinOn_primalHuberROF benchmarkImage2x2 hα.le hε
  obtain ⟨qStarε, ⟨hq_mem, hq_min⟩, -⟩ :=
    existsUnique_isMinOn_dualHuberROFObj benchmarkImage2x2 hα hε
  obtain ⟨hu_eq, hgap⟩ := dualHuberROF_strong_duality hα hε hu_min hq_mem hq_min
  have hvar := (TauCeti.isMinOn_iff_forall_inner_grad_nonneg (convex_dualBall 2 2 α)
    (convexOn_dualHuberROFObj benchmarkImage2x2 hα hε) hq_mem
    (hasFDerivAt_dualHuberROFObj benchmarkImage2x2 α ε qStarε)).1 hq_min
  have hq_ne : qStarε ≠ 0 := by
    intro hq0; let g := gradNeumann 2 2 benchmarkImage2x2
    have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 gradNeumann_benchmarkImage2x2_ne_zero
    let q_test : DualFieldSpace 2 2 := (α / ‖g‖) • g
    have hq_test_mem : q_test ∈ dualBall 2 2 α := fun r ↦ by
      have hnorm_g : ‖g‖ ^ 2 = ∑ s : Fin 2 × Fin 2, ‖g s‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
      have hr : ‖g r‖ ≤ ‖g‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
        (hnorm_g ▸ Finset.single_le_sum (fun s _ ↦ sq_nonneg ‖g s‖) (Finset.mem_univ r))
      simp only [q_test, WithLp.ofLp_smul, Pi.smul_apply, norm_smul,
        Real.norm_of_nonneg (div_nonneg hα.le hg_pos.le)]
      calc (α / ‖g‖) * ‖g r‖ ≤ (α / ‖g‖) * ‖g‖ :=
            mul_le_mul_of_nonneg_left hr (div_nonneg hα.le hg_pos.le)
        _ = α := div_mul_cancel₀ _ hg_pos.ne'
    have hv := hvar q_test hq_test_mem
    rw [hq0, sub_zero, dualHuberROFGrad_def, map_zero, zero_add, smul_zero, add_zero] at hv
    simp only [q_test, inner_neg_left, real_inner_smul_right, real_inner_self_eq_norm_sq, g] at hv
    linarith [(by positivity : 0 < (α / ‖g‖) * ‖g‖ ^ 2)]
  have hu_ne : uStarε ≠ benchmarkImage2x2 := by
    intro hu_b
    have hdiv0 : divNeumann 2 2 qStarε = 0 := by
      have hsub : uStarε - benchmarkImage2x2 = divNeumann 2 2 qStarε := by rw [hu_eq]; abel
      rw [hu_b, sub_self] at hsub; exact hsub.symm
    have hv := hvar 0 (zero_mem_dualBall hα.le)
    rw [dualHuberROFGrad_def, hdiv0, zero_add, zero_sub, inner_add_left, inner_neg_left,
      inner_neg_right, real_inner_smul_left, inner_neg_right,
      inner_gradNeumann_eq_neg_inner_divNeumann, hdiv0, inner_zero_right,
      real_inner_self_eq_norm_sq] at hv
    linarith [mul_pos (div_pos hε hα) (sq_pos_of_pos (norm_pos_iff.2 hq_ne))]
  obtain ⟨Ω₀, mΩ₀, μ₀, hprob, R, hRx0, hRh0⟩ := exists_proxSkipTrajectory
    (dualHuberROFGrad benchmarkImage2x2 α ε) (TauCeti.erealIndicator (dualBall 2 2 α))
    (by norm_num [L, α, ε] : 0 < 1 / L) (by norm_num [p] : 0 < p) hp_le
    (0 : DualFieldSpace 2 2) 0
  have hγ_le : 1 / L ≤ 2 / (μ + L) := by
    rw [div_le_div_iff₀ (by norm_num [L, α, ε]) (by norm_num [μ, L, α, ε])]; norm_num [μ, L, α, ε]
  refine ⟨hsqrt, hopt_le, hp_le, uStarε, qStarε, hu_min, hq_mem, hq_min, hq_ne, hu_ne, hu_eq,
    hgap, ⟨Ω₀, mΩ₀, μ₀, hprob, R, hRx0, hRh0, fun k ↦ ?_,
      dualHuberROF_proxSkip_ae_tendsto hα hε R hu_min hq_mem hq_min hγ_le,
      R.expected_proxCalls_eq 5000⟩,
    fun k ↦ (dualHuberROF_apg_linear_rate hα hε hu_min hq_mem hq_min 0 k).2.1⟩
  simpa [hRx0, hRh0] using dualHuberROF_proxSkip_optimal_prob_rate hα hε R hq_mem hq_min rfl
    hopt_le k

end BenchmarkWitness

end ImagingInverse

end

end
