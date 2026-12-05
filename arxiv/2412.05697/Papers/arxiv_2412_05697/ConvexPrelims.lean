module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orizon P. Ferreira, Boris S. Mordukhovich,
   Wilkreffy M. S. Santos, João Carlos O. Souza, "An Inexact Boosted Difference of Convex
   Algorithm for Nondifferentiable Functions", arXiv:2412.05697,
   https://arxiv.org/abs/2412.05697. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.BrondstedRockafellar
public import PaperLib.Analysis.Convex.DirectionalDerivative
public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.FirstOrder.AffineSmoothness
import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Preliminaries from Convex and Variational Analysis

Formalization of Section 2 of *An Inexact Boosted Difference of Convex Algorithm
for Nondifferentiable Functions* (`arXiv:2412.05697`), stated on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers (`EuclideanSpace ℝ (Fin n)`, `StrongConvexOn`, `ConvexOn`,
`Optimization.hilbertSubdiff`, `TauCeti.rightDirDeriv`, `TauCeti.epsSubdifferential`,
`VariationalAnalysis.clarkeDirDeriv`, `VariationalAnalysis.clarkeGradSubdiff`,
`VariationalAnalysis.innerFrechetSubdiff`, and `VariationalAnalysis.innerLimitingSubdiff`).

## Main declarations

- Smoothness and convex subdifferential properties: `descent_lemma_lipschitz_grad`,
  `hilbertSubdiff_nonempty_convex_compact`, `rightDirDeriv_eq_sSup_hilbertSubdiff`,
  `tendsto_slope_rightDirDeriv`, `hilbertSubdiff_seq_bounded_and_cluster`,
  `hilbertSubdiff_eq_singleton_gradient`.
- Strong convexity and constrained minimization: `strongConvexOn_tfae`,
  `strongConvexOn_add_convexOn`, `existsUnique_minOn_of_strongConvexOn`,
  `isMinOn_iff_forall_inner_gradient_nonneg_of_strongConvexOn`,
  `existsUnique_minOn_of_strongConvexOn_diff`.
- Approximate ($\varepsilon$-)subdifferential and nonconvex subdifferentials:
  `mem_epsSubdifferential_inner_coe_iff`, `zero_mem_epsSubdifferential_inner_coe_iff`,
  `epsSubdifferential_inner_nonempty_convex_compact`, `mem_epsSubdifferential_inner_of_tendsto`,
  `clarkeGradSubdiff_eq_hilbertSubdiff_of_convexOn`, `hilbertSubdiff_subset_innerFrechetSubdiff`,
  `mem_innerFrechetSubdiff_coe_iff_liminf`, `mem_innerLimitingSubdiff_coe_iff_seq`.

## Source correspondence

- `\label{def:cssf}`: `StrongConvexOn` (`strongConvexOn_iff_convex`).
- `\label{global_est}`: `descent_lemma_lipschitz_grad`.
- `\label{sub}`: `Optimization.hilbertSubdiff`, `Optimization.mem_hilbertSubdiff_iff`.
- `\label{nonemptiness}`: `hilbertSubdiff_nonempty_convex_compact`,
  `rightDirDeriv_eq_sSup_hilbertSubdiff`, `tendsto_slope_rightDirDeriv`.
- `\label{boundednessofy^k}`: `hilbertSubdiff_seq_bounded_and_cluster`.
- `\label{remark:gradcont}`: `hilbertSubdiff_eq_singleton_gradient`,
  `Optimization.continuous_gradient_of_convexOn`.
- `\label{equistronglyconvex}`: `strongConvexOn_tfae`.
- `\label{lema_soma}`: `strongConvexOn_add_convexOn`.
- `\label{str-conv}`: `existsUnique_minOn_of_strongConvexOn`,
  `isMinOn_iff_forall_inner_gradient_nonneg_of_strongConvexOn`,
  `existsUnique_minOn_of_strongConvexOn_diff`.
- `\label{e-sub}` and Section 2 nonconvex subdifferentials:
  `TauCeti.epsSubdifferential`, `mem_epsSubdifferential_inner_coe_iff`,
  `zero_mem_epsSubdifferential_inner_coe_iff`,
  `epsSubdifferential_inner_nonempty_convex_compact`, `mem_epsSubdifferential_inner_of_tendsto`,
  `VariationalAnalysis.clarkeDirDeriv`, `VariationalAnalysis.clarkeGradSubdiff`,
  `clarkeGradSubdiff_eq_hilbertSubdiff_of_convexOn`, `VariationalAnalysis.innerFrechetSubdiff`,
  `mem_innerFrechetSubdiff_coe_iff_liminf`, `VariationalAnalysis.innerLimitingSubdiff`,
  `mem_innerLimitingSubdiff_coe_iff_seq`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2412_05697

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Descent lemma for globally Lipschitz-gradient functions** (`\eqref{global_est}`):
if `f : E → ℝ` is differentiable and `gradient f` is `L`-Lipschitz on `E`, then
`f (x + λ • d) ≤ f x + λ * ⟪gradient f x, d⟫_ℝ + (L : ℝ) * λ ^ 2 * ‖d‖ ^ 2 / 2` for all
`x, d : E` and all `λ : ℝ`. -/
theorem descent_lemma_lipschitz_grad [CompleteSpace E] {f : E → ℝ} {L : NNReal}
    (hdiff : Differentiable ℝ f) (hlip : LipschitzWith L (gradient f))
    (x d : E) (lam : ℝ) :
    f (x + lam • d) ≤ f x + lam * ⟪gradient f x, d⟫_ℝ +
      (L : ℝ) * lam ^ 2 * ‖d‖ ^ 2 / 2 := by
  have hlipOn : LipschitzOnWith L (gradient f) univ := hlip.lipschitzOnWith
  rcases le_total 0 lam with hlam | hlam
  · have h := Optimization.descent_lemma_of_lipschitzOnWith_gradient convex_univ hlam
      (mem_univ x) (mem_univ _) (fun z _ ↦ hdiff z) hlipOn (d := d)
    linarith
  · have h := Optimization.descent_lemma_of_lipschitzOnWith_gradient convex_univ
      (neg_nonneg.mpr hlam) (mem_univ x) (mem_univ _) (fun z _ ↦ hdiff z) hlipOn (d := -d)
    have hpt : x + (-lam) • (-d) = x + lam • d := by simp [smul_neg, neg_smul]
    rw [hpt, inner_neg_right, norm_neg, neg_sq] at h
    linarith

/-- **Subdifferential singleton at a point of differentiability**:
if `f` is convex on `univ` and differentiable at `xBar`, then
`Optimization.hilbertSubdiff f xBar = {gradient f xBar}`. -/
theorem hilbertSubdiff_eq_singleton_gradient [CompleteSpace E] {f : E → ℝ}
    (hf : ConvexOn ℝ univ f) {xBar : E} (hdiff : DifferentiableAt ℝ f xBar) :
    Optimization.hilbertSubdiff f xBar = {gradient f xBar} := by
  have hepi : Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ p.2} := by
    simpa using convexOn_iff_convex_epigraph.mp hf
  ext y
  rw [mem_singleton_iff]
  constructor
  · intro hy
    have hgrad := TauCeti.gradient_toReal_eq_of_mem_subdifferential hy
      (Eventually.of_forall fun z ↦ EReal.coe_ne_top (f z))
      (by simpa only [EReal.toReal_coe] using hdiff)
    simpa only [EReal.toReal_coe] using hgrad.symm
  · rintro rfl
    have hgrad := TauCeti.gradient_toReal_mem_subdifferential hepi
      (fun z ↦ EReal.coe_ne_bot (f z)) (EReal.coe_ne_top (f xBar))
      (by simpa only [EReal.toReal_coe] using hdiff)
    simpa only [EReal.toReal_coe, Optimization.hilbertSubdiff_def] using hgrad

/-- **Sum of strongly convex and convex functions**:
if `f` is `σ`-strongly convex on `univ` and `fBar` is convex on `univ`, then `f + fBar` is
`σ`-strongly convex on `univ`. -/
theorem strongConvexOn_add_convexOn {f fBar : E → ℝ} {σ : ℝ}
    (hf : StrongConvexOn univ σ f) (hfBar : ConvexOn ℝ univ fBar) :
    StrongConvexOn univ σ (f + fBar) := by
  have hsum := hf.add hfBar.uniformConvexOn_zero
  simpa only [StrongConvexOn, Pi.add_apply, add_zero] using hsum

/-- Membership characterization of `TauCeti.epsSubdifferential (innerₗ E)` for real-valued
functions (`\eqref{e-sub}`). -/
theorem mem_epsSubdifferential_inner_coe_iff {f : E → ℝ} {ε : ℝ} {x y : E} :
    y ∈ TauCeti.epsSubdifferential (innerₗ E) (fun z ↦ (f z : EReal)) ε x ↔
      ∀ z : E, f x + ⟪y, z - x⟫_ℝ - ε ≤ f z := by
  rw [TauCeti.mem_epsSubdifferential_coe_iff]
  refine forall_congr' fun z ↦ ?_
  simp only [innerₗ_apply_apply, real_inner_comm]

/-- Approximate optimality condition (`\eqref{e-sub}`): `0 ∈ ∂_ε f(x)` if and only if
`f x ≤ f z + ε` for all `z : E`. -/
theorem zero_mem_epsSubdifferential_inner_coe_iff {f : E → ℝ} {ε : ℝ} {x : E} :
    (0 : E) ∈ TauCeti.epsSubdifferential (innerₗ E) (fun z ↦ (f z : EReal)) ε x ↔
      ∀ z : E, f x ≤ f z + ε := by
  simp only [mem_epsSubdifferential_inner_coe_iff, inner_zero_left, add_zero, sub_le_iff_le_add]

/-- **Sequential outer semicontinuity of the $\varepsilon$-subdifferential** (Section 2):
for a continuous function `f : E → ℝ`, if `x k → xBar`, `ε k → εBar`, and `w k → wBar` with
`w k ∈ ∂_{ε k} f(x k)`, then `wBar ∈ ∂_{εBar} f(xBar)`. -/
theorem mem_epsSubdifferential_inner_of_tendsto {f : E → ℝ} (hfcont : Continuous f)
    {x : ℕ → E} {xBar : E} (hx : Tendsto x atTop (𝓝 xBar))
    {ε : ℕ → ℝ} {εBar : ℝ} (hε : Tendsto ε atTop (𝓝 εBar))
    {w : ℕ → E} {wBar : E} (hw : Tendsto w atTop (𝓝 wBar))
    (hmem : ∀ k, w k ∈ TauCeti.epsSubdifferential (innerₗ E) (fun z ↦ (f z : EReal)) (ε k) (x k)) :
    wBar ∈ TauCeti.epsSubdifferential (innerₗ E) (fun z ↦ (f z : EReal)) εBar xBar := by
  rw [mem_epsSubdifferential_inner_coe_iff]
  intro z
  have hlim : Tendsto (fun k ↦ f (x k) + ⟪w k, z - x k⟫_ℝ - ε k) atTop
      (𝓝 (f xBar + ⟪wBar, z - xBar⟫_ℝ - εBar)) :=
    ((hfcont.tendsto xBar |>.comp hx).add
      (hw.inner (tendsto_const_nhds.sub hx))).sub hε
  exact le_of_tendsto hlim
    (Eventually.of_forall fun k ↦ mem_epsSubdifferential_inner_coe_iff.mp (hmem k) z)

/-- For a convex function `f : E → ℝ` continuous at `x`, `VariationalAnalysis.clarkeGradSubdiff`
coincides with `Optimization.hilbertSubdiff`. -/
theorem clarkeGradSubdiff_eq_hilbertSubdiff_of_convexOn {f : E → ℝ}
    (hf : ConvexOn ℝ univ f) {x : E} (hcont : ContinuousAt f x) :
    VariationalAnalysis.clarkeGradSubdiff f x = Optimization.hilbertSubdiff f x := by
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hf hcont]
  ext v
  simp [Optimization.mem_hilbertSubdiff_iff]

/-- Every convex subgradient in `Optimization.hilbertSubdiff f x` belongs to
`VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (f z : EReal)) x`. -/
theorem hilbertSubdiff_subset_innerFrechetSubdiff (f : E → ℝ) (x : E) :
    Optimization.hilbertSubdiff f x ⊆
      VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (f z : EReal)) x := by
  intro v hv
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ⟨1, zero_lt_one, fun y _ ↦ ?_⟩⟩
  rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
  have hsub := Optimization.mem_hilbertSubdiff_iff.mp hv y
  have hnn : 0 ≤ ε * ‖y - x‖ := mul_nonneg hε.le (norm_nonneg _)
  linarith

/-- Equivalence between `VariationalAnalysis.innerFrechetSubdiff` and the `liminf` difference
quotient formula in Section 2 of `arXiv:2412.05697`. -/
theorem mem_innerFrechetSubdiff_coe_iff_liminf {f : E → ℝ} {x v : E} :
    v ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (f z : EReal)) x ↔
      (0 : EReal) ≤ Filter.liminf
        (fun y : E ↦ (((f y - f x - ⟪v, y - x⟫_ℝ) / ‖y - x‖ : ℝ) : EReal)) (𝓝[≠] x) := by
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  simp only [ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, EReal.toReal_coe,
    EReal.coe_le_coe_iff, true_and]
  let q : E → EReal := fun y ↦ (((f y - f x - ⟪v, y - x⟫_ℝ) / ‖y - x‖ : ℝ) : EReal)
  constructor
  · intro h
    have hlb : ∀ ε : ℝ, 0 < ε → ((-ε : ℝ) : EReal) ≤ Filter.liminf q (𝓝[≠] x) := by
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := h ε hε
      rw [Filter.liminf_eq]
      refine le_sSup ?_
      rw [mem_ofPred_eq, eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds x hδ] with y hyB hyne
      have hyx : ‖y - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
      have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyne)
      have hineq := hball y hyx
      rw [EReal.coe_le_coe_iff, le_div_iff₀ hpos]
      linarith
    cases hlim : Filter.liminf q (𝓝[≠] x) with
    | bot =>
      have h1 := hlb 1 one_pos
      rw [hlim] at h1
      exact False.elim (EReal.coe_ne_bot _ (le_bot_iff.mp h1))
    | top => exact le_top
    | coe r =>
      rw [EReal.coe_nonneg]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h1 := hlb ε hε
      rw [hlim, EReal.coe_le_coe_iff] at h1
      linarith
  · intro hlim ε hε
    have hlt : ((-ε : ℝ) : EReal) < Filter.liminf q (𝓝[≠] x) :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (neg_lt_zero.mpr hε)) hlim
    have hev := Filter.eventually_lt_of_lt_liminf hlt
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    refine ⟨δ, hδ, fun y hyx ↦ ?_⟩
    rcases eq_or_ne y x with rfl | hne
    · simp
    · have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hdist : dist y x < δ := by rwa [dist_eq_norm]
      have hq := hball hdist hne
      dsimp only [q] at hq
      rw [EReal.coe_lt_coe_iff, lt_div_iff₀ hpos] at hq
      linarith

/-- Sequential characterization of `VariationalAnalysis.innerLimitingSubdiff` for real-valued
functions matching Section 2 (`arXiv:2412.05697`). -/
theorem mem_innerLimitingSubdiff_coe_iff_seq [CompleteSpace E] {f : E → ℝ} {x v : E} :
    v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal)) x ↔
      ∃ (xk vk : ℕ → E),
        (∀ k, vk k ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (f z : EReal)) (xk k)) ∧
        Tendsto xk atTop (𝓝 x) ∧ Tendsto (fun k ↦ f (xk k)) atTop (𝓝 (f x)) ∧
        Tendsto vk atTop (𝓝 v) := by
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq]
  simp only [ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, EReal.toReal_coe,
    true_and]

/-- **Variational inequality characterization of constrained minima** (`\label{str-conv}` part 2):
for a differentiable strongly convex function `f` (modulus `σ ≥ 0`) on a convex set `C`,
`xBar ∈ C` minimizes `f` on `C` iff `0 ≤ ⟪gradient f xBar, x - xBar⟫_ℝ` for all `x ∈ C`. -/
theorem isMinOn_iff_forall_inner_gradient_nonneg_of_strongConvexOn [CompleteSpace E]
    {f : E → ℝ} (hdiff : Differentiable ℝ f) {σ : ℝ} (hσ : 0 ≤ σ)
    (hf : StrongConvexOn univ σ f) {C : Set E} (hCconv : Convex ℝ C) {xBar : E}
    (hxBar : xBar ∈ C) :
    IsMinOn f C xBar ↔ ∀ x ∈ C, 0 ≤ ⟪gradient f xBar, x - xBar⟫_ℝ := by
  constructor
  · intro hmin x hx
    have hline0 : HasDerivAt (fun t : ℝ ↦ xBar + t • (x - xBar)) (x - xBar) 0 := by
      simpa [one_mul] using ((hasDerivAt_id (0 : ℝ)).smul_const (x - xBar)).const_add xBar
    have hf0 : HasFDerivAt f
        (InnerProductSpace.toDual ℝ E (gradient f xBar)) (xBar + (0 : ℝ) • (x - xBar)) := by
      simpa using (hdiff xBar).hasGradientAt.hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ f (xBar + t • (x - xBar)))
        ⟪gradient f xBar, x - xBar⟫_ℝ 0 := by
      have hcomp := hf0.comp_hasDerivAt 0 hline0
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
    have hderiv := (hasDerivWithinAt_iff_tendsto_slope'
      (self_notMem_Ioi (a := (0 : ℝ)))).mp hline.hasDerivWithinAt
    have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] 0,
        0 ≤ slope (fun s : ℝ ↦ f (xBar + s • (x - xBar))) 0 t := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hmem : xBar + t • (x - xBar) ∈ C := by
        have heq : xBar + t • (x - xBar) = (1 - t) • xBar + t • x := by module
        rw [heq]
        exact hCconv hxBar hx (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      rw [slope_def_field, zero_smul, add_zero, sub_zero]
      exact div_nonneg (sub_nonneg.mpr (hmin hmem)) ht.1.le
    exact ge_of_tendsto hderiv hnonneg
  · intro hvar x hx
    have hsc : f xBar + ⟪gradient f xBar, x - xBar⟫_ℝ + σ / 2 * ‖x - xBar‖ ^ 2 ≤ f x := by
      simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm] using
        hf.add_add_le_of_hasFDerivWithinAt (mem_univ xBar) (mem_univ x)
          (hdiff xBar).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
    have hv : 0 ≤ ⟪gradient f xBar, x - xBar⟫_ℝ := hvar x hx
    have hsq : 0 ≤ σ / 2 * ‖x - xBar‖ ^ 2 := by positivity
    exact (le_add_of_nonneg_right (add_nonneg hv hsq)).trans (by linarith [hsc])

end InnerProduct

section FiniteDim

variable {n : ℕ}

/-- **Nonemptiness, convexity, and compactness of the convex subdifferential**: for convex `f :
EuclideanSpace ℝ (Fin n) → ℝ`,
`Optimization.hilbertSubdiff f x` is nonempty, convex, and compact. -/
theorem hilbertSubdiff_nonempty_convex_compact {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ univ f) (x : EuclideanSpace ℝ (Fin n)) :
    (Optimization.hilbertSubdiff f x).Nonempty ∧
      Convex ℝ (Optimization.hilbertSubdiff f x) ∧
      IsCompact (Optimization.hilbertSubdiff f x) := by
  have hepi : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | (f p.1 : EReal) ≤ p.2} := by
    simpa using convexOn_iff_convex_epigraph.mp hf
  have hbot : ∀ z : EuclideanSpace ℝ (Fin n), (f z : EReal) ≠ ⊥ := fun z ↦ EReal.coe_ne_bot (f z)
  have hdom : {z : EuclideanSpace ℝ (Fin n) | (f z : EReal) ≠ ⊤} = univ := by ext z; simp
  refine ⟨?_, Optimization.convex_hilbertSubdiff f x, ?_⟩
  · refine TauCeti.nonempty_subdifferential_of_mem_interior hepi hbot ?_
    rw [hdom, interior_univ]
    exact mem_univ x
  · have hcomp := TauCeti.isCompact_subgradientImage hepi hbot
      (isCompact_singleton (x := x)) (by rw [hdom, interior_univ]; exact subset_univ _)
    have heq : TauCeti.subgradientImage (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (f z : EReal)) {x} = Optimization.hilbertSubdiff f x := by
      ext y; simp [Optimization.hilbertSubdiff_def]
    rwa [heq] at hcomp

/-- **Directional derivative support-function formula**:
for convex `f : EuclideanSpace ℝ (Fin n) → ℝ`, `TauCeti.rightDirDeriv f x d` equals
`sSup {r | ∃ y ∈ Optimization.hilbertSubdiff f x, r = ⟪y, d⟫_ℝ}` and is attained. -/
theorem rightDirDeriv_eq_sSup_hilbertSubdiff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ univ f) (x d : EuclideanSpace ℝ (Fin n)) :
    TauCeti.rightDirDeriv f x d =
        sSup {r : ℝ | ∃ y ∈ Optimization.hilbertSubdiff f x, r = ⟪y, d⟫_ℝ} ∧
      ∃ y ∈ Optimization.hilbertSubdiff f x, TauCeti.rightDirDeriv f x d = ⟪y, d⟫_ℝ := by
  have hcont : ContinuousAt f x := (continuousOn_univ.mp (hf.continuousOn isOpen_univ)).continuousAt
  have hgr := TauCeti.isGreatest_eval_subdifferential_coe hf hcont d
  let Φ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
  have hΦ : ∀ (ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n)),
      ⟪Φ.symm ℓ, w⟫_ℝ = ℓ w := fun ℓ w ↦ by
    simp [Φ]
  have himg : (fun ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ↦ ℓ d) ''
      TauCeti.subdifferential (topDualPairing ℝ (EuclideanSpace ℝ (Fin n))).flip
        (fun z ↦ (f z : EReal)) x =
      {r : ℝ | ∃ y ∈ Optimization.hilbertSubdiff f x, r = ⟪y, d⟫_ℝ} := by
    ext r
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      refine ⟨Φ.symm ℓ, ?_, (hΦ ℓ d).symm⟩
      rw [Optimization.mem_hilbertSubdiff_iff]
      intro z
      rw [hΦ ℓ (z - x)]
      have h := (TauCeti.mem_subdifferential_coe_iff _ f).mp hℓ z
      simpa only [LinearMap.flip_apply, topDualPairing_apply] using h
    · rintro ⟨y, hy, rfl⟩
      refine ⟨Φ y, ?_, by simp [Φ, InnerProductSpace.toDual_apply_apply]⟩
      rw [TauCeti.mem_subdifferential_coe_iff]
      intro z
      have h := Optimization.mem_hilbertSubdiff_iff.mp hy z
      simpa only [LinearMap.flip_apply, topDualPairing_apply, Φ,
        InnerProductSpace.toDual_apply_apply] using h
  rw [himg] at hgr
  refine ⟨hgr.csSup_eq.symm, ?_⟩
  rcases hgr.1 with ⟨y, hy, hyd⟩
  exact ⟨y, hy, hyd⟩

/-- For convex `f : EuclideanSpace ℝ (Fin n) → ℝ`, directional difference quotients converge
as `t → 0⁺` to `TauCeti.rightDirDeriv f x d`. -/
theorem tendsto_slope_rightDirDeriv {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ univ f) (x d : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun t : ℝ ↦ (f (x + t • d) - f x) / t) (𝓝[>] 0)
      (𝓝 (TauCeti.rightDirDeriv f x d)) := by
  simpa only [TauCeti.rightDirDerivOn_univ] using
    TauCeti.tendsto_rightDirDerivOn hf (mem_univ x) ⟨1, zero_lt_one, mem_univ _, mem_univ _⟩

/-- **Local boundedness and sequential graph closedness of the subdifferential**: if `f :
EuclideanSpace ℝ (Fin n) → ℝ` is convex, `x k → xBar`,
and `y k ∈ Optimization.hilbertSubdiff f (x k)`, then `(y k)` is bounded and every accumulation
point belongs to `Optimization.hilbertSubdiff f xBar`. -/
theorem hilbertSubdiff_seq_bounded_and_cluster {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ univ f) {x : ℕ → EuclideanSpace ℝ (Fin n)} {xBar : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto x atTop (𝓝 xBar)) {y : ℕ → EuclideanSpace ℝ (Fin n)}
    (hy : ∀ k, y k ∈ Optimization.hilbertSubdiff f (x k)) :
    Bornology.IsBounded (range y) ∧
      ∀ yBar, MapClusterPt yBar atTop y → yBar ∈ Optimization.hilbertSubdiff f xBar := by
  have hcont : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hepi : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | (f p.1 : EReal) ≤ p.2} := by
    simpa using convexOn_iff_convex_epigraph.mp hf
  have hbot : ∀ z : EuclideanSpace ℝ (Fin n), (f z : EReal) ≠ ⊥ := fun z ↦ EReal.coe_ne_bot (f z)
  have hdom : {z : EuclideanSpace ℝ (Fin n) | (f z : EReal) ≠ ⊤} = univ := by ext z; simp
  have hK : IsCompact (insert xBar (range x)) := hx.isCompact_insert_range
  obtain ⟨R, hR⟩ := TauCeti.exists_norm_le_of_mem_subdifferential hepi hbot hK
    (by rw [hdom, interior_univ]; exact subset_univ _)
  refine ⟨isBounded_iff_forall_norm_le.mpr ⟨R, ?_⟩, fun yBar hyBar ↦ ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact hR (x k) (mem_insert_of_mem _ (mem_range_self k)) (y k) (hy k)
  · obtain ⟨φ, hφmono, hφy⟩ := subseq_tendsto_of_neBot hyBar
    have hφx : Tendsto (x ∘ φ) atTop (𝓝 xBar) := hx.comp hφmono.tendsto_atTop
    rw [Optimization.mem_hilbertSubdiff_iff]
    intro z
    have hlim : Tendsto (fun k ↦ f (x (φ k)) + ⟪y (φ k), z - x (φ k)⟫_ℝ) atTop
        (𝓝 (f xBar + ⟪yBar, z - xBar⟫_ℝ)) :=
      ((hcont.tendsto xBar).comp hφx).add (hφy.inner (tendsto_const_nhds.sub hφx))
    exact le_of_tendsto hlim
      (Eventually.of_forall fun k ↦ Optimization.mem_hilbertSubdiff_iff.mp (hy (φ k)) z)

/-- **Equivalent characterizations of strong convexity**:
for convex `f : EuclideanSpace ℝ (Fin n) → ℝ` and `σ : ℝ`, strong convexity, subgradient
quadratic lower bounds, and strong monotonicity of `Optimization.hilbertSubdiff` are
equivalent. -/
theorem strongConvexOn_tfae {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ univ f)
    (σ : ℝ) :
    [ StrongConvexOn univ σ f,
      ∀ x y : EuclideanSpace ℝ (Fin n), ∀ v ∈ Optimization.hilbertSubdiff f x,
        f x + ⟪v, y - x⟫_ℝ + σ / 2 * ‖y - x‖ ^ 2 ≤ f y,
      ∀ x y : EuclideanSpace ℝ (Fin n), ∀ w ∈ Optimization.hilbertSubdiff f x,
        ∀ v ∈ Optimization.hilbertSubdiff f y,
        σ * ‖y - x‖ ^ 2 ≤ ⟪w - v, x - y⟫_ℝ
    ].TFAE := by
  have hcont : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hlip : ∀ x : EuclideanSpace ℝ (Fin n), VariationalAnalysis.IsLocallyLipschitzAt f x :=
    fun x ↦ VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hf
      hcont.continuousAt
  have hceq : ∀ x : EuclideanSpace ℝ (Fin n),
      VariationalAnalysis.clarkeGradSubdiff f x = Optimization.hilbertSubdiff f x :=
    fun x ↦ clarkeGradSubdiff_eq_hilbertSubdiff_of_convexOn hf hcont.continuousAt
  tfae_have 1 ↔ 2 := by
    rw [VariationalAnalysis.strongConvexOn_univ_iff_isClarkeStronglyConvexOn hlip,
      VariationalAnalysis.isClarkeStronglyConvexOn_iff]
    simp only [mem_univ, forall_true_left, hceq]
  tfae_have 1 ↔ 3 := by
    rw [VariationalAnalysis.strongConvexOn_iff_monotone_clarkeGradSubdiff isOpen_univ convex_univ
      (fun x _ ↦ hlip x)]
    simp only [mem_univ, forall_true_left, hceq, norm_sub_rev]
  tfae_finish

/-- **Unique minimizer of a strongly convex function on a nonempty closed convex set**
(nondifferentiable version extending `\label{str-conv}`): if `f : EuclideanSpace ℝ (Fin n) → ℝ`
is `σ`-strongly convex (`σ > 0`) and `C` is nonempty, closed, and convex, then `f` admits a
unique minimizer `xBar ∈ C`. -/
theorem existsUnique_minOn_of_strongConvexOn {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {σ : ℝ} (hσ : 0 < σ) (hf : StrongConvexOn univ σ f)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCne : C.Nonempty) (hCclosed : IsClosed C)
    (hCconv : Convex ℝ C) :
    ∃! xBar ∈ C, IsMinOn f C xBar := by
  have hfconv : ConvexOn ℝ univ f := hf.convexOn (fun _ ↦ by positivity)
  have hfcont : Continuous f := continuousOn_univ.mp (hfconv.continuousOn isOpen_univ)
  obtain ⟨x₀, hx₀⟩ := hCne
  obtain ⟨v₀, hv₀⟩ := (hilbertSubdiff_nonempty_convex_compact hfconv x₀).1
  have h12 : StrongConvexOn univ σ f ↔
      ∀ x y : EuclideanSpace ℝ (Fin n), ∀ v ∈ Optimization.hilbertSubdiff f x,
        f x + ⟪v, y - x⟫_ℝ + σ / 2 * ‖y - x‖ ^ 2 ≤ f y :=
    (strongConvexOn_tfae hfconv σ).out 1 2
  have hquad : ∀ y, f x₀ + ⟪v₀, y - x₀⟫_ℝ + σ / 2 * ‖y - x₀‖ ^ 2 ≤ f y :=
    fun y ↦ h12.mp hf x₀ y v₀ hv₀
  let R : ℝ := max 1 (2 * ‖v₀‖ / σ + 1)
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let S : Set (EuclideanSpace ℝ (Fin n)) := C ∩ Metric.closedBall x₀ R
  have hScomp : IsCompact S := (isCompact_closedBall x₀ R).inter_left hCclosed
  have hSne : S.Nonempty := ⟨x₀, hx₀, Metric.mem_closedBall_self hRpos.le⟩
  obtain ⟨xBar, hxBarS, hminS⟩ := hScomp.exists_isMinOn hSne hfcont.continuousOn
  have hminC : IsMinOn f C xBar := by
    intro y hy
    by_cases hyB : y ∈ Metric.closedBall x₀ R
    · exact hminS ⟨hy, hyB⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hyB
      have hcs : -‖v₀‖ * ‖y - x₀‖ ≤ ⟪v₀, y - x₀⟫_ℝ := by
        have h := real_inner_le_norm (-v₀) (y - x₀)
        rw [inner_neg_left, norm_neg] at h
        linarith
      have hgt : 2 * ‖v₀‖ / σ < ‖y - x₀‖ :=
        lt_of_le_of_lt ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)) hyB
      have hnorm_pos : 0 < ‖y - x₀‖ := (by positivity : 0 ≤ 2 * ‖v₀‖ / σ).trans_lt hgt
      have h1 : 2 * ‖v₀‖ < ‖y - x₀‖ * σ := (div_lt_iff₀ hσ).mp hgt
      have hquad_lt : ‖v₀‖ * ‖y - x₀‖ < σ / 2 * ‖y - x₀‖ ^ 2 := by nlinarith
      have hbar_le : f xBar ≤ f x₀ := hminS ⟨hx₀, Metric.mem_closedBall_self hRpos.le⟩
      have hquad_pos : f x₀ ≤ f x₀ + ⟪v₀, y - x₀⟫_ℝ + σ / 2 * ‖y - x₀‖ ^ 2 := by
        have h1' : -‖v₀‖ * ‖y - x₀‖ + σ / 2 * ‖y - x₀‖ ^ 2 ≤
            ⟪v₀, y - x₀⟫_ℝ + σ / 2 * ‖y - x₀‖ ^ 2 := add_le_add_left hcs _
        have h2' : 0 ≤ -‖v₀‖ * ‖y - x₀‖ + σ / 2 * ‖y - x₀‖ ^ 2 := by linarith [hquad_lt]
        exact (le_add_of_nonneg_right (h2'.trans h1')).trans_eq (add_assoc _ _ _).symm
      exact hbar_le.trans (hquad_pos.trans (hquad y))
  have hstrictC : StrictConvexOn ℝ C f :=
    ⟨hCconv, fun a _ b _ hab u v hu hv huv ↦
      (hf.strictConvexOn hσ).2 (mem_univ a) (mem_univ b) hab hu hv huv⟩
  refine ⟨xBar, ⟨hxBarS.1, hminC⟩, ?_⟩
  rintro y ⟨hyC, hymin⟩
  exact hstrictC.eq_of_isMinOn hymin hminC hyC hxBarS.1

/-- **Unique minimizer and first-order variational characterization**:
combining `existsUnique_minOn_of_strongConvexOn` with
`isMinOn_iff_forall_inner_gradient_nonneg_of_strongConvexOn` for differentiable strongly convex
functions on closed convex sets. -/
theorem existsUnique_minOn_of_strongConvexOn_diff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hdiff : Differentiable ℝ f) {σ : ℝ} (hσ : 0 < σ) (hf : StrongConvexOn univ σ f)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCne : C.Nonempty) (hCclosed : IsClosed C)
    (hCconv : Convex ℝ C) :
    (∃! xBar ∈ C, IsMinOn f C xBar) ∧
      ∀ xBar ∈ C, (IsMinOn f C xBar ↔ ∀ x ∈ C, 0 ≤ ⟪gradient f xBar, x - xBar⟫_ℝ) :=
  ⟨existsUnique_minOn_of_strongConvexOn hσ hf hCne hCclosed hCconv,
    fun _ hxBar ↦
      isMinOn_iff_forall_inner_gradient_nonneg_of_strongConvexOn hdiff hσ.le hf hCconv hxBar⟩

/-- **Nonemptiness, convexity, and compactness of the $\varepsilon$-subdifferential**
(Section 2): for convex `f : EuclideanSpace ℝ (Fin n) → ℝ`, `x`, and `ε ≥ 0`,
`TauCeti.epsSubdifferential (innerₗ _) (fun z ↦ (f z : EReal)) ε x` is nonempty, convex, and
compact. -/
theorem epsSubdifferential_inner_nonempty_convex_compact {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ univ f) (x : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 ≤ ε) :
    (TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (f z : EReal)) ε x).Nonempty ∧
      Convex ℝ (TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (f z : EReal)) ε x) ∧
      IsCompact (TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (f z : EReal)) ε x) := by
  obtain ⟨⟨y₀, hy₀⟩, _, _⟩ := hilbertSubdiff_nonempty_convex_compact hf x
  have hcont : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn hcont.continuousOn
  let R : ℝ := max 0 (M - f x + ε)
  have hsub_ball : TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (f z : EReal)) ε x ⊆ Metric.closedBall 0 R := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hy0 : y = 0
    · simp [hy0, R]
    · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let z : EuclideanSpace ℝ (Fin n) := x + (1 / ‖y‖) • y
      have hzB : z ∈ Metric.closedBall x 1 := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos (by positivity), one_div, inv_mul_cancel₀ hyn.ne']
      have hfz : f z ≤ M := (abs_le.mp (by simpa only [Real.norm_eq_abs] using hM z hzB)).2
      have hineq := mem_epsSubdifferential_inner_coe_iff.mp hy z
      have hlin : ⟪y, z - x⟫_ℝ = ‖y‖ := by
        simp only [z, add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hyn.ne']
      rw [hlin] at hineq
      exact le_max_of_le_right (by linarith)
  have hcl : IsClosed (TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (f z : EReal)) ε x) :=
    TauCeti.isClosed_epsSubdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun u ↦ by change Continuous (fun v ↦ inner ℝ u v); fun_prop) _ _ _
  refine ⟨⟨y₀, TauCeti.subdifferential_subset_epsSubdifferential (innerₗ _) hε hy₀⟩,
    TauCeti.convex_epsSubdifferential (innerₗ _) _ _ _,
    (isCompact_closedBall 0 R).of_isClosed_subset hcl hsub_ball⟩

end FiniteDim

end Papers.arxiv_2412_05697
