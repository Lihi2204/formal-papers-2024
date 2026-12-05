module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Csaba László, "A proximal-gradient
   inertial algorithm with Tikhonov regularization: strong convergence to the minimal norm
   solution", arXiv:2407.10350, https://arxiv.org/abs/2407.10350. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.StronglyConvexAPG
public import Papers.arxiv_2407_10350.Defs

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Properties of Tikhonov-Regularized Minimizers in Hilbert Spaces

Formalization of Appendix C (`proxgradtikhonovnew1.tex:1096-1137`),
establishing existence, uniqueness, subdifferential optimality, quadratic growth, consecutive-step
stability, strong convergence to the minimal-norm minimizer in general real Hilbert spaces, and
composite objective energy bounds for the Tikhonov-regularized problems
$\min_{x \in \mathcal{H}} \left(f(x) + g(x) + \frac{\varepsilon_k}{2} \|x\|^2\right)$.

## Main declarations

* `Papers.arxiv_2407_10350.existsUnique_tikhonovMinimizer`,
  `Papers.arxiv_2407_10350.tikhonovMinimizer`,
  `Papers.arxiv_2407_10350.tikhonovMinimizer_def`,
  `Papers.arxiv_2407_10350.tikhonovMinimizer_spec`,
  `Papers.arxiv_2407_10350.tikhonovMinimizer_mem_dom`,
  `Papers.arxiv_2407_10350.tikhonovMinimizer_isMinOn`,
  `Papers.arxiv_2407_10350.tikhonovMinimizer_unique`,
  `Papers.arxiv_2407_10350.tikhonovMinimizer_le`,
  `Papers.arxiv_2407_10350.tikhonovMinimizer_ereal_le`: existence, uniqueness, and global
  minimality of the Tikhonov-regularized minimizer $\bar{x}_k$.
* `Papers.arxiv_2407_10350.neg_grad_sub_smul_mem_subdifferential_tikhonovMinimizer`: first-order
  Fermat inclusion `-(\nabla g(\bar{x}_k) + \varepsilon_k \bar{x}_k) \in \partial f(\bar{x}_k)`.
* `Papers.arxiv_2407_10350.tikhonovObj_subgradient_ineq`,
  `Papers.arxiv_2407_10350.half_mul_norm_sub_tikhonovMinimizer_sq_le`: strong-convexity
  subgradient inequality and quadratic growth around $\bar{x}_k$.
* `Papers.arxiv_2407_10350.norm_tikhonovMinimizer_succ_sub_le`: consecutive-step stability
  bound for `‖\bar{x}_{k+1} - \bar{x}_k‖`.
* `Papers.arxiv_2407_10350.norm_tikhonovMinimizer_le_norm_minNormMinimizer`,
  `Papers.arxiv_2407_10350.tendsto_toWeakSpace_tikhonovMinimizer`,
  `Papers.arxiv_2407_10350.tendsto_tikhonovMinimizer_minNormMinimizer`,
  `Papers.arxiv_2407_10350.tendsto_of_div_tikhonovObj_sub_tendsto_zero`: norm bound
  `‖\bar{x}_k‖ ≤ ‖x^*‖` and strong convergence $\bar{x}_k \to x^*$ in general Hilbert spaces.
* `Papers.arxiv_2407_10350.compositeObj_sub_le_tikhonovObj_sub`,
  `Papers.arxiv_2407_10350.compositeObj_sub_minNormMinimizer_le`: upper bounds for the
  unregularized composite objective gap `(f + g)(x) - (f + g)(y)`.

## Source correspondence

* `proxgradtikhonovnew1.tex:1098-1102`: `existsUnique_tikhonovMinimizer`, `tikhonovMinimizer`,
  `tikhonovMinimizer_mem_dom`, `tikhonovMinimizer_isMinOn`,
  `norm_tikhonovMinimizer_le_norm_minNormMinimizer`, `tendsto_tikhonovMinimizer_minNormMinimizer`.
* `\eqref{fontos0}` (`proxgradtikhonovnew1.tex:1104-1107`):
  `neg_grad_sub_smul_mem_subdifferential_tikhonovMinimizer`.
* `\eqref{lfos}` (`proxgradtikhonovnew1.tex:1108-1111`): `norm_tikhonovMinimizer_succ_sub_le`.
* `\eqref{fontos2}` (`proxgradtikhonovnew1.tex:1113-1116`): `tikhonovObj_subgradient_ineq`.
* `\eqref{fontos3}` (`proxgradtikhonovnew1.tex:1118-1120`):
  `half_mul_norm_sub_tikhonovMinimizer_sq_le`.
* `proxgradtikhonovnew1.tex:1122-1125`: `tendsto_of_div_tikhonovObj_sub_tendsto_zero`.
* `\eqref{fontos5}` (`proxgradtikhonovnew1.tex:1127-1136`): `compositeObj_sub_le_tikhonovObj_sub`,
  `compositeObj_sub_minNormMinimizer_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_10350

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Existence, uniqueness, and basic properties of the Tikhonov minimizer -/

section TikhonovExistence

private lemma strongConvexOn_tikhonovSmooth {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {g : H → ℝ} (hg_conv : ConvexOn ℝ Set.univ g) (m : ℝ) :
    StrongConvexOn Set.univ m (fun x ↦ g x + m / 2 * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hg_conv.2 hx hy ha hb hab
  have h2 := (TauCeti.strongConvexOn_half_mul_norm_sq m).2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  linarith

private lemma hasFDerivAt_tikhonovSmooth {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {g : H → ℝ} {gradG : H → H} {L : ℝ}
    (hg_lip : TauCeti.HasLipschitzGrad L g gradG) (m : ℝ) (x : H) :
    HasFDerivAt (fun z ↦ g z + m / 2 * ‖z‖ ^ 2) (innerSL ℝ (gradG x + m • x)) x := by
  have hnorm : HasFDerivAt (fun z : H ↦ m / 2 * ‖z‖ ^ 2) (innerSL ℝ (m • x)) x := by
    have hd := (TauCeti.hasLipschitzGrad_half_norm_sq (E := H).hasFDerivAt x).const_mul m
    have hfun : (fun z : H ↦ m * (‖z‖ ^ 2 / 2)) = (fun z : H ↦ m / 2 * ‖z‖ ^ 2) := by
      ext z
      ring
    have hlin : m • innerSL ℝ (id x) = innerSL ℝ (m • x) := by
      ext v
      simp
    rwa [hfun, hlin] at hd
  have hsum := (hg_lip.hasFDerivAt x).add hnorm
  have hlin_sum : innerSL ℝ (gradG x) + innerSL ℝ (m • x) = innerSL ℝ (gradG x + m • x) := by
    ext v
    simp
  rwa [hlin_sum] at hsum

/-- **Existence and uniqueness of the Tikhonov-regularized minimizer** $\bar{x}_k$ minimizing
$f(x) + g(x) + \frac{\varepsilon_k}{2} \|x\|^2$ over $\mathcal{H}$ when $\varepsilon_k > 0$. -/
theorem existsUnique_tikhonovMinimizer {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H}
    {L : ℝ} (hprob : IsCompositeConvexProblem f g gradG L) {ε : ℕ → ℝ} {k : ℕ}
    (hε : 0 < ε k) :
    ∃! xBar : H, f xBar ≠ ⊤ ∧
      IsMinOn (TauCeti.compositeObj (fun x ↦ g x + ε k / 2 * ‖x‖ ^ 2) f)
        {x | f x ≠ ⊤} xBar := by
  obtain ⟨hf_prop, hf_lsc, hf_conv, hg_conv, hg_lip, _⟩ := hprob
  have hG_sc := strongConvexOn_tikhonovSmooth hg_conv (ε k)
  have hG_cont : Continuous (fun x ↦ g x + ε k / 2 * ‖x‖ ^ 2) :=
    hg_lip.continuous.add (continuous_const.mul (continuous_norm.pow 2))
  exact TauCeti.existsUnique_isMinOn_compositeObj_of_strongConvexOn
    isClosed_univ (Set.subset_univ _) hf_prop hf_lsc hf_conv hε hG_sc
    hG_cont.continuousOn.lowerSemicontinuousOn

/-- The unique minimizer $\bar{x}_k$ of $f(x) + g(x) + \frac{\varepsilon_k}{2} \|x\|^2$ when
one exists (and `0` otherwise). -/
def tikhonovMinimizer {H : Type*} [NormedAddCommGroup H] (g : H → ℝ) (f : H → EReal)
    (ε : ℕ → ℝ) (k : ℕ) : H := by
  classical
  exact if h : ∃ xBar : H, f xBar ≠ ⊤ ∧
      IsMinOn (TauCeti.compositeObj (fun x ↦ g x + ε k / 2 * ‖x‖ ^ 2) f)
        {x | f x ≠ ⊤} xBar then
    h.choose
  else
    0

/-- Definitional unfolding of `tikhonovMinimizer`. -/
theorem tikhonovMinimizer_def {H : Type*} [NormedAddCommGroup H] (g : H → ℝ) (f : H → EReal)
    (ε : ℕ → ℝ) (k : ℕ) :
    tikhonovMinimizer g f ε k =
      @dite H (∃ xBar : H, f xBar ≠ ⊤ ∧
          IsMinOn (TauCeti.compositeObj (fun x ↦ g x + ε k / 2 * ‖x‖ ^ 2) f)
            {x | f x ≠ ⊤} xBar)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by
  classical
  rfl

/-- Combined domain membership and minimality specification of `tikhonovMinimizer`. -/
theorem tikhonovMinimizer_spec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H} {L : ℝ}
    (hprob : IsCompositeConvexProblem f g gradG L) {ε : ℕ → ℝ} {k : ℕ} (hε : 0 < ε k) :
    f (tikhonovMinimizer g f ε k) ≠ ⊤ ∧
      IsMinOn (TauCeti.compositeObj (fun x ↦ g x + ε k / 2 * ‖x‖ ^ 2) f)
        {x | f x ≠ ⊤} (tikhonovMinimizer g f ε k) := by
  classical
  have hex := (existsUnique_tikhonovMinimizer hprob hε).exists
  simp only [tikhonovMinimizer, hex, ↓reduceDIte]
  exact hex.choose_spec

/-- The Tikhonov minimizer $\bar{x}_k$ belongs to the effective domain `{x | f x ≠ ⊤}`. -/
theorem tikhonovMinimizer_mem_dom {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H} {L : ℝ}
    (hprob : IsCompositeConvexProblem f g gradG L) {ε : ℕ → ℝ} {k : ℕ} (hε : 0 < ε k) :
    f (tikhonovMinimizer g f ε k) ≠ ⊤ :=
  (tikhonovMinimizer_spec hprob hε).1

/-- The Tikhonov minimizer $\bar{x}_k$ minimizes `compositeObj (fun x ↦ g x + ε k / 2 * ‖x‖ ^ 2) f`
over `{x | f x ≠ ⊤}`. -/
theorem tikhonovMinimizer_isMinOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H} {L : ℝ}
    (hprob : IsCompositeConvexProblem f g gradG L) {ε : ℕ → ℝ} {k : ℕ} (hε : 0 < ε k) :
    IsMinOn (TauCeti.compositeObj (fun x ↦ g x + ε k / 2 * ‖x‖ ^ 2) f)
      {x | f x ≠ ⊤} (tikhonovMinimizer g f ε k) :=
  (tikhonovMinimizer_spec hprob hε).2

/-- Uniqueness characterization of `tikhonovMinimizer`. -/
theorem tikhonovMinimizer_unique {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H} {L : ℝ}
    (hprob : IsCompositeConvexProblem f g gradG L) {ε : ℕ → ℝ} {k : ℕ} (hε : 0 < ε k)
    {x : H} (hx_dom : f x ≠ ⊤)
    (hx_min : IsMinOn (TauCeti.compositeObj (fun z ↦ g z + ε k / 2 * ‖z‖ ^ 2) f)
      {z | f z ≠ ⊤} x) :
    x = tikhonovMinimizer g f ε k :=
  (existsUnique_tikhonovMinimizer hprob hε).unique ⟨hx_dom, hx_min⟩
    (tikhonovMinimizer_spec hprob hε)

/-- Pointwise real-valued optimality inequality for `tikhonovMinimizer`. -/
theorem tikhonovMinimizer_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H} {L : ℝ}
    (hprob : IsCompositeConvexProblem f g gradG L) {ε : ℕ → ℝ} {k : ℕ} (hε : 0 < ε k)
    {z : H} (hz : f z ≠ ⊤) :
    TauCeti.compositeObj (fun x ↦ g x + ε k / 2 * ‖x‖ ^ 2) f (tikhonovMinimizer g f ε k) ≤
      TauCeti.compositeObj (fun x ↦ g x + ε k / 2 * ‖x‖ ^ 2) f z :=
  isMinOn_iff.1 (tikhonovMinimizer_isMinOn hprob hε) z hz

/-- Extended-real global optimality of `tikhonovMinimizer` on all of `H`. -/
theorem tikhonovMinimizer_ereal_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H} {L : ℝ}
    (hprob : IsCompositeConvexProblem f g gradG L) {ε : ℕ → ℝ} {k : ℕ} (hε : 0 < ε k)
    (z : H) :
    TauCeti.erealCompositeObj (fun x ↦ g x + ε k / 2 * ‖x‖ ^ 2) f (tikhonovMinimizer g f ε k) ≤
      TauCeti.erealCompositeObj (fun x ↦ g x + ε k / 2 * ‖x‖ ^ 2) f z := by
  rcases eq_or_ne (f z) ⊤ with hz_top | hz_top
  · rw [TauCeti.erealCompositeObj_eq_top_iff.2 hz_top]
    exact le_top
  · have hx_dom := tikhonovMinimizer_mem_dom hprob hε
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hprob.1.ne_bot _) hx_dom,
      TauCeti.erealCompositeObj_eq_coe_compositeObj (hprob.1.ne_bot z) hz_top,
      EReal.coe_le_coe_iff]
    exact tikhonovMinimizer_le hprob hε hz_top

end TikhonovExistence

/-! ### First-order optimality, quadratic growth, and step stability -/

section OptimalityAndQuadraticGrowth

/-- **First-order optimality inclusion (`\eqref{fontos0}`, `L1104-1107`)**:
$-(\nabla g(\bar{x}_k) + \varepsilon_k \bar{x}_k) \in \partial f(\bar{x}_k)$. -/
theorem neg_grad_sub_smul_mem_subdifferential_tikhonovMinimizer {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → EReal} {g : H → ℝ} {gradG : H → H} {L : ℝ}
    (hprob : IsCompositeConvexProblem f g gradG L) {ε : ℕ → ℝ} {k : ℕ} (hε : 0 < ε k) :
    -(gradG (tikhonovMinimizer g f ε k) + ε k • tikhonovMinimizer g f ε k) ∈
      TauCeti.subdifferential (innerₗ H) f (tikhonovMinimizer g f ε k) := by
  have hGk_conv : ConvexOn ℝ Set.univ (fun x ↦ g x + ε k / 2 * ‖x‖ ^ 2) :=
    strongConvexOn_zero.1 ((strongConvexOn_tikhonovSmooth hprob.2.2.2.1 (ε k)).mono hε.le)
  exact (TauCeti.neg_mem_subdifferential_iff_forall_erealCompositeObj_le hprob.1 hprob.2.2.1
    hGk_conv (hasFDerivAt_tikhonovSmooth hprob.2.2.2.2.1 (ε k))
    (tikhonovMinimizer g f ε k)).2 (tikhonovMinimizer_ereal_le hprob hε)

/-- **Strong-convexity subgradient inequality (`\eqref{fontos2}`, `L1113-1116`)** for
$F_k(z) = f(z) + g(z) + \frac{\varepsilon_k}{2} \|z\|^2$. -/
theorem tikhonovObj_subgradient_ineq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {g : H → ℝ} {gradG : H → H} {L : ℝ}
    (hprob : IsCompositeConvexProblem f g gradG L) {ε : ℕ → ℝ} {k : ℕ}
    {x y u : H} (hu : u ∈ TauCeti.subdifferential (innerₗ H) f x)
    (hy : f y ≠ ⊤) :
    TauCeti.compositeObj (fun z ↦ g z + ε k / 2 * ‖z‖ ^ 2) f x +
        ⟪u + gradG x + ε k • x, y - x⟫ + ε k / 2 * ‖y - x‖ ^ 2 ≤
      TauCeti.compositeObj (fun z ↦ g z + ε k / 2 * ‖z‖ ^ 2) f y := by
  obtain ⟨_, _, _, hg_conv, hg_lip, _⟩ := hprob
  have hf_sub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hu hy
  rw [innerₗ_apply_apply, real_inner_comm u (y - x)] at hf_sub
  have hg_sub := hg_conv.add_inner_le_of_hasFDerivAt (g := gradG) (hg_lip.hasFDerivAt x) y
  have hquad_eq : ε k / 2 * ‖x‖ ^ 2 + ⟪ε k • x, y - x⟫ + ε k / 2 * ‖y - x‖ ^ 2 =
      ε k / 2 * ‖y‖ ^ 2 := by
    rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq,
      norm_sub_sq_real y x, real_inner_comm y x]
    ring
  have hinner : ⟪u + gradG x + ε k • x, y - x⟫ =
      ⟪u, y - x⟫ + ⟪gradG x, y - x⟫ + ⟪ε k • x, y - x⟫ := by
    rw [inner_add_left, inner_add_left]
  simp only [TauCeti.compositeObj_def]
  linarith

/-- **Quadratic growth around the Tikhonov minimizer (`\eqref{fontos3}`, `L1118-1120`)**:
$\frac{\varepsilon_k}{2} \|x - \bar{x}_k\|^2 \le F_k(x) - F_k(\bar{x}_k)$
for all $x \in \mathrm{dom}(f)$. -/
theorem half_mul_norm_sub_tikhonovMinimizer_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H}
    {L : ℝ} (hprob : IsCompositeConvexProblem f g gradG L) {ε : ℕ → ℝ} {k : ℕ}
    (hε : 0 < ε k) {x : H} (hx : f x ≠ ⊤) :
    ε k / 2 * ‖x - tikhonovMinimizer g f ε k‖ ^ 2 ≤
      TauCeti.compositeObj (fun z ↦ g z + ε k / 2 * ‖z‖ ^ 2) f x -
        TauCeti.compositeObj (fun z ↦ g z + ε k / 2 * ‖z‖ ^ 2) f
          (tikhonovMinimizer g f ε k) := by
  set xBar := tikhonovMinimizer g f ε k
  have hu := neg_grad_sub_smul_mem_subdifferential_tikhonovMinimizer hprob hε
  have hineq := tikhonovObj_subgradient_ineq (ε := ε) (k := k) hprob hu hx
  have hzero : -(gradG xBar + ε k • xBar) + gradG xBar + ε k • xBar = 0 := by abel
  rw [hzero, inner_zero_left, add_zero] at hineq
  linarith

/-- Two-parameter stability bound between Tikhonov minimizers $\bar{x}_m$ and $\bar{x}_n$ when
$0 < \varepsilon_n \le \varepsilon_m$. -/
theorem norm_tikhonovMinimizer_sub_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H}
    {L : ℝ} (hprob : IsCompositeConvexProblem f g gradG L) {ε : ℕ → ℝ} {m n : ℕ}
    (hεn : 0 < ε n) (hε_le : ε n ≤ ε m) :
    ‖tikhonovMinimizer g f ε n - tikhonovMinimizer g f ε m‖ ≤
      min ((ε m - ε n) / ε n * ‖tikhonovMinimizer g f ε m‖)
        ((ε m - ε n) / ε m * ‖tikhonovMinimizer g f ε n‖) := by
  have hεm : 0 < ε m := hεn.trans_le hε_le
  set xm := tikhonovMinimizer g f ε m
  set xn := tikhonovMinimizer g f ε n
  have hxm_dom := tikhonovMinimizer_mem_dom hprob hεm
  have hxn_dom := tikhonovMinimizer_mem_dom hprob hεn
  have hum := neg_grad_sub_smul_mem_subdifferential_tikhonovMinimizer hprob hεm
  have hun := neg_grad_sub_smul_mem_subdifferential_tikhonovMinimizer hprob hεn
  have hsub1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hum hxn_dom
  have hsub2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hun hxm_dom
  rw [innerₗ_apply_apply] at hsub1 hsub2
  have hg_mono : 0 ≤ ⟪gradG xm - gradG xn, xm - xn⟫ := by
    have h1 := hprob.2.2.2.1.add_inner_le_of_hasFDerivAt (hprob.2.2.2.2.1.hasFDerivAt xm) xn
    have h2 := hprob.2.2.2.1.add_inner_le_of_hasFDerivAt (hprob.2.2.2.2.1.hasFDerivAt xn) xm
    rw [show xn - xm = -(xm - xn) by abel, inner_neg_right] at h1
    rw [inner_sub_left]
    linarith
  have hcomb : ⟪ε m • xm - ε n • xn, xm - xn⟫ ≤ 0 := by
    have h1' : ⟪xn - xm, -(gradG xm + ε m • xm)⟫ +
        ⟪xm - xn, -(gradG xn + ε n • xn)⟫ ≤ 0 := by linarith
    have hid : ⟪xn - xm, -(gradG xm + ε m • xm)⟫ +
        ⟪xm - xn, -(gradG xn + ε n • xn)⟫ =
        ⟪gradG xm - gradG xn, xm - xn⟫ + ⟪ε m • xm - ε n • xn, xm - xn⟫ := by
      rw [show xn - xm = -(xm - xn) by abel, inner_neg_left, inner_neg_right, neg_neg,
        real_inner_comm (xm - xn), real_inner_comm (xm - xn), ← inner_add_right,
        ← inner_add_right]
      congr 1
      abel
    rw [hid] at h1'
    linarith
  have hdiff_nonneg : 0 ≤ ε m - ε n := sub_nonneg.2 hε_le
  refine le_min ?_ ?_
  · have hsplit : ε m • xm - ε n • xn = ε n • (xm - xn) + (ε m - ε n) • xm := by module
    rw [hsplit, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hcomb
    have hcs : -(ε m - ε n) * (‖xm‖ * ‖xn - xm‖) ≤ (ε m - ε n) * ⟪xm, xm - xn⟫ := by
      rw [neg_mul, ← mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ hdiff_nonneg
      rw [norm_sub_rev xn xm]
      exact (neg_le_neg (abs_real_inner_le_norm xm (xm - xn))).trans (neg_abs_le _)
    have hquad : ε n * ‖xn - xm‖ ^ 2 ≤ (ε m - ε n) * ‖xm‖ * ‖xn - xm‖ := by
      rw [norm_sub_rev xn xm] at hcs ⊢
      linarith [show (ε m - ε n) * ‖xm‖ * ‖xm - xn‖ =
        (ε m - ε n) * (‖xm‖ * ‖xm - xn‖) by ring]
    rcases eq_or_ne ‖xn - xm‖ 0 with h0 | hne
    · rw [h0]
      positivity
    · have hpos : 0 < ‖xn - xm‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      rw [sq] at hquad
      have h1 : ε n * ‖xn - xm‖ ≤ (ε m - ε n) * ‖xm‖ := by nlinarith
      rwa [div_mul_eq_mul_div, le_div_iff₀' hεn]
  · have hsplit : ε m • xm - ε n • xn = ε m • (xm - xn) + (ε m - ε n) • xn := by module
    rw [hsplit, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hcomb
    have hcs : -(ε m - ε n) * (‖xn‖ * ‖xn - xm‖) ≤ (ε m - ε n) * ⟪xn, xm - xn⟫ := by
      rw [neg_mul, ← mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ hdiff_nonneg
      rw [norm_sub_rev xn xm]
      exact (neg_le_neg (abs_real_inner_le_norm xn (xm - xn))).trans (neg_abs_le _)
    have hquad : ε m * ‖xn - xm‖ ^ 2 ≤ (ε m - ε n) * ‖xn‖ * ‖xn - xm‖ := by
      rw [norm_sub_rev xn xm] at hcs ⊢
      linarith [show (ε m - ε n) * ‖xn‖ * ‖xn - xm‖ =
        (ε m - ε n) * (‖xn‖ * ‖xn - xm‖) by ring]
    rcases eq_or_ne ‖xn - xm‖ 0 with h0 | hne
    · rw [h0]
      positivity
    · have hpos : 0 < ‖xn - xm‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      rw [sq] at hquad
      have h1 : ε m * ‖xn - xm‖ ≤ (ε m - ε n) * ‖xn‖ := by nlinarith
      rwa [div_mul_eq_mul_div, le_div_iff₀' hεm]

/-- **Consecutive-step stability bound (`\eqref{lfos}`, `L1108-1111`)**:
$\|\bar{x}_{k+1} - \bar{x}_k\| \le \min\bigl(
\frac{\varepsilon_k - \varepsilon_{k+1}}{\varepsilon_{k+1}} \|\bar{x}_k\|,
\frac{\varepsilon_k - \varepsilon_{k+1}}{\varepsilon_k} \|\bar{x}_{k+1}\|\bigr)$. -/
theorem norm_tikhonovMinimizer_succ_sub_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H}
    {L : ℝ} (hprob : IsCompositeConvexProblem f g gradG L) {ε : ℕ → ℝ} {k : ℕ}
    (hε_succ : 0 < ε (k + 1)) (hε_anti : ε (k + 1) ≤ ε k) :
    ‖tikhonovMinimizer g f ε (k + 1) - tikhonovMinimizer g f ε k‖ ≤
      min ((ε k - ε (k + 1)) / ε (k + 1) * ‖tikhonovMinimizer g f ε k‖)
        ((ε k - ε (k + 1)) / ε k * ‖tikhonovMinimizer g f ε (k + 1)‖) :=
  norm_tikhonovMinimizer_sub_le hprob hε_succ hε_anti

end OptimalityAndQuadraticGrowth

/-! ### Strong convergence $\bar{x}_k \to x^*$ in general Hilbert spaces and energy bounds -/

section StrongConvergenceAndEnergy

/-- **Norm bound (`L1102`)**: $\|\bar{x}_k\| \le \|x^*\|$ for the minimal-norm minimizer $x^*$. -/
theorem norm_tikhonovMinimizer_le_norm_minNormMinimizer {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H}
    {L : ℝ} (hprob : IsCompositeConvexProblem f g gradG L) {ε : ℕ → ℝ} {k : ℕ}
    (hε : 0 < ε k) {xStar : H} (hxStar : IsMinNormMinimizer g f xStar) :
    ‖tikhonovMinimizer g f ε k‖ ≤ ‖xStar‖ := by
  set xBar := tikhonovMinimizer g f ε k
  have hxBar_dom := tikhonovMinimizer_mem_dom hprob hε
  have hxStar_dom := ne_top_of_mem_argminComposite hprob.1 hxStar.1
  have hmin_comp : TauCeti.compositeObj g f xStar ≤ TauCeti.compositeObj g f xBar := by
    have h1 := mem_argminComposite_iff.1 hxStar.1 xBar
    rwa [TauCeti.erealCompositeObj_eq_coe_compositeObj (hprob.1.ne_bot xStar) hxStar_dom,
      TauCeti.erealCompositeObj_eq_coe_compositeObj (hprob.1.ne_bot xBar) hxBar_dom,
      EReal.coe_le_coe_iff] at h1
  have hmin_tikh := tikhonovMinimizer_le hprob hε hxStar_dom
  simp only [TauCeti.compositeObj_def] at hmin_comp hmin_tikh
  have hsq : ‖xBar‖ ^ 2 ≤ ‖xStar‖ ^ 2 := by
    have hmul : ε k / 2 * ‖xBar‖ ^ 2 ≤ ε k / 2 * ‖xStar‖ ^ 2 := by linarith
    exact le_of_mul_le_mul_left hmul (by positivity)
  nlinarith [norm_nonneg xBar, norm_nonneg xStar]

private lemma lowerSemicontinuous_erealCompositeObj {H : Type*} [TopologicalSpace H]
    {g : H → ℝ} {f : H → EReal} (hf : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f)
    (hg : Continuous g) :
    LowerSemicontinuous (TauCeti.erealCompositeObj g f) := by
  intro x r hr
  rcases eq_or_ne r ⊥ with rfl | hr_bot
  · exact Eventually.of_forall fun y ↦
      bot_lt_iff_ne_bot.2 (TauCeti.erealCompositeObj_ne_bot hf.ne_bot y)
  rcases eq_or_ne r ⊤ with rfl | hr_top
  · exact absurd hr not_top_lt
  have hr_coe : ((r.toReal : ℝ) : EReal) = r := EReal.coe_toReal hr_top hr_bot
  rw [← hr_coe] at hr ⊢
  rw [TauCeti.erealCompositeObj_def] at hr
  have hlt_f : (((r.toReal - g x : ℝ)) : EReal) < f x := by
    rcases eq_or_ne (f x) ⊤ with htop | htop
    · rw [htop]
      exact EReal.coe_lt_top _
    have hbot : f x ≠ ⊥ := hf.ne_bot x
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add] at hr
    have hr' : r.toReal < g x + (f x).toReal := EReal.coe_lt_coe_iff.1 hr
    rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff]
    linarith
  set δ : ℝ := if h : f x = ⊤ then 1 else ((f x).toReal - (r.toReal - g x)) / 2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with htop
    · exact zero_lt_one
    · have hbot : f x ≠ ⊥ := hf.ne_bot x
      rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff] at hlt_f
      linarith
  have hf_ev : ∀ᶠ y in 𝓝 x, (((r.toReal - g x + δ : ℝ)) : EReal) < f y := by
    refine hlsc x _ ?_
    rcases eq_or_ne (f x) ⊤ with htop | htop
    · rw [htop]
      exact EReal.coe_lt_top _
    have hbot : f x ≠ ⊥ := hf.ne_bot x
    rw [← EReal.coe_toReal htop hbot, gt_iff_lt, EReal.coe_lt_coe_iff]
    have hδ_eq : δ = ((f x).toReal - (r.toReal - g x)) / 2 := by
      dsimp only [δ]
      split_ifs with h
      · exact absurd h htop
      · rfl
    rw [hδ_eq]
    rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff] at hlt_f
    linarith
  have hg_ev : ∀ᶠ y in 𝓝 x, g x - δ < g y :=
    hg.continuousAt.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hf_ev, hg_ev] with y hfy hgy
  rw [TauCeti.erealCompositeObj_def]
  rcases eq_or_ne (f y) ⊤ with htop | htop
  · rw [htop, EReal.coe_add_top]
    exact EReal.coe_lt_top _
  have hbot : f y ≠ ⊥ := hf.ne_bot y
  rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff] at hfy
  rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, gt_iff_lt, EReal.coe_lt_coe_iff]
  linarith

private lemma mem_of_tendsto_toWeakSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {s : Set H} (hs_closed : IsClosed s) (hs_conv : Convex ℝ s)
    {w : ℕ → H} {xTil : H} (hw : ∀ᶠ n in atTop, w n ∈ s)
    (htend : Tendsto (fun n ↦ toWeakSpace ℝ H (w n)) atTop (𝓝 (toWeakSpace ℝ H xTil))) :
    xTil ∈ s := by
  have hcl : IsClosed (toWeakSpace ℝ H '' s) := by
    rw [← closure_eq_iff_isClosed, ← hs_conv.toWeakSpace_closure ℝ, hs_closed.closure_eq]
  have hmem : toWeakSpace ℝ H xTil ∈ toWeakSpace ℝ H '' s :=
    hcl.mem_of_tendsto htend (hw.mono fun _ hn ↦ ⟨_, hn, rfl⟩)
  rcases hmem with ⟨y, hy, hy_eq⟩
  exact (toWeakSpace ℝ H).injective hy_eq ▸ hy

private lemma isClosed_erealCompositeObj_sublevel {H : Type*} [TopologicalSpace H]
    {g : H → ℝ} {f : H → EReal} (hf : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f)
    (hg : Continuous g) (c : EReal) :
    IsClosed {w : H | TauCeti.erealCompositeObj g f w ≤ c} :=
  (lowerSemicontinuous_erealCompositeObj hf hlsc hg).isClosed_preimage c

private lemma convex_erealCompositeObj_sublevel {H : Type*} [AddCommGroup H] [Module ℝ H]
    {g : H → ℝ} {f : H → EReal} (hf : TauCeti.IsProper f)
    (hconv_f : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hconv_g : ConvexOn ℝ Set.univ g) (c : ℝ) :
    Convex ℝ {w : H | TauCeti.erealCompositeObj g f w ≤ (c : EReal)} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq] at hx hy ⊢
  have hx_top : f x ≠ ⊤ := fun htop ↦ by
    rw [TauCeti.erealCompositeObj_eq_top_iff.2 htop, top_le_iff] at hx
    exact EReal.coe_ne_top c hx
  have hy_top : f y ≠ ⊤ := fun htop ↦ by
    rw [TauCeti.erealCompositeObj_eq_top_iff.2 htop, top_le_iff] at hy
    exact EReal.coe_ne_top c hy
  have hw_top : f (a • x + b • y) ≠ ⊤ :=
    (TauCeti.convex_setOf_ne_top hconv_f) hx_top hy_top ha hb hab
  rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hf.ne_bot x) hx_top,
    EReal.coe_le_coe_iff] at hx
  rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hf.ne_bot y) hy_top,
    EReal.coe_le_coe_iff] at hy
  rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hf.ne_bot _) hw_top, EReal.coe_le_coe_iff]
  have hcomp := (TauCeti.convexOn_compositeObj hconv_g hconv_f hf.ne_bot).2 hx_top hy_top ha hb hab
  simp only [smul_eq_mul] at hcomp
  have hsum : a * c + b * c = c := by
    rw [← add_mul, hab, one_mul]
  nlinarith

/-- Weak convergence of the Tikhonov minimizers $\bar{x}_k$ to the minimal-norm minimizer $x^*$
in an arbitrary real Hilbert space. -/
theorem tendsto_toWeakSpace_tikhonovMinimizer {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H}
    {L : ℝ} (hprob : IsCompositeConvexProblem f g gradG L) {ε : ℕ → ℝ}
    (hε_pos : ∀ k, 1 ≤ k → 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {xStar : H} (hxStar : IsMinNormMinimizer g f xStar) :
    Tendsto (fun k ↦ toWeakSpace ℝ H (tikhonovMinimizer g f ε k))
      atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  set xBar := tikhonovMinimizer g f ε
  have hball : ∀ k, 1 ≤ k → xBar k ∈ Metric.closedBall (0 : H) ‖xStar‖ := fun k hk ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_tikhonovMinimizer_le_norm_minNormMinimizer hprob (hε_pos k hk) hxStar
  have hcomp_cl : IsCompact (closure (toWeakSpace ℝ H '' Metric.closedBall (0 : H) ‖xStar‖)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (𝕜 := ℝ) (E := H))
      Metric.isBounded_closedBall
  refine (tendsto_add_atTop_iff_nat 1).1 (Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_)
  obtain ⟨xTil, ms, hms_mono, hsub_weak⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp_cl
      (fun n ↦ hball (ns n + 1) (Nat.le_add_left 1 _))
  have hxTil_norm : ‖xTil‖ ≤ ‖xStar‖ := by
    have hmem := mem_of_tendsto_toWeakSpace Metric.isClosed_closedBall
      (convex_closedBall (0 : H) ‖xStar‖)
      (Eventually.of_forall fun n ↦ hball (ns (ms n) + 1) (Nat.le_add_left 1 _))
      hsub_weak
    rwa [Metric.mem_closedBall, dist_zero_right] at hmem
  have hxTil_opt : xTil ∈ argminComposite g f := by
    rw [mem_argminComposite_iff]
    intro z
    rcases eq_or_ne (f z) ⊤ with hz_top | hz_top
    · rw [TauCeti.erealCompositeObj_eq_top_iff.2 hz_top]
      exact le_top
    set c : ℝ := TauCeti.compositeObj g f z
    have hsub_atTop : Tendsto (fun n ↦ ns (ms n) + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp (hns.comp hms_mono.tendsto_atTop)
    have hsub_sublevel : ∀ δ : ℝ, 0 < δ → xTil ∈
        {w : H | TauCeti.erealCompositeObj g f w ≤ ((c + δ : ℝ) : EReal)} := by
      intro δ hδ
      have hev_eps : ∀ᶠ n in atTop, ε (ns (ms n) + 1) / 2 * ‖z‖ ^ 2 < δ := by
        have hlim_z : Tendsto (fun n ↦ ε (ns (ms n) + 1) / 2 * ‖z‖ ^ 2) atTop (𝓝 0) := by
          simpa using ((hε_lim.comp hsub_atTop).div_const 2).mul_const (‖z‖ ^ 2)
        exact hlim_z.eventually (Iio_mem_nhds hδ)
      refine mem_of_tendsto_toWeakSpace
        (isClosed_erealCompositeObj_sublevel hprob.1 hprob.2.1 hprob.2.2.2.2.1.continuous
          ((c + δ : ℝ) : EReal))
        (convex_erealCompositeObj_sublevel hprob.1 hprob.2.2.1 hprob.2.2.2.1 (c + δ))
        ?_ hsub_weak
      filter_upwards [hev_eps] with n hn_eps
      have hk1 : 1 ≤ ns (ms n) + 1 := Nat.le_add_left 1 _
      have hm_dom := tikhonovMinimizer_mem_dom hprob (hε_pos _ hk1)
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hprob.1.ne_bot _) hm_dom,
        EReal.coe_le_coe_iff]
      have hmin := tikhonovMinimizer_le hprob (hε_pos _ hk1) hz_top
      simp only [TauCeti.compositeObj_def] at hmin ⊢
      have hnonneg : 0 ≤ ε (ns (ms n) + 1) / 2 * ‖xBar (ns (ms n) + 1)‖ ^ 2 := by
        have := (hε_pos _ hk1).le
        positivity
      dsimp only [c, TauCeti.compositeObj_def] at hn_eps ⊢
      linarith
    have hxTil_dom : f xTil ≠ ⊤ := fun htop ↦ by
      have h1 := hsub_sublevel 1 zero_lt_one
      change TauCeti.erealCompositeObj g f xTil ≤ ((c + 1 : ℝ) : EReal) at h1
      rw [TauCeti.erealCompositeObj_eq_top_iff.2 htop, top_le_iff] at h1
      exact EReal.coe_ne_top _ h1
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hprob.1.ne_bot xTil) hxTil_dom,
      TauCeti.erealCompositeObj_eq_coe_compositeObj (hprob.1.ne_bot z) hz_top,
      EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hmem := hsub_sublevel δ hδ
    change TauCeti.erealCompositeObj g f xTil ≤ ((c + δ : ℝ) : EReal) at hmem
    rwa [TauCeti.erealCompositeObj_eq_coe_compositeObj (hprob.1.ne_bot xTil) hxTil_dom,
      EReal.coe_le_coe_iff] at hmem
  have hxTil_minNorm : IsMinNormMinimizer g f xTil :=
    ⟨hxTil_opt, fun z hz ↦ hxTil_norm.trans (hxStar.2 z hz)⟩
  have hxTil_eq : xTil = xStar :=
    (minNormMinimizer_unique hprob hxTil_minNorm).trans
      (minNormMinimizer_unique hprob hxStar).symm
  exact ⟨ms, hxTil_eq ▸ hsub_weak⟩

/-- **Strong convergence of the Tikhonov minimizers (`L1102`)**:
In any real Hilbert space $\mathcal{H}$, $\lim_{k \to +\infty} \bar{x}_k = x^*$ strongly in norm
whenever $\varepsilon_k > 0$ for $k \ge 1$ and $\varepsilon_k \to 0$. -/
theorem tendsto_tikhonovMinimizer_minNormMinimizer {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H}
    {L : ℝ} (hprob : IsCompositeConvexProblem f g gradG L) {ε : ℕ → ℝ}
    (hε_pos : ∀ k, 1 ≤ k → 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {xStar : H} (hxStar : IsMinNormMinimizer g f xStar) :
    Tendsto (tikhonovMinimizer g f ε) atTop (𝓝 xStar) := by
  set xBar := tikhonovMinimizer g f ε
  have hweak := tendsto_toWeakSpace_tikhonovMinimizer hprob hε_pos hε_lim hxStar
  set φStar : StrongDual ℝ H := InnerProductSpace.toDual ℝ H xStar
  have heval_cont : Continuous (fun w : WeakSpace ℝ H ↦ (topDualPairing ℝ H).flip w φStar) :=
    WeakBilin.eval_continuous (topDualPairing ℝ H).flip φStar
  have hinner_lim : Tendsto (fun k ↦ ⟪xStar, xBar k⟫) atTop (𝓝 ⟪xStar, xStar⟫) := by
    have hcomp := (heval_cont.tendsto (toWeakSpace ℝ H xStar)).comp hweak
    exact hcomp
  have hbound_lim : Tendsto (fun k ↦ 2 * (⟪xStar, xStar⟫ - ⟪xStar, xBar k⟫)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := ⟪xStar, xStar⟫)).sub hinner_lim).const_mul (2 : ℝ)
  have hsq_lim : Tendsto (fun k ↦ ‖xBar k - xStar‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
      (Eventually.of_forall fun k ↦ sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hnorm_le := norm_tikhonovMinimizer_le_norm_minNormMinimizer hprob (hε_pos k hk) hxStar
    have hnorm_sq_le : ‖xBar k‖ ^ 2 ≤ ‖xStar‖ ^ 2 := by
      nlinarith [norm_nonneg (xBar k), norm_nonneg xStar]
    have hexp : ‖xBar k - xStar‖ ^ 2 = ‖xBar k‖ ^ 2 - 2 * ⟪xBar k, xStar⟫ + ‖xStar‖ ^ 2 :=
      norm_sub_sq_real (xBar k) xStar
    have hcomm : ⟪xBar k, xStar⟫ = ⟪xStar, xBar k⟫ := real_inner_comm _ _
    have hself : ⟪xStar, xStar⟫ = ‖xStar‖ ^ 2 := real_inner_self_eq_norm_sq xStar
    linarith
  have hnorm_lim : Tendsto (fun k ↦ ‖xBar k - xStar‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.2 hnorm_lim

/-- **Strong convergence criterion via Tikhonov energy gap (`L1122-1125`)**:
if $(F_k(x_k) - F_k(\bar{x}_k)) / \varepsilon_k \to 0$,
then $x_k \to x^*$ strongly in $\mathcal{H}$. -/
theorem tendsto_of_div_tikhonovObj_sub_tendsto_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H}
    {L : ℝ} (hprob : IsCompositeConvexProblem f g gradG L) {ε : ℕ → ℝ}
    (hε_pos : ∀ k, 1 ≤ k → 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {xStar : H} (hxStar : IsMinNormMinimizer g f xStar) {x : ℕ → H}
    (hx_dom : ∀ᶠ k in atTop, f (x k) ≠ ⊤)
    (hgap : Tendsto (fun k ↦
        (TauCeti.compositeObj (fun z ↦ g z + ε k / 2 * ‖z‖ ^ 2) f (x k) -
          TauCeti.compositeObj (fun z ↦ g z + ε k / 2 * ‖z‖ ^ 2) f
            (tikhonovMinimizer g f ε k)) / ε k)
      atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 xStar) := by
  set xBar := tikhonovMinimizer g f ε
  have hdiff_lim : Tendsto (fun k ↦ x k - xBar k) atTop (𝓝 0) := by
    have hbound_lim : Tendsto (fun k ↦ 2 *
        ((TauCeti.compositeObj (fun z ↦ g z + ε k / 2 * ‖z‖ ^ 2) f (x k) -
          TauCeti.compositeObj (fun z ↦ g z + ε k / 2 * ‖z‖ ^ 2) f (xBar k)) / ε k))
        atTop (𝓝 0) := by
      simpa using hgap.const_mul (2 : ℝ)
    have hsq_lim : Tendsto (fun k ↦ ‖x k - xBar k‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
        (Eventually.of_forall fun k ↦ sq_nonneg _) ?_
      filter_upwards [eventually_ge_atTop 1, hx_dom] with k hk hxk
      have hqg := half_mul_norm_sub_tikhonovMinimizer_sq_le hprob (hε_pos k hk) hxk
      have hεk_pos : 0 < ε k := hε_pos k hk
      have hmul := mul_le_mul_of_nonneg_left hqg (by positivity : 0 ≤ 2 / ε k)
      have hε_ne : ε k ≠ 0 := hεk_pos.ne'
      have h1 : 2 / ε k * (ε k / 2 * ‖x k - xBar k‖ ^ 2) = ‖x k - xBar k‖ ^ 2 := by
        field_simp
      have h2 : 2 / ε k *
          (TauCeti.compositeObj (fun z ↦ g z + ε k / 2 * ‖z‖ ^ 2) f (x k) -
            TauCeti.compositeObj (fun z ↦ g z + ε k / 2 * ‖z‖ ^ 2) f (xBar k)) =
          2 * ((TauCeti.compositeObj (fun z ↦ g z + ε k / 2 * ‖z‖ ^ 2) f (x k) -
            TauCeti.compositeObj (fun z ↦ g z + ε k / 2 * ‖z‖ ^ 2) f (xBar k)) / ε k) := by
        ring
      linarith
    have hnorm_lim : Tendsto (fun k ↦ ‖x k - xBar k‖) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
    exact tendsto_iff_norm_sub_tendsto_zero.2 (by simpa using hnorm_lim)
  have hadd := hdiff_lim.add (tendsto_tikhonovMinimizer_minNormMinimizer hprob hε_pos hε_lim hxStar)
  simpa [xBar] using hadd

/-- **Composite objective gap upper bound (`\eqref{fontos5}`, `L1127-1131`)**:
$(f + g)(x) - (f + g)(y) \le F_k(x) - F_k(\bar{x}_k) + \frac{\varepsilon_k}{2} \|y\|^2$. -/
theorem compositeObj_sub_le_tikhonovObj_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H}
    {L : ℝ} (hprob : IsCompositeConvexProblem f g gradG L) {ε : ℕ → ℝ} {k : ℕ}
    (hε : 0 < ε k) {x y : H} (hy : f y ≠ ⊤) :
    TauCeti.compositeObj g f x - TauCeti.compositeObj g f y ≤
      TauCeti.compositeObj (fun z ↦ g z + ε k / 2 * ‖z‖ ^ 2) f x -
        TauCeti.compositeObj (fun z ↦ g z + ε k / 2 * ‖z‖ ^ 2) f
          (tikhonovMinimizer g f ε k) + ε k / 2 * ‖y‖ ^ 2 := by
  have hmin := tikhonovMinimizer_le hprob hε hy
  simp only [TauCeti.compositeObj_def] at hmin ⊢
  have hnonneg : 0 ≤ ε k / 2 * ‖x‖ ^ 2 := by
    have := hε.le
    positivity
  linarith

/-- **Suboptimality upper bound relative to the minimal-norm minimizer (`L1135`)**:
$(f + g)(x) - (f + g)(x^*) \le F_k(x) - F_k(\bar{x}_k) + \frac{\varepsilon_k}{2} \|x^*\|^2$. -/
theorem compositeObj_sub_minNormMinimizer_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H}
    {L : ℝ} (hprob : IsCompositeConvexProblem f g gradG L) {ε : ℕ → ℝ} {k : ℕ}
    (hε : 0 < ε k) {x xStar : H} (hxStar : IsMinNormMinimizer g f xStar) :
    TauCeti.compositeObj g f x - TauCeti.compositeObj g f xStar ≤
      TauCeti.compositeObj (fun z ↦ g z + ε k / 2 * ‖z‖ ^ 2) f x -
        TauCeti.compositeObj (fun z ↦ g z + ε k / 2 * ‖z‖ ^ 2) f
          (tikhonovMinimizer g f ε k) + ε k / 2 * ‖xStar‖ ^ 2 :=
  compositeObj_sub_le_tikhonovObj_sub hprob hε (ne_top_of_mem_argminComposite hprob.1 hxStar.1)

end StrongConvergenceAndEnergy

end

end Papers.arxiv_2407_10350
