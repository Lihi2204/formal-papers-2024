module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Alkousa, Fedor Stonyakin,
   Alexander Gasnikov, Asmaa Abdo, Mohammad Alcheikh, "Higher Degree Inexact Model for
   Optimization problems", arXiv:2405.16140, https://arxiv.org/abs/2405.16140. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Order.SaddlePoint
public import Papers.arxiv_2405_16140.MirrorProxVI

import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Higher-Degree Inexact $(\delta, L, q)$-Models for Saddle-Point Problems

Formalizes convex-concave saddle-point problems on Euclidean product spaces, the smooth
saddle-point VI operator, $(\delta, L, q)$-models for saddle-point problems, VI reductions, a
counterexample, and repaired $O(1/N + \delta / N^{q/2})$ primal-dual Mirror-Prox gap
bounds for `arXiv:2405.16140v3` under standard Lean axioms.

## Main declarations
- `isSaddlePointOn_iff_forall_le`, `withLp_two_prod_norm`, `withLp_two_prod_norm_sq`,
  `withLp_two_prod_inner`, `prodConstraint`, `convex_prodConstraint`, `isCompact_prodConstraint`,
  `nonempty_prodConstraint`, `mirrorProxAvg_fst`, `mirrorProxAvg_snd`.
- `saddleOperator`, `saddleOperator_first_order_le`, `saddleOperator_isMonotoneOperatorOn`,
  `isSaddlePointOn_of_isVariationalInequalitySol`.
- `saddleBifun`, `convexOn_saddleBifun`, `IsSaddleInexactModelOn`,
  `IsSaddleInexactModelOn.isVIInexactModelOn_self`, `IsSaddleInexactModelOn.to_viModel`.
- `counterexample_saddle_theorem_literal`, `saddle_mirrorProxAvg_mem`,
  `saddle_mirrorProx_gap_le`, `saddle_mirrorProx_sSup_sub_sInf_le`,
  `exists_saddle_mirrorProx_bilinear_witness`.

## Source correspondence
Section 8 (`\label{Sect:SPP}`, `\eqref{eq31}`, `\eqref{SPP_problem}`, `\eqref{operator_spp}`,
`\label{DefSaddleModel}`, `\eqref{eq33}`, `\eqref{eq36}`, `\eqref{eq37}`) of
`main_arxiv.tex` (`arXiv:2405.16140v3`).

## Formalization notes
1. Convexity of $u \mapsto f(u, v)$ on $Q_1$ and concavity of $v \mapsto f(u, v)$ on $Q_2$
   (Section 8) are needed for the ergodic Jensen step from Eq. (8.5) to Eq. (8.6).
2. Initial step bound $L_0 \le 2\widehat{L}$ ($L_0 \le 2L$ when $\delta = 0$) ensures
   $L_{k+1} \le 2\widehat{L}$ and $S_N \ge N / (2\widehat{L})$ from step $k = 0$.
3. Paralleling Section 7, unreduced $\delta \|x - y\|^q$ slack in Definition 8.1, Eq. (8.4) at
   $q > 0$ does not decay as $N^{-q/2}$ (`counterexample_saddle_theorem_literal`); under reduced
   tolerance $\widehat{\delta}(\rho^*)$ in Eq. (8.4) and `MirrorProxExitCond` (in particular zero
   slack in Eq. (8.4), as for smooth/Hölder saddle operators), Algorithm 4 achieves Theorem 8.2,
   Eq. (8.6) (`saddle_mirrorProx_gap_le`, `saddle_mirrorProx_sSup_sub_sInf_le`).
-/

public section
noncomputable section

namespace Papers.arxiv_2405_16140

open Set Filter Topology BigOperators
open scoped InnerProductSpace

/-! ### 1. Saddle-point formulation, product Euclidean norm, and smooth saddle operator -/

/-- For feasible $(u_*, v_*) \in Q_1 \times Q_2$, `IsSaddlePointOn Q₁ Q₂ f uStar vStar` holds iff
$f(u_*, v) \le f(u_*, v_*) \le f(u, v_*)$ for all $u \in Q_1$ and $v \in Q_2$. -/
theorem isSaddlePointOn_iff_forall_le {E₁ E₂ β : Type*} [Preorder β] {Q₁ : Set E₁} {Q₂ : Set E₂}
    {f : E₁ → E₂ → β} {uStar : E₁} {vStar : E₂} (huStar : uStar ∈ Q₁) (hvStar : vStar ∈ Q₂) :
    IsSaddlePointOn Q₁ Q₂ f uStar vStar ↔
      ∀ u ∈ Q₁, ∀ v ∈ Q₂, f uStar v ≤ f uStar vStar ∧ f uStar vStar ≤ f u vStar :=
  ⟨fun h u hu v hv ↦ ⟨h uStar huStar v hv, h u hu vStar hvStar⟩,
    fun h u hu v hv ↦ (h u hu v hv).1.trans (h u hu v hv).2⟩

/-- Euclidean $\ell_2$ norm $\|x\| = \sqrt{\|x_1\|^2 + \|x_2\|^2}$ on `WithLp 2 (E₁ × E₂)`. -/
theorem withLp_two_prod_norm {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] (x : WithLp 2 (E₁ × E₂)) :
    ‖x‖ = Real.sqrt (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2) :=
  WithLp.prod_norm_eq_of_L2 x

/-- Squared $\ell_2$ norm $\|x\|^2 = \|x_1\|^2 + \|x_2\|^2$ on `WithLp 2 (E₁ × E₂)`. -/
theorem withLp_two_prod_norm_sq {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] (x : WithLp 2 (E₁ × E₂)) :
    ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_eq_of_L2, Real.sq_sqrt (by positivity)]

/-- Inner-product decomposition on `WithLp 2 (E₁ × E₂)`. -/
theorem withLp_two_prod_inner {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] (x y : WithLp 2 (E₁ × E₂)) :
    ⟪x, y⟫_ℝ = ⟪x.fst, y.fst⟫_ℝ + ⟪x.snd, y.snd⟫_ℝ := by
  rw [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.ofLp_snd]

/-- Product constraint set $Q = Q_1 \times Q_2 \subseteq \mathrm{WithLp}\ 2\ (E_1 \times E_2)$. -/
def prodConstraint {E₁ E₂ : Type*} (Q₁ : Set E₁) (Q₂ : Set E₂) : Set (WithLp 2 (E₁ × E₂)) :=
  {x | x.fst ∈ Q₁ ∧ x.snd ∈ Q₂}
theorem prodConstraint_def {E₁ E₂ : Type*} (Q₁ : Set E₁) (Q₂ : Set E₂) :
    prodConstraint Q₁ Q₂ = {x | x.fst ∈ Q₁ ∧ x.snd ∈ Q₂} := by rfl
@[simp, grind =] theorem mem_prodConstraint_iff {E₁ E₂ : Type*} {Q₁ : Set E₁} {Q₂ : Set E₂}
    {x : WithLp 2 (E₁ × E₂)} : x ∈ prodConstraint Q₁ Q₂ ↔ x.fst ∈ Q₁ ∧ x.snd ∈ Q₂ := by rfl

/-- Convexity of `prodConstraint Q₁ Q₂` when $Q_1$ and $Q_2$ are convex. -/
theorem convex_prodConstraint {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] {Q₁ : Set E₁} {Q₂ : Set E₂}
    (hQ₁ : Convex ℝ Q₁) (hQ₂ : Convex ℝ Q₂) : Convex ℝ (prodConstraint Q₁ Q₂) :=
  fun _ hx _ hy _ _ ha hb hab ↦ ⟨by
    rw [WithLp.add_fst, WithLp.smul_fst, WithLp.smul_fst]; exact hQ₁ hx.1 hy.1 ha hb hab, by
    rw [WithLp.add_snd, WithLp.smul_snd, WithLp.smul_snd]; exact hQ₂ hx.2 hy.2 ha hb hab⟩

/-- Compactness of `prodConstraint Q₁ Q₂` when $Q_1$ and $Q_2$ are compact. -/
theorem isCompact_prodConstraint {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    {Q₁ : Set E₁} {Q₂ : Set E₂} (hQ₁ : IsCompact Q₁) (hQ₂ : IsCompact Q₂) :
    IsCompact (prodConstraint Q₁ Q₂) := by
  have heq : prodConstraint Q₁ Q₂ = (WithLp.homeomorphProd 2 E₁ E₂).symm '' (Q₁ ×ˢ Q₂) := by
    ext x; exact ⟨fun hx ↦ ⟨(x.fst, x.snd), hx, rfl⟩, by rintro ⟨⟨u, v⟩, huv, rfl⟩; exact huv⟩
  rw [heq]; exact (hQ₁.prod hQ₂).image (WithLp.homeomorphProd 2 E₁ E₂).symm.continuous

/-- Nonemptiness of `prodConstraint Q₁ Q₂` when $Q_1$ and $Q_2$ are nonempty. -/
theorem nonempty_prodConstraint {E₁ E₂ : Type*} {Q₁ : Set E₁} {Q₂ : Set E₂}
    (hQ₁ : Q₁.Nonempty) (hQ₂ : Q₂.Nonempty) : (prodConstraint Q₁ Q₂).Nonempty :=
  let ⟨u, hu⟩ := hQ₁; let ⟨v, hv⟩ := hQ₂; ⟨WithLp.toLp 2 (u, v), hu, hv⟩

/-- First-coordinate projection of `mirrorProxAvg` on `WithLp 2 (E₁ × E₂)`. -/
theorem mirrorProxAvg_fst {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂]
    [Module ℝ E₂] (N : ℕ) (w : ℕ → WithLp 2 (E₁ × E₂)) (Lseq : ℕ → ℝ) :
    (mirrorProxAvg N w Lseq).fst = mirrorProxAvg N (fun k ↦ (w k).fst) Lseq := by
  change WithLp.fstₗ 2 ℝ E₁ E₂ (mirrorProxAvg N w Lseq) = _
  rw [mirrorProxAvg_def, mirrorProxAvg_def, map_smul, map_sum]; rfl

/-- Second-coordinate projection of `mirrorProxAvg` on `WithLp 2 (E₁ × E₂)`. -/
theorem mirrorProxAvg_snd {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂]
    [Module ℝ E₂] (N : ℕ) (w : ℕ → WithLp 2 (E₁ × E₂)) (Lseq : ℕ → ℝ) :
    (mirrorProxAvg N w Lseq).snd = mirrorProxAvg N (fun k ↦ (w k).snd) Lseq := by
  change WithLp.sndₗ 2 ℝ E₁ E₂ (mirrorProxAvg N w Lseq) = _
  rw [mirrorProxAvg_def, mirrorProxAvg_def, map_smul, map_sum]; rfl

/-- Saddle-point VI operator $G(x) = (g_u(u_x, v_x), -g_v(u_x, v_x))$ on `WithLp 2 (E₁ × E₂)`. -/
def saddleOperator {E₁ E₂ : Type*} [Neg E₂] (gu : E₁ → E₂ → E₁) (gv : E₁ → E₂ → E₂)
    (x : WithLp 2 (E₁ × E₂)) : WithLp 2 (E₁ × E₂) :=
  WithLp.toLp 2 (gu x.fst x.snd, -gv x.fst x.snd)
theorem saddleOperator_def {E₁ E₂ : Type*} [Neg E₂] (gu : E₁ → E₂ → E₁) (gv : E₁ → E₂ → E₂)
    (x : WithLp 2 (E₁ × E₂)) :
    saddleOperator gu gv x = WithLp.toLp 2 (gu x.fst x.snd, -gv x.fst x.snd) := by rfl
@[simp, grind =] theorem saddleOperator_fst {E₁ E₂ : Type*} [Neg E₂] (gu : E₁ → E₂ → E₁)
    (gv : E₁ → E₂ → E₂) (x : WithLp 2 (E₁ × E₂)) :
    (saddleOperator gu gv x).fst = gu x.fst x.snd := by rfl
@[simp, grind =] theorem saddleOperator_snd {E₁ E₂ : Type*} [Neg E₂] (gu : E₁ → E₂ → E₁)
    (gv : E₁ → E₂ → E₂) (x : WithLp 2 (E₁ × E₂)) :
    (saddleOperator gu gv x).snd = -gv x.fst x.snd := by rfl

section SaddleOperator
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- First-order convex-concave saddle inequality: if $f$ is convex in $u$ on $Q_1$ and concave in
$v$ on $Q_2$ with partial within-set Fréchet gradients $g_u, g_v$, then
$f(u_y, v_x) - f(u_x, v_y) \le -\langle G(y), x - y \rangle$ for all $x, y \in Q_1 \times Q_2$. -/
theorem saddleOperator_first_order_le {Q₁ : Set E₁} {Q₂ : Set E₂} {f : E₁ → E₂ → ℝ}
    {gu : E₁ → E₂ → E₁} {gv : E₁ → E₂ → E₂} (hf_conv : ∀ v ∈ Q₂, ConvexOn ℝ Q₁ (fun u ↦ f u v))
    (hf_conc : ∀ u ∈ Q₁, ConcaveOn ℝ Q₂ (fun v ↦ f u v))
    (hdu : ∀ u ∈ Q₁, ∀ v ∈ Q₂, HasFDerivWithinAt (fun u' ↦ f u' v) (innerSL ℝ (gu u v)) Q₁ u)
    (hdv : ∀ u ∈ Q₁, ∀ v ∈ Q₂, HasFDerivWithinAt (fun v' ↦ f u v') (innerSL ℝ (gv u v)) Q₂ v)
    {x y : WithLp 2 (E₁ × E₂)} (hx : x ∈ prodConstraint Q₁ Q₂) (hy : y ∈ prodConstraint Q₁ Q₂) :
    f y.fst x.snd - f x.fst y.snd ≤ -⟪saddleOperator gu gv y, x - y⟫_ℝ := by
  have hu := convexOn_apply_add_fderivWithin_le (hf_conv y.snd hy.2) hy.1 hx.1
    (hdu y.fst hy.1 y.snd hy.2)
  have hv := convexOn_apply_add_fderivWithin_le (neg_convexOn_iff.mpr (hf_conc y.fst hy.1))
    hy.2 hx.2 ((hdv y.fst hy.1 y.snd hy.2).neg)
  simp only [Pi.neg_apply, neg_apply, innerSL_apply_apply] at hu hv
  rw [withLp_two_prod_inner, saddleOperator_fst, saddleOperator_snd, WithLp.sub_fst,
    WithLp.sub_snd, inner_neg_left]; linarith

/-- Monotonicity of `saddleOperator gu gv` on $Q_1 \times Q_2$ for partially differentiable
convex-concave $f$. -/
theorem saddleOperator_isMonotoneOperatorOn {Q₁ : Set E₁} {Q₂ : Set E₂} {f : E₁ → E₂ → ℝ}
    {gu : E₁ → E₂ → E₁} {gv : E₁ → E₂ → E₂} (hf_conv : ∀ v ∈ Q₂, ConvexOn ℝ Q₁ (fun u ↦ f u v))
    (hf_conc : ∀ u ∈ Q₁, ConcaveOn ℝ Q₂ (fun v ↦ f u v))
    (hdu : ∀ u ∈ Q₁, ∀ v ∈ Q₂, HasFDerivWithinAt (fun u' ↦ f u' v) (innerSL ℝ (gu u v)) Q₁ u)
    (hdv : ∀ u ∈ Q₁, ∀ v ∈ Q₂, HasFDerivWithinAt (fun v' ↦ f u v') (innerSL ℝ (gv u v)) Q₂ v) :
    GameTheory.IsMonotoneOperatorOn (prodConstraint Q₁ Q₂) (saddleOperator gu gv) := by
  rw [GameTheory.isMonotoneOperatorOn_iff]; intro x hx y hy
  have hinner : ⟪saddleOperator gu gv x - saddleOperator gu gv y, x - y⟫_ℝ =
      -⟪saddleOperator gu gv y, x - y⟫_ℝ - ⟪saddleOperator gu gv x, y - x⟫_ℝ := by
    rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right]; ring
  linarith [saddleOperator_first_order_le hf_conv hf_conc hdu hdv hx hy,
    saddleOperator_first_order_le hf_conv hf_conc hdu hdv hy hx]

/-- Every VI solution for `saddleOperator gu gv` on $Q_1 \times Q_2$ is a saddle point of $f$. -/
theorem isSaddlePointOn_of_isVariationalInequalitySol {Q₁ : Set E₁} {Q₂ : Set E₂}
    {f : E₁ → E₂ → ℝ} {gu : E₁ → E₂ → E₁} {gv : E₁ → E₂ → E₂}
    (hf_conv : ∀ v ∈ Q₂, ConvexOn ℝ Q₁ (fun u ↦ f u v))
    (hf_conc : ∀ u ∈ Q₁, ConcaveOn ℝ Q₂ (fun v ↦ f u v))
    (hdu : ∀ u ∈ Q₁, ∀ v ∈ Q₂, HasFDerivWithinAt (fun u' ↦ f u' v) (innerSL ℝ (gu u v)) Q₁ u)
    (hdv : ∀ u ∈ Q₁, ∀ v ∈ Q₂, HasFDerivWithinAt (fun v' ↦ f u v') (innerSL ℝ (gv u v)) Q₂ v)
    {xStar : WithLp 2 (E₁ × E₂)} (hsol : GameTheory.IsVariationalInequalitySol
      (prodConstraint Q₁ Q₂) (saddleOperator gu gv) xStar) :
    IsSaddlePointOn Q₁ Q₂ f xStar.fst xStar.snd := fun u hu v hv ↦ by
  have hx : (WithLp.toLp 2 (u, v) : WithLp 2 (E₁ × E₂)) ∈ prodConstraint Q₁ Q₂ := ⟨hu, hv⟩
  have hfo := saddleOperator_first_order_le hf_conv hf_conc hdu hdv hx hsol.mem
  change f xStar.fst v - f u xStar.snd ≤ _ at hfo
  linarith [hsol.inner_nonneg hx]

end SaddleOperator

/-! ### 2. Higher-degree $(\delta, L, q)$-models for saddle-point problems and VI reductions -/

/-- Skew-symmetric saddle-point gap bifunction $\Psi_f(x, y) = f(u_x, v_y) - f(u_y, v_x)$. -/
def saddleBifun {E₁ E₂ : Type*} (f : E₁ → E₂ → ℝ) (x y : WithLp 2 (E₁ × E₂)) : ℝ :=
  f x.fst y.snd - f y.fst x.snd
theorem saddleBifun_def {E₁ E₂ : Type*} (f : E₁ → E₂ → ℝ) (x y : WithLp 2 (E₁ × E₂)) :
    saddleBifun f x y = f x.fst y.snd - f y.fst x.snd := by rfl
@[simp, grind =] theorem saddleBifun_apply {E₁ E₂ : Type*} (f : E₁ → E₂ → ℝ)
    (x y : WithLp 2 (E₁ × E₂)) : saddleBifun f x y = f x.fst y.snd - f y.fst x.snd := by rfl

/-- Convexity of $x \mapsto \mathrm{saddleBifun}\ f\ x\ u$ on $Q_1 \times Q_2$ for convex-concave
$f$. -/
theorem convexOn_saddleBifun {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] {Q₁ : Set E₁} {Q₂ : Set E₂} {f : E₁ → E₂ → ℝ}
    (hf_conv : ∀ v ∈ Q₂, ConvexOn ℝ Q₁ (fun u ↦ f u v))
    (hf_conc : ∀ u ∈ Q₁, ConcaveOn ℝ Q₂ (fun v ↦ f u v))
    {u : WithLp 2 (E₁ × E₂)} (hu : u ∈ prodConstraint Q₁ Q₂) :
    ConvexOn ℝ (prodConstraint Q₁ Q₂) (fun x ↦ saddleBifun f x u) := by
  refine ⟨convex_prodConstraint (hf_conv u.snd hu.2).1 (hf_conc u.fst hu.1).1,
    fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := (hf_conv u.snd hu.2).2 hx.1 hy.1 ha hb hab
  have h2 := (hf_conc u.fst hu.1).2 hx.2 hy.2 ha hb hab
  dsimp only at h1 h2 ⊢
  simp only [saddleBifun_apply, WithLp.add_fst, WithLp.smul_fst, WithLp.add_snd, WithLp.smul_snd,
    smul_eq_mul] at h1 h2 ⊢; linarith

section SaddleModel
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Higher-degree $(\delta, L, q)$-model $\psi_{\mathrm{model}}$ for the saddle-point problem on
$Q = Q_1 \times Q_2 \subseteq \mathrm{WithLp}\ 2\ (E_1 \times E_2)$. -/
def IsSaddleInexactModelOn (Q₁ : Set E₁) (Q₂ : Set E₂) (δ L q : ℝ) (f : E₁ → E₂ → ℝ)
    (ψModel : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂) → ℝ) : Prop :=
  let Q := prodConstraint Q₁ Q₂
  0 ≤ δ ∧ 0 < L ∧ q ∈ Set.Ico (0 : ℝ) 2 ∧ (∀ y ∈ Q, ConvexOn ℝ Q (fun x ↦ ψModel x y)) ∧
    (∀ x ∈ Q, ψModel x x = 0) ∧ (∀ x ∈ Q, ∀ y ∈ Q, ψModel x y + ψModel y x ≤ δ * ‖x - y‖ ^ q) ∧
    (∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, ψModel x y ≤ ψModel x z + ψModel z y +
      L / 2 * (‖z - x‖ ^ 2 + ‖z - y‖ ^ 2) + δ / 2 * (‖z - x‖ ^ q + ‖z - y‖ ^ q)) ∧
    ∀ x ∈ Q, ∀ y ∈ Q, f y.fst x.snd - f x.fst y.snd ≤ -ψModel x y + δ * ‖x - y‖ ^ q
theorem isSaddleInexactModelOn_def (Q₁ : Set E₁) (Q₂ : Set E₂) (δ L q : ℝ) (f : E₁ → E₂ → ℝ)
    (ψModel : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂) → ℝ) :
    IsSaddleInexactModelOn Q₁ Q₂ δ L q f ψModel = (let Q := prodConstraint Q₁ Q₂
      0 ≤ δ ∧ 0 < L ∧ q ∈ Set.Ico (0 : ℝ) 2 ∧ (∀ y ∈ Q, ConvexOn ℝ Q (fun x ↦ ψModel x y)) ∧
        (∀ x ∈ Q, ψModel x x = 0) ∧
        (∀ x ∈ Q, ∀ y ∈ Q, ψModel x y + ψModel y x ≤ δ * ‖x - y‖ ^ q) ∧
        (∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, ψModel x y ≤ ψModel x z + ψModel z y +
          L / 2 * (‖z - x‖ ^ 2 + ‖z - y‖ ^ 2) + δ / 2 * (‖z - x‖ ^ q + ‖z - y‖ ^ q)) ∧
        ∀ x ∈ Q, ∀ y ∈ Q, f y.fst x.snd - f x.fst y.snd ≤ -ψModel x y + δ * ‖x - y‖ ^ q) := by rfl
@[simp, grind =] theorem isSaddleInexactModelOn_iff {Q₁ : Set E₁} {Q₂ : Set E₂} {δ L q : ℝ}
    {f : E₁ → E₂ → ℝ} {ψModel : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂) → ℝ} :
    IsSaddleInexactModelOn Q₁ Q₂ δ L q f ψModel ↔
      0 ≤ δ ∧ 0 < L ∧ q ∈ Set.Ico (0 : ℝ) 2 ∧
        (∀ y ∈ prodConstraint Q₁ Q₂, ConvexOn ℝ (prodConstraint Q₁ Q₂) (fun x ↦ ψModel x y)) ∧
        (∀ x ∈ prodConstraint Q₁ Q₂, ψModel x x = 0) ∧
        (∀ x ∈ prodConstraint Q₁ Q₂, ∀ y ∈ prodConstraint Q₁ Q₂,
          ψModel x y + ψModel y x ≤ δ * ‖x - y‖ ^ q) ∧
        (∀ x ∈ prodConstraint Q₁ Q₂, ∀ y ∈ prodConstraint Q₁ Q₂, ∀ z ∈ prodConstraint Q₁ Q₂,
          ψModel x y ≤ ψModel x z + ψModel z y + L / 2 * (‖z - x‖ ^ 2 + ‖z - y‖ ^ 2) +
            δ / 2 * (‖z - x‖ ^ q + ‖z - y‖ ^ q)) ∧
        ∀ x ∈ prodConstraint Q₁ Q₂, ∀ y ∈ prodConstraint Q₁ Q₂,
          f y.fst x.snd - f x.fst y.snd ≤ -ψModel x y + δ * ‖x - y‖ ^ q := by rfl

/-- Every saddle-point $(\delta, L, q)$-model is a VI $(\delta, L, q)$-model for itself on
`prodConstraint Q₁ Q₂`. -/
theorem IsSaddleInexactModelOn.isVIInexactModelOn_self {Q₁ : Set E₁} {Q₂ : Set E₂} {δ L q : ℝ}
    {f : E₁ → E₂ → ℝ} {ψModel : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂) → ℝ}
    (h : IsSaddleInexactModelOn Q₁ Q₂ δ L q f ψModel) :
    IsVIInexactModelOn (prodConstraint Q₁ Q₂) δ L q ψModel ψModel := by
  rcases isSaddleInexactModelOn_iff.mp h with ⟨hδ, hL, hq, hconv, hdiag, hmono, hsmooth, _⟩
  exact isVIInexactModelOn_iff.mpr ⟨hδ, hL, hq, fun x _ y _ ↦ by
    have : 0 ≤ δ * ‖x - y‖ ^ q := by positivity
    linarith, hconv, hdiag, hmono, hsmooth⟩

/-- Reduction of a skew-symmetric exact-gap saddle $(\delta, L, q)$-model for convex-concave $f$
to `IsVIInexactModelOn` for `saddleBifun f` with exact conditions (i) and (iv). -/
theorem IsSaddleInexactModelOn.to_viModel {Q₁ : Set E₁} {Q₂ : Set E₂} {δ L q : ℝ}
    {f : E₁ → E₂ → ℝ} {ψModel : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂) → ℝ}
    (h : IsSaddleInexactModelOn Q₁ Q₂ δ L q f ψModel)
    (hf_conv : ∀ v ∈ Q₂, ConvexOn ℝ Q₁ (fun u ↦ f u v))
    (hf_conc : ∀ u ∈ Q₁, ConcaveOn ℝ Q₂ (fun v ↦ f u v))
    (hexact : ∀ x ∈ prodConstraint Q₁ Q₂, ∀ y ∈ prodConstraint Q₁ Q₂,
      f y.fst x.snd - f x.fst y.snd ≤ -ψModel x y)
    (hskew : ∀ x ∈ prodConstraint Q₁ Q₂, ∀ y ∈ prodConstraint Q₁ Q₂,
      ψModel x y + ψModel y x = 0) :
    IsVIInexactModelOn (prodConstraint Q₁ Q₂) δ L q (saddleBifun f) ψModel ∧
      (∀ x ∈ prodConstraint Q₁ Q₂, ∀ y ∈ prodConstraint Q₁ Q₂,
        saddleBifun f x y ≤ ψModel x y ∧ ψModel x y + ψModel y x ≤ 0) ∧
      ∀ u ∈ prodConstraint Q₁ Q₂,
        ConvexOn ℝ (prodConstraint Q₁ Q₂) (fun x ↦ saddleBifun f x u) := by
  rcases isSaddleInexactModelOn_iff.mp h with ⟨hδ, hL, hq, hconv, hdiag, hmono, hsmooth, _⟩
  have h14 : ∀ x ∈ prodConstraint Q₁ Q₂, ∀ y ∈ prodConstraint Q₁ Q₂,
      saddleBifun f x y ≤ ψModel x y ∧ ψModel x y + ψModel y x ≤ 0 := fun x hx y hy ↦
    ⟨by simp only [saddleBifun_apply]; linarith [hexact y hy x hx, hskew x hx y hy],
      (hskew x hx y hy).le⟩
  refine ⟨isVIInexactModelOn_iff.mpr ⟨hδ, hL, hq, fun x hx y hy ↦ ?_, hconv, hdiag, hmono,
    hsmooth⟩, h14, fun u hu ↦ convexOn_saddleBifun hf_conv hf_conc hu⟩
  have : 0 ≤ δ * ‖x - y‖ ^ q := by positivity
  linarith [(h14 x hx y hy).1]

end SaddleModel

/-! ### 3. Counterexample to unreduced $\delta \|x - y\|^q$ slack in Eq. (8.4) -/

private abbrev SE1 := EuclideanSpace ℝ (Fin 1)
private def spt1 (t : ℝ) : SE1 := WithLp.toLp 2 ![t]
@[simp] private theorem spt1_apply (t : ℝ) : spt1 t 0 = t := rfl
private theorem norm_se1 (v : SE1) : ‖v‖ = |v 0| :=
  (sq_eq_sq₀ (norm_nonneg v) (abs_nonneg _)).mp
    (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs])

/-- 1D smooth convex-concave counterexample showing that unreduced $\delta \|x - y\|^q$ slack in
the saddle model inequality at $q = 1$ violates the $O(1/N + \delta / N^{q/2})$ bound at
$N = 100$. -/
theorem counterexample_saddle_theorem_literal :
    let E₁ := EuclideanSpace ℝ (Fin 1); let E₂ := EuclideanSpace ℝ (Fin 1)
    let Q₁ : Set E₁ := {u | u 0 ∈ Set.Icc (0 : ℝ) 1}; let Q₂ : Set E₂ := {v | v 0 ∈ Set.Icc 0 1}
    let f : E₁ → E₂ → ℝ := fun u _ ↦ -u 0
    let ψModel : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂) → ℝ := fun _ _ ↦ 0
    let z0 : WithLp 2 (E₁ × E₂) := 0
    let z : ℕ → WithLp 2 (E₁ × E₂) := fun _ ↦ z0; let w : ℕ → WithLp 2 (E₁ × E₂) := fun _ ↦ z0
    let Lseq : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℤ)); let iseq : ℕ → ℕ := fun _ ↦ 0
    let yHat : WithLp 2 (E₁ × E₂) := mirrorProxAvg 100 w Lseq
    (∀ v ∈ Q₂, ConvexOn ℝ Q₁ (fun u ↦ f u v)) ∧ (∀ u ∈ Q₁, ConcaveOn ℝ Q₂ (fun v ↦ f u v)) ∧
      IsSaddleInexactModelOn Q₁ Q₂ 1 1 1 f ψModel ∧
      (∀ x ∈ prodConstraint Q₁ Q₂, ‖x - z0‖ ^ 2 ≤ 2) ∧
      IsMirrorProxTraj (prodConstraint Q₁ Q₂) ψModel 1 1 1 z w Lseq iseq ∧
      WithLp.toLp 2 ![1] ∈ Q₁ ∧ WithLp.toLp 2 ![0] ∈ Q₂ ∧
      f yHat.fst (WithLp.toLp 2 ![0]) - f (WithLp.toLp 2 ![1]) yHat.snd = 1 ∧
      1 * 2 / (100 : ℝ) + (Real.sqrt (2 * 2 / 3)) ^ (1 : ℝ) *
          (3 / (100 : ℝ) ^ ((1 : ℝ) / 2)) * 1 <
        f yHat.fst (WithLp.toLp 2 ![0]) - f (WithLp.toLp 2 ![1]) yHat.snd := by
  dsimp only; set Q₁ : Set SE1 := {u | u 0 ∈ Icc (0 : ℝ) 1}
  set Q : Set (WithLp 2 (SE1 × SE1)) := prodConstraint Q₁ Q₁
  set z0 : WithLp 2 (SE1 × SE1) := 0; set Lseq : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℤ))
  have hQ₁_conv : Convex ℝ Q₁ := (convex_Icc (0 : ℝ) 1).linear_preimage
    (EuclideanSpace.proj (𝕜 := ℝ) 0).toLinearMap
  have hQ_conv : Convex ℝ Q := convex_prodConstraint hQ₁_conv hQ₁_conv
  have h0_mem : z0 ∈ Q := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hf_conv : ∀ v ∈ Q₁, ConvexOn ℝ Q₁ (fun u : SE1 ↦ -u 0) := fun _ _ ↦
    ⟨hQ₁_conv, fun x _ y _ a b _ _ _ ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩
  have hmod : IsSaddleInexactModelOn Q₁ Q₁ 1 1 1 (fun (u _ : SE1) ↦ -u 0) (fun _ _ ↦ 0) := by
    rw [isSaddleInexactModelOn_iff]; refine ⟨zero_le_one, zero_lt_one, ⟨zero_le_one, one_lt_two⟩,
      fun _ _ ↦ convexOn_const 0 hQ_conv, fun _ _ ↦ rfl,
      fun _ _ _ _ ↦ by simp only [add_zero]; positivity,
      fun _ _ _ _ _ _ ↦ by simp only [add_zero]; positivity, fun x _ y _ ↦ ?_⟩
    simp only [neg_zero, zero_add, one_mul, Real.rpow_one]
    have hle_fst : |x.fst 0 - y.fst 0| ≤ ‖x - y‖ := by
      rw [WithLp.prod_norm_eq_of_L2, WithLp.sub_fst, norm_se1, PiLp.sub_apply]
      exact (Real.sqrt_sq (abs_nonneg _)).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
    linarith [le_abs_self (x.fst 0 - y.fst 0)]
  have hD : ∀ x ∈ Q, ‖x - z0‖ ^ 2 ≤ 2 := fun x hx ↦ by
    rw [sub_zero, withLp_two_prod_norm_sq, norm_se1, norm_se1, sq_abs, sq_abs]
    nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
  have htraj : IsMirrorProxTraj Q (fun _ _ ↦ 0) 1 1 1 (fun _ ↦ z0) (fun _ ↦ z0) Lseq
      (fun _ ↦ 0) := by
    rw [isMirrorProxTraj_iff]; refine ⟨zero_lt_one, h0_mem, by simp [Lseq],
      fun k ↦ mirrorProxStepOn_iff.mpr ?_⟩
    have hM_pos : 0 < Lseq (k + 1) := zpow_pos (by norm_num) _
    have hmin : IsMinOn (proxModelObj (fun _ ↦ (0 : ℝ)) (Lseq (k + 1)) z0) Q z0 := fun x _ ↦ by
      change proxModelObj _ _ _ z0 ≤ proxModelObj _ _ _ x
      simp only [proxModelObj_def, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]
      positivity
    exact ⟨by simp only [Lseq, Nat.cast_zero, zero_sub]; rw [← zpow_add₀ (by norm_num)]; congr 1
              omega, h0_mem, hmin, h0_mem, hmin,
      mirrorProxExitCond_iff.mpr (by simp only [add_zero]; positivity), fun j hj ↦ by simp at hj⟩
  have havg : mirrorProxAvg 100 (fun _ ↦ z0) Lseq = z0 := by simp [z0]
  have hgap : -(mirrorProxAvg 100 (fun _ ↦ z0) Lseq).fst 0 - -(spt1 1 0) = 1 := by
    rw [havg, spt1_apply]; simp [z0]
  refine ⟨hf_conv, fun u _ ↦ concaveOn_const (-u 0) hQ₁_conv, hmod, hD, htraj,
    ⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, hgap, ?_⟩
  change _ < -(mirrorProxAvg 100 (fun _ ↦ z0) Lseq).fst 0 - -(spt1 1 0)
  rw [hgap, Real.rpow_one, show (100 : ℝ) ^ ((1 : ℝ) / 2) = 10 by
    rw [show (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num]
  linarith [Real.sqrt_le_iff.mpr ⟨by norm_num, (by norm_num : (2 : ℝ) * 2 / 3 ≤ (3 / 2) ^ 2)⟩]

/-! ### 4. Repaired higher-degree Mirror-Prox primal-dual gap bounds and 2D bilinear witness -/

private theorem traj_pos_and_mem {E : Type*} [NormedAddCommGroup E] {Q : Set E}
    {ψModel : E → E → ℝ} {δ q L0 : ℝ} {z w : ℕ → E} {Lseq : ℕ → ℝ} {iseq : ℕ → ℕ}
    (htraj : IsMirrorProxTraj Q ψModel δ q L0 z w Lseq iseq) :
    (∀ k, 0 < Lseq k) ∧ ∀ k, w k ∈ Q := by
  rcases isMirrorProxTraj_iff.mp htraj with ⟨hL0, _, h0, hs⟩
  refine ⟨fun k ↦ ?_, fun k ↦ (mirrorProxStepOn_iff.mp (hs k)).2.1⟩
  induction k with
  | zero => rwa [h0]
  | succ m ih =>
    rw [(mirrorProxStepOn_iff.mp (hs m)).1]; exact mul_pos (zpow_pos (by norm_num) _) ih

section RepairedSaddleBounds
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Feasibility of $(\widehat{u}_N, \widehat{v}_N)$ on convex $Q_1 \times Q_2$ for $N \ge 1$. -/
theorem saddle_mirrorProxAvg_mem {Q₁ : Set E₁} {Q₂ : Set E₂} (hQ₁ : Convex ℝ Q₁)
    (hQ₂ : Convex ℝ Q₂) {ψModel : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂) → ℝ}
    {δ q L0 : ℝ} {z w : ℕ → WithLp 2 (E₁ × E₂)} {Lseq : ℕ → ℝ} {iseq : ℕ → ℕ}
    (htraj : IsMirrorProxTraj (prodConstraint Q₁ Q₂) ψModel δ q L0 z w Lseq iseq)
    {N : ℕ} (hN : 1 ≤ N) :
    (mirrorProxAvg N w Lseq).fst ∈ Q₁ ∧ (mirrorProxAvg N w Lseq).snd ∈ Q₂ :=
  have ⟨hL, hw⟩ := traj_pos_and_mem htraj
  mem_prodConstraint_iff.mp <| mirrorProxAvg_mem (convex_prodConstraint hQ₁ hQ₂) hN
    (fun k ↦ hL (k + 1)) hw

/-- Pointwise higher-degree Mirror-Prox saddle-gap bound for all $u \in Q_1$ and $v \in Q_2$. -/
theorem saddle_mirrorProx_gap_le {Q₁ : Set E₁} {Q₂ : Set E₂} {δ L q L0 D : ℝ}
    {f : E₁ → E₂ → ℝ} {ψModel : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂) → ℝ}
    {z w : ℕ → WithLp 2 (E₁ × E₂)} {Lseq : ℕ → ℝ} {iseq : ℕ → ℕ} {N : ℕ}
    (hf_conv : ∀ v ∈ Q₂, ConvexOn ℝ Q₁ (fun u ↦ f u v))
    (hf_conc : ∀ u ∈ Q₁, ConcaveOn ℝ Q₂ (fun v ↦ f u v))
    (hmod : IsSaddleInexactModelOn Q₁ Q₂ δ L q f ψModel)
    (hslack : ∀ x ∈ prodConstraint Q₁ Q₂, ∀ y ∈ prodConstraint Q₁ Q₂,
      f y.fst x.snd - f x.fst y.snd ≤
        -ψModel x y + reducedDelta δ q (mirrorProxOptRho D q δ N))
    (htraj : IsMirrorProxTraj (prodConstraint Q₁ Q₂) ψModel
      (reducedDelta δ q (mirrorProxOptRho D q δ N)) 0 L0 z w Lseq iseq)
    (hL0 : L0 ≤ 2 * reducedLip L q (mirrorProxOptRho D q δ N))
    (hD_pos : 0 < D) (hD : ∀ x ∈ prodConstraint Q₁ Q₂, ‖x - z 0‖ ^ 2 ≤ D) (hN : 1 ≤ N)
    {u : E₁} (hu : u ∈ Q₁) {v : E₂} (hv : v ∈ Q₂) :
    f (mirrorProxAvg N w Lseq).fst v - f u (mirrorProxAvg N w Lseq).snd ≤
      L * D / (N : ℝ) + (Real.sqrt (2 * D / 3)) ^ q * (3 / (N : ℝ) ^ (q / 2)) * δ := by
  set Q := prodConstraint Q₁ Q₂; set ρStar := mirrorProxOptRho D q δ N
  set δHat := reducedDelta δ q ρStar; set LHat := reducedLip L q ρStar
  rcases isSaddleInexactModelOn_iff.mp hmod with ⟨hδ, hL, hq, hconv, _, _, hsmooth, _⟩
  have hLHat : 0 < LHat := by
    rcases eq_or_lt_of_le hδ with rfl | hδ_pos
    · simpa only [LHat, ρStar, mirrorProxOptRho_apply, mul_zero, zero_div, reducedLip_apply,
        add_zero] using hL
    · exact reducedLip_pos hL hq.1 (mirrorProxOptRho_pos q hD_pos hδ_pos hN)
  have hsmooth0 : ∀ x ∈ Q, ∀ y ∈ Q, ∀ z' ∈ Q, ψModel x y ≤
      ψModel x z' + ψModel z' y + LHat / 2 * (‖z' - x‖ ^ 2 + ‖z' - y‖ ^ 2) + δHat := by
    intro x hx y hy z' hz'; rcases eq_or_lt_of_le hδ with rfl | hδ_pos
    · have h2q : (2 : ℝ) / (2 - q) ≠ 0 := by have := sub_pos.mpr hq.2; positivity
      have h5 := hsmooth x hx y hy z' hz'
      simp only [LHat, δHat, ρStar, mirrorProxOptRho_apply, mul_zero, zero_div, reducedLip_apply,
        add_zero, reducedDelta_apply, Real.zero_rpow h2q] at h5 ⊢; linarith
    · exact hmod.isVIInexactModelOn_self.generalizedSmooth_reduced
        (mirrorProxOptRho_pos q hD_pos hδ_pos hN) hx hy hz'
  let p : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 (u, v)
  have hp : p ∈ Q := ⟨hu, hv⟩
  have hdual := mirrorProx_zero_deg_dual_le hconv hLHat hsmooth0 htraj hL0 hD hN hp
  obtain ⟨hLpos, hwk_mem⟩ := traj_pos_and_mem htraj
  set S : ℝ := mirrorProxStepSum N Lseq
  have hS : 0 < S := by
    simp only [S, mirrorProxStepSum_def]
    exact Finset.sum_pos (fun k _ ↦ inv_pos.mpr (hLpos (k + 1)))
      (Finset.nonempty_range_iff.mpr (by omega))
  have hw_nn : ∀ k ∈ Finset.range N, 0 ≤ S⁻¹ * (Lseq (k + 1))⁻¹ := fun k _ ↦
    mul_nonneg (inv_nonneg.mpr hS.le) (inv_nonneg.mpr (hLpos (k + 1)).le)
  have hw_sum : ∑ k ∈ Finset.range N, S⁻¹ * (Lseq (k + 1))⁻¹ = 1 := by
    rw [← Finset.mul_sum, ← mirrorProxStepSum_def, inv_mul_cancel₀ hS.ne']
  have hjensen : saddleBifun f (mirrorProxAvg N w Lseq) p ≤
      ∑ k ∈ Finset.range N, (S⁻¹ * (Lseq (k + 1))⁻¹) * saddleBifun f (w k) p := by
    rw [mirrorProxAvg_def, Finset.smul_sum]; simpa only [smul_smul, smul_eq_mul] using
      (convexOn_saddleBifun hf_conv hf_conc hp).map_sum_le hw_nn hw_sum fun k _ ↦ hwk_mem k
  have hδHat_nn : 0 ≤ δHat := reducedDelta_optRho_nonneg hδ hq hD_pos hN
  have hsum := Finset.sum_le_sum (s := Finset.range N) fun k hk ↦ by
    have hbd : saddleBifun f (w k) p ≤ -ψModel p (w k) + 2 * δHat := by
      simp only [saddleBifun_apply]; linarith [hslack p hp (w k) (hwk_mem k)]
    exact show (S⁻¹ * (Lseq (k + 1))⁻¹) * saddleBifun f (w k) p ≤
        (S⁻¹ * (Lseq (k + 1))⁻¹) * (-ψModel p (w k)) + (S⁻¹ * (Lseq (k + 1))⁻¹) * (2 * δHat) by
      linarith [mul_le_mul_of_nonneg_left hbd (hw_nn k hk),
        show (S⁻¹ * (Lseq (k + 1))⁻¹) * (-ψModel p (w k) + 2 * δHat) =
          (S⁻¹ * (Lseq (k + 1))⁻¹) * (-ψModel p (w k)) +
            (S⁻¹ * (Lseq (k + 1))⁻¹) * (2 * δHat) by ring]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, one_mul] at hsum
  have hle : f (mirrorProxAvg N w Lseq).fst v - f u (mirrorProxAvg N w Lseq).snd ≤
      LHat * D / (N : ℝ) + 3 * δHat := by
    change saddleBifun f (mirrorProxAvg N w Lseq) p ≤ _; linarith
  exact hle.trans_eq (mirrorProx_optRho_eval_eq hδ hq hD_pos hN)

/-- Primal-dual $\sup_{v \in Q_2} f(\widehat{u}_N, v) - \inf_{u \in Q_1} f(u, \widehat{v}_N)$
convergence bound for Generalized Mirror Prox on nonempty compact $Q_1 \times Q_2$. -/
theorem saddle_mirrorProx_sSup_sub_sInf_le {Q₁ : Set E₁} {Q₂ : Set E₂}
    (hQ₁_ne : Q₁.Nonempty) (hQ₂_ne : Q₂.Nonempty)
    (hQ₁_comp : IsCompact Q₁) (hQ₂_comp : IsCompact Q₂) {δ L q L0 D : ℝ}
    {f : E₁ → E₂ → ℝ} {ψModel : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂) → ℝ}
    {z w : ℕ → WithLp 2 (E₁ × E₂)} {Lseq : ℕ → ℝ} {iseq : ℕ → ℕ} {N : ℕ}
    (hf_conv : ∀ v ∈ Q₂, ConvexOn ℝ Q₁ (fun u ↦ f u v))
    (hf_conc : ∀ u ∈ Q₁, ConcaveOn ℝ Q₂ (fun v ↦ f u v))
    (hcont_v : ContinuousOn (fun v ↦ f (mirrorProxAvg N w Lseq).fst v) Q₂)
    (hcont_u : ContinuousOn (fun u ↦ f u (mirrorProxAvg N w Lseq).snd) Q₁)
    (hmod : IsSaddleInexactModelOn Q₁ Q₂ δ L q f ψModel)
    (hslack : ∀ x ∈ prodConstraint Q₁ Q₂, ∀ y ∈ prodConstraint Q₁ Q₂,
      f y.fst x.snd - f x.fst y.snd ≤
        -ψModel x y + reducedDelta δ q (mirrorProxOptRho D q δ N))
    (htraj : IsMirrorProxTraj (prodConstraint Q₁ Q₂) ψModel
      (reducedDelta δ q (mirrorProxOptRho D q δ N)) 0 L0 z w Lseq iseq)
    (hL0 : L0 ≤ 2 * reducedLip L q (mirrorProxOptRho D q δ N))
    (hD_pos : 0 < D) (hD : ∀ x ∈ prodConstraint Q₁ Q₂, ‖x - z 0‖ ^ 2 ≤ D) (hN : 1 ≤ N) :
    BddAbove ((fun v ↦ f (mirrorProxAvg N w Lseq).fst v) '' Q₂) ∧
      BddBelow ((fun u ↦ f u (mirrorProxAvg N w Lseq).snd) '' Q₁) ∧
      sSup ((fun v ↦ f (mirrorProxAvg N w Lseq).fst v) '' Q₂) -
          sInf ((fun u ↦ f u (mirrorProxAvg N w Lseq).snd) '' Q₁) ≤
        L * D / (N : ℝ) + (Real.sqrt (2 * D / 3)) ^ q * (3 / (N : ℝ) ^ (q / 2)) * δ := by
  refine ⟨hQ₂_comp.bddAbove_image hcont_v, hQ₁_comp.bddBelow_image hcont_u, ?_⟩
  rw [sub_le_iff_le_add]; refine csSup_le (hQ₂_ne.image _) ?_; rintro _ ⟨v, hv, rfl⟩
  rw [← sub_le_iff_le_add']; refine le_csInf (hQ₁_ne.image _) ?_; rintro _ ⟨u, hu, rfl⟩
  linarith [saddle_mirrorProx_gap_le hf_conv hf_conc hmod hslack htraj hL0 hD_pos hD hN hu hv]

end RepairedSaddleBounds

/-- Non-degenerate 2D bilinear saddle-point witness on
$\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 2) \times
\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 2)$ with $Q_1 = Q_2 = \overline{B}(0, 1)$,
$f(u, v) = \langle u, v \rangle_{\mathbb{R}}$, and unique saddle point $(0, 0)$. -/
theorem exists_saddle_mirrorProx_bilinear_witness (N : ℕ) (hN : 1 ≤ N) :
    let V := EuclideanSpace ℝ (Fin 2)
    let Q₁ : Set V := Metric.closedBall 0 1; let Q₂ : Set V := Metric.closedBall 0 1
    let f : V → V → ℝ := fun u v ↦ ⟪u, v⟫_ℝ
    let G : WithLp 2 (V × V) → WithLp 2 (V × V) := saddleOperator (fun _ v ↦ v) (fun u _ ↦ u)
    let ψModel : WithLp 2 (V × V) → WithLp 2 (V × V) → ℝ := fun x y ↦ ⟪G y, x - y⟫_ℝ
    let z0 : WithLp 2 (V × V) := WithLp.toLp 2 (WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1])
    let ρStar : ℝ := mirrorProxOptRho 8 1 (1 / 10) N
    (∀ uStar vStar : V, (uStar ∈ Q₁ ∧ vStar ∈ Q₂ ∧ IsSaddlePointOn Q₁ Q₂ f uStar vStar) ↔
      uStar = 0 ∧ vStar = 0) ∧ z0 ≠ 0 ∧ z0 ∈ prodConstraint Q₁ Q₂ ∧
      IsSaddleInexactModelOn Q₁ Q₂ (1 / 10) 1 1 f ψModel ∧
      IsVIInexactModelOn (prodConstraint Q₁ Q₂) (1 / 10) 1 1 (saddleBifun f) ψModel ∧
      ∃ (z w : ℕ → WithLp 2 (V × V)) (Lseq : ℕ → ℝ) (iseq : ℕ → ℕ),
        z 0 = z0 ∧ IsMirrorProxTraj (prodConstraint Q₁ Q₂) ψModel
          (reducedDelta (1 / 10) 1 ρStar) 0 1 z w Lseq iseq ∧
        (mirrorProxAvg N w Lseq).fst ∈ Q₁ ∧ (mirrorProxAvg N w Lseq).snd ∈ Q₂ ∧
        0 ≤ sSup ((fun v ↦ f (mirrorProxAvg N w Lseq).fst v) '' Q₂) -
          sInf ((fun u ↦ f u (mirrorProxAvg N w Lseq).snd) '' Q₁) ∧
        sSup ((fun v ↦ f (mirrorProxAvg N w Lseq).fst v) '' Q₂) -
            sInf ((fun u ↦ f u (mirrorProxAvg N w Lseq).snd) '' Q₁) ≤
          1 * 8 / (N : ℝ) +
            (Real.sqrt (2 * 8 / 3)) ^ (1 : ℝ) * (3 / (N : ℝ) ^ ((1 : ℝ) / 2)) * (1 / 10) := by
  intro V Q₁ Q₂ f G ψModel z0 ρStar
  have h0_ball : (0 : V) ∈ Q₁ := Metric.mem_closedBall_self zero_le_one
  have hQ_conv : Convex ℝ (prodConstraint Q₁ Q₂) :=
    convex_prodConstraint (convex_closedBall (0 : V) 1) (convex_closedBall (0 : V) 1)
  have hQ_comp : IsCompact (prodConstraint Q₁ Q₂) :=
    isCompact_prodConstraint (isCompact_closedBall (0 : V) 1) (isCompact_closedBall (0 : V) 1)
  have hsaddle_iff : ∀ uStar vStar : V,
      (uStar ∈ Q₁ ∧ vStar ∈ Q₂ ∧ IsSaddlePointOn Q₁ Q₂ f uStar vStar) ↔
        uStar = 0 ∧ vStar = 0 := fun uStar vStar ↦ ⟨fun ⟨hu, hv, hs⟩ ↦ by
    have hneg_v : -vStar ∈ Q₁ := by
      rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.mp hv
    have hineq := hs (-vStar) hneg_v uStar hu; dsimp only [f] at hineq
    rw [inner_neg_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hineq
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg ‖vStar‖])
        (sq_nonneg _))),
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg ‖uStar‖])
        (sq_nonneg _)))⟩,
    by rintro ⟨rfl, rfl⟩; exact ⟨h0_ball, h0_ball, fun _ _ _ _ ↦ by simp [f]⟩⟩
  have hz0_ne : z0 ≠ 0 := fun h0 ↦ by
    have h := congr_arg (fun x : WithLp 2 (V × V) ↦ x.fst 0) h0; simp [z0] at h
  have hz0_mem : z0 ∈ prodConstraint Q₁ Q₂ := by
    refine ⟨?_, ?_⟩ <;> (
      rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
        EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, z0])
  have hf_conv : ∀ v ∈ Q₂, ConvexOn ℝ Q₁ (fun u ↦ f u v) := fun v _ ↦
    ⟨convex_closedBall (0 : V) 1, fun x _ y _ a b _ _ _ ↦ by
      dsimp only [f]; rw [inner_add_left, inner_smul_left, inner_smul_left]; simp⟩
  have hf_conc : ∀ u ∈ Q₁, ConcaveOn ℝ Q₂ (fun v ↦ f u v) := fun u _ ↦
    ⟨convex_closedBall (0 : V) 1, fun x _ y _ a b _ _ _ ↦ by
      dsimp only [f]; rw [inner_add_right, inner_smul_right, inner_smul_right]; simp⟩
  have hexact : ∀ x y : WithLp 2 (V × V), f y.fst x.snd - f x.fst y.snd = -ψModel x y := by
    intro x y
    simp only [f, ψModel, G, inner_sub_right, withLp_two_prod_inner, saddleOperator_fst,
      saddleOperator_snd, inner_neg_left, real_inner_comm y.snd]; ring
  have hskew : ∀ x y : WithLp 2 (V × V), ψModel x y + ψModel y x = 0 := fun x y ↦ by
    linarith [hexact x y, hexact y x]
  have hmod : IsSaddleInexactModelOn Q₁ Q₂ (1 / 10) 1 1 f ψModel := by
    rw [isSaddleInexactModelOn_iff]; refine ⟨by norm_num, zero_lt_one, ⟨zero_le_one, one_lt_two⟩,
      fun y _ ↦ convexOn_inner_sub hQ_conv (G y) y, fun x _ ↦ by simp [ψModel],
      fun x _ y _ ↦ by rw [hskew x y, Real.rpow_one]; positivity, fun x _ y _ z _ ↦ ?_,
      fun x _ y _ ↦ by rw [hexact x y, Real.rpow_one]; linarith [norm_nonneg (x - y)]⟩
    have hGlip : ‖G y - G z‖ = ‖z - y‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [withLp_two_prod_norm_sq, withLp_two_prod_norm_sq, WithLp.sub_fst, WithLp.sub_snd,
        WithLp.sub_fst, WithLp.sub_snd]
      simp only [G, saddleOperator_fst, saddleOperator_snd, neg_sub_neg, norm_sub_rev]; ring)
    have hamgm : ‖z - y‖ * ‖x - z‖ ≤ 1 / 2 * (‖z - x‖ ^ 2 + ‖z - y‖ ^ 2) := by
      rw [norm_sub_rev x z]; nlinarith [sq_nonneg (‖z - x‖ - ‖z - y‖)]
    have hdiff : ψModel x y - ψModel x z - ψModel z y = ⟪G y - G z, x - z⟫_ℝ := by
      simp only [ψModel, inner_sub_left, inner_sub_right]; ring
    have hcs : ⟪G y - G z, x - z⟫_ℝ ≤ ‖z - y‖ * ‖x - z‖ := by
      rw [← hGlip]; exact real_inner_le_norm (G y - G z) (x - z)
    linarith [show 0 ≤ (1 / 10 : ℝ) / 2 * (‖z - x‖ ^ (1 : ℝ) + ‖z - y‖ ^ (1 : ℝ)) by positivity]
  have hvi := (hmod.to_viModel hf_conv hf_conc (fun x _ y _ ↦ (hexact x y).le)
    (fun x _ y _ ↦ hskew x y)).1
  have hρ : 0 < ρStar := mirrorProxOptRho_pos 1 (by norm_num) (by norm_num) hN
  have hδ_nn := reducedDelta_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10) ⟨zero_le_one, one_lt_two⟩ hρ
  have hmod0 := hmod.isVIInexactModelOn_self.to_zero_deg hρ fun x _ y _ ↦
    ⟨by linarith, by rw [hskew x y]; exact hδ_nn⟩
  have hψ_reg : ∀ y ∈ prodConstraint Q₁ Q₂,
      ConvexOn ℝ (prodConstraint Q₁ Q₂) (fun x ↦ ψModel x y) ∧
        ContinuousOn (fun x ↦ ψModel x y) (prodConstraint Q₁ Q₂) :=
    fun y _ ↦ ⟨convexOn_inner_sub hQ_conv (G y) y,
      ((innerSL ℝ (G y)).continuous.comp (continuous_id.sub continuous_const)).continuousOn⟩
  obtain ⟨z, w, Lseq, iseq, hz_init, htraj, _⟩ := exists_isMirrorProxTraj
    (nonempty_prodConstraint ⟨0, h0_ball⟩ ⟨0, h0_ball⟩) hQ_comp hψ_reg
    (isVIInexactModelOn_iff.mp hmod0).2.1
    (isVIInexactModelOn_iff.mp hmod0).2.2.2.2.2.2.2 hz0_mem zero_lt_one
  have hD : ∀ x ∈ prodConstraint Q₁ Q₂, ‖x - z 0‖ ^ 2 ≤ 8 := fun x hx ↦ by
    rw [hz_init]
    have hx_sq : ‖x‖ ^ 2 ≤ 2 := by
      rw [withLp_two_prod_norm_sq]; nlinarith [mem_closedBall_zero_iff.mp hx.1,
        mem_closedBall_zero_iff.mp hx.2, norm_nonneg x.fst, norm_nonneg x.snd]
    have hz0_sq : ‖z0‖ ^ 2 ≤ 2 := by
      rw [withLp_two_prod_norm_sq]; nlinarith [mem_closedBall_zero_iff.mp hz0_mem.1,
        mem_closedBall_zero_iff.mp hz0_mem.2, norm_nonneg z0.fst, norm_nonneg z0.snd]
    nlinarith [norm_sub_le x z0, norm_nonneg (x - z0), sq_nonneg (‖x‖ - ‖z0‖)]
  have hmem := saddle_mirrorProxAvg_mem (convex_closedBall (0 : V) 1)
    (convex_closedBall (0 : V) 1) htraj hN
  have hgap := saddle_mirrorProx_sSup_sub_sInf_le ⟨0, h0_ball⟩ ⟨0, h0_ball⟩
    (isCompact_closedBall (0 : V) 1) (isCompact_closedBall (0 : V) 1) hf_conv hf_conc
    (innerSL ℝ (mirrorProxAvg N w Lseq).fst).continuous.continuousOn
    (Continuous.inner continuous_id continuous_const).continuousOn hmod
    (fun x _ y _ ↦ by rw [hexact x y]; linarith)
    htraj (by rw [reducedLip_def]; linarith [hρ]) (by norm_num) hD hN
  exact ⟨hsaddle_iff, hz0_ne, hz0_mem, hmod, hvi, z, w, Lseq, iseq, hz_init, htraj, hmem.1,
    hmem.2, sub_nonneg.mpr ((csInf_le hgap.2.1 ⟨_, hmem.1, rfl⟩).trans
      (le_csSup hgap.1 ⟨_, hmem.2, rfl⟩)), hgap.2.2⟩

/- Compiled kernel witness directly instantiating `saddle_mirrorProx_gap_le` on the 2D
   bilinear saddle-point problem `f u v = ⟪u, v⟫_ℝ` on `closedBall 0 1 × closedBall 0 1`
   at `N = 4`. -/
example :
    let V := EuclideanSpace ℝ (Fin 2)
    let Q₁ : Set V := Metric.closedBall 0 1
    let Q₂ : Set V := Metric.closedBall 0 1
    let f : V → V → ℝ := fun u v ↦ ⟪u, v⟫_ℝ
    let G : WithLp 2 (V × V) → WithLp 2 (V × V) := saddleOperator (fun _ v ↦ v) (fun u _ ↦ u)
    let ψModel : WithLp 2 (V × V) → WithLp 2 (V × V) → ℝ := fun x y ↦ ⟪G y, x - y⟫_ℝ
    let z0 : WithLp 2 (V × V) := WithLp.toLp 2 (WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1])
    let ρStar : ℝ := mirrorProxOptRho 8 1 (1 / 10) 4
    ∃ (z w : ℕ → WithLp 2 (V × V)) (Lseq : ℕ → ℝ) (iseq : ℕ → ℕ),
      z 0 = z0 ∧
      IsMirrorProxTraj (prodConstraint Q₁ Q₂) ψModel
        (reducedDelta (1 / 10) 1 ρStar) 0 1 z w Lseq iseq ∧
      ∀ u ∈ Q₁, ∀ v ∈ Q₂,
        f (mirrorProxAvg 4 w Lseq).fst v - f u (mirrorProxAvg 4 w Lseq).snd ≤
          1 * 8 / (4 : ℝ) +
            (Real.sqrt (2 * 8 / 3)) ^ (1 : ℝ) * (3 / (4 : ℝ) ^ ((1 : ℝ) / 2)) * (1 / 10) := by
  intro V Q₁ Q₂ f G ψModel z0 ρStar
  obtain ⟨_, _, hz0_mem, hmod, _, z, w, Lseq, iseq, hz_init, htraj, _, _, _, _⟩ :=
    exists_saddle_mirrorProx_bilinear_witness 4 (by norm_num)
  have hρ : 0 < ρStar := mirrorProxOptRho_pos 1 (by norm_num) (by norm_num) (by norm_num)
  have hδ_nn : 0 ≤ reducedDelta (1 / 10) 1 ρStar :=
    reducedDelta_nonneg (by norm_num) ⟨zero_le_one, one_lt_two⟩ hρ
  have hf_conv : ∀ v ∈ Q₂, ConvexOn ℝ Q₁ (fun u ↦ f u v) := fun v _ ↦
    ⟨convex_closedBall (0 : V) 1, fun x _ y _ a b _ _ _ ↦ by
      dsimp only [f]; rw [inner_add_left, inner_smul_left, inner_smul_left]; simp⟩
  have hf_conc : ∀ u ∈ Q₁, ConcaveOn ℝ Q₂ (fun v ↦ f u v) := fun u _ ↦
    ⟨convex_closedBall (0 : V) 1, fun x _ y _ a b _ _ _ ↦ by
      dsimp only [f]; rw [inner_add_right, inner_smul_right, inner_smul_right]; simp⟩
  have hexact : ∀ x y : WithLp 2 (V × V), f y.fst x.snd - f x.fst y.snd = -ψModel x y := by
    intro x y
    simp only [f, ψModel, G, inner_sub_right, withLp_two_prod_inner, saddleOperator_fst,
      saddleOperator_snd, inner_neg_left, real_inner_comm y.snd]; ring
  have hD : ∀ x ∈ prodConstraint Q₁ Q₂, ‖x - z 0‖ ^ 2 ≤ 8 := fun x hx ↦ by
    rw [hz_init]
    have hx_sq : ‖x‖ ^ 2 ≤ 2 := by
      rw [withLp_two_prod_norm_sq]; nlinarith [mem_closedBall_zero_iff.mp hx.1,
        mem_closedBall_zero_iff.mp hx.2, norm_nonneg x.fst, norm_nonneg x.snd]
    have hz0_sq : ‖z0‖ ^ 2 ≤ 2 := by
      rw [withLp_two_prod_norm_sq]; nlinarith [mem_closedBall_zero_iff.mp hz0_mem.1,
        mem_closedBall_zero_iff.mp hz0_mem.2, norm_nonneg z0.fst, norm_nonneg z0.snd]
    nlinarith [norm_sub_le x z0, norm_nonneg (x - z0), sq_nonneg (‖x‖ - ‖z0‖)]
  refine ⟨z, w, Lseq, iseq, hz_init, htraj, fun u hu v hv ↦ ?_⟩
  simpa only [Nat.cast_ofNat] using
    saddle_mirrorProx_gap_le (D := 8) (N := 4) hf_conv hf_conc hmod
      (fun x _ y _ ↦ by rw [hexact x y]; linarith)
      htraj (by rw [reducedLip_def]; linarith [hρ]) (by norm_num) hD (by norm_num) hu hv

end Papers.arxiv_2405_16140
