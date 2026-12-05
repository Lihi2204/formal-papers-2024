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

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Minimax Problem Setup and Second-Order Similarity

Core definitions and basic calculus lemmas for the distributed convex-concave minimax problem
$$\min_{x \in \mathcal{X}} \max_{y \in \mathcal{Y}} f(x, y) := \frac{1}{n} \sum_{i=1}^n f_i(x, y)$$
on the Euclidean product space `WithLp 2 (X × Y)` (with $z = (x, y)$), covering Assumptions 1–7,
convex-concave monotonicity and slice convexity/concavity, Lemma 2 (Lipschitz continuity of
$F_i - F$ under $\delta$-second-order similarity), and Proposition 1 (equivalence up to a factor of
$2$ between $\delta$-second-order similarity and $\delta$-average-second-order similarity).

## Main declarations

- `Papers.arxiv_2405_16126.SaddleSpace`: the $L^2$-product Hilbert space `WithLp 2 (X × Y)`.
- `Papers.arxiv_2405_16126.IsConvexConcave`,
  `Papers.arxiv_2405_16126.IsStronglyConvexConcave`: first-order convex-concave and
  $\mu$-strongly-convex-$\mu$-strongly-concave conditions (Assumptions 4 and 5), with slice
  convexity/concavity (`IsConvexConcave.convexOn_fst`, `IsConvexConcave.concaveOn_snd`) and
  monotonicity bounds.
- `Papers.arxiv_2405_16126.IsSecondOrderSimilar`,
  `Papers.arxiv_2405_16126.IsAverageSecondOrderSimilar`,
  `Papers.arxiv_2405_16126.IsMeanSquaredSimilar`: componentwise second-order similarity
  (Assumption 6), average operator-norm similarity (Assumption 7), and mean-squared second-order
  similarity.
- `Papers.arxiv_2405_16126.saddleOp`, `Papers.arxiv_2405_16126.avgOp`,
  `Papers.arxiv_2405_16126.avgObjective`: local saddle operators
  $F_i(x, y) = (\nabla_x f_i(x, y), -\nabla_y f_i(x, y))$ and global averages $F$ and $f$.
- `Papers.arxiv_2405_16126.lipschitz_sub_avgSaddleOp_of_secondOrderSimilar`: Lemma 2 (Lipschitz
  continuity of $F_i - F$ with constant $\delta$ under $\delta$-second-order similarity).
- `Papers.arxiv_2405_16126.isSecondOrderSimilar_of_average`,
  `Papers.arxiv_2405_16126.isAverageSecondOrderSimilar_of_secondOrderSimilar`: Proposition 1.

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.16126`):
- Section 2 (`\label{asm:set}`–`\label{asm:ss}`, lines 115–165).
- Appendix A (`\label{lem:ss}`, lines 718–775).

## Formalization notes

None.
-/

public section

open Filter Set Topology Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16126

/-! ### Product Hilbert Space and Saddle Operators -/

section SaddleSpaceBasic

/-- The stacked Euclidean product space $z = (x, y) \in X \times Y$ endowed with the $\ell^2$
inner product $\langle (x_1, y_1), (x_2, y_2) \rangle = \langle x_1, x_2 \rangle +
\langle y_1, y_2 \rangle$ and norm $\|(x, y)\|^2 = \|x\|^2 + \|y\|^2$. -/
abbrev SaddleSpace (X Y : Type*) := WithLp 2 (X × Y)

/-- Construct a point $z = (x, y)$ in `SaddleSpace X Y`. -/
@[expose] def mkZ {X Y : Type*} (x : X) (y : Y) : SaddleSpace X Y := WithLp.toLp 2 (x, y)

/-- Definitional unfolding of `mkZ`. -/
theorem mkZ_def {X Y : Type*} (x : X) (y : Y) : mkZ x y = WithLp.toLp 2 (x, y) := rfl

@[simp, grind =]
theorem mkZ_fst {X Y : Type*} (x : X) (y : Y) : (mkZ x y).fst = x := rfl

@[simp, grind =]
theorem mkZ_snd {X Y : Type*} (x : X) (y : Y) : (mkZ x y).snd = y := rfl

@[simp, grind =]
theorem mkZ_eta {X Y : Type*} (z : SaddleSpace X Y) : mkZ z.fst z.snd = z := rfl

/-- Extensionality for `SaddleSpace X Y`: two points coincide iff their `fst` and `snd`
components coincide. -/
theorem saddleSpace_ext {X Y : Type*} {z₁ z₂ : SaddleSpace X Y}
    (hfst : z₁.fst = z₂.fst) (hsnd : z₁.snd = z₂.snd) : z₁ = z₂ := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext hfst hsnd

@[simp, grind =]
theorem mkZ_add {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (x₁ x₂ : X) (y₁ y₂ : Y) :
    mkZ x₁ y₁ + mkZ x₂ y₂ = mkZ (x₁ + x₂) (y₁ + y₂) := rfl

@[simp, grind =]
theorem mkZ_sub {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (x₁ x₂ : X) (y₁ y₂ : Y) :
    mkZ x₁ y₁ - mkZ x₂ y₂ = mkZ (x₁ - x₂) (y₁ - y₂) := rfl

@[simp, grind =]
theorem mkZ_smul {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (c : ℝ) (x : X) (y : Y) :
    c • mkZ x y = mkZ (c • x) (c • y) := rfl

@[simp, grind =]
theorem mkZ_zero {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] :
    (mkZ (0 : X) (0 : Y)) = 0 := rfl

/-- First coordinate of a finite sum in `SaddleSpace X Y`. -/
theorem fst_sum {ι X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (s : Finset ι) (g : ι → SaddleSpace X Y) :
    (∑ i ∈ s, g i).fst = ∑ i ∈ s, (g i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (g a).fst + (∑ i ∈ s, g i).fst = _
    rw [ih]

/-- Second coordinate of a finite sum in `SaddleSpace X Y`. -/
theorem snd_sum {ι X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (s : Finset ι) (g : ι → SaddleSpace X Y) :
    (∑ i ∈ s, g i).snd = ∑ i ∈ s, (g i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (g a).snd + (∑ i ∈ s, g i).snd = _
    rw [ih]

/-- Squared norm identity $\|(x, y)\|^2 = \|x\|^2 + \|y\|^2$ on `SaddleSpace X Y`. -/
theorem norm_sq_eq {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (z : SaddleSpace X Y) :
    ‖z‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]

/-- Squared norm identity for `mkZ x y`. -/
@[simp, grind =]
theorem norm_mkZ_sq {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] (x : X) (y : Y) :
    ‖mkZ x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 :=
  norm_sq_eq (mkZ x y)

/-- The constraint product set $\mathcal{Z} = \mathcal{X} \times \mathcal{Y} \subseteq
\mathrm{SaddleSpace}\ X\ Y$. -/
@[expose] def prodConstraint {X Y : Type*} (Xset : Set X) (Yset : Set Y) : Set (SaddleSpace X Y) :=
  {z | z.fst ∈ Xset ∧ z.snd ∈ Yset}

/-- Definitional unfolding of `prodConstraint`. -/
theorem prodConstraint_def {X Y : Type*} (Xset : Set X) (Yset : Set Y) :
    prodConstraint Xset Yset = {z : SaddleSpace X Y | z.fst ∈ Xset ∧ z.snd ∈ Yset} := rfl

@[simp, grind =]
theorem mem_prodConstraint_iff {X Y : Type*} {Xset : Set X} {Yset : Set Y} {z : SaddleSpace X Y} :
    z ∈ prodConstraint Xset Yset ↔ z.fst ∈ Xset ∧ z.snd ∈ Yset := Iff.rfl

/-- `prodConstraint Xset Yset` is nonempty whenever both factors are nonempty. -/
theorem prodConstraint_nonempty {X Y : Type*} {Xset : Set X} {Yset : Set Y}
    (hX : Xset.Nonempty) (hY : Yset.Nonempty) :
    (prodConstraint Xset Yset).Nonempty := by
  obtain ⟨x, hx⟩ := hX
  obtain ⟨y, hy⟩ := hY
  exact ⟨mkZ x y, hx, hy⟩

/-- `prodConstraint Xset Yset` is convex whenever both factors are convex. -/
theorem prodConstraint_convex {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Xset : Set X} {Yset : Set Y}
    (hX : Convex ℝ Xset) (hY : Convex ℝ Yset) :
    Convex ℝ (prodConstraint Xset Yset) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  exact ⟨hX hz₁.1 hz₂.1 ha hb hab, hY hz₁.2 hz₂.2 ha hb hab⟩

/-- `prodConstraint Xset Yset` is closed whenever both factors are closed. -/
theorem prodConstraint_isClosed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {Xset : Set X} {Yset : Set Y} (hX : IsClosed Xset) (hY : IsClosed Yset) :
    IsClosed (prodConstraint Xset Yset) := by
  have hpre : prodConstraint Xset Yset =
      (@WithLp.ofLp 2 (X × Y)) ⁻¹' (Xset ×ˢ Yset) := rfl
  rw [hpre]
  exact (hX.prod hY).preimage (WithLp.prod_continuous_ofLp 2 X Y)

/-- Bounded diameter condition (Assumption 2): `‖z₁ - z₂‖ ≤ D` for all `z₁, z₂ ∈ Z`. -/
@[expose] def HasDiameterBound {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (Z : Set (SaddleSpace X Y)) (D : ℝ) : Prop :=
  ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, ‖z₁ - z₂‖ ≤ D

/-- Definitional unfolding of `HasDiameterBound`. -/
theorem hasDiameterBound_def {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (Z : Set (SaddleSpace X Y)) (D : ℝ) :
    HasDiameterBound Z D ↔ ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, ‖z₁ - z₂‖ ≤ D := Iff.rfl

/-- The saddle operator $F(x, y) = (\nabla_x f(x, y), -\nabla_y f(x, y))$ associated with partial
gradient maps `gx`, `gy`. -/
@[expose] def saddleOp {X Y : Type*} [Neg Y] (gx : X → Y → X) (gy : X → Y → Y)
    (z : SaddleSpace X Y) : SaddleSpace X Y :=
  mkZ (gx z.fst z.snd) (-gy z.fst z.snd)

/-- Definitional unfolding of `saddleOp`. -/
theorem saddleOp_def {X Y : Type*} [Neg Y] (gx : X → Y → X) (gy : X → Y → Y)
    (z : SaddleSpace X Y) :
    saddleOp gx gy z = mkZ (gx z.fst z.snd) (-gy z.fst z.snd) := rfl

@[simp, grind =]
theorem saddleOp_fst {X Y : Type*} [Neg Y] (gx : X → Y → X) (gy : X → Y → Y)
    (z : SaddleSpace X Y) :
    (saddleOp gx gy z).fst = gx z.fst z.snd := rfl

@[simp, grind =]
theorem saddleOp_snd {X Y : Type*} [Neg Y] (gx : X → Y → X) (gy : X → Y → Y)
    (z : SaddleSpace X Y) :
    (saddleOp gx gy z).snd = -gy z.fst z.snd := rfl

/-- Average objective $f(x, y) = \frac{1}{n} \sum_{i=1}^n f_i(x, y)$ over `n` nodes. -/
@[expose] noncomputable def avgObjective {X Y : Type*} {n : ℕ}
    (f : Fin n → SaddleSpace X Y → ℝ) (z : SaddleSpace X Y) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f i z

/-- Definitional unfolding of `avgObjective`. -/
theorem avgObjective_def {X Y : Type*} {n : ℕ}
    (f : Fin n → SaddleSpace X Y → ℝ) (z : SaddleSpace X Y) :
    avgObjective f z = (n : ℝ)⁻¹ * ∑ i : Fin n, f i z := rfl

/-- Average vector operator $F(z) = \frac{1}{n} \sum_{i=1}^n F_i(z)$ over `n` nodes. -/
@[expose] noncomputable def avgOp {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    (F : Fin n → SaddleSpace X Y → SaddleSpace X Y) (z : SaddleSpace X Y) : SaddleSpace X Y :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, F i z

/-- Definitional unfolding of `avgOp`. -/
theorem avgOp_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    (F : Fin n → SaddleSpace X Y → SaddleSpace X Y) (z : SaddleSpace X Y) :
    avgOp F z = ((n : ℝ)⁻¹) • ∑ i : Fin n, F i z := rfl

end SaddleSpaceBasic

section InnerSetup

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Inner product identity $\langle z_1, z_2 \rangle = \langle x_1, x_2 \rangle +
\langle y_1, y_2 \rangle$ on `SaddleSpace X Y`. -/
theorem inner_eq (z₁ z₂ : SaddleSpace X Y) :
    inner ℝ z₁ z₂ = inner ℝ z₁.fst z₂.fst + inner ℝ z₁.snd z₂.snd := by
  simp [WithLp.prod_inner_apply]

/-- Inner product identity for `mkZ`. -/
@[simp, grind =]
theorem inner_mkZ (x₁ x₂ : X) (y₁ y₂ : Y) :
    inner ℝ (mkZ x₁ y₁) (mkZ x₂ y₂) = inner ℝ x₁ x₂ + inner ℝ y₁ y₂ :=
  inner_eq (mkZ x₁ y₁) (mkZ x₂ y₂)

end InnerSetup

/-- The sign-flip involution $(x, y) \mapsto (x, -y)$ on `SaddleSpace X Y`, which is a linear
isometry converting full gradients $(\nabla_x f, \nabla_y f)$ into saddle operators
$F(x, y) = (\nabla_x f, -\nabla_y f)$. -/
@[expose] def signFlip (X Y : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] :
    SaddleSpace X Y →L[ℝ] SaddleSpace X Y where
  toFun z := mkZ z.fst (-z.snd)
  map_add' z₁ z₂ := by
    apply saddleSpace_ext
    · rfl
    · change -(z₁.snd + z₂.snd) = -z₁.snd + -z₂.snd
      abel
  map_smul' c z := by
    apply saddleSpace_ext
    · rfl
    · change -(c • z.snd) = c • (-z.snd)
      simp
  cont := by
    have h₁ : Continuous (fun z : SaddleSpace X Y ↦ (z.fst, -z.snd)) :=
      (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 X Y)).prodMk
        (continuous_neg.comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 X Y)))
    exact (WithLp.prod_continuous_toLp 2 X Y).comp h₁

section InnerSetup

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Definitional unfolding of `signFlip`. -/
theorem signFlip_def (z : SaddleSpace X Y) :
    signFlip X Y z = mkZ z.fst (-z.snd) := rfl

@[simp, grind =]
theorem signFlip_apply_fst (z : SaddleSpace X Y) : (signFlip X Y z).fst = z.fst := rfl

@[simp, grind =]
theorem signFlip_apply_snd (z : SaddleSpace X Y) : (signFlip X Y z).snd = -z.snd := rfl

/-- `signFlip` preserves norms: `‖signFlip X Y z‖ = ‖z‖`. -/
@[simp, grind =]
theorem norm_signFlip (z : SaddleSpace X Y) : ‖signFlip X Y z‖ = ‖z‖ := by
  have hsq : ‖signFlip X Y z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    simp [signFlip_def]
  nlinarith [norm_nonneg (signFlip X Y z), norm_nonneg z]

/-- The operator norm of `signFlip` is at most `1`. -/
theorem opNorm_signFlip_le : ‖signFlip X Y‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    rw [one_mul, norm_signFlip]

/-- The full gradient map `gradF f z` of a differentiable scalar function `f : SaddleSpace X Y → ℝ`
on a complete inner product space, characterized by `HasGradientAt f (gradF f z) z`. -/
@[expose] noncomputable def gradF [CompleteSpace X] [CompleteSpace Y]
    (f : SaddleSpace X Y → ℝ) (z : SaddleSpace X Y) : SaddleSpace X Y :=
  gradient f z

/-- Definitional unfolding of `gradF`. -/
theorem gradF_def [CompleteSpace X] [CompleteSpace Y]
    (f : SaddleSpace X Y → ℝ) (z : SaddleSpace X Y) :
    gradF f z = gradient f z := rfl

/-- The canonical saddle operator $F_f(z) = (\nabla_x f(x, y), -\nabla_y f(x, y))$ obtained by
applying `signFlip` to the full gradient `gradient f z`. -/
@[expose] noncomputable def canonicalSaddleOp [CompleteSpace X] [CompleteSpace Y]
    (f : SaddleSpace X Y → ℝ) (z : SaddleSpace X Y) : SaddleSpace X Y :=
  signFlip X Y (gradient f z)

/-- Definitional unfolding of `canonicalSaddleOp`. -/
theorem canonicalSaddleOp_def [CompleteSpace X] [CompleteSpace Y]
    (f : SaddleSpace X Y → ℝ) (z : SaddleSpace X Y) :
    canonicalSaddleOp f z = signFlip X Y (gradient f z) := rfl

/-- If `f` is differentiable everywhere, the gradient of `avgObjective f` is the average of the
gradients of `f i`. -/
theorem gradient_avgObjective [CompleteSpace X] [CompleteSpace Y]
    {n : ℕ} {f : Fin n → SaddleSpace X Y → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) (z : SaddleSpace X Y) :
    gradient (avgObjective f) z = ((n : ℝ)⁻¹) • ∑ i : Fin n, gradient (f i) z := by
  have hsum : HasFDerivAt (fun w ↦ ∑ i : Fin n, f i w)
      (InnerProductSpace.toDual ℝ (SaddleSpace X Y) (∑ i : Fin n, gradient (f i) z)) z := by
    rw [map_sum]
    exact HasFDerivAt.fun_sum (u := Finset.univ) (A := fun i w ↦ f i w)
      (A' := fun i ↦ InnerProductSpace.toDual ℝ (SaddleSpace X Y) (gradient (f i) z))
      (x := z) (fun i _ ↦ (hf i z).hasGradientAt.hasFDerivAt)
  have hsmul : HasGradientAt (avgObjective f) (((n : ℝ)⁻¹) • ∑ i : Fin n, gradient (f i) z) z := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact hsum.const_smul (n : ℝ)⁻¹
  exact hsmul.gradient

/-- Linearity of `canonicalSaddleOp` under finite averaging: the canonical saddle operator of
`avgObjective f` is `avgOp (fun i ↦ canonicalSaddleOp (f i))`. -/
theorem canonicalSaddleOp_avgObjective [CompleteSpace X] [CompleteSpace Y]
    {n : ℕ} {f : Fin n → SaddleSpace X Y → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) (z : SaddleSpace X Y) :
    canonicalSaddleOp (avgObjective f) z =
      avgOp (fun i ↦ canonicalSaddleOp (f i)) z := by
  rw [canonicalSaddleOp_def, gradient_avgObjective hf, map_smul, map_sum, avgOp_def]
  rfl

/-- The Hessian operator $\nabla^2 f(z) : E \to_L E$ defined as the Fréchet derivative of
`gradient f` at `z`. -/
@[expose] noncomputable def hessianOp [CompleteSpace X] [CompleteSpace Y]
    (f : SaddleSpace X Y → ℝ) (z : SaddleSpace X Y) :
    SaddleSpace X Y →L[ℝ] SaddleSpace X Y :=
  fderiv ℝ (gradient f) z

/-- Definitional unfolding of `hessianOp`. -/
theorem hessianOp_def [CompleteSpace X] [CompleteSpace Y]
    (f : SaddleSpace X Y → ℝ) (z : SaddleSpace X Y) :
    hessianOp f z = fderiv ℝ (gradient f) z := rfl

/-- Linearity of `hessianOp` under finite averaging when every `gradient (f i)` is
differentiable. -/
theorem hessianOp_avgObjective [CompleteSpace X] [CompleteSpace Y]
    {n : ℕ} {f : Fin n → SaddleSpace X Y → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i))
    (hgrad : ∀ i, Differentiable ℝ (gradient (f i)))
    (z : SaddleSpace X Y) :
    hessianOp (avgObjective f) z = ((n : ℝ)⁻¹) • ∑ i : Fin n, hessianOp (f i) z := by
  have heq : gradient (avgObjective f) = fun w ↦ ((n : ℝ)⁻¹) • ∑ i : Fin n, gradient (f i) w := by
    ext w
    exact gradient_avgObjective hf w
  rw [hessianOp_def, heq]
  have hsum : HasFDerivAt (fun w ↦ ∑ i : Fin n, gradient (f i) w)
      (∑ i : Fin n, fderiv ℝ (gradient (f i)) z) z :=
    HasFDerivAt.fun_sum (u := Finset.univ) (A := fun i w ↦ gradient (f i) w)
      (A' := fun i ↦ fderiv ℝ (gradient (f i)) z) (x := z)
      (fun i _ ↦ (hgrad i z).hasFDerivAt)
  exact (hsum.const_smul (n : ℝ)⁻¹).fderiv

end InnerSetup

/-! ### Assumptions 3–7: Smoothness, Convexity-Concavity, and Second-Order Similarity -/

section Assumptions

/-- $L$-smoothness of a saddle operator $F : \mathrm{SaddleSpace}\ X\ Y \to
\mathrm{SaddleSpace}\ X\ Y$ (Assumption 3): $\|F(z_1) - F(z_2)\| \le L \|z_1 - z_2\|$. -/
@[expose] def IsSmoothOp {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (F : SaddleSpace X Y → SaddleSpace X Y) (L : ℝ) : Prop :=
  ∀ z₁ z₂, ‖F z₁ - F z₂‖ ≤ L * ‖z₁ - z₂‖

/-- Definitional unfolding of `IsSmoothOp`. -/
theorem isSmoothOp_def {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (F : SaddleSpace X Y → SaddleSpace X Y) (L : ℝ) :
    IsSmoothOp F L ↔ ∀ z₁ z₂, ‖F z₁ - F z₂‖ ≤ L * ‖z₁ - z₂‖ := Iff.rfl

/-- Average of $L$-smooth operators is $L$-smooth. -/
theorem isSmoothOp_avgOp {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} (hn : 0 < n)
    {F : Fin n → SaddleSpace X Y → SaddleSpace X Y} {L : ℝ}
    (hF : ∀ i, IsSmoothOp (F i) L) :
    IsSmoothOp (avgOp F) L := by
  intro z₁ z₂
  rw [avgOp_def, avgOp_def, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (F i z₁ - F i z₂)‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖F i z₁ - F i z₂‖ := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (L * ‖z₁ - z₂‖) := by
        gcongr with i
        exact hF i z₁ z₂
    _ = (n : ℝ)⁻¹ * ((n : ℝ) * (L * ‖z₁ - z₂‖)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = L * ‖z₁ - z₂‖ := by
        field_simp [hnR.ne']

/-- Mean-squared (variance-form) $\delta$-second-order similarity:
$\frac{1}{n} \sum_{i=1}^n \|(F_i - F)(z_1) - (F_i - F)(z_2)\|^2 \le \delta^2 \|z_1 - z_2\|^2$. -/
@[expose] def IsMeanSquaredSimilar {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    (F : Fin n → SaddleSpace X Y → SaddleSpace X Y) (δ : ℝ) : Prop :=
  ∀ z₁ z₂, (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖(F i z₁ - avgOp F z₁) - (F i z₂ - avgOp F z₂)‖ ^ 2 ≤ δ ^ 2 * ‖z₁ - z₂‖ ^ 2

/-- Definitional unfolding of `IsMeanSquaredSimilar`. -/
theorem isMeanSquaredSimilar_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    (F : Fin n → SaddleSpace X Y → SaddleSpace X Y) (δ : ℝ) :
    IsMeanSquaredSimilar F δ ↔
      ∀ z₁ z₂, (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖(F i z₁ - avgOp F z₁) - (F i z₂ - avgOp F z₂)‖ ^ 2 ≤ δ ^ 2 * ‖z₁ - z₂‖ ^ 2 :=
  Iff.rfl

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- First-order convex-concave condition (Assumption 4) for `f` with saddle operator `F`:
$f(x, y) \ge f(x', y) + \langle F_x(x', y), x - x' \rangle$ and
$f(x, y) \le f(x, y') + \langle -F_y(x, y'), y - y' \rangle$. -/
@[expose] def IsConvexConcave (f : SaddleSpace X Y → ℝ)
    (F : SaddleSpace X Y → SaddleSpace X Y) : Prop :=
  (∀ x x' y, f (mkZ x y) ≥ f (mkZ x' y) + inner ℝ (F (mkZ x' y)).fst (x - x')) ∧
  (∀ x y y', f (mkZ x y) ≤ f (mkZ x y') - inner ℝ (F (mkZ x y')).snd (y - y'))

/-- Definitional unfolding of `IsConvexConcave`. -/
theorem isConvexConcave_def (f : SaddleSpace X Y → ℝ)
    (F : SaddleSpace X Y → SaddleSpace X Y) :
    IsConvexConcave f F ↔
      (∀ x x' y, f (mkZ x y) ≥ f (mkZ x' y) + inner ℝ (F (mkZ x' y)).fst (x - x')) ∧
      (∀ x y y', f (mkZ x y) ≤ f (mkZ x y') - inner ℝ (F (mkZ x y')).snd (y - y')) := Iff.rfl

/-- $\mu$-strongly-convex-$\mu$-strongly-concave condition (Assumption 5):
$f(x, y) - \frac{\mu}{2}\|x\|^2 + \frac{\mu}{2}\|y\|^2$ is convex-concave, equivalently
the first-order quadratic lower/upper bounds hold with curvature $\mu$. -/
@[expose] def IsStronglyConvexConcave (f : SaddleSpace X Y → ℝ)
    (F : SaddleSpace X Y → SaddleSpace X Y) (μ : ℝ) : Prop :=
  (∀ x x' y, f (mkZ x y) ≥
      f (mkZ x' y) + inner ℝ (F (mkZ x' y)).fst (x - x') + (μ / 2) * ‖x - x'‖ ^ 2) ∧
  (∀ x y y', f (mkZ x y) ≤
      f (mkZ x y') - inner ℝ (F (mkZ x y')).snd (y - y') - (μ / 2) * ‖y - y'‖ ^ 2)

/-- Definitional unfolding of `IsStronglyConvexConcave`. -/
theorem isStronglyConvexConcave_def (f : SaddleSpace X Y → ℝ)
    (F : SaddleSpace X Y → SaddleSpace X Y) (μ : ℝ) :
    IsStronglyConvexConcave f F μ ↔
      (∀ x x' y, f (mkZ x y) ≥
        f (mkZ x' y) + inner ℝ (F (mkZ x' y)).fst (x - x') + (μ / 2) * ‖x - x'‖ ^ 2) ∧
      (∀ x y y', f (mkZ x y) ≤
        f (mkZ x y') - inner ℝ (F (mkZ x y')).snd (y - y') - (μ / 2) * ‖y - y'‖ ^ 2) := Iff.rfl

/-- Equivalence between `IsStronglyConvexConcave` and `IsConvexConcave` of the shifted function
$f(x, y) - \frac{\mu}{2}\|x\|^2 + \frac{\mu}{2}\|y\|^2$ with shifted saddle operator
$F(x, y) - \mu (x, y)$. -/
theorem isStronglyConvexConcave_iff_shifted (f : SaddleSpace X Y → ℝ)
    (F : SaddleSpace X Y → SaddleSpace X Y) (μ : ℝ) :
    IsStronglyConvexConcave f F μ ↔
      IsConvexConcave
        (fun z ↦ f z - (μ / 2) * ‖z.fst‖ ^ 2 + (μ / 2) * ‖z.snd‖ ^ 2)
        (fun z ↦ F z - μ • z) := by
  have hlinX : ∀ (g u v : X),
      inner ℝ (g - μ • v) (u - v) =
        inner ℝ g (u - v) - μ * (inner ℝ v u - ‖v‖ ^ 2) := by
    intro g u v
    rw [inner_sub_left, inner_smul_left, inner_sub_right v u v, real_inner_self_eq_norm_sq]
    simp [conj_trivial]
  have hlinY : ∀ (g u v : Y),
      inner ℝ (g - μ • v) (u - v) =
        inner ℝ g (u - v) - μ * (inner ℝ v u - ‖v‖ ^ 2) := by
    intro g u v
    rw [inner_sub_left, inner_smul_left, inner_sub_right v u v, real_inner_self_eq_norm_sq]
    simp [conj_trivial]
  constructor
  · rintro ⟨hcx, hcc⟩
    refine ⟨fun x x' y ↦ ?_, fun x y y' ↦ ?_⟩
    · have h := hcx x x' y
      have hnorm : ‖x - x'‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x' x + ‖x'‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_comm]
      have hlin := hlinX (F (mkZ x' y)).fst x x'
      change f (mkZ x y) - (μ / 2) * ‖x‖ ^ 2 + (μ / 2) * ‖y‖ ^ 2 ≥
        f (mkZ x' y) - (μ / 2) * ‖x'‖ ^ 2 + (μ / 2) * ‖y‖ ^ 2 +
          inner ℝ ((F (mkZ x' y)).fst - μ • x') (x - x')
      rw [hnorm] at h
      rw [hlin]
      linarith
    · have h := hcc x y y'
      have hnorm : ‖y - y'‖ ^ 2 = ‖y‖ ^ 2 - 2 * inner ℝ y' y + ‖y'‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_comm]
      have hlin := hlinY (F (mkZ x y')).snd y y'
      change f (mkZ x y) - (μ / 2) * ‖x‖ ^ 2 + (μ / 2) * ‖y‖ ^ 2 ≤
        f (mkZ x y') - (μ / 2) * ‖x‖ ^ 2 + (μ / 2) * ‖y'‖ ^ 2 -
          inner ℝ ((F (mkZ x y')).snd - μ • y') (y - y')
      rw [hnorm] at h
      rw [hlin]
      linarith
  · rintro ⟨hcx, hcc⟩
    refine ⟨fun x x' y ↦ ?_, fun x y y' ↦ ?_⟩
    · have h : f (mkZ x y) - (μ / 2) * ‖x‖ ^ 2 + (μ / 2) * ‖y‖ ^ 2 ≥
          f (mkZ x' y) - (μ / 2) * ‖x'‖ ^ 2 + (μ / 2) * ‖y‖ ^ 2 +
            inner ℝ ((F (mkZ x' y)).fst - μ • x') (x - x') := hcx x x' y
      have hnorm : ‖x - x'‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x' x + ‖x'‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_comm]
      have hlin := hlinX (F (mkZ x' y)).fst x x'
      rw [hlin] at h
      rw [hnorm]
      linarith
    · have h : f (mkZ x y) - (μ / 2) * ‖x‖ ^ 2 + (μ / 2) * ‖y‖ ^ 2 ≤
          f (mkZ x y') - (μ / 2) * ‖x‖ ^ 2 + (μ / 2) * ‖y'‖ ^ 2 -
            inner ℝ ((F (mkZ x y')).snd - μ • y') (y - y') := hcc x y y'
      have hnorm : ‖y - y'‖ ^ 2 = ‖y‖ ^ 2 - 2 * inner ℝ y' y + ‖y'‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_comm]
      have hlin := hlinY (F (mkZ x y')).snd y y'
      rw [hlin] at h
      rw [hnorm]
      linarith

/-- Convex-concave is equivalent to `0`-strongly-convex-concave. -/
theorem isConvexConcave_iff_strongly_zero (f : SaddleSpace X Y → ℝ)
    (F : SaddleSpace X Y → SaddleSpace X Y) :
    IsConvexConcave f F ↔ IsStronglyConvexConcave f F 0 := by
  simp [IsConvexConcave, IsStronglyConvexConcave]

/-- Every $\mu$-strongly-convex-concave function with $\mu \ge 0$ is convex-concave. -/
theorem IsStronglyConvexConcave.isConvexConcave {f : SaddleSpace X Y → ℝ}
    {F : SaddleSpace X Y → SaddleSpace X Y} {μ : ℝ} (hμ : 0 ≤ μ)
    (h : IsStronglyConvexConcave f F μ) : IsConvexConcave f F := by
  refine ⟨fun x x' y ↦ ?_, fun x y y' ↦ ?_⟩
  · have h1 := h.1 x x' y
    have h2 : 0 ≤ (μ / 2) * ‖x - x'‖ ^ 2 := by positivity
    linarith
  · have h1 := h.2 x y y'
    have h2 : 0 ≤ (μ / 2) * ‖y - y'‖ ^ 2 := by positivity
    linarith

/-- A convex-concave function is convex in its first argument on any convex set `Xset`. -/
theorem IsConvexConcave.convexOn_fst {f : SaddleSpace X Y → ℝ}
    {F : SaddleSpace X Y → SaddleSpace X Y} (hcc : IsConvexConcave f F)
    {Xset : Set X} (hX : Convex ℝ Xset) (y : Y) :
    ConvexOn ℝ Xset (fun x ↦ f (mkZ x y)) := by
  refine ⟨hX, fun x _ x' _ a b ha hb hab ↦ ?_⟩
  set u : X := a • x + b • x'
  have h1 := hcc.1 x u y
  have h2 := hcc.1 x' u y
  have hcomb : a • (x - u) + b • (x' - u) = 0 := by
    calc a • (x - u) + b • (x' - u)
        = (a • x + b • x') - (a + b) • u := by
          rw [smul_sub, smul_sub, add_smul]; abel
      _ = u - (1 : ℝ) • u := by rw [hab]
      _ = 0 := by rw [one_smul, sub_self]
  have hlin : a * inner ℝ (F (mkZ u y)).fst (x - u) +
      b * inner ℝ (F (mkZ u y)).fst (x' - u) = 0 := by
    calc a * inner ℝ (F (mkZ u y)).fst (x - u) +
          b * inner ℝ (F (mkZ u y)).fst (x' - u)
        = inner ℝ (F (mkZ u y)).fst (a • (x - u) + b • (x' - u)) := by
          rw [inner_add_right, inner_smul_right, inner_smul_right]
      _ = 0 := by rw [hcomb, inner_zero_right]
  have hmul1 := mul_le_mul_of_nonneg_left h1 ha
  have hmul2 := mul_le_mul_of_nonneg_left h2 hb
  calc f (mkZ (a • x + b • x') y)
      = (a + b) * f (mkZ u y) := by rw [hab, one_mul]
    _ = a * f (mkZ u y) + b * f (mkZ u y) +
          (a * inner ℝ (F (mkZ u y)).fst (x - u) +
            b * inner ℝ (F (mkZ u y)).fst (x' - u)) := by
        rw [hlin]; ring
    _ = a * (f (mkZ u y) + inner ℝ (F (mkZ u y)).fst (x - u)) +
          b * (f (mkZ u y) + inner ℝ (F (mkZ u y)).fst (x' - u)) := by ring
    _ ≤ a * f (mkZ x y) + b * f (mkZ x' y) := add_le_add hmul1 hmul2
    _ = a • f (mkZ x y) + b • f (mkZ x' y) := by simp only [smul_eq_mul]

/-- A convex-concave function is concave in its second argument on any convex set `Yset`. -/
theorem IsConvexConcave.concaveOn_snd {f : SaddleSpace X Y → ℝ}
    {F : SaddleSpace X Y → SaddleSpace X Y} (hcc : IsConvexConcave f F)
    (x : X) {Yset : Set Y} (hY : Convex ℝ Yset) :
    ConcaveOn ℝ Yset (fun y ↦ f (mkZ x y)) := by
  refine ⟨hY, fun y _ y' _ a b ha hb hab ↦ ?_⟩
  set u : Y := a • y + b • y'
  have h1 := hcc.2 x y u
  have h2 := hcc.2 x y' u
  have hcomb : a • (y - u) + b • (y' - u) = 0 := by
    calc a • (y - u) + b • (y' - u)
        = (a • y + b • y') - (a + b) • u := by
          rw [smul_sub, smul_sub, add_smul]; abel
      _ = u - (1 : ℝ) • u := by rw [hab]
      _ = 0 := by rw [one_smul, sub_self]
  have hlin : a * inner ℝ (F (mkZ x u)).snd (y - u) +
      b * inner ℝ (F (mkZ x u)).snd (y' - u) = 0 := by
    calc a * inner ℝ (F (mkZ x u)).snd (y - u) +
          b * inner ℝ (F (mkZ x u)).snd (y' - u)
        = inner ℝ (F (mkZ x u)).snd (a • (y - u) + b • (y' - u)) := by
          rw [inner_add_right, inner_smul_right, inner_smul_right]
      _ = 0 := by rw [hcomb, inner_zero_right]
  have hmul1 := mul_le_mul_of_nonneg_left h1 ha
  have hmul2 := mul_le_mul_of_nonneg_left h2 hb
  calc a • f (mkZ x y) + b • f (mkZ x y')
      = a * f (mkZ x y) + b * f (mkZ x y') := by simp only [smul_eq_mul]
    _ ≤ a * (f (mkZ x u) - inner ℝ (F (mkZ x u)).snd (y - u)) +
          b * (f (mkZ x u) - inner ℝ (F (mkZ x u)).snd (y' - u)) := add_le_add hmul1 hmul2
    _ = (a + b) * f (mkZ x u) -
          (a * inner ℝ (F (mkZ x u)).snd (y - u) +
            b * inner ℝ (F (mkZ x u)).snd (y' - u)) := by ring
    _ = f (mkZ x (a • y + b • y')) := by rw [hlin, sub_zero, hab, one_mul]

/-- Linearization bound for a convex-concave function:
$f(x, y') - f(x', y) \le \langle F(x, y), (x, y) - (x', y') \rangle$. -/
theorem sub_le_inner_saddleOp_of_convexConcave {f : SaddleSpace X Y → ℝ}
    {F : SaddleSpace X Y → SaddleSpace X Y} (h : IsConvexConcave f F)
    (z z' : SaddleSpace X Y) :
    f (mkZ z.fst z'.snd) - f (mkZ z'.fst z.snd) ≤ inner ℝ (F z) (z - z') := by
  have hx := h.1 z'.fst z.fst z.snd
  have hy := h.2 z.fst z'.snd z.snd
  rw [mkZ_eta] at hx hy
  have hinner : inner ℝ (F z) (z - z') =
      inner ℝ (F z).fst (z.fst - z'.fst) + inner ℝ (F z).snd (z.snd - z'.snd) := by
    rw [inner_eq]; rfl
  have hnegx : inner ℝ (F z).fst (z'.fst - z.fst) = -inner ℝ (F z).fst (z.fst - z'.fst) := by
    rw [← inner_neg_right, neg_sub]
  have hnegy : inner ℝ (F z).snd (z'.snd - z.snd) = -inner ℝ (F z).snd (z.snd - z'.snd) := by
    rw [← inner_neg_right, neg_sub]
  linarith

/-- Strong monotonicity of the saddle operator $F$ of a $\mu$-strongly-convex-$\mu$-strongly-concave
function: $\langle F(z_1) - F(z_2), z_1 - z_2 \rangle \ge \mu \|z_1 - z_2\|^2$. -/
theorem inner_saddleOp_sub_ge_of_stronglyConvexConcave {f : SaddleSpace X Y → ℝ}
    {F : SaddleSpace X Y → SaddleSpace X Y} {μ : ℝ}
    (h : IsStronglyConvexConcave f F μ) (z₁ z₂ : SaddleSpace X Y) :
    μ * ‖z₁ - z₂‖ ^ 2 ≤ inner ℝ (F z₁ - F z₂) (z₁ - z₂) := by
  have hx₁ := h.1 z₂.fst z₁.fst z₁.snd
  have hx₂ := h.1 z₁.fst z₂.fst z₂.snd
  have hy₁ := h.2 z₁.fst z₂.snd z₁.snd
  have hy₂ := h.2 z₂.fst z₁.snd z₂.snd
  rw [mkZ_eta] at hx₁ hx₂ hy₁ hy₂
  have hnx : ‖z₂.fst - z₁.fst‖ ^ 2 = ‖z₁.fst - z₂.fst‖ ^ 2 := by rw [norm_sub_rev]
  have hny : ‖z₂.snd - z₁.snd‖ ^ 2 = ‖z₁.snd - z₂.snd‖ ^ 2 := by rw [norm_sub_rev]
  have hinner : inner ℝ (F z₁ - F z₂) (z₁ - z₂) =
      inner ℝ (F z₁).fst (z₁.fst - z₂.fst) - inner ℝ (F z₂).fst (z₁.fst - z₂.fst) +
      (inner ℝ (F z₁).snd (z₁.snd - z₂.snd) - inner ℝ (F z₂).snd (z₁.snd - z₂.snd)) := by
    rw [inner_sub_left, inner_eq, inner_eq]
    have h1 : (z₁ - z₂).fst = z₁.fst - z₂.fst := rfl
    have h2 : (z₁ - z₂).snd = z₁.snd - z₂.snd := rfl
    rw [h1, h2]
    ring
  have hnegx₁ : inner ℝ (F z₁).fst (z₂.fst - z₁.fst) =
      -inner ℝ (F z₁).fst (z₁.fst - z₂.fst) := by
    rw [← inner_neg_right, neg_sub]
  have hnegy₁ : inner ℝ (F z₁).snd (z₂.snd - z₁.snd) =
      -inner ℝ (F z₁).snd (z₁.snd - z₂.snd) := by
    rw [← inner_neg_right, neg_sub]
  have hnorm : ‖z₁ - z₂‖ ^ 2 = ‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd - z₂.snd‖ ^ 2 := norm_sq_eq (z₁ - z₂)
  rw [hnx] at hx₁
  rw [hny] at hy₁
  rw [hnorm]
  linarith

/-- Monotonicity of the saddle operator $F$ of a convex-concave function:
$\langle F(z_1) - F(z_2), z_1 - z_2 \rangle \ge 0$. -/
theorem inner_saddleOp_sub_nonneg_of_convexConcave {f : SaddleSpace X Y → ℝ}
    {F : SaddleSpace X Y → SaddleSpace X Y} (h : IsConvexConcave f F)
    (z₁ z₂ : SaddleSpace X Y) :
    0 ≤ inner ℝ (F z₁ - F z₂) (z₁ - z₂) := by
  have h0 := inner_saddleOp_sub_ge_of_stronglyConvexConcave
    ((isConvexConcave_iff_strongly_zero f F).mp h) z₁ z₂
  simpa using h0

/-- The average of convex-concave local functions is convex-concave. -/
theorem isConvexConcave_avgObjective {n : ℕ}
    {f : Fin n → SaddleSpace X Y → ℝ}
    {F : Fin n → SaddleSpace X Y → SaddleSpace X Y}
    (h : ∀ i, IsConvexConcave (f i) (F i)) :
    IsConvexConcave (avgObjective f) (avgOp F) := by
  have hinv : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  refine ⟨fun x x' y ↦ ?_, fun x y y' ↦ ?_⟩
  · rw [avgObjective_def, avgObjective_def, avgOp_def]
    have hfst : (((n : ℝ)⁻¹) • ∑ i : Fin n, F i (mkZ x' y)).fst =
        ((n : ℝ)⁻¹) • ∑ i : Fin n, (F i (mkZ x' y)).fst := by
      change ((n : ℝ)⁻¹) • (∑ i : Fin n, F i (mkZ x' y)).fst = _
      rw [fst_sum]
    rw [hfst, inner_smul_left, sum_inner]
    simp only [conj_trivial]
    have hsum : ∑ i : Fin n, f i (mkZ x y) ≥
        ∑ i : Fin n, (f i (mkZ x' y) + inner ℝ (F i (mkZ x' y)).fst (x - x')) :=
      Finset.sum_le_sum fun i _ ↦ (h i).1 x x' y
    rw [Finset.sum_add_distrib] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum hinv
    linarith
  · rw [avgObjective_def, avgObjective_def, avgOp_def]
    have hsnd : (((n : ℝ)⁻¹) • ∑ i : Fin n, F i (mkZ x y')).snd =
        ((n : ℝ)⁻¹) • ∑ i : Fin n, (F i (mkZ x y')).snd := by
      change ((n : ℝ)⁻¹) • (∑ i : Fin n, F i (mkZ x y')).snd = _
      rw [snd_sum]
    rw [hsnd, inner_smul_left, sum_inner]
    simp only [conj_trivial]
    have hsum : ∑ i : Fin n, f i (mkZ x y) ≤
        ∑ i : Fin n, (f i (mkZ x y') - inner ℝ (F i (mkZ x y')).snd (y - y')) :=
      Finset.sum_le_sum fun i _ ↦ (h i).2 x y y'
    rw [Finset.sum_sub_distrib] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum hinv
    linarith

/-- Componentwise $\delta$-second-order similarity (Assumption 6): each $f_i$ is twice
differentiable and $\|\nabla^2 f_i(z) - \nabla^2 f(z)\| \le \delta$ for all $i \in [n]$ and
$z \in X \times Y$. -/
@[expose] def IsSecondOrderSimilar [CompleteSpace X] [CompleteSpace Y]
    {n : ℕ} (f : Fin n → SaddleSpace X Y → ℝ) (δ : ℝ) : Prop :=
  (∀ i, Differentiable ℝ (f i)) ∧
  (∀ i, Differentiable ℝ (gradient (f i))) ∧
  ∀ i z, ‖hessianOp (f i) z - hessianOp (avgObjective f) z‖ ≤ δ

/-- Definitional unfolding of `IsSecondOrderSimilar`. -/
theorem isSecondOrderSimilar_def [CompleteSpace X] [CompleteSpace Y]
    {n : ℕ} (f : Fin n → SaddleSpace X Y → ℝ) (δ : ℝ) :
    IsSecondOrderSimilar f δ ↔
      (∀ i, Differentiable ℝ (f i)) ∧
      (∀ i, Differentiable ℝ (gradient (f i))) ∧
      ∀ i z, ‖hessianOp (f i) z - hessianOp (avgObjective f) z‖ ≤ δ := Iff.rfl

/-- Average $\delta$-second-order similarity (Assumption 7): each $f_i$ is twice differentiable and
$\frac{1}{n} \sum_{i=1}^n \|\nabla^2 f_i(z) - \nabla^2 f_j(z)\|^2 \le \delta^2$ for all
$z$ and $j \in [n]$. -/
@[expose] def IsAverageSecondOrderSimilar [CompleteSpace X] [CompleteSpace Y]
    {n : ℕ} (f : Fin n → SaddleSpace X Y → ℝ) (δ : ℝ) : Prop :=
  (∀ i, Differentiable ℝ (f i)) ∧
  (∀ i, Differentiable ℝ (gradient (f i))) ∧
  ∀ j z, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖hessianOp (f i) z - hessianOp (f j) z‖ ^ 2 ≤ δ ^ 2

/-- Definitional unfolding of `IsAverageSecondOrderSimilar`. -/
theorem isAverageSecondOrderSimilar_def [CompleteSpace X] [CompleteSpace Y]
    {n : ℕ} (f : Fin n → SaddleSpace X Y → ℝ) (δ : ℝ) :
    IsAverageSecondOrderSimilar f δ ↔
      (∀ i, Differentiable ℝ (f i)) ∧
      (∀ i, Differentiable ℝ (gradient (f i))) ∧
      ∀ j z, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖hessianOp (f i) z - hessianOp (f j) z‖ ^ 2 ≤ δ ^ 2 :=
  Iff.rfl

/-! ### Lemma 2 and Proposition 1 -/

/-- **Lemma 2**: Under $\delta$-second-order similarity (Assumption 6),
for every node $i \in [n]$, the difference operator $F_i - F$ is $\delta$-Lipschitz continuous:
$\|(F_i(z_1) - F(z_1)) - (F_i(z_2) - F(z_2))\| \le \delta \|z_1 - z_2\|$. -/
theorem lipschitz_sub_avgSaddleOp_of_secondOrderSimilar
    [CompleteSpace X] [CompleteSpace Y]
    {n : ℕ} {f : Fin n → SaddleSpace X Y → ℝ} {δ : ℝ}
    (hss : IsSecondOrderSimilar f δ) (i : Fin n) (z₁ z₂ : SaddleSpace X Y) :
    ‖(canonicalSaddleOp (f i) z₁ - canonicalSaddleOp (avgObjective f) z₁) -
      (canonicalSaddleOp (f i) z₂ - canonicalSaddleOp (avgObjective f) z₂)‖ ≤
      δ * ‖z₁ - z₂‖ := by
  obtain ⟨hf, hgrad, hhess⟩ := hss
  have hdiff_avg : Differentiable ℝ (gradient (avgObjective f)) := by
    have heq : gradient (avgObjective f) = fun w ↦ ((n : ℝ)⁻¹) • ∑ j : Fin n, gradient (f j) w := by
      ext w
      exact gradient_avgObjective hf w
    rw [heq]
    exact (Differentiable.fun_sum fun j _ ↦ hgrad j).const_smul (n : ℝ)⁻¹
  set g : SaddleSpace X Y → SaddleSpace X Y :=
    fun w ↦ gradient (f i) w - gradient (avgObjective f) w
  have hg_diff : Differentiable ℝ g := (hgrad i).sub hdiff_avg
  have hbound : ∀ w, ‖fderiv ℝ g w‖ ≤ δ := by
    intro w
    have hfd : fderiv ℝ g w = hessianOp (f i) w - hessianOp (avgObjective f) w :=
      ((hgrad i w).hasFDerivAt.sub (hdiff_avg w).hasFDerivAt).fderiv
    rw [hfd]
    exact hhess i w
  have hmv : ‖g z₁ - g z₂‖ ≤ δ * ‖z₁ - z₂‖ := by
    have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := g) (s := Set.univ) (fun w _ ↦ hg_diff w) (fun w _ ↦ hbound w) convex_univ
      (Set.mem_univ z₂) (Set.mem_univ z₁)
    simpa only [g] using hlip
  have hflip :
      (canonicalSaddleOp (f i) z₁ - canonicalSaddleOp (avgObjective f) z₁) -
        (canonicalSaddleOp (f i) z₂ - canonicalSaddleOp (avgObjective f) z₂) =
      signFlip X Y (g z₁ - g z₂) := by
    simp only [canonicalSaddleOp_def, g, map_sub]
  rw [hflip, norm_signFlip]
  exact hmv

/-- Componentwise $\delta$-second-order similarity implies $\delta$-mean-squared similarity of the
canonical saddle operators. -/
theorem isMeanSquaredSimilar_of_secondOrderSimilar
    [CompleteSpace X] [CompleteSpace Y]
    {n : ℕ} (hn : 0 < n) {f : Fin n → SaddleSpace X Y → ℝ} {δ : ℝ}
    (hss : IsSecondOrderSimilar f δ) :
    IsMeanSquaredSimilar (fun i ↦ canonicalSaddleOp (f i)) δ := by
  intro z₁ z₂
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have havg : ∀ z, avgOp (fun i ↦ canonicalSaddleOp (f i)) z =
      canonicalSaddleOp (avgObjective f) z :=
    fun z ↦ (canonicalSaddleOp_avgObjective hss.1 z).symm
  simp_rw [havg]
  calc (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖(canonicalSaddleOp (f i) z₁ - canonicalSaddleOp (avgObjective f) z₁) -
          (canonicalSaddleOp (f i) z₂ - canonicalSaddleOp (avgObjective f) z₂)‖ ^ 2
      ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (δ * ‖z₁ - z₂‖) ^ 2 := by
        gcongr with i
        have hle := lipschitz_sub_avgSaddleOp_of_secondOrderSimilar hss i z₁ z₂
        nlinarith [norm_nonneg
          ((canonicalSaddleOp (f i) z₁ - canonicalSaddleOp (avgObjective f) z₁) -
            (canonicalSaddleOp (f i) z₂ - canonicalSaddleOp (avgObjective f) z₂))]
    _ = (n : ℝ)⁻¹ * ((n : ℝ) * (δ ^ 2 * ‖z₁ - z₂‖ ^ 2)) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_pow]
    _ = δ ^ 2 * ‖z₁ - z₂‖ ^ 2 := by
        field_simp [hnR.ne']

/-- **Proposition 1, Part 1**: If twice differentiable functions
$\{f_i\}_{i=1}^n$ ($n \ge 1$) satisfy $\delta$-average-second-order similarity (Assumption 7) with
$\delta \ge 0$, then they satisfy $\delta$-second-order similarity (Assumption 6). -/
theorem isSecondOrderSimilar_of_average [CompleteSpace X] [CompleteSpace Y]
    {n : ℕ} (hn : 0 < n) {f : Fin n → SaddleSpace X Y → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (havg : IsAverageSecondOrderSimilar f δ) :
    IsSecondOrderSimilar f δ := by
  obtain ⟨hf, hgrad, hbound⟩ := havg
  refine ⟨hf, hgrad, fun j z ↦ ?_⟩
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiff : hessianOp (f j) z - hessianOp (avgObjective f) z =
      ((n : ℝ)⁻¹) • ∑ i : Fin n, (hessianOp (f j) z - hessianOp (f i) z) := by
    rw [hessianOp_avgObjective hf hgrad, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hnR.ne', one_smul]
  have hnorm_le : ‖hessianOp (f j) z - hessianOp (avgObjective f) z‖ ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖hessianOp (f i) z - hessianOp (f j) z‖ := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnR.le)]
    gcongr
    calc ‖∑ i : Fin n, (hessianOp (f j) z - hessianOp (f i) z)‖
        ≤ ∑ i : Fin n, ‖hessianOp (f j) z - hessianOp (f i) z‖ := norm_sum_le _ _
      _ = ∑ i : Fin n, ‖hessianOp (f i) z - hessianOp (f j) z‖ :=
          Finset.sum_congr rfl fun i _ ↦ norm_sub_rev _ _
  have hsq : ‖hessianOp (f j) z - hessianOp (avgObjective f) z‖ ^ 2 ≤ δ ^ 2 := by
    have hcs : (∑ i : Fin n, ‖hessianOp (f i) z - hessianOp (f j) z‖) ^ 2 ≤
        (n : ℝ) * ∑ i : Fin n, ‖hessianOp (f i) z - hessianOp (f j) z‖ ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun i : Fin n ↦ ‖hessianOp (f i) z - hessianOp (f j) z‖)
      simpa using h
    calc ‖hessianOp (f j) z - hessianOp (avgObjective f) z‖ ^ 2
        ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖hessianOp (f i) z - hessianOp (f j) z‖) ^ 2 := by
          have h0 : 0 ≤ ‖hessianOp (f j) z - hessianOp (avgObjective f) z‖ := norm_nonneg _
          nlinarith
      _ = ((n : ℝ)⁻¹) ^ 2 * (∑ i : Fin n, ‖hessianOp (f i) z - hessianOp (f j) z‖) ^ 2 := by
          ring
      _ ≤ ((n : ℝ)⁻¹) ^ 2 *
            ((n : ℝ) * ∑ i : Fin n, ‖hessianOp (f i) z - hessianOp (f j) z‖ ^ 2) := by
          gcongr
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖hessianOp (f i) z - hessianOp (f j) z‖ ^ 2 := by
          field_simp [hnR.ne']
      _ ≤ δ ^ 2 := hbound j z
  nlinarith [norm_nonneg (hessianOp (f j) z - hessianOp (avgObjective f) z)]

/-- **Proposition 1, Part 2**: If twice differentiable functions
$\{f_i\}_{i=1}^n$ ($n \ge 1$) satisfy $\delta$-second-order similarity (Assumption 6), then they
satisfy $2\delta$-average-second-order similarity (Assumption 7). -/
theorem isAverageSecondOrderSimilar_of_secondOrderSimilar [CompleteSpace X] [CompleteSpace Y]
    {n : ℕ} (hn : 0 < n) {f : Fin n → SaddleSpace X Y → ℝ} {δ : ℝ}
    (hss : IsSecondOrderSimilar f δ) :
    IsAverageSecondOrderSimilar f (2 * δ) := by
  obtain ⟨hf, hgrad, hbound⟩ := hss
  refine ⟨hf, hgrad, fun j z ↦ ?_⟩
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hterm : ∀ i : Fin n,
      ‖hessianOp (f i) z - hessianOp (f j) z‖ ^ 2 ≤ (2 * δ) ^ 2 := by
    intro i
    have htri : ‖hessianOp (f i) z - hessianOp (f j) z‖ ≤
        ‖hessianOp (f i) z - hessianOp (avgObjective f) z‖ +
        ‖hessianOp (f j) z - hessianOp (avgObjective f) z‖ := by
      have hsub : hessianOp (f i) z - hessianOp (f j) z =
          (hessianOp (f i) z - hessianOp (avgObjective f) z) -
          (hessianOp (f j) z - hessianOp (avgObjective f) z) := by abel
      rw [hsub]
      exact norm_sub_le _ _
    have hle : ‖hessianOp (f i) z - hessianOp (f j) z‖ ≤ 2 * δ := by
      linarith [hbound i z, hbound j z]
    have h0 : 0 ≤ ‖hessianOp (f i) z - hessianOp (f j) z‖ := norm_nonneg _
    nlinarith
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, ‖hessianOp (f i) z - hessianOp (f j) z‖ ^ 2
      ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (2 * δ) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
          (inv_nonneg.mpr hnR.le)
    _ = (n : ℝ)⁻¹ * ((n : ℝ) * (2 * δ) ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (2 * δ) ^ 2 := by
        field_simp [hnR.ne']

end Assumptions

end Papers.arxiv_2405_16126
