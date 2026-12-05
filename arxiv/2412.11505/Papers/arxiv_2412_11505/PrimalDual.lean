module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Boţ, Dang-Khoa Nguyen, Chunxiang
   Zong, "Fast Reflected Forward-Backward algorithm: achieving fast convergence rates for convex
   optimization with linear cone constraints", arXiv:2412.11505,
   https://arxiv.org/abs/2412.11505, DOI: https://doi.org/10.1007/s10915-025-03103-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2412_11505.Convergence

import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Convex.Differentiability

/-!
# Primal-Dual Full Splitting Algorithms for Saddle-Point and Composite Optimization

Applications of the Fast Reflected Forward–Backward algorithm to convex-concave saddle point
problems and composite convex optimization problems.

## Main declarations

- `Papers.arxiv_2412_11505.prodSubdiff`: product subdifferential operator
  $(\partial f, \partial g)$ on the $L^2$ Hilbert product `WithLp 2 (X × Y)`, with maximal
  monotonicity (`isMaximalMonotone_prodSubdiff`) and resolvent formula
  (`resolvent_prodSubdiff_eq`).
- `Papers.arxiv_2412_11505.IsSaddlePoint`, `Papers.arxiv_2412_11505.fastSaddle_x`,
  `Papers.arxiv_2412_11505.fastSaddle_lam`, `Papers.arxiv_2412_11505.fastSaddle_convergence`:
  full splitting primal-dual algorithm for convex-concave saddle point problems.
- `Papers.arxiv_2412_11505.compositeLagrangian`, `Papers.arxiv_2412_11505.IsCompositeKKT`,
  `Papers.arxiv_2412_11505.isCompositeKKT_iff_isSaddlePoint`,
  `Papers.arxiv_2412_11505.fastComposite_convergence`: full splitting primal-dual algorithm for
  composite convex optimization $f(x) + g(Ax) + h(x)$.

## Source correspondence

Anchored to `fastreflectedfb20251016.tex` (`arXiv:2412.11505`):
- Section 3.1: `fastSaddle_*`,
  `fastSaddle_convergence`.
- Section 3.2: `compositeLagrangian`,
  `IsCompositeKKT`, `isCompositeKKT_iff_isSaddlePoint`, `fastComposite_convergence`.

## Formalization Notes

None for the declarations in this module.
-/

@[expose] public section

open Filter Real Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2412_11505

/-! ### Product Subdifferential and Resolvent Splitting -/

section ProductSubdiff

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The product subdifferential operator $(x, \lambda) \mapsto \partial f(x) \times \partial
g(\lambda)$ on the $L^2$ Hilbert product `WithLp 2 (X × Y)`. -/
def prodSubdiff (f : X → EReal) (g : Y → EReal) :
    WithLp 2 (X × Y) → Set (WithLp 2 (X × Y)) := fun z ↦
  {w | w.fst ∈ TauCeti.subdifferential (innerₗ X) f z.fst ∧
    w.snd ∈ TauCeti.subdifferential (innerₗ Y) g z.snd}

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Definitional unfolding of `prodSubdiff`. -/
lemma prodSubdiff_def (f : X → EReal) (g : Y → EReal) (z : WithLp 2 (X × Y)) :
    prodSubdiff f g z =
      {w | w.fst ∈ TauCeti.subdifferential (innerₗ X) f z.fst ∧
        w.snd ∈ TauCeti.subdifferential (innerₗ Y) g z.snd} := rfl

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Membership characterization for `prodSubdiff`. -/
@[simp, grind =] lemma mem_prodSubdiff_iff {f : X → EReal} {g : Y → EReal}
    {z w : WithLp 2 (X × Y)} :
    w ∈ prodSubdiff f g z ↔
      w.fst ∈ TauCeti.subdifferential (innerₗ X) f z.fst ∧
        w.snd ∈ TauCeti.subdifferential (innerₗ Y) g z.snd := Iff.rfl

omit [CompleteSpace X] [CompleteSpace Y] in
/-- The product subdifferential `prodSubdiff f g` is monotone on `WithLp 2 (X × Y)`. -/
theorem isSetMonotone_prodSubdiff (f : X → EReal) (g : Y → EReal) :
    MonotoneOperator.IsSetMonotone (prodSubdiff f g) := by
  intro z₁ z₂ w₁ w₂ hw₁ hw₂
  rw [mem_prodSubdiff_iff] at hw₁ hw₂
  have h1 : 0 ≤ ⟪z₁.fst - z₂.fst, w₁.fst - w₂.fst⟫_ℝ := by
    have hsub := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ X) hw₂.1 hw₁.1
    simpa only [innerₗ_apply_apply, inner_sub_right] using sub_nonneg.mpr hsub
  have h2 : 0 ≤ ⟪z₁.snd - z₂.snd, w₁.snd - w₂.snd⟫_ℝ := by
    have hsub := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ Y) hw₂.2 hw₁.2
    simpa only [innerₗ_apply_apply, inner_sub_right] using sub_nonneg.mpr hsub
  rw [WithLp.prod_inner_apply]
  change 0 ≤ ⟪z₁.fst - z₂.fst, w₁.fst - w₂.fst⟫_ℝ + ⟪z₁.snd - z₂.snd, w₁.snd - w₂.snd⟫_ℝ
  exact add_nonneg h1 h2

/-- Maximal monotonicity of `prodSubdiff f g` for proper, epigraph-convex, lower-semicontinuous
functions `f` and `g`. -/
theorem isMaximalMonotone_prodSubdiff {f : X → EReal} {g : Y → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : X × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g) :
    MonotoneOperator.IsMaximalMonotone (prodSubdiff f g) := by
  refine (isSetMonotone_prodSubdiff f g).isMaximalMonotone_of_surjective_id_add fun y ↦ ?_
  let p₁ : X := VariationalAnalysis.proximalOp f 1 y.fst
  let p₂ : Y := VariationalAnalysis.proximalOp g 1 y.snd
  refine ⟨WithLp.toLp 2 (p₁, p₂), ?_⟩
  have hm₁ := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
    hf_prop hf_conv hf_lsc zero_lt_one y.fst
  have hm₂ := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
    hg_prop hg_conv hg_lsc zero_lt_one y.snd
  simp only [NNReal.coe_one, inv_one, one_smul] at hm₁ hm₂
  rw [mem_prodSubdiff_iff]
  have hsub1 : (y - WithLp.toLp 2 (p₁, p₂)).fst = y.fst - p₁ := rfl
  have hsub2 : (y - WithLp.toLp 2 (p₁, p₂)).snd = y.snd - p₂ := rfl
  exact ⟨hsub1 ▸ hm₁, hsub2 ▸ hm₂⟩

/-- Resolvent formula for `prodSubdiff f g`: for $\gamma > 0$, the resolvent at $(y_1, y_2)$
splits componentwise into $(\mathrm{prox}_{\gamma f}(y_1), \mathrm{prox}_{\gamma g}(y_2))$. -/
theorem resolvent_prodSubdiff_eq {f : X → EReal} {g : Y → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : X × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    {γ : ℝ} (hγ : 0 < γ) (y : WithLp 2 (X × Y)) :
    MonotoneOperator.resolvent (prodSubdiff f g) γ y =
      WithLp.toLp 2 (VariationalAnalysis.proximalOp f ⟨γ, hγ.le⟩ y.fst,
        VariationalAnalysis.proximalOp g ⟨γ, hγ.le⟩ y.snd) := by
  have hM := isMaximalMonotone_prodSubdiff hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc
  symm
  rw [hM.eq_resolvent_iff_mem hγ, mem_prodSubdiff_iff]
  have hτ : (0 : ℝ≥0) < ⟨γ, hγ.le⟩ := hγ
  have hm₁ := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
    hf_prop hf_conv hf_lsc hτ y.fst
  have hm₂ := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
    hg_prop hg_conv hg_lsc hτ y.snd
  change γ⁻¹ • (y.fst - VariationalAnalysis.proximalOp f ⟨γ, hγ.le⟩ y.fst) ∈
    TauCeti.subdifferential (innerₗ X) f (VariationalAnalysis.proximalOp f ⟨γ, hγ.le⟩ y.fst) at hm₁
  change γ⁻¹ • (y.snd - VariationalAnalysis.proximalOp g ⟨γ, hγ.le⟩ y.snd) ∈
    TauCeti.subdifferential (innerₗ Y) g (VariationalAnalysis.proximalOp g ⟨γ, hγ.le⟩ y.snd) at hm₂
  exact ⟨by simpa only [WithLp.smul_fst, WithLp.sub_fst, WithLp.toLp_fst] using hm₁,
    by simpa only [WithLp.smul_snd, WithLp.sub_snd, WithLp.toLp_snd] using hm₂⟩

end ProductSubdiff

/-! ### Convex-Concave Saddle Point Problems (Section 3.1) -/

section SaddlePoint

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Partial gradient $\nabla_x \Phi(x, \lambda)$ of $\Phi : X \times Y \to \mathbb{R}$ with
respect to the first argument. -/
noncomputable def gradX (Φ : X × Y → ℝ) (x : X) (lam : Y) : X :=
  gradient (fun x' ↦ Φ (x', lam)) x

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
/-- Definitional unfolding of `gradX`. -/
lemma gradX_def (Φ : X × Y → ℝ) (x : X) (lam : Y) :
    gradX Φ x lam = gradient (fun x' ↦ Φ (x', lam)) x := rfl

/-- Partial gradient $\nabla_\lambda \Phi(x, \lambda)$ of $\Phi : X \times Y \to \mathbb{R}$
with respect to the second argument. -/
noncomputable def gradY (Φ : X × Y → ℝ) (x : X) (lam : Y) : Y :=
  gradient (fun lam' ↦ Φ (x, lam')) lam

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- Definitional unfolding of `gradY`. -/
lemma gradY_def (Φ : X × Y → ℝ) (x : X) (lam : Y) :
    gradY Φ x lam = gradient (fun lam' ↦ Φ (x, lam')) lam := rfl

/-- Single-valued monotone saddle-gradient operator $F(x, \lambda) = (\nabla_x \Phi(x, \lambda),
-\nabla_\lambda \Phi(x, \lambda))$ on `WithLp 2 (X × Y)`. -/
noncomputable def saddleGradOp (Φ : X × Y → ℝ) :
    WithLp 2 (X × Y) → WithLp 2 (X × Y) := fun z ↦
  WithLp.toLp 2 (gradX Φ z.fst z.snd, -gradY Φ z.fst z.snd)

@[simp, grind =] lemma saddleGradOp_fst (Φ : X × Y → ℝ) (z : WithLp 2 (X × Y)) :
    (saddleGradOp Φ z).fst = gradX Φ z.fst z.snd := rfl

@[simp, grind =] lemma saddleGradOp_snd (Φ : X × Y → ℝ) (z : WithLp 2 (X × Y)) :
    (saddleGradOp Φ z).snd = -gradY Φ z.fst z.snd := rfl

/-- Extended-real saddle objective $\Psi(x, \lambda) = f(x) + \Phi(x, \lambda) - g(\lambda)$. -/
noncomputable def saddleFun (f : X → EReal) (g : Y → EReal) (Φ : X × Y → ℝ)
    (x : X) (lam : Y) : EReal :=
  f x + (Φ (x, lam) : EReal) - g lam

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
/-- Definitional unfolding of `saddleFun`. -/
lemma saddleFun_def (f : X → EReal) (g : Y → EReal) (Φ : X × Y → ℝ)
    (x : X) (lam : Y) :
    saddleFun f g Φ x lam = f x + (Φ (x, lam) : EReal) - g lam := rfl

/-- A point $(x_*, \lambda_*) \in X \times Y$ is a saddle point of
$\Psi(x, \lambda) = f(x) + \Phi(x, \lambda) - g(\lambda)$ if $x_* \in \mathrm{dom}(f)$,
$\lambda_* \in \mathrm{dom}(g)$, and $\Psi(x_*, \lambda) \le \Psi(x_*, \lambda_*) \le
\Psi(x, \lambda_*)$ for all $(x, \lambda) \in X \times Y$. -/
def IsSaddlePoint (f : X → EReal) (g : Y → EReal) (Φ : X × Y → ℝ)
    (z : X × Y) : Prop :=
  f z.1 ≠ ⊤ ∧ g z.2 ≠ ⊤ ∧
    ∀ (x : X) (lam : Y),
      saddleFun f g Φ z.1 lam ≤ saddleFun f g Φ z.1 z.2 ∧
      saddleFun f g Φ z.1 z.2 ≤ saddleFun f g Φ x z.2

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
/-- Definitional unfolding of `IsSaddlePoint`. -/
lemma isSaddlePoint_def (f : X → EReal) (g : Y → EReal) (Φ : X × Y → ℝ)
    (z : X × Y) :
    IsSaddlePoint f g Φ z =
      (f z.1 ≠ ⊤ ∧ g z.2 ≠ ⊤ ∧
        ∀ (x : X) (lam : Y),
          saddleFun f g Φ z.1 lam ≤ saddleFun f g Φ z.1 z.2 ∧
          saddleFun f g Φ z.1 z.2 ≤ saddleFun f g Φ x z.2) := rfl

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
/-- Characterization of `IsSaddlePoint`. -/
@[simp, grind =] lemma isSaddlePoint_iff (f : X → EReal) (g : Y → EReal) (Φ : X × Y → ℝ)
    (z : X × Y) :
    IsSaddlePoint f g Φ z ↔
      f z.1 ≠ ⊤ ∧ g z.2 ≠ ⊤ ∧
        ∀ (x : X) (lam : Y),
          saddleFun f g Φ z.1 lam ≤ saddleFun f g Φ z.1 z.2 ∧
          saddleFun f g Φ z.1 z.2 ≤ saddleFun f g Φ x z.2 := Iff.rfl

/-- Monotonicity of the saddle gradient operator $F(x, \lambda) = (\nabla_x \Phi(x, \lambda),
-\nabla_\lambda \Phi(x, \lambda))$ when $\Phi$ is convex in $x$, concave in $\lambda$, and
differentiable in each variable. -/
theorem isSetMonotone_saddleGradOp {Φ : X × Y → ℝ}
    (hPhi_diff_x : ∀ lam : Y, Differentiable ℝ (fun x' ↦ Φ (x', lam)))
    (hPhi_diff_y : ∀ x : X, Differentiable ℝ (fun lam' ↦ Φ (x, lam')))
    (hPhi_conv : ∀ lam : Y, ConvexOn ℝ Set.univ (fun x' ↦ Φ (x', lam)))
    (hPhi_conc : ∀ x : X, ConvexOn ℝ Set.univ (fun lam' ↦ -Φ (x, lam'))) :
    MonotoneOperator.IsSetMonotone (MonotoneOperator.ofFun (saddleGradOp Φ)) := by
  intro z₁ z₂ w₁ w₂ hw₁ hw₂
  rw [MonotoneOperator.mem_ofFun_iff] at hw₁ hw₂
  subst hw₁ hw₂
  have hx₁ := (hPhi_conv z₁.snd).inner_gradient_sub_le (hPhi_diff_x z₁.snd z₁.fst) z₂.fst
  have hx₂ := (hPhi_conv z₂.snd).inner_gradient_sub_le (hPhi_diff_x z₂.snd z₂.fst) z₁.fst
  have hneg_grad : ∀ (x : X) (lam : Y),
      HasGradientAt (fun lam' ↦ -Φ (x, lam')) (-gradY Φ x lam) lam := fun x lam ↦ by
    have h1 := (hPhi_diff_y x lam).hasGradientAt.hasFDerivAt.neg
    rwa [← map_neg] at h1
  have hy₁ := (hPhi_conc z₁.fst).inner_gradient_sub_le
    (hneg_grad z₁.fst z₁.snd).differentiableAt z₂.snd
  have hy₂ := (hPhi_conc z₂.fst).inner_gradient_sub_le
    (hneg_grad z₂.fst z₂.snd).differentiableAt z₁.snd
  rw [(hneg_grad z₁.fst z₁.snd).gradient] at hy₁
  rw [(hneg_grad z₂.fst z₂.snd).gradient] at hy₂
  have hx_rev₁ : ⟪gradX Φ z₁.fst z₁.snd, z₂.fst - z₁.fst⟫_ℝ =
      -⟪gradX Φ z₁.fst z₁.snd, z₁.fst - z₂.fst⟫_ℝ := by
    rw [show z₂.fst - z₁.fst = -(z₁.fst - z₂.fst) by abel, inner_neg_right]
  have hy_rev₁ : ⟪-gradY Φ z₁.fst z₁.snd, z₂.snd - z₁.snd⟫_ℝ =
      -⟪-gradY Φ z₁.fst z₁.snd, z₁.snd - z₂.snd⟫_ℝ := by
    rw [show z₂.snd - z₁.snd = -(z₁.snd - z₂.snd) by abel, inner_neg_right]
  have hid :
      ⟪gradX Φ z₁.fst z₁.snd - gradX Φ z₂.fst z₂.snd, z₁.fst - z₂.fst⟫_ℝ +
        ⟪(-gradY Φ z₁.fst z₁.snd) - (-gradY Φ z₂.fst z₂.snd), z₁.snd - z₂.snd⟫_ℝ =
      -⟪gradX Φ z₁.fst z₁.snd, z₂.fst - z₁.fst⟫_ℝ -
        ⟪gradX Φ z₂.fst z₂.snd, z₁.fst - z₂.fst⟫_ℝ -
        ⟪-gradY Φ z₁.fst z₁.snd, z₂.snd - z₁.snd⟫_ℝ -
        ⟪-gradY Φ z₂.fst z₂.snd, z₁.snd - z₂.snd⟫_ℝ := by
    rw [inner_sub_left, inner_sub_left, hx_rev₁, hy_rev₁]; ring
  have hres : 0 ≤ -⟪gradX Φ z₁.fst z₁.snd, z₂.fst - z₁.fst⟫_ℝ -
      ⟪gradX Φ z₂.fst z₂.snd, z₁.fst - z₂.fst⟫_ℝ -
      ⟪-gradY Φ z₁.fst z₁.snd, z₂.snd - z₁.snd⟫_ℝ -
      ⟪-gradY Φ z₂.fst z₂.snd, z₁.snd - z₂.snd⟫_ℝ := by
    dsimp only [gradX, gradY] at hx₁ hx₂ hy₁ hy₂ ⊢
    linarith
  rw [WithLp.prod_inner_apply]
  change 0 ≤ ⟪z₁.fst - z₂.fst, gradX Φ z₁.fst z₁.snd - gradX Φ z₂.fst z₂.snd⟫_ℝ +
    ⟪z₁.snd - z₂.snd, -gradY Φ z₁.fst z₁.snd - -gradY Φ z₂.fst z₂.snd⟫_ℝ
  rw [real_inner_comm (gradX Φ z₁.fst z₁.snd - gradX Φ z₂.fst z₂.snd) (z₁.fst - z₂.fst),
    real_inner_comm (-gradY Φ z₁.fst z₁.snd - -gradY Φ z₂.fst z₂.snd) (z₁.snd - z₂.snd), hid]
  exact hres

private lemma isMin_add_diff_mem_subdifferential {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {φ : E → EReal} {ψ : E → ℝ} {x₀ : E}
    (hφ_bot : ∀ x, φ x ≠ ⊥) (hφ_conv : Convex ℝ {q : E × ℝ | φ q.1 ≤ q.2})
    (hx₀_top : φ x₀ ≠ ⊤) (hψ_diff : DifferentiableAt ℝ ψ x₀)
    (hmin : ∀ x : E, φ x ≠ ⊤ → (φ x₀).toReal + ψ x₀ ≤ (φ x).toReal + ψ x) :
    -gradient ψ x₀ ∈ TauCeti.subdifferential (innerₗ E) φ x₀ := by
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E)
    hφ_bot hx₀_top).2 fun x hx_top ↦ ?_
  have hderiv : HasDerivAt (fun t : ℝ ↦ ψ (x₀ + t • (x - x₀)))
      ⟪gradient ψ x₀, x - x₀⟫_ℝ 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • (x - x₀)) (x - x₀) 0 := by
      simpa only [id_eq, one_smul] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (x - x₀)).const_add x₀
    have hψ' : HasFDerivAt ψ (InnerProductSpace.toDual ℝ E (gradient ψ x₀))
        (x₀ + (0 : ℝ) • (x - x₀)) := by
      simpa only [zero_smul, add_zero] using hψ_diff.hasGradientAt.hasFDerivAt
    have hcomp := hψ'.comp_hasDerivAt (0 : ℝ) hline
    rw [InnerProductSpace.toDual_apply_apply] at hcomp
    convert hcomp using 1; rfl
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (ψ (x₀ + t • (x - x₀)) - ψ x₀))
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪gradient ψ x₀, x - x₀⟫_ℝ) := by
    have hsub_set : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ :=
      fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht)
    have hs := (hasDerivAt_iff_tendsto_slope.1 hderiv).mono_left
      (nhdsWithin_mono (0 : ℝ) hsub_set)
    refine hs.congr fun t ↦ ?_
    simp only [slope_def_module, sub_zero, zero_smul, add_zero, smul_eq_mul]
  have hlim : Tendsto (fun t : ℝ ↦
      ((φ x).toReal - (φ x₀).toReal) + t⁻¹ * (ψ (x₀ + t • (x - x₀)) - ψ x₀))
      (𝓝[>] (0 : ℝ)) (𝓝 (((φ x).toReal - (φ x₀).toReal) + ⟪gradient ψ x₀, x - x₀⟫_ℝ)) :=
    tendsto_const_nhds.add hslope
  have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ ((φ x).toReal - (φ x₀).toReal) + t⁻¹ * (ψ (x₀ + t • (x - x₀)) - ψ x₀) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht_pos, ht_lt⟩
    let xt : E := (1 - t) • x₀ + t • x
    have hxt_eq : xt = x₀ + t • (x - x₀) := by dsimp only [xt]; module
    have hmem : (xt, (1 - t) * (φ x₀).toReal + t * (φ x).toReal) ∈
        {q : E × ℝ | φ q.1 ≤ q.2} := by
      simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using
        hφ_conv (x := (x₀, (φ x₀).toReal)) (y := (x, (φ x).toReal))
          (by simp [EReal.coe_toReal hx₀_top (hφ_bot x₀)])
          (by simp [EReal.coe_toReal hx_top (hφ_bot x)])
          (sub_nonneg.mpr ht_lt.le) ht_pos.le (sub_add_cancel 1 t)
    have hxt_le : φ xt ≤ (((1 - t) * (φ x₀).toReal + t * (φ x).toReal : ℝ) : EReal) := hmem
    have hxt_top : φ xt ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hxt_le
    have hxt_real : (φ xt).toReal ≤ (1 - t) * (φ x₀).toReal + t * (φ x).toReal := by
      have h1 := EReal.toReal_le_toReal hxt_le (hφ_bot xt) (EReal.coe_ne_top _)
      rwa [EReal.toReal_coe] at h1
    have hmin_xt := hmin xt hxt_top
    rw [hxt_eq] at hmin_xt hxt_real
    have h0 : 0 ≤ t * ((φ x).toReal - (φ x₀).toReal) + (ψ (x₀ + t • (x - x₀)) - ψ x₀) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left h0 (inv_nonneg.mpr ht_pos.le)
    rw [mul_zero] at hmul
    calc 0 ≤ t⁻¹ * (t * ((φ x).toReal - (φ x₀).toReal) + (ψ (x₀ + t • (x - x₀)) - ψ x₀)) := hmul
      _ = ((φ x).toReal - (φ x₀).toReal) + t⁻¹ * (ψ (x₀ + t • (x - x₀)) - ψ x₀) := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul]
  have hge0 : 0 ≤ ((φ x).toReal - (φ x₀).toReal) + ⟪gradient ψ x₀, x - x₀⟫_ℝ :=
    ge_of_tendsto hlim hnonneg
  rw [real_inner_comm] at hge0
  simp only [innerₗ_apply_apply, inner_neg_right]
  linarith

/-- Characterization of saddle points of $\Psi(x, \lambda) = f(x) + \Phi(x, \lambda) - g(\lambda)$
as zeros of $(\partial f, \partial g) + (\nabla_x \Phi, -\nabla_\lambda \Phi)$. -/
theorem mem_zeroSet_saddle_iff_isSaddlePoint {f : X → EReal} {g : Y → EReal} {Φ : X × Y → ℝ}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : X × ℝ | f q.1 ≤ q.2})
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2})
    (hPhi_diff_x : ∀ lam : Y, Differentiable ℝ (fun x' ↦ Φ (x', lam)))
    (hPhi_diff_y : ∀ x : X, Differentiable ℝ (fun lam' ↦ Φ (x, lam')))
    (hPhi_conv : ∀ lam : Y, ConvexOn ℝ Set.univ (fun x' ↦ Φ (x', lam)))
    (hPhi_conc : ∀ x : X, ConvexOn ℝ Set.univ (fun lam' ↦ -Φ (x, lam'))) (z : X × Y) :
    WithLp.toLp 2 z ∈ MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (prodSubdiff f g) (MonotoneOperator.ofFun (saddleGradOp Φ))) ↔
      IsSaddlePoint f g Φ z := by
  rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
  have hmem_iff : (∃ u ∈ prodSubdiff f g (WithLp.toLp 2 z),
        ∃ v ∈ MonotoneOperator.ofFun (saddleGradOp Φ) (WithLp.toLp 2 z), u + v = 0) ↔
      -gradX Φ z.1 z.2 ∈ TauCeti.subdifferential (innerₗ X) f z.1 ∧
        gradY Φ z.1 z.2 ∈ TauCeti.subdifferential (innerₗ Y) g z.2 := by
    refine ⟨fun ⟨u, hu, v, hv, huv⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ ?_⟩
    · rw [MonotoneOperator.mem_ofFun_iff] at hv
      rw [mem_prodSubdiff_iff] at hu
      have hfst : u.fst + v.fst = 0 := by rw [← WithLp.add_fst, huv]; rfl
      have hsnd : u.snd + v.snd = 0 := by rw [← WithLp.add_snd, huv]; rfl
      have hv1 : v.fst = gradX Φ z.1 z.2 := by rw [hv]; rfl
      have hv2 : v.snd = -gradY Φ z.1 z.2 := by rw [hv]; rfl
      have hu1 : u.fst = -gradX Φ z.1 z.2 := eq_neg_of_add_eq_zero_left (hv1 ▸ hfst)
      have hu2 : u.snd = gradY Φ z.1 z.2 := by
        rw [hv2, ← sub_eq_add_neg, sub_eq_zero] at hsnd; exact hsnd
      exact ⟨hu1 ▸ hu.1, hu2 ▸ hu.2⟩
    · refine ⟨WithLp.toLp 2 (-gradX Φ z.1 z.2, gradY Φ z.1 z.2), ?_,
        saddleGradOp Φ (WithLp.toLp 2 z), rfl, ?_⟩
      · exact ⟨hx, hy⟩
      · apply (WithLp.equiv 2 (X × Y)).injective
        ext <;> simp [saddleGradOp]
  rw [hmem_iff]
  refine ⟨fun ⟨hx, hy⟩ ↦ ?_, fun ⟨hf_top, hg_top, hsaddle⟩ ↦ ⟨?_, ?_⟩⟩
  · have hf_top : f z.1 ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hx
    have hg_top : g z.2 ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) hy
    refine ⟨hf_top, hg_top, fun x lam ↦ ⟨?_, ?_⟩⟩
    · dsimp only [saddleFun]
      rw [← EReal.coe_toReal hf_top (hf_prop.ne_bot z.1),
        ← EReal.coe_toReal hg_top (hg_prop.ne_bot z.2)]
      by_cases hgl : g lam = ⊤
      · rw [hgl, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
        exact bot_le
      · rw [← EReal.coe_toReal hgl (hg_prop.ne_bot lam)]
        have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ Y) hy hgl
        have hgrad_neg :
            HasGradientAt (fun lam' ↦ -Φ (z.1, lam')) (-gradY Φ z.1 z.2) z.2 := by
          have h1 := (hPhi_diff_y z.1 z.2).hasGradientAt.hasFDerivAt.neg
          rwa [← map_neg] at h1
        have hconc := (hPhi_conc z.1).inner_gradient_sub_le hgrad_neg.differentiableAt lam
        rw [hgrad_neg.gradient, inner_neg_left] at hconc
        simp only [innerₗ_apply_apply] at hsub
        rw [real_inner_comm] at hsub
        have hconc' : -⟪gradY Φ z.1 z.2, lam - z.2⟫_ℝ ≤ -Φ (z.1, lam) - -Φ (z.1, z.2) := hconc
        simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
    · dsimp only [saddleFun]
      rw [← EReal.coe_toReal hf_top (hf_prop.ne_bot z.1),
        ← EReal.coe_toReal hg_top (hg_prop.ne_bot z.2)]
      by_cases hfx : f x = ⊤
      · rw [hfx, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        simp only [sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
      · rw [← EReal.coe_toReal hfx (hf_prop.ne_bot x)]
        have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ X) hx hfx
        have hconv := (hPhi_conv z.2).inner_gradient_sub_le (hPhi_diff_x z.2 z.1) x
        simp only [innerₗ_apply_apply, inner_neg_right] at hsub
        rw [real_inner_comm] at hsub
        have hconv' : ⟪gradX Φ z.1 z.2, x - z.1⟫_ℝ ≤ Φ (x, z.2) - Φ (z.1, z.2) := hconv
        simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
  · refine isMin_add_diff_mem_subdifferential hf_prop.ne_bot hf_conv hf_top
      (hPhi_diff_x z.2 z.1) fun x hfx ↦ ?_
    have h2 := (hsaddle x z.2).2
    dsimp only [saddleFun] at h2
    rw [← EReal.coe_toReal hf_top (hf_prop.ne_bot z.1), ← EReal.coe_toReal hfx (hf_prop.ne_bot x),
      ← EReal.coe_toReal hg_top (hg_prop.ne_bot z.2)] at h2
    simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h2
    linarith
  · have hmin_y : ∀ lam : Y, g lam ≠ ⊤ →
        (g z.2).toReal + (-Φ (z.1, z.2)) ≤ (g lam).toReal + (-Φ (z.1, lam)) := fun lam hgl ↦ by
      have h1 := (hsaddle z.1 lam).1
      dsimp only [saddleFun] at h1
      rw [← EReal.coe_toReal hf_top (hf_prop.ne_bot z.1),
        ← EReal.coe_toReal hg_top (hg_prop.ne_bot z.2),
        ← EReal.coe_toReal hgl (hg_prop.ne_bot lam)] at h1
      simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h1
      linarith
    have hgrad_neg :
        HasGradientAt (fun lam' ↦ -Φ (z.1, lam')) (-gradY Φ z.1 z.2) z.2 := by
      have h1 := (hPhi_diff_y z.1 z.2).hasGradientAt.hasFDerivAt.neg
      rwa [← map_neg] at h1
    have hmem := isMin_add_diff_mem_subdifferential hg_prop.ne_bot hg_conv hg_top
      hgrad_neg.differentiableAt hmin_y
    rwa [hgrad_neg.gradient, neg_neg] at hmem

section SaddleIterates

variable (f : X → EReal) (g : Y → EReal) (Φ : X × Y → ℝ) (p : FastRFBParams)
  (x₀ y₁₀ w₁₀ : X) (lam₀ y₂₀ w₂₀ : Y)

/-- Primal iterate $x_k$ of the full splitting saddle-point algorithm. -/
noncomputable def fastSaddle_x (k : ℕ) : X :=
  (fastRFB_z (prodSubdiff f g) (saddleGradOp Φ) p
    (WithLp.toLp 2 (x₀, lam₀)) (WithLp.toLp 2 (y₁₀, y₂₀)) (WithLp.toLp 2 (w₁₀, w₂₀)) k).fst

/-- Dual iterate $\lambda_k$ of the full splitting saddle-point algorithm. -/
noncomputable def fastSaddle_lam (k : ℕ) : Y :=
  (fastRFB_z (prodSubdiff f g) (saddleGradOp Φ) p
    (WithLp.toLp 2 (x₀, lam₀)) (WithLp.toLp 2 (y₁₀, y₂₀)) (WithLp.toLp 2 (w₁₀, w₂₀)) k).snd

/-- Auxiliary primal sequence $y_{1,k}$ of the full splitting saddle-point algorithm. -/
noncomputable def fastSaddle_y1 (k : ℕ) : X :=
  (fastRFB_y (prodSubdiff f g) (saddleGradOp Φ) p
    (WithLp.toLp 2 (x₀, lam₀)) (WithLp.toLp 2 (y₁₀, y₂₀)) (WithLp.toLp 2 (w₁₀, w₂₀)) k).fst

/-- Auxiliary dual sequence $y_{2,k}$ of the full splitting saddle-point algorithm. -/
noncomputable def fastSaddle_y2 (k : ℕ) : Y :=
  (fastRFB_y (prodSubdiff f g) (saddleGradOp Φ) p
    (WithLp.toLp 2 (x₀, lam₀)) (WithLp.toLp 2 (y₁₀, y₂₀)) (WithLp.toLp 2 (w₁₀, w₂₀)) k).snd

/-- Reflected primal point $w_{1,k}$ of the full splitting saddle-point algorithm. -/
noncomputable def fastSaddle_w1 (k : ℕ) : X :=
  (fastRFB_w (prodSubdiff f g) (saddleGradOp Φ) p
    (WithLp.toLp 2 (x₀, lam₀)) (WithLp.toLp 2 (y₁₀, y₂₀)) (WithLp.toLp 2 (w₁₀, w₂₀)) k).fst

/-- Reflected dual point $w_{2,k}$ of the full splitting saddle-point algorithm. -/
noncomputable def fastSaddle_w2 (k : ℕ) : Y :=
  (fastRFB_w (prodSubdiff f g) (saddleGradOp Φ) p
    (WithLp.toLp 2 (x₀, lam₀)) (WithLp.toLp 2 (y₁₀, y₂₀)) (WithLp.toLp 2 (w₁₀, w₂₀)) k).snd

/-- Primal subgradient $u_k$ associated with the saddle-point update. -/
noncomputable def fastSaddle_u (k : ℕ) : X :=
  (fastRFB_xi (prodSubdiff f g) (saddleGradOp Φ) p
    (WithLp.toLp 2 (x₀, lam₀)) (WithLp.toLp 2 (y₁₀, y₂₀)) (WithLp.toLp 2 (w₁₀, w₂₀)) k).fst

/-- Dual subgradient $v_k$ associated with the saddle-point update. -/
noncomputable def fastSaddle_v (k : ℕ) : Y :=
  (fastRFB_xi (prodSubdiff f g) (saddleGradOp Φ) p
    (WithLp.toLp 2 (x₀, lam₀)) (WithLp.toLp 2 (y₁₀, y₂₀)) (WithLp.toLp 2 (w₁₀, w₂₀)) k).snd

@[simp] lemma fastSaddle_x_zero : fastSaddle_x f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ 0 = x₀ := rfl
@[simp] lemma fastSaddle_lam_zero : fastSaddle_lam f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ 0 = lam₀ := rfl
@[simp] lemma fastSaddle_y1_zero : fastSaddle_y1 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ 0 = y₁₀ := rfl
@[simp] lemma fastSaddle_y2_zero : fastSaddle_y2 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ 0 = y₂₀ := rfl
@[simp] lemma fastSaddle_w1_zero : fastSaddle_w1 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ 0 = w₁₀ := rfl
@[simp] lemma fastSaddle_w2_zero : fastSaddle_w2 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ 0 = w₂₀ := rfl

/-- Extrapolated primal iterate $y_{1,k}$ update for $k \ge 1$. -/
lemma fastSaddle_y1_at {k : ℕ} (hk : 1 ≤ k) :
    fastSaddle_y1 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k =
      fastSaddle_x f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k +
        (1 - p.alpha / ((k : ℝ) + p.alpha)) •
          (fastSaddle_x f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k -
            fastSaddle_x f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ (k - 1)) +
        (1 - p.c / ((k : ℝ) + p.alpha)) •
          (fastSaddle_y1 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ (k - 1) -
            fastSaddle_x f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k) :=
  congrArg (fun z : WithLp 2 (X × Y) ↦ z.fst)
    (fastRFB_y_eq (prodSubdiff f g) (saddleGradOp Φ) p
      (WithLp.toLp 2 (x₀, lam₀)) (WithLp.toLp 2 (y₁₀, y₂₀)) (WithLp.toLp 2 (w₁₀, w₂₀)) hk)

/-- Extrapolated dual iterate $y_{2,k}$ update for $k \ge 1$. -/
lemma fastSaddle_y2_at {k : ℕ} (hk : 1 ≤ k) :
    fastSaddle_y2 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k =
      fastSaddle_lam f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k +
        (1 - p.alpha / ((k : ℝ) + p.alpha)) •
          (fastSaddle_lam f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k -
            fastSaddle_lam f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ (k - 1)) +
        (1 - p.c / ((k : ℝ) + p.alpha)) •
          (fastSaddle_y2 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ (k - 1) -
            fastSaddle_lam f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k) :=
  congrArg (fun z : WithLp 2 (X × Y) ↦ z.snd)
    (fastRFB_y_eq (prodSubdiff f g) (saddleGradOp Φ) p
      (WithLp.toLp 2 (x₀, lam₀)) (WithLp.toLp 2 (y₁₀, y₂₀)) (WithLp.toLp 2 (w₁₀, w₂₀)) hk)

/-- Reflected primal point $w_{1,k}$ update for $k \ge 1$. -/
lemma fastSaddle_w1_at {k : ℕ} (hk : 1 ≤ k) :
    fastSaddle_w1 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k =
      fastSaddle_y1 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k -
        (fastSaddle_y1 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ (k - 1) -
          fastSaddle_x f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k) := by
  have hw := congrArg (fun z : WithLp 2 (X × Y) ↦ z.fst)
    (fastRFB_w_eq (prodSubdiff f g) (saddleGradOp Φ) p
      (WithLp.toLp 2 (x₀, lam₀)) (WithLp.toLp 2 (y₁₀, y₂₀)) (WithLp.toLp 2 (w₁₀, w₂₀)) hk)
  change fastSaddle_w1 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k =
    fastSaddle_x f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k +
      (fastSaddle_y1 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k -
        fastSaddle_y1 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ (k - 1)) at hw
  rw [hw]; abel

/-- Reflected dual point $w_{2,k}$ update for $k \ge 1$. -/
lemma fastSaddle_w2_at {k : ℕ} (hk : 1 ≤ k) :
    fastSaddle_w2 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k =
      fastSaddle_y2 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k -
        (fastSaddle_y2 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ (k - 1) -
          fastSaddle_lam f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k) := by
  have hw := congrArg (fun z : WithLp 2 (X × Y) ↦ z.snd)
    (fastRFB_w_eq (prodSubdiff f g) (saddleGradOp Φ) p
      (WithLp.toLp 2 (x₀, lam₀)) (WithLp.toLp 2 (y₁₀, y₂₀)) (WithLp.toLp 2 (w₁₀, w₂₀)) hk)
  change fastSaddle_w2 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k =
    fastSaddle_lam f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k +
      (fastSaddle_y2 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k -
        fastSaddle_y2 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ (k - 1)) at hw
  rw [hw]; abel

/-- Formula for the primal subgradient $u_{k+1}$ in terms of $y_{1,k}$, $w_{1,k}$, $w_{2,k}$, and
$x_{k+1}$. -/
lemma fastSaddle_u_succ (k : ℕ) :
    fastSaddle_u f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ (k + 1) =
      p.gamma⁻¹ • fastSaddle_y1 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k -
        gradX Φ (fastSaddle_w1 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k)
          (fastSaddle_w2 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k) -
        p.gamma⁻¹ • fastSaddle_x f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ (k + 1) := by
  have hxi := congrArg (fun z : WithLp 2 (X × Y) ↦ z.fst)
    (fastRFB_xi_succ (prodSubdiff f g) (saddleGradOp Φ) p
      (WithLp.toLp 2 (x₀, lam₀)) (WithLp.toLp 2 (y₁₀, y₂₀)) (WithLp.toLp 2 (w₁₀, w₂₀)) k)
  change fastSaddle_u f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ (k + 1) =
      p.gamma⁻¹ • (fastSaddle_y1 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k -
        fastSaddle_x f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ (k + 1)) -
        gradX Φ (fastSaddle_w1 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k)
          (fastSaddle_w2 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k) at hxi
  rw [hxi, smul_sub]
  abel

/-- Formula for the dual subgradient $v_{k+1}$ in terms of $y_{2,k}$, $w_{1,k}$, $w_{2,k}$, and
$\lambda_{k+1}$. -/
lemma fastSaddle_v_succ (k : ℕ) :
    fastSaddle_v f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ (k + 1) =
      p.gamma⁻¹ • fastSaddle_y2 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k +
        gradY Φ (fastSaddle_w1 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k)
          (fastSaddle_w2 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k) -
        p.gamma⁻¹ • fastSaddle_lam f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ (k + 1) := by
  have hxi := congrArg (fun z : WithLp 2 (X × Y) ↦ z.snd)
    (fastRFB_xi_succ (prodSubdiff f g) (saddleGradOp Φ) p
      (WithLp.toLp 2 (x₀, lam₀)) (WithLp.toLp 2 (y₁₀, y₂₀)) (WithLp.toLp 2 (w₁₀, w₂₀)) k)
  change fastSaddle_v f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ (k + 1) =
      p.gamma⁻¹ • (fastSaddle_y2 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k -
        fastSaddle_lam f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ (k + 1)) -
        (-gradY Φ (fastSaddle_w1 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k)
          (fastSaddle_w2 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k)) at hxi
  rw [hxi, smul_sub]
  abel

section ProxEquations

variable {f g}
  (hf_prop : VariationalAnalysis.IsProperPotential f)
  (hf_conv : Convex ℝ {q : X × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
  (hg_prop : VariationalAnalysis.IsProperPotential g)
  (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
include hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc

/-- Proximal update formula for the primal iterate $x_{k+1}$. -/
lemma fastSaddle_x_succ (k : ℕ) :
    fastSaddle_x f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ (k + 1) =
      VariationalAnalysis.proximalOp f ⟨p.gamma, p.gamma_pos.le⟩
        (fastSaddle_y1 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k -
          p.gamma • gradX Φ (fastSaddle_w1 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k)
            (fastSaddle_w2 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k)) := by
  have hz := congrArg (fun z : WithLp 2 (X × Y) ↦ z.fst)
    (fastRFB_z_succ (prodSubdiff f g) (saddleGradOp Φ) p
      (WithLp.toLp 2 (x₀, lam₀)) (WithLp.toLp 2 (y₁₀, y₂₀)) (WithLp.toLp 2 (w₁₀, w₂₀)) k)
  rw [resolvent_prodSubdiff_eq hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc p.gamma_pos] at hz
  exact hz

/-- Proximal update formula for the dual iterate $\lambda_{k+1}$. -/
lemma fastSaddle_lam_succ (k : ℕ) :
    fastSaddle_lam f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ (k + 1) =
      VariationalAnalysis.proximalOp g ⟨p.gamma, p.gamma_pos.le⟩
        (fastSaddle_y2 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k +
          p.gamma • gradY Φ (fastSaddle_w1 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k)
            (fastSaddle_w2 f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k)) := by
  have hz := congrArg (fun z : WithLp 2 (X × Y) ↦ z.snd)
    (fastRFB_z_succ (prodSubdiff f g) (saddleGradOp Φ) p
      (WithLp.toLp 2 (x₀, lam₀)) (WithLp.toLp 2 (y₁₀, y₂₀)) (WithLp.toLp 2 (w₁₀, w₂₀)) k)
  rw [resolvent_prodSubdiff_eq hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc p.gamma_pos] at hz
  simp only [WithLp.sub_snd, WithLp.smul_snd, saddleGradOp, WithLp.toLp_snd,
    smul_neg, sub_neg_eq_add] at hz
  exact hz

/-- Subdifferential membership $u_{k+1} \in \partial f(x_{k+1})$. -/
lemma fastSaddle_u_succ_mem (k : ℕ) :
    fastSaddle_u f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ (k + 1) ∈
      TauCeti.subdifferential (innerₗ X) f
        (fastSaddle_x f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ (k + 1)) := by
  have hmem := fastRFB_xi_succ_mem
    (isMaximalMonotone_prodSubdiff hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc)
    (saddleGradOp Φ) p (WithLp.toLp 2 (x₀, lam₀)) (WithLp.toLp 2 (y₁₀, y₂₀))
    (WithLp.toLp 2 (w₁₀, w₂₀)) k
  exact (mem_prodSubdiff_iff.mp hmem).1

/-- Subdifferential membership $v_{k+1} \in \partial g(\lambda_{k+1})$. -/
lemma fastSaddle_v_succ_mem (k : ℕ) :
    fastSaddle_v f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ (k + 1) ∈
      TauCeti.subdifferential (innerₗ Y) g
        (fastSaddle_lam f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ (k + 1)) := by
  have hmem := fastRFB_xi_succ_mem
    (isMaximalMonotone_prodSubdiff hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc)
    (saddleGradOp Φ) p (WithLp.toLp 2 (x₀, lam₀)) (WithLp.toLp 2 (y₁₀, y₂₀))
    (WithLp.toLp 2 (w₁₀, w₂₀)) k
  exact (mem_prodSubdiff_iff.mp hmem).2

end ProxEquations

end SaddleIterates

/-- Weak convergence of the primal-dual iterates $(x_k, \lambda_k)_{k \ge 0}$ of the full
splitting saddle-point algorithm to a saddle point of
$\Psi(x, \lambda) = f(x) + \Phi(x, \lambda) - g(\lambda)$, together with nonergodic $o(1/k)$
convergence rates for the primal/dual discrete velocities, residuals, pairing, and primal-dual
gap $\Psi(x_k, \lambda_*) - \Psi(x_*, \lambda_k)$. -/
theorem fastSaddle_convergence {f : X → EReal} {g : Y → EReal} {Φ : X × Y → ℝ}
    (p : FastRFBParams)
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : X × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    (hPhi_diff_x : ∀ lam : Y, Differentiable ℝ (fun x' ↦ Φ (x', lam)))
    (hPhi_diff_y : ∀ x : X, Differentiable ℝ (fun lam' ↦ Φ (x, lam')))
    (hPhi_conv : ∀ lam : Y, ConvexOn ℝ Set.univ (fun x' ↦ Φ (x', lam)))
    (hPhi_conc : ∀ x : X, ConvexOn ℝ Set.univ (fun lam' ↦ -Φ (x, lam')))
    (hPhi_lip : ∀ z₁ z₂ : WithLp 2 (X × Y),
      ‖saddleGradOp Φ z₁ - saddleGradOp Φ z₂‖ ≤ p.L * ‖z₁ - z₂‖)
    (x₀ y₁₀ w₁₀ : X) (lam₀ y₂₀ w₂₀ : Y) {xStar : X} {lamStar : Y}
    (hsaddle : IsSaddlePoint f g Φ (xStar, lamStar)) :
    let x := fastSaddle_x f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
    let lam := fastSaddle_lam f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
    let u := fastSaddle_u f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
    let v := fastSaddle_v f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
    (∃ zHat : X × Y, IsSaddlePoint f g Φ zHat ∧
        Tendsto (fun k : ℕ ↦ toWeakSpace ℝ (WithLp 2 (X × Y)) (WithLp.toLp 2 (x k, lam k)))
          atTop (𝓝 (toWeakSpace ℝ (WithLp 2 (X × Y)) (WithLp.toLp 2 zHat)))) ∧
      (fun k : ℕ ↦ ‖x k - x (k - 1)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) ∧
      (fun k : ℕ ↦ ‖lam k - lam (k - 1)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) ∧
      (fun k : ℕ ↦ ‖u k + gradX Φ (x k) (lam k)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) ∧
      (fun k : ℕ ↦ ‖v k - gradY Φ (x k) (lam k)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) ∧
      (fun k : ℕ ↦
        ⟪x k - xStar, u k + gradX Φ (x k) (lam k)⟫_ℝ +
          ⟪lam k - lamStar, v k - gradY Φ (x k) (lam k)⟫_ℝ) =o[atTop]
        (fun k : ℕ ↦ (k : ℝ)⁻¹) ∧
      (∀ k : ℕ, 1 ≤ k →
        f (x k) ≠ ⊤ ∧ g (lam k) ≠ ⊤ ∧
          saddleFun f g Φ (x k) lamStar - saddleFun f g Φ xStar (lam k) =
            (((f (x k)).toReal + Φ (x k, lamStar) - (g lamStar).toReal -
              ((f xStar).toReal + Φ (xStar, lam k) - (g (lam k)).toReal) : ℝ) : EReal)) ∧
      (fun k : ℕ ↦
        ((f (x k)).toReal + Φ (x k, lamStar) - (g lamStar).toReal) -
          ((f xStar).toReal + Φ (xStar, lam k) - (g (lam k)).toReal)) =o[atTop]
        (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
  have hM := isMaximalMonotone_prodSubdiff hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc
  have hF_mono := isSetMonotone_saddleGradOp hPhi_diff_x hPhi_diff_y hPhi_conv hPhi_conc
  let z₀ := WithLp.toLp 2 (x₀, lam₀)
  let y₀ := WithLp.toLp 2 (y₁₀, y₂₀)
  let w₀ := WithLp.toLp 2 (w₁₀, w₂₀)
  let zStar := WithLp.toLp 2 (xStar, lamStar)
  have hzStar : zStar ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd (prodSubdiff f g) (MonotoneOperator.ofFun (saddleGradOp Φ))) :=
    (mem_zeroSet_saddle_iff_isSaddlePoint hf_prop hf_conv hg_prop hg_conv
      hPhi_diff_x hPhi_diff_y hPhi_conv hPhi_conc (xStar, lamStar)).2 hsaddle
  obtain ⟨zHat_lp, hzHat_mem, hweak_lp⟩ :=
    fastRFB_tendsto_toWeakSpace (prodSubdiff f g) p hM hF_mono hPhi_lip z₀ y₀ w₀ ⟨zStar, hzStar⟩
  have heq_lp : ∀ z : WithLp 2 (X × Y), WithLp.toLp 2 (z.fst, z.snd) = z := fun z ↦ by cases z; rfl
  have hconv : ∃ zHat : X × Y, IsSaddlePoint f g Φ zHat ∧
      Tendsto (fun k : ℕ ↦ toWeakSpace ℝ (WithLp 2 (X × Y))
        (WithLp.toLp 2 (fastSaddle_x f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k,
          fastSaddle_lam f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k)))
        atTop (𝓝 (toWeakSpace ℝ (WithLp 2 (X × Y)) (WithLp.toLp 2 zHat))) := by
    refine ⟨(zHat_lp.fst, zHat_lp.snd), ?_, ?_⟩
    · refine (mem_zeroSet_saddle_iff_isSaddlePoint hf_prop hf_conv hg_prop hg_conv
        hPhi_diff_x hPhi_diff_y hPhi_conv hPhi_conc (zHat_lp.fst, zHat_lp.snd)).1 ?_
      rwa [heq_lp zHat_lp]
    · have heq : (fun k : ℕ ↦ toWeakSpace ℝ (WithLp 2 (X × Y))
          (WithLp.toLp 2 (fastSaddle_x f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k,
            fastSaddle_lam f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k))) =
          fun k : ℕ ↦ toWeakSpace ℝ (WithLp 2 (X × Y))
            (fastRFB_z (prodSubdiff f g) (saddleGradOp Φ) p z₀ y₀ w₀ k) :=
        funext fun k ↦ congrArg (toWeakSpace ℝ (WithLp 2 (X × Y))) (heq_lp _)
      rw [heq, heq_lp zHat_lp]
      exact hweak_lp
  obtain ⟨ho_dz, ho_res, ho_inn, _, _⟩ :=
    fastRFB_littleO_rates (prodSubdiff f g) p hM hF_mono hPhi_lip z₀ y₀ w₀ hzStar
  have hfst_le : ∀ z : WithLp 2 (X × Y), ‖z.fst‖ ≤ ‖z‖ := fun z ↦ by
    have h1 : ‖z.fst‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖z.snd‖]
    exact le_of_sq_le_sq h1 (norm_nonneg z)
  have hsnd_le : ∀ z : WithLp 2 (X × Y), ‖z.snd‖ ≤ ‖z‖ := fun z ↦ by
    have h1 : ‖z.snd‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖z.fst‖]
    exact le_of_sq_le_sq h1 (norm_nonneg z)
  let x := fastSaddle_x f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
  let lam := fastSaddle_lam f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
  let u := fastSaddle_u f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
  let v := fastSaddle_v f g Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
  have ho_dx : (fun k : ℕ ↦ ‖x k - x (k - 1)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) :=
    (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun k ↦ by
      rw [one_mul, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
      exact hfst_le (fastRFB_z (prodSubdiff f g) (saddleGradOp Φ) p z₀ y₀ w₀ k -
        fastRFB_z (prodSubdiff f g) (saddleGradOp Φ) p z₀ y₀ w₀ (k - 1)))).trans_isLittleO ho_dz
  have ho_dlam : (fun k : ℕ ↦ ‖lam k - lam (k - 1)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) :=
    (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun k ↦ by
      rw [one_mul, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
      exact hsnd_le (fastRFB_z (prodSubdiff f g) (saddleGradOp Φ) p z₀ y₀ w₀ k -
        fastRFB_z (prodSubdiff f g) (saddleGradOp Φ) p z₀ y₀ w₀ (k - 1)))).trans_isLittleO ho_dz
  have ho_u : (fun k : ℕ ↦ ‖u k + gradX Φ (x k) (lam k)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) :=
    (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun k ↦ by
      rw [one_mul, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
      exact hfst_le (fastRFB_xi (prodSubdiff f g) (saddleGradOp Φ) p z₀ y₀ w₀ k +
        saddleGradOp Φ
          (fastRFB_z (prodSubdiff f g) (saddleGradOp Φ) p z₀ y₀ w₀ k)))).trans_isLittleO
      ho_res
  have ho_v : (fun k : ℕ ↦ ‖v k - gradY Φ (x k) (lam k)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) :=
    (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun k ↦ by
      rw [one_mul, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
      have hsnd_eq : v k - gradY Φ (x k) (lam k) =
          (fastRFB_xi (prodSubdiff f g) (saddleGradOp Φ) p z₀ y₀ w₀ k +
            saddleGradOp Φ (fastRFB_z (prodSubdiff f g) (saddleGradOp Φ) p z₀ y₀ w₀ k)).snd := by
        dsimp [v, x, lam, saddleGradOp]; rw [sub_eq_add_neg]; rfl
      rw [hsnd_eq]
      exact hsnd_le _)).trans_isLittleO ho_res
  have ho_pair : (fun k : ℕ ↦
      ⟪x k - xStar, u k + gradX Φ (x k) (lam k)⟫_ℝ +
        ⟪lam k - lamStar, v k - gradY Φ (x k) (lam k)⟫_ℝ) =o[atTop]
      (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
    refine ho_inn.congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [WithLp.prod_inner_apply]
    change ⟪u k + gradX Φ (x k) (lam k), x k - xStar⟫_ℝ +
        ⟪v k + (-gradY Φ (x k) (lam k)), lam k - lamStar⟫_ℝ =
      ⟪x k - xStar, u k + gradX Φ (x k) (lam k)⟫_ℝ +
        ⟪lam k - lamStar, v k - gradY Φ (x k) (lam k)⟫_ℝ
    rw [← sub_eq_add_neg, real_inner_comm (x k - xStar) (u k + gradX Φ (x k) (lam k)),
      real_inner_comm (lam k - lamStar) (v k - gradY Φ (x k) (lam k))]
  have hfin_gap : ∀ k : ℕ, 1 ≤ k →
      f (x k) ≠ ⊤ ∧ g (lam k) ≠ ⊤ ∧
        saddleFun f g Φ (x k) lamStar - saddleFun f g Φ xStar (lam k) =
          (((f (x k)).toReal + Φ (x k, lamStar) - (g lamStar).toReal -
            ((f xStar).toReal + Φ (xStar, lam k) - (g (lam k)).toReal) : ℝ) : EReal) := by
    intro k hk
    rcases k with _ | m
    · exact absurd hk (by omega)
    · have hu := fastSaddle_u_succ_mem (f := f) (g := g) (Φ := Φ) p
        x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc m
      have hv := fastSaddle_v_succ_mem (f := f) (g := g) (Φ := Φ) p
        x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc m
      have hfx := TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hu
      have hgl := TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) hv
      refine ⟨hfx, hgl, ?_⟩
      dsimp only [saddleFun]
      conv_lhs =>
        rw [← EReal.coe_toReal hfx (hf_prop.ne_bot _),
          ← EReal.coe_toReal hsaddle.1 (hf_prop.ne_bot _),
          ← EReal.coe_toReal hsaddle.2.1 (hg_prop.ne_bot _),
          ← EReal.coe_toReal hgl (hg_prop.ne_bot _)]
      simp only [← EReal.coe_add, ← EReal.coe_sub]
      rfl
  have hgap_bound : ∀ k : ℕ, 1 ≤ k →
      0 ≤ ((f (x k)).toReal + Φ (x k, lamStar) - (g lamStar).toReal) -
        ((f xStar).toReal + Φ (xStar, lam k) - (g (lam k)).toReal) ∧
      ((f (x k)).toReal + Φ (x k, lamStar) - (g lamStar).toReal) -
        ((f xStar).toReal + Φ (xStar, lam k) - (g (lam k)).toReal) ≤
        ⟪x k - xStar, u k + gradX Φ (x k) (lam k)⟫_ℝ +
          ⟪lam k - lamStar, v k - gradY Φ (x k) (lam k)⟫_ℝ := by
    intro k hk
    rcases k with _ | m
    · exact absurd hk (by omega)
    · have hu := fastSaddle_u_succ_mem (f := f) (g := g) (Φ := Φ) p
        x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc m
      have hv := fastSaddle_v_succ_mem (f := f) (g := g) (Φ := Φ) p
        x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc m
      have hfx := TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hu
      have hgl := TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) hv
      have hs1 := (hsaddle.2.2 (x (m + 1)) (lam (m + 1))).1
      have hs2 := (hsaddle.2.2 (x (m + 1)) (lam (m + 1))).2
      have h0 : 0 ≤ ((f (x (m + 1))).toReal + Φ (x (m + 1), lamStar) - (g lamStar).toReal) -
          ((f xStar).toReal + Φ (xStar, lam (m + 1)) - (g (lam (m + 1))).toReal) := by
        have hs_trans := hs1.trans hs2
        dsimp only [saddleFun] at hs_trans
        rw [← EReal.coe_toReal hfx (hf_prop.ne_bot _),
          ← EReal.coe_toReal hsaddle.1 (hf_prop.ne_bot _),
          ← EReal.coe_toReal hsaddle.2.1 (hg_prop.ne_bot _),
          ← EReal.coe_toReal hgl (hg_prop.ne_bot _)] at hs_trans
        simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hs_trans
        linarith
      have hsub_f := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ X) hu hsaddle.1
      have hsub_g := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ Y) hv hsaddle.2.1
      have hcx := (hPhi_conv (lam (m + 1))).inner_gradient_sub_le
        (hPhi_diff_x (lam (m + 1)) (x (m + 1))) xStar
      have hgrad_neg :
          HasGradientAt (fun lam' ↦ -Φ (x (m + 1), lam'))
            (-gradY Φ (x (m + 1)) (lam (m + 1))) (lam (m + 1)) := by
        have h1 := (hPhi_diff_y (x (m + 1)) (lam (m + 1))).hasGradientAt.hasFDerivAt.neg
        rwa [← map_neg] at h1
      have hcy := (hPhi_conc (x (m + 1))).inner_gradient_sub_le hgrad_neg.differentiableAt lamStar
      rw [hgrad_neg.gradient, inner_neg_left] at hcy
      simp only [innerₗ_apply_apply] at hsub_f hsub_g
      have hrev_x : ∀ w : X, ⟪xStar - x (m + 1), w⟫_ℝ = -⟪x (m + 1) - xStar, w⟫_ℝ := fun w ↦ by
        rw [show xStar - x (m + 1) = -(x (m + 1) - xStar) by abel, inner_neg_left]
      have hrev_y : ∀ w : Y, ⟪lamStar - lam (m + 1), w⟫_ℝ =
          -⟪lam (m + 1) - lamStar, w⟫_ℝ := fun w ↦ by
        rw [show lamStar - lam (m + 1) = -(lam (m + 1) - lamStar) by abel, inner_neg_left]
      rw [hrev_x] at hsub_f
      rw [hrev_y] at hsub_g
      have hcx' : ⟪xStar - x (m + 1), gradX Φ (x (m + 1)) (lam (m + 1))⟫_ℝ ≤
          Φ (xStar, lam (m + 1)) - Φ (x (m + 1), lam (m + 1)) := by
        rw [real_inner_comm (gradX Φ (x (m + 1)) (lam (m + 1))) (xStar - x (m + 1))]
        exact hcx
      rw [hrev_x] at hcx'
      have hcy' : -⟪lamStar - lam (m + 1), gradY Φ (x (m + 1)) (lam (m + 1))⟫_ℝ ≤
          -Φ (x (m + 1), lamStar) - -Φ (x (m + 1), lam (m + 1)) := by
        rw [real_inner_comm (gradY Φ (x (m + 1)) (lam (m + 1))) (lamStar - lam (m + 1))]
        exact hcy
      rw [hrev_y] at hcy'
      rw [inner_add_right, inner_sub_right]
      exact ⟨h0, by linarith⟩
  have ho_gap : (fun k : ℕ ↦
      ((f (x k)).toReal + Φ (x k, lamStar) - (g lamStar).toReal) -
        ((f xStar).toReal + Φ (xStar, lam k) - (g (lam k)).toReal)) =o[atTop]
      (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
    refine (Asymptotics.IsBigO.of_bound 1 ?_).trans_isLittleO ho_pair
    filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨h0, hle⟩ := hgap_bound k hk
    rw [one_mul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans hle)]
    exact hle
  exact ⟨hconv, ho_dx, ho_dlam, ho_u, ho_v, ho_pair, hfin_gap, ho_gap⟩

end SaddlePoint

/-! ### Composite Convex Optimization & Linear Cone Constraints (Sections 3.2 & 3.3) -/

section CompositeHelpers

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Smooth coupling term $\Phi(x, \lambda) = h(x) + \langle \lambda, Ax - b \rangle$
for composite ($b = 0$) and conic-constrained ($b \in Y$) convex optimization. -/
noncomputable def compositePhi (h : X → ℝ) (A : X →L[ℝ] Y) (b : Y) (p : X × Y) : ℝ :=
  h p.1 + ⟪p.2, A p.1 - b⟫_ℝ

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Evaluation formula for `compositePhi`. -/
lemma compositePhi_apply (h : X → ℝ) (A : X →L[ℝ] Y) (b : Y) (p : X × Y) :
    compositePhi h A b p = h p.1 + ⟪p.2, A p.1 - b⟫_ℝ := rfl

/-- Partial Fréchet/Hilbert gradient of `compositePhi` with respect to $x$:
$\nabla_x \Phi(x, \lambda) = \nabla h(x) + A^* \lambda$. -/
lemma hasGradientAt_compositePhi_x {h : X → ℝ} (A : X →L[ℝ] Y) (b : Y)
    (hh_diff : Differentiable ℝ h) (x : X) (lam : Y) :
    HasGradientAt (fun x' ↦ compositePhi h A b (x', lam))
      (gradient h x + ContinuousLinearMap.adjoint A lam) x := by
  have hlin : HasGradientAt (fun x' : X ↦ ⟪lam, A x' - b⟫_ℝ)
      (ContinuousLinearMap.adjoint A lam) x := by
    have heq : (fun x' : X ↦ ⟪lam, A x' - b⟫_ℝ) =
        fun x' : X ↦ (InnerProductSpace.toDual ℝ X (ContinuousLinearMap.adjoint A lam)) x' -
          ⟪lam, b⟫_ℝ := by
      ext x'
      rw [inner_sub_right, InnerProductSpace.toDual_apply_apply,
        ContinuousLinearMap.adjoint_inner_left]
    rw [heq, hasGradientAt_iff_hasFDerivAt]
    exact (ContinuousLinearMap.hasFDerivAt
      (InnerProductSpace.toDual ℝ X (ContinuousLinearMap.adjoint A lam))).sub_const ⟪lam, b⟫_ℝ
  have hsum : HasFDerivAt (fun x' ↦ h x' + ⟪lam, A x' - b⟫_ℝ)
      (InnerProductSpace.toDual ℝ X (gradient h x + ContinuousLinearMap.adjoint A lam)) x := by
    rw [map_add]
    exact (hh_diff x).hasGradientAt.hasFDerivAt.add hlin.hasFDerivAt
  simpa only [compositePhi, hasGradientAt_iff_hasFDerivAt] using hsum

omit [CompleteSpace X] in
/-- Partial gradient of `compositePhi` with respect to $\lambda$:
$\nabla_\lambda \Phi(x, \lambda) = Ax - b$. -/
lemma hasGradientAt_compositePhi_y (h : X → ℝ) (A : X →L[ℝ] Y) (b : Y)
    (x : X) (lam : Y) :
    HasGradientAt (fun lam' ↦ compositePhi h A b (x, lam')) (A x - b) lam := by
  have heq : (fun lam' : Y ↦ compositePhi h A b (x, lam')) =
      fun lam' : Y ↦ h x + (InnerProductSpace.toDual ℝ Y (A x - b)) lam' := by
    ext lam'
    simp only [compositePhi, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  exact (ContinuousLinearMap.hasFDerivAt
    (InnerProductSpace.toDual ℝ Y (A x - b))).const_add (h x)

/-- Formula for `gradX (compositePhi h A b) x lam`. -/
lemma gradX_compositePhi {h : X → ℝ} (A : X →L[ℝ] Y) (b : Y)
    (hh_diff : Differentiable ℝ h) (x : X) (lam : Y) :
    gradX (compositePhi h A b) x lam = gradient h x + ContinuousLinearMap.adjoint A lam :=
  (hasGradientAt_compositePhi_x A b hh_diff x lam).gradient

omit [CompleteSpace X] in
/-- Formula for `gradY (compositePhi h A b) x lam`. -/
lemma gradY_compositePhi (h : X → ℝ) (A : X →L[ℝ] Y) (b : Y) (x : X) (lam : Y) :
    gradY (compositePhi h A b) x lam = A x - b :=
  (hasGradientAt_compositePhi_y h A b x lam).gradient

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Convexity of `compositePhi h A b (·, lam)` whenever `h` is convex. -/
lemma convexOn_compositePhi_x {h : X → ℝ} (A : X →L[ℝ] Y) (b : Y)
    (hh_conv : ConvexOn ℝ Set.univ h) (lam : Y) :
    ConvexOn ℝ Set.univ (fun x' ↦ compositePhi h A b (x', lam)) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ α β hα hβ hsum ↦ ?_⟩
  have hh := hh_conv.2 (x := x₁) trivial (y := x₂) trivial hα hβ hsum
  simp only [compositePhi, smul_eq_mul, map_add, map_smul] at hh ⊢
  have hlin : ⟪lam, α • A x₁ + β • A x₂ - b⟫_ℝ = α * ⟪lam, A x₁ - b⟫_ℝ + β * ⟪lam, A x₂ - b⟫_ℝ := by
    have hb : α • b + β • b = b := by rw [← add_smul, hsum, one_smul]
    calc ⟪lam, α • A x₁ + β • A x₂ - b⟫_ℝ
        = ⟪lam, α • A x₁ + β • A x₂ - (α • b + β • b)⟫_ℝ := by rw [hb]
      _ = ⟪lam, α • (A x₁ - b) + β • (A x₂ - b)⟫_ℝ := by
          congr 1; rw [smul_sub, smul_sub]; abel
      _ = α * ⟪lam, A x₁ - b⟫_ℝ + β * ⟪lam, A x₂ - b⟫_ℝ := by
          rw [inner_add_right, inner_smul_right, inner_smul_right]
  linarith

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Convexity of `-compositePhi h A b (x, ·)` (concavity in $\lambda$). -/
lemma convexOn_neg_compositePhi_y (h : X → ℝ) (A : X →L[ℝ] Y) (b : Y) (x : X) :
    ConvexOn ℝ Set.univ (fun lam' ↦ -compositePhi h A b (x, lam')) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ α β _ _ hsum ↦ ?_⟩
  simp only [compositePhi, smul_eq_mul, RCLike.conj_to_real, inner_add_left, inner_smul_left]
  have hconst : h x = α * h x + β * h x := by rw [← add_mul, hsum, one_mul]
  linarith

/-- Lipschitz bound for `saddleGradOp (compositePhi h A b)` with constant
$\sqrt{(L_{\nabla h} + \|A\|)^2 + \|A\|^2}$. -/
lemma lipschitz_saddleGradOp_compositePhi {h : X → ℝ} (A : X →L[ℝ] Y) (b : Y)
    (hh_diff : Differentiable ℝ h) {L_h : ℝ} (hL_h : 0 ≤ L_h)
    (hL_lip : ∀ x₁ x₂ : X, ‖gradient h x₁ - gradient h x₂‖ ≤ L_h * ‖x₁ - x₂‖)
    (z₁ z₂ : WithLp 2 (X × Y)) :
    ‖saddleGradOp (compositePhi h A b) z₁ - saddleGradOp (compositePhi h A b) z₂‖ ≤
      Real.sqrt ((L_h + ‖A‖) ^ 2 + ‖A‖ ^ 2) * ‖z₁ - z₂‖ := by
  have hfst : ‖(saddleGradOp (compositePhi h A b) z₁ - saddleGradOp (compositePhi h A b) z₂).fst‖ ≤
      L_h * ‖z₁.fst - z₂.fst‖ + ‖A‖ * ‖z₁.snd - z₂.snd‖ := by
    change ‖gradX (compositePhi h A b) z₁.fst z₁.snd -
        gradX (compositePhi h A b) z₂.fst z₂.snd‖ ≤
      L_h * ‖z₁.fst - z₂.fst‖ + ‖A‖ * ‖z₁.snd - z₂.snd‖
    rw [gradX_compositePhi A b hh_diff, gradX_compositePhi A b hh_diff]
    have hsplit : (gradient h z₁.fst + ContinuousLinearMap.adjoint A z₁.snd) -
        (gradient h z₂.fst + ContinuousLinearMap.adjoint A z₂.snd) =
        (gradient h z₁.fst - gradient h z₂.fst) +
          ContinuousLinearMap.adjoint A (z₁.snd - z₂.snd) := by
      rw [map_sub]; abel
    rw [hsplit]
    have hA_adj : ‖ContinuousLinearMap.adjoint A‖ = ‖A‖ :=
      LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint A
    calc ‖(gradient h z₁.fst - gradient h z₂.fst) +
            ContinuousLinearMap.adjoint A (z₁.snd - z₂.snd)‖
        ≤ ‖gradient h z₁.fst - gradient h z₂.fst‖ +
            ‖ContinuousLinearMap.adjoint A (z₁.snd - z₂.snd)‖ := norm_add_le _ _
      _ ≤ L_h * ‖z₁.fst - z₂.fst‖ +
            ‖ContinuousLinearMap.adjoint A‖ * ‖z₁.snd - z₂.snd‖ :=
          add_le_add (hL_lip z₁.fst z₂.fst) (ContinuousLinearMap.le_opNorm _ _)
      _ = L_h * ‖z₁.fst - z₂.fst‖ + ‖A‖ * ‖z₁.snd - z₂.snd‖ := by rw [hA_adj]
  have hsnd : ‖(saddleGradOp (compositePhi h A b) z₁ - saddleGradOp (compositePhi h A b) z₂).snd‖ ≤
      ‖A‖ * ‖z₁.fst - z₂.fst‖ := by
    change ‖-gradY (compositePhi h A b) z₁.fst z₁.snd -
        (-gradY (compositePhi h A b) z₂.fst z₂.snd)‖ ≤ ‖A‖ * ‖z₁.fst - z₂.fst‖
    rw [gradY_compositePhi, gradY_compositePhi]
    have hid : -(A z₁.fst - b) - -(A z₂.fst - b) = -(A (z₁.fst - z₂.fst)) := by
      rw [map_sub]; abel
    rw [hid, norm_neg]
    exact ContinuousLinearMap.le_opNorm A (z₁.fst - z₂.fst)
  have hsq₁ :
      ‖(saddleGradOp (compositePhi h A b) z₁ - saddleGradOp (compositePhi h A b) z₂).fst‖ ^ 2 ≤
      (L_h ^ 2 + ‖A‖ ^ 2) * (‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd - z₂.snd‖ ^ 2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hfst 2
    have hcs : (L_h * ‖z₁.fst - z₂.fst‖ + ‖A‖ * ‖z₁.snd - z₂.snd‖) ^ 2 ≤
        (L_h ^ 2 + ‖A‖ ^ 2) * (‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd - z₂.snd‖ ^ 2) := by
      nlinarith [sq_nonneg (L_h * ‖z₁.snd - z₂.snd‖ - ‖A‖ * ‖z₁.fst - z₂.fst‖)]
    exact h1.trans hcs
  have hsq₂ :
      ‖(saddleGradOp (compositePhi h A b) z₁ - saddleGradOp (compositePhi h A b) z₂).snd‖ ^ 2 ≤
      ‖A‖ ^ 2 * (‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd - z₂.snd‖ ^ 2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hsnd 2
    nlinarith [sq_nonneg ‖A‖, sq_nonneg ‖z₁.snd - z₂.snd‖]
  have hsq_tot :
      ‖saddleGradOp (compositePhi h A b) z₁ - saddleGradOp (compositePhi h A b) z₂‖ ^ 2 ≤
      ((L_h + ‖A‖) ^ 2 + ‖A‖ ^ 2) * ‖z₁ - z₂‖ ^ 2 := by
    have hzf : (z₁ - z₂).fst = z₁.fst - z₂.fst := rfl
    have hzs : (z₁ - z₂).snd = z₁.snd - z₂.snd := rfl
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, hzf, hzs]
    have hcross : 0 ≤ 2 * L_h * ‖A‖ * (‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd - z₂.snd‖ ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hL_h) (norm_nonneg A))
        (add_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith
  have hrad : Real.sqrt (((L_h + ‖A‖) ^ 2 + ‖A‖ ^ 2) * ‖z₁ - z₂‖ ^ 2) =
      Real.sqrt ((L_h + ‖A‖) ^ 2 + ‖A‖ ^ 2) * ‖z₁ - z₂‖ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  rw [← hrad]
  calc ‖saddleGradOp (compositePhi h A b) z₁ - saddleGradOp (compositePhi h A b) z₂‖
      = Real.sqrt (‖saddleGradOp (compositePhi h A b) z₁ -
          saddleGradOp (compositePhi h A b) z₂‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (((L_h + ‖A‖) ^ 2 + ‖A‖ ^ 2) * ‖z₁ - z₂‖ ^ 2) :=
        Real.sqrt_le_sqrt hsq_tot

/-- Construct `FastRFBParams` from composite/conic stepsize parameters
$(\alpha, c, \gamma, L_{\nabla h}, A)$ satisfying
$0 < \gamma < 1 / (2 \sqrt{(L_{\nabla h} + \|A\|)^2 + \|A\|^2})$. -/
noncomputable def mkCompositeFastRFBParams (alpha c gamma L_h : ℝ) (A : X →L[ℝ] Y)
    (halpha : 2 < alpha) (hc1 : alpha / 2 < c) (hc2 : c < alpha - 1)
    (hgamma_pos : 0 < gamma)
    (hgamma_lt : gamma < 1 / (2 * Real.sqrt ((L_h + ‖A‖) ^ 2 + ‖A‖ ^ 2))) :
    FastRFBParams where
  alpha := alpha
  c := c
  gamma := gamma
  L := Real.sqrt ((L_h + ‖A‖) ^ 2 + ‖A‖ ^ 2)
  alpha_gt_two := halpha
  c_gt := hc1
  c_lt := hc2
  gamma_pos := hgamma_pos
  L_pos := by
    rw [Real.sqrt_pos]
    by_contra hle
    push Not at hle
    have hsum_nn : 0 ≤ (L_h + ‖A‖) ^ 2 + ‖A‖ ^ 2 := by positivity
    have hsum_zero : (L_h + ‖A‖) ^ 2 + ‖A‖ ^ 2 = 0 := le_antisymm hle hsum_nn
    have hsqrt0 : Real.sqrt ((L_h + ‖A‖) ^ 2 + ‖A‖ ^ 2) = 0 := by rw [hsum_zero, Real.sqrt_zero]
    rw [hsqrt0, mul_zero, div_zero] at hgamma_lt
    linarith
  gamma_lt := hgamma_lt

omit [CompleteSpace X] [CompleteSpace Y] in
@[simp, grind =] lemma mkCompositeFastRFBParams_gamma (alpha c gamma L_h : ℝ) (A : X →L[ℝ] Y)
    (halpha : 2 < alpha) (hc1 : alpha / 2 < c) (hc2 : c < alpha - 1)
    (hgamma_pos : 0 < gamma)
    (hgamma_lt : gamma < 1 / (2 * Real.sqrt ((L_h + ‖A‖) ^ 2 + ‖A‖ ^ 2))) :
    (mkCompositeFastRFBParams alpha c gamma L_h A halpha hc1 hc2
      hgamma_pos hgamma_lt).gamma = gamma := rfl

end CompositeHelpers

/-! ### Composite Convex Optimization (Section 3.2) -/

section CompositeOptimization

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Primal-dual Lagrangian
$\mathcal{L}(x, \lambda) = f(x) + h(x) + \langle \lambda, Ax \rangle - g^\star(\lambda)$
for composite optimization $\min f(x) + g(Ax) + h(x)$. -/
noncomputable def compositeLagrangian (f : X → EReal) (g : Y → EReal) (h : X → ℝ)
    (A : X →L[ℝ] Y) (x : X) (lam : Y) : EReal :=
  saddleFun f (TauCeti.fenchelConjugate (innerₗ Y) g) (compositePhi h A 0) x lam

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Definitional unfolding of `compositeLagrangian`. -/
lemma compositeLagrangian_def (f : X → EReal) (g : Y → EReal) (h : X → ℝ)
    (A : X →L[ℝ] Y) (x : X) (lam : Y) :
    compositeLagrangian f g h A x lam =
      saddleFun f (TauCeti.fenchelConjugate (innerₗ Y) g) (compositePhi h A 0) x lam := rfl

/-- KKT optimality system for composite optimization $\min f(x) + g(Ax) + h(x)$:
$-(\nabla h(x_*) + A^* \lambda_*) \in \partial f(x_*)$ and
$Ax_* \in \partial g^\star(\lambda_*)$. -/
def IsCompositeKKT (f : X → EReal) (g : Y → EReal) (h : X → ℝ) (A : X →L[ℝ] Y)
    (z : X × Y) : Prop :=
  -(gradient h z.1 + ContinuousLinearMap.adjoint A z.2) ∈
      TauCeti.subdifferential (innerₗ X) f z.1 ∧
    A z.1 ∈ TauCeti.subdifferential (innerₗ Y)
      (TauCeti.fenchelConjugate (innerₗ Y) g) z.2

/-- Definitional unfolding of `IsCompositeKKT`. -/
lemma isCompositeKKT_def (f : X → EReal) (g : Y → EReal) (h : X → ℝ) (A : X →L[ℝ] Y)
    (z : X × Y) :
    IsCompositeKKT f g h A z =
      (-(gradient h z.1 + ContinuousLinearMap.adjoint A z.2) ∈
          TauCeti.subdifferential (innerₗ X) f z.1 ∧
        A z.1 ∈ TauCeti.subdifferential (innerₗ Y)
          (TauCeti.fenchelConjugate (innerₗ Y) g) z.2) := rfl

/-- Characterization of `IsCompositeKKT`. -/
@[simp, grind =] lemma isCompositeKKT_iff (f : X → EReal) (g : Y → EReal) (h : X → ℝ)
    (A : X →L[ℝ] Y) (z : X × Y) :
    IsCompositeKKT f g h A z ↔
      -(gradient h z.1 + ContinuousLinearMap.adjoint A z.2) ∈
          TauCeti.subdifferential (innerₗ X) f z.1 ∧
        A z.1 ∈ TauCeti.subdifferential (innerₗ Y)
          (TauCeti.fenchelConjugate (innerₗ Y) g) z.2 := Iff.rfl

/-- Equivalence between KKT solutions (`IsCompositeKKT`) and saddle points of
`compositeLagrangian`. -/
theorem isCompositeKKT_iff_isSaddlePoint {f : X → EReal} {g : Y → EReal} {h : X → ℝ}
    (A : X →L[ℝ] Y)
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : X × ℝ | f q.1 ≤ q.2})
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    (hh_conv : ConvexOn ℝ Set.univ h) (hh_diff : Differentiable ℝ h) (z : X × Y) :
    IsCompositeKKT f g h A z ↔
      IsSaddlePoint f (TauCeti.fenchelConjugate (innerₗ Y) g) (compositePhi h A 0) z := by
  have hg_reg := VariationalAnalysis.fenchelConjugate_innerₗ_regularity hg_prop hg_conv hg_lsc
  have hzero_iff := mem_zeroSet_saddle_iff_isSaddlePoint hf_prop hf_conv hg_reg.1 hg_reg.2.1
    (fun lam x ↦ (hasGradientAt_compositePhi_x A 0 hh_diff x lam).differentiableAt)
    (fun x lam ↦ (hasGradientAt_compositePhi_y h A 0 x lam).differentiableAt)
    (convexOn_compositePhi_x A 0 hh_conv)
    (convexOn_neg_compositePhi_y h A 0) z
  rw [← hzero_iff, MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
  refine ⟨fun ⟨hx, hy⟩ ↦ ?_, ?_⟩
  · refine ⟨WithLp.toLp 2 (-(gradient h z.1 + ContinuousLinearMap.adjoint A z.2), A z.1),
      ⟨hx, hy⟩, saddleGradOp (compositePhi h A 0) (WithLp.toLp 2 z), rfl, ?_⟩
    apply (WithLp.equiv 2 (X × Y)).injective
    ext <;> simp [saddleGradOp, gradX_compositePhi A 0 hh_diff, gradY_compositePhi]
  · rintro ⟨u, hu, v, hv, huv⟩
    rw [MonotoneOperator.mem_ofFun_iff] at hv
    rw [mem_prodSubdiff_iff] at hu
    have hfst : u.fst + v.fst = 0 := by rw [← WithLp.add_fst, huv]; rfl
    have hsnd : u.snd + v.snd = 0 := by rw [← WithLp.add_snd, huv]; rfl
    have hv1 : v.fst = gradient h z.1 + ContinuousLinearMap.adjoint A z.2 := by
      rw [hv]; simp [saddleGradOp, gradX_compositePhi A 0 hh_diff]
    have hv2 : v.snd = -(A z.1) := by
      rw [hv]; simp [saddleGradOp, gradY_compositePhi]
    have hu1 : u.fst = -(gradient h z.1 + ContinuousLinearMap.adjoint A z.2) :=
      eq_neg_of_add_eq_zero_left (hv1 ▸ hfst)
    have hu2 : u.snd = A z.1 := by
      rw [hv2, ← sub_eq_add_neg, sub_eq_zero] at hsnd; exact hsnd
    exact ⟨hu1 ▸ hu.1, hu2 ▸ hu.2⟩

/-- Weak convergence and nonergodic $o(1/k)$ rates of the primal-dual full splitting algorithm
for composite convex optimization $\min f(x) + g(Ax) + h(x)$. -/
theorem fastComposite_convergence {f : X → EReal} {g : Y → EReal} {h : X → ℝ}
    (A : X →L[ℝ] Y) (alpha c gamma L_h : ℝ)
    (halpha : 2 < alpha) (hc1 : alpha / 2 < c) (hc2 : c < alpha - 1)
    (hL_h : 0 ≤ L_h) (hgamma_pos : 0 < gamma)
    (hgamma_lt : gamma < 1 / (2 * Real.sqrt ((L_h + ‖A‖) ^ 2 + ‖A‖ ^ 2)))
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : X × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    (hh_conv : ConvexOn ℝ Set.univ h) (hh_diff : Differentiable ℝ h)
    (hh_lip : ∀ x₁ x₂ : X, ‖gradient h x₁ - gradient h x₂‖ ≤ L_h * ‖x₁ - x₂‖)
    (x₀ y₁₀ w₁₀ : X) (lam₀ y₂₀ w₂₀ : Y) {xStar : X} {lamStar : Y}
    (hkkt : IsCompositeKKT f g h A (xStar, lamStar)) :
    let p := mkCompositeFastRFBParams alpha c gamma L_h A halpha hc1 hc2
      hgamma_pos hgamma_lt
    let gConj := TauCeti.fenchelConjugate (innerₗ Y) g
    let Φ := compositePhi h A 0
    let x := fastSaddle_x f gConj Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
    let lam := fastSaddle_lam f gConj Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
    let y₁ := fastSaddle_y1 f gConj Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
    let y₂ := fastSaddle_y2 f gConj Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
    let w₁ := fastSaddle_w1 f gConj Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
    let w₂ := fastSaddle_w2 f gConj Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
    let u := fastSaddle_u f gConj Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
    let v := fastSaddle_v f gConj Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
    (∀ k : ℕ, 1 ≤ k →
        y₁ k = x k + (1 - alpha / ((k : ℝ) + alpha)) • (x k - x (k - 1)) +
          (1 - c / ((k : ℝ) + alpha)) • (y₁ (k - 1) - x k) ∧
        y₂ k = lam k + (1 - alpha / ((k : ℝ) + alpha)) • (lam k - lam (k - 1)) +
          (1 - c / ((k : ℝ) + alpha)) • (y₂ (k - 1) - lam k) ∧
        w₁ k = y₁ k - (y₁ (k - 1) - x k) ∧
        w₂ k = y₂ k - (y₂ (k - 1) - lam k)) ∧
      (∀ k : ℕ,
        x (k + 1) = VariationalAnalysis.proximalOp f ⟨gamma, hgamma_pos.le⟩
          (y₁ k - gamma • gradient h (w₁ k) - gamma • ContinuousLinearMap.adjoint A (w₂ k)) ∧
        lam (k + 1) = VariationalAnalysis.proximalOp gConj ⟨gamma, hgamma_pos.le⟩
          (y₂ k + gamma • A (w₁ k)) ∧
        u (k + 1) = gamma⁻¹ • y₁ k - gradient h (w₁ k) -
          ContinuousLinearMap.adjoint A (w₂ k) - gamma⁻¹ • x (k + 1) ∧
        v (k + 1) = gamma⁻¹ • y₂ k + A (w₁ k) - gamma⁻¹ • lam (k + 1) ∧
        u (k + 1) ∈ TauCeti.subdifferential (innerₗ X) f (x (k + 1)) ∧
        v (k + 1) ∈ TauCeti.subdifferential (innerₗ Y) gConj (lam (k + 1))) ∧
      (∃ zHat : X × Y, IsCompositeKKT f g h A zHat ∧
        Tendsto (fun k : ℕ ↦ toWeakSpace ℝ (WithLp 2 (X × Y)) (WithLp.toLp 2 (x k, lam k)))
          atTop (𝓝 (toWeakSpace ℝ (WithLp 2 (X × Y)) (WithLp.toLp 2 zHat)))) ∧
      (fun k : ℕ ↦ ‖x k - x (k - 1)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) ∧
      (fun k : ℕ ↦ ‖lam k - lam (k - 1)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) ∧
      (fun k : ℕ ↦ ‖u k + gradient h (x k) + ContinuousLinearMap.adjoint A (lam k)‖) =o[atTop]
        (fun k : ℕ ↦ (k : ℝ)⁻¹) ∧
      (fun k : ℕ ↦ ‖v k - A (x k)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) ∧
      (∀ k : ℕ, 1 ≤ k →
        f (x k) ≠ ⊤ ∧ gConj (lam k) ≠ ⊤ ∧ f xStar ≠ ⊤ ∧ gConj lamStar ≠ ⊤ ∧
          compositeLagrangian f g h A (x k) lamStar -
              compositeLagrangian f g h A xStar (lam k) =
            ((((f (x k)).toReal + h (x k) + ⟪lamStar, A (x k)⟫_ℝ - (gConj lamStar).toReal) -
              ((f xStar).toReal + h xStar + ⟪lam k, A xStar⟫_ℝ -
                (gConj (lam k)).toReal) : ℝ) : EReal)) ∧
      (fun k : ℕ ↦
        ((f (x k)).toReal + h (x k) + ⟪lamStar, A (x k)⟫_ℝ - (gConj lamStar).toReal) -
          ((f xStar).toReal + h xStar + ⟪lam k, A xStar⟫_ℝ - (gConj (lam k)).toReal)) =o[atTop]
        (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
  let p := mkCompositeFastRFBParams alpha c gamma L_h A halpha hc1 hc2
    hgamma_pos hgamma_lt
  have hg_reg := VariationalAnalysis.fenchelConjugate_innerₗ_regularity hg_prop hg_conv hg_lsc
  have hdiff_x : ∀ lam : Y, Differentiable ℝ (fun x' ↦ compositePhi h A 0 (x', lam)) :=
    fun lam x ↦ (hasGradientAt_compositePhi_x A 0 hh_diff x lam).differentiableAt
  have hdiff_y : ∀ x : X, Differentiable ℝ (fun lam' ↦ compositePhi h A 0 (x, lam')) :=
    fun x lam ↦ (hasGradientAt_compositePhi_y h A 0 x lam).differentiableAt
  have hsaddle : IsSaddlePoint f (TauCeti.fenchelConjugate (innerₗ Y) g)
      (compositePhi h A 0) (xStar, lamStar) :=
    (isCompositeKKT_iff_isSaddlePoint A hf_prop hf_conv hg_prop hg_conv hg_lsc hh_conv hh_diff
      (xStar, lamStar)).1 hkkt
  obtain ⟨hconv, ho_dx, ho_dlam, ho_u, ho_v, _, hfin_gap, ho_gap⟩ :=
    fastSaddle_convergence p hf_prop hf_conv hf_lsc hg_reg.1 hg_reg.2.1 hg_reg.2.2
      hdiff_x hdiff_y (convexOn_compositePhi_x A 0 hh_conv)
      (convexOn_neg_compositePhi_y h A 0)
      (lipschitz_saddleGradOp_compositePhi A 0 hh_diff hL_h hh_lip)
      x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ hsaddle
  let gConj := TauCeti.fenchelConjugate (innerₗ Y) g
  let x := fastSaddle_x f gConj (compositePhi h A 0) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
  let lam := fastSaddle_lam f gConj (compositePhi h A 0) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
  let y₁ := fastSaddle_y1 f gConj (compositePhi h A 0) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
  let y₂ := fastSaddle_y2 f gConj (compositePhi h A 0) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
  let w₁ := fastSaddle_w1 f gConj (compositePhi h A 0) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
  let w₂ := fastSaddle_w2 f gConj (compositePhi h A 0) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
  let u := fastSaddle_u f gConj (compositePhi h A 0) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
  let v := fastSaddle_v f gConj (compositePhi h A 0) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
  have hyw : ∀ k : ℕ, 1 ≤ k →
      y₁ k = x k + (1 - alpha / ((k : ℝ) + alpha)) • (x k - x (k - 1)) +
        (1 - c / ((k : ℝ) + alpha)) • (y₁ (k - 1) - x k) ∧
      y₂ k = lam k + (1 - alpha / ((k : ℝ) + alpha)) • (lam k - lam (k - 1)) +
        (1 - c / ((k : ℝ) + alpha)) • (y₂ (k - 1) - lam k) ∧
      w₁ k = y₁ k - (y₁ (k - 1) - x k) ∧
      w₂ k = y₂ k - (y₂ (k - 1) - lam k) := fun k hk ↦
    ⟨fastSaddle_y1_at f gConj (compositePhi h A 0) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ hk,
      fastSaddle_y2_at f gConj (compositePhi h A 0) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ hk,
      fastSaddle_w1_at f gConj (compositePhi h A 0) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ hk,
      fastSaddle_w2_at f gConj (compositePhi h A 0) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ hk⟩
  have heqns : ∀ k : ℕ,
      x (k + 1) = VariationalAnalysis.proximalOp f ⟨gamma, hgamma_pos.le⟩
        (y₁ k - gamma • gradient h (w₁ k) - gamma • ContinuousLinearMap.adjoint A (w₂ k)) ∧
      lam (k + 1) = VariationalAnalysis.proximalOp gConj ⟨gamma, hgamma_pos.le⟩
        (y₂ k + gamma • A (w₁ k)) ∧
      u (k + 1) = gamma⁻¹ • y₁ k - gradient h (w₁ k) -
        ContinuousLinearMap.adjoint A (w₂ k) - gamma⁻¹ • x (k + 1) ∧
      v (k + 1) = gamma⁻¹ • y₂ k + A (w₁ k) - gamma⁻¹ • lam (k + 1) ∧
      u (k + 1) ∈ TauCeti.subdifferential (innerₗ X) f (x (k + 1)) ∧
      v (k + 1) ∈ TauCeti.subdifferential (innerₗ Y) gConj (lam (k + 1)) := by
    intro k
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hx := fastSaddle_x_succ (f := f) (g := gConj) (Φ := compositePhi h A 0)
        p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ hf_prop hf_conv hf_lsc hg_reg.1 hg_reg.2.1 hg_reg.2.2 k
      rw [gradX_compositePhi A 0 hh_diff, smul_add] at hx
      simpa only [x, y₁, w₁, w₂, p, mkCompositeFastRFBParams, sub_sub] using hx
    · have hl := fastSaddle_lam_succ (f := f) (g := gConj) (Φ := compositePhi h A 0)
        p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ hf_prop hf_conv hf_lsc hg_reg.1 hg_reg.2.1 hg_reg.2.2 k
      rw [gradY_compositePhi, sub_zero] at hl
      exact hl
    · have hu := fastSaddle_u_succ f gConj (compositePhi h A 0) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k
      rw [gradX_compositePhi A 0 hh_diff] at hu
      simpa only [u, y₁, w₁, w₂, x, p, mkCompositeFastRFBParams, sub_sub] using hu
    · have hv := fastSaddle_v_succ f gConj (compositePhi h A 0) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k
      rw [gradY_compositePhi, sub_zero] at hv
      exact hv
    · exact fastSaddle_u_succ_mem (f := f) (g := gConj) (Φ := compositePhi h A 0)
        p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ hf_prop hf_conv hf_lsc hg_reg.1 hg_reg.2.1 hg_reg.2.2 k
    · exact fastSaddle_v_succ_mem (f := f) (g := gConj) (Φ := compositePhi h A 0)
        p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ hf_prop hf_conv hf_lsc hg_reg.1 hg_reg.2.1 hg_reg.2.2 k
  obtain ⟨zHat, hzHat_sad, hweak⟩ := hconv
  refine ⟨hyw, heqns, ⟨zHat, (isCompositeKKT_iff_isSaddlePoint A hf_prop hf_conv hg_prop hg_conv
    hg_lsc hh_conv hh_diff zHat).2 hzHat_sad, hweak⟩, ho_dx, ho_dlam, ?_, ?_, ?_, ?_⟩
  · simpa only [gradX_compositePhi A 0 hh_diff, add_assoc] using ho_u
  · simpa only [gradY_compositePhi, sub_zero] using ho_v
  · intro k hk
    obtain ⟨hfx, hgl, hgap⟩ := hfin_gap k hk
    refine ⟨hfx, hgl, hsaddle.1, hsaddle.2.1, ?_⟩
    simpa only [compositeLagrangian, compositePhi_apply, sub_zero, add_assoc] using hgap
  · simpa only [compositePhi, sub_zero, add_assoc] using ho_gap

end CompositeOptimization

end Papers.arxiv_2412_11505
