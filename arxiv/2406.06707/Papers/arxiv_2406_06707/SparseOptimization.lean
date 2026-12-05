module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teddy Meissner, Karl Glasner, "Simultaneous
   model discovery and state estimation under high data corruption", arXiv:2406.06707,
   https://arxiv.org/abs/2406.06707, DOI: https://doi.org/10.1137/24m1681008. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06707.MidpointDiscretization
public import PaperLib.Combinatorics.SimpleGraph.StarColoring
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Sparse Hessian Recovery and Generalized Levenberg–Marquardt Optimization

Lean 4 formalization of automatic-differentiation Hessian-vector products (HVPs), Euclidean
Hessian matrices, separable and stencil-overlap Hessian sparsity, compressed symmetric Hessian
recovery via `3`-color and `3d`-color star colorings on arbitrary grids, and the exact-Hessian
generalized Levenberg–Marquardt algorithm from Section 4 (*Optimization*) and Appendix B
(*Levenberg-Marquardt*) of Teddy Meissner and Karl Glasner, *Simultaneous model discovery and state
estimation under high data corruption* (`arXiv:2406.06707`,
`Manuscript.tex`).

## Main declarations and source correspondence

* **AD HVPs and Euclidean Hessian** (, lines 684–696):
  `hasGradientAt_inner_gradient`, `gradient_inner_gradient_eq_hessianOperator`,
  `hessianOperator_add`, `hessianOperator_sum`, `euclidHessianMatrix`, `euclidHessianMatrix_apply`,
  `isSymm_euclidHessianMatrix`, `mulVec_euclidHessianMatrix_eq_gradient_hvp`,
  `euclidHessianMatrix_sum`.
* **Stencil sparsity and compressed star-coloring recovery** (, lines 668–697):
  `stencilGraph`, `euclidHessianMatrix_eq_zero_of_not_mem_stencil`,
  `isSupportedOn_bot_euclidHessianMatrix_sum`, `euclidHessianMatrix_sum_filter_stencil`,
  `isSupportedOn_stencilGraph_euclidHessianMatrix`, `midpointStencil`,
  `stencilGraph_midpointStencil_eq_pathGraph`, `reconstruct_midpoint_hessian_from_three_hvps`,
  `reconstruct_discreteSparseHybridLoss_scalar_hessian`, `midpointBlockStencil`, `blockPathGraph`,
  `isStarColoring_blockPathGraph`, `reconstruct_block_midpoint_hessian_from_three_mul_d_hvps`.
* **Generalized Levenberg–Marquardt** (, ,
  lines 655–664, 1192–1221): `lmModifiedHessian`, `lmModifiedHessian_zero_eq_neg_iff`,
  `tendsto_smul_lmStep_atTop`, `lmPredictedDecrease`, `lmPredictedDecrease_eq_of_lmStep`,
  `lmAgreementRatio`, `lmStep`, `lmStep_obj_le`, `lmStep_obj_lt_iff`, `lmStep_damping_mem_Icc`,
  `IsLMPosDef`, `isLMPosDef_of_norm_lt`, `injective_lmModifiedHessian`, `inner_grad_lmStep_neg`,
  `lmPredictedDecrease_pos`, `bijective_lmModifiedHessian`, `existsUnique_lmStep`,
  `exists_nonquadratic_lm_strict_decrease_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06707

open Filter InnerProductSpace Set Topology
open scoped ContDiff Gradient Matrix

noncomputable section

/-! ### 1. Automatic differentiation HVP and canonical Euclidean Hessian matrix -/

section HilbertHVP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Automatic differentiation Hessian-vector product (`HasGradientAt` form)**: for any real
Hilbert space $E$, $C^2$ scalar functional $f : E \to \mathbb{R}$ at $x$, and direction $v \in E$,
the directional derivative functional $y \mapsto \langle \nabla f(y), v \rangle$ has gradient
$\nabla^2 f(x) v$ (`TauCeti.hessianOperator f x v`) at $x$. -/
theorem hasGradientAt_inner_gradient {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (v : E) :
    HasGradientAt (fun y ↦ inner ℝ (gradient f y) v) (TauCeti.hessianOperator f x v) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp : HasFDerivAt (fun y ↦ (toDual ℝ E v) (gradient f y))
      ((toDual ℝ E v).comp (TauCeti.hessianOperator f x)) x :=
    (toDual ℝ E v).hasFDerivAt.comp x hf.hasFDerivAt_gradient
  have hfun : (fun y ↦ (toDual ℝ E v) (gradient f y)) = fun y ↦ inner ℝ (gradient f y) v := by
    ext y; simp
  have hlin : (toDual ℝ E v).comp (TauCeti.hessianOperator f x) =
      toDual ℝ E (TauCeti.hessianOperator f x v) := by
    ext w; simp only [ContinuousLinearMap.comp_apply, toDual_apply_apply]
    have hsa : ContinuousLinearMap.adjoint (TauCeti.hessianOperator f x) =
        TauCeti.hessianOperator f x :=
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hf.isSelfAdjoint_hessianOperator
    calc inner ℝ v (TauCeti.hessianOperator f x w)
      _ = inner ℝ (ContinuousLinearMap.adjoint (TauCeti.hessianOperator f x) v) w :=
          (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = inner ℝ (TauCeti.hessianOperator f x v) w := by rw [hsa]
  rwa [hfun, hlin] at hcomp

/-- **Automatic differentiation Hessian-vector product identity**:
$\nabla_x \langle \nabla f(x), v \rangle = \nabla^2 f(x) v$. -/
theorem gradient_inner_gradient_eq_hessianOperator {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v : E) :
    gradient (fun y ↦ inner ℝ (gradient f y) v) x = TauCeti.hessianOperator f x v :=
  (hasGradientAt_inner_gradient hf v).gradient

/-- Additivity of `TauCeti.hessianOperator` on $C^2$ functions at $x$. -/
theorem hessianOperator_add {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    TauCeti.hessianOperator (fun y ↦ f y + g y) x =
      TauCeti.hessianOperator f x + TauCeti.hessianOperator g x := by
  have hev : (∇ fun y ↦ f y + g y) =ᶠ[𝓝 x] ∇ f + ∇ g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hyf hyg
    have hdf := (hyf.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiableAt one_ne_zero
    have hdg := (hyg.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiableAt one_ne_zero
    simp [gradient, fderiv_fun_add hdf hdg]
  exact (hf.add hg).hasFDerivAt_gradient.unique
    ((hf.hasFDerivAt_gradient.add hg.hasFDerivAt_gradient).congr_of_eventuallyEq hev)

/-- Finite-sum linearity of `TauCeti.hessianOperator` on $C^2$ summands at $x$. -/
theorem hessianOperator_sum {α : Type*} (s : Finset α) {φ : α → E → ℝ} {x : E}
    (hφ : ∀ a ∈ s, ContDiffAt ℝ 2 (φ a) x) :
    TauCeti.hessianOperator (fun y ↦ ∑ a ∈ s, φ a y) x =
      ∑ a ∈ s, TauCeti.hessianOperator (φ a) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : HasFDerivAt (∇ fun _ : E ↦ (0 : ℝ)) (0 : E →L[ℝ] E) x := by
      simpa using hasFDerivAt_const (0 : E) x
    simpa using contDiffAt_const.hasFDerivAt_gradient.unique h0
  | @insert a s has ih =>
    have ha := hφ a (Finset.mem_insert_self a s)
    have hs_mem : ∀ b ∈ s, ContDiffAt ℝ 2 (φ b) x :=
      fun b hb ↦ hφ b (Finset.mem_insert_of_mem hb)
    have hs_cd := ContDiffAt.sum (𝕜 := ℝ) fun b hb ↦ hs_mem b hb
    simp only [Finset.sum_insert has]
    rw [hessianOperator_add ha hs_cd, ih hs_mem]

end HilbertHVP

section EuclidHessian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Canonical Hessian matrix of $f : \mathbb{R}^\iota \to \mathbb{R}$ at $x$ in the standard
orthonormal basis `EuclideanSpace.basisFun ι ℝ`. -/
def euclidHessianMatrix (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis (EuclideanSpace.basisFun ι ℝ).toBasis
    (TauCeti.hessianOperator f x).toLinearMap
theorem euclidHessianMatrix_def (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    euclidHessianMatrix f x =
      LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis
        (EuclideanSpace.basisFun ι ℝ).toBasis (TauCeti.hessianOperator f x).toLinearMap := by rfl

/-- Entry $(i, j)$ of `euclidHessianMatrix f x` equals the second directional derivative
$D^2 f(x)(e_j, e_i)$. -/
theorem euclidHessianMatrix_apply (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (i j : ι) :
    euclidHessianMatrix f x i j =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
  rw [euclidHessianMatrix_def, OrthonormalBasis.toMatrix_hessianOperator_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply]

/-- For $f$ of class $C^2$ at $x$, `euclidHessianMatrix f x` is symmetric. -/
theorem isSymm_euclidHessianMatrix {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x) : (euclidHessianMatrix f x).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, euclidHessianMatrix_apply, euclidHessianMatrix_apply]
  exact hf.isSymmSndFDerivAt (by norm_num) _ _

/-- Matrix-vector multiplication by `euclidHessianMatrix f x` evaluates `TauCeti.hessianOperator`
in standard coordinates. -/
theorem mulVec_euclidHessianMatrix_eq_hessianOperator (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (v : ι → ℝ) :
    euclidHessianMatrix f x *ᵥ v = (TauCeti.hessianOperator f x (WithLp.toLp 2 v)).ofLp := by
  let b := EuclideanSpace.basisFun ι ℝ
  ext i
  have hsum : ∑ j : ι, v j • b j = WithLp.toLp 2 v := b.sum_repr_symm (WithLp.toLp 2 v)
  calc (euclidHessianMatrix f x *ᵥ v) i
    _ = ∑ j : ι, euclidHessianMatrix f x i j * v j := by rw [Matrix.mulVec, dotProduct]
    _ = ∑ j : ι, v j * (TauCeti.hessianOperator f x (b j)) i := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [euclidHessianMatrix_def, LinearMap.toMatrix_apply, b.coe_toBasis,
          b.coe_toBasis_repr_apply, ContinuousLinearMap.coe_coe, EuclideanSpace.basisFun_repr,
          mul_comm]
    _ = (TauCeti.hessianOperator f x (∑ j : ι, v j • b j)).ofLp i := by rw [map_sum]; simp
    _ = (TauCeti.hessianOperator f x (WithLp.toLp 2 v)).ofLp i := by rw [hsum]

/-- **Matrix-vector AD HVP bridge**: for $f$ of class $C^2$ at $x$, `euclidHessianMatrix f x *ᵥ v`
equals the coordinate gradient of $y \mapsto \langle \nabla f(y), v \rangle$ at $x$. -/
theorem mulVec_euclidHessianMatrix_eq_gradient_hvp {f : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hf : ContDiffAt ℝ 2 f x) (v : ι → ℝ) :
    euclidHessianMatrix f x *ᵥ v =
      (gradient (fun y ↦ inner ℝ (gradient f y) (WithLp.toLp 2 v)) x).ofLp := by
  rw [mulVec_euclidHessianMatrix_eq_hessianOperator,
    gradient_inner_gradient_eq_hessianOperator hf]

/-- Finite-sum linearity of `euclidHessianMatrix` on $C^2$ summands at $x$. -/
theorem euclidHessianMatrix_sum {α : Type*} (s : Finset α) {φ : α → EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hφ : ∀ a ∈ s, ContDiffAt ℝ 2 (φ a) x) :
    euclidHessianMatrix (fun y ↦ ∑ a ∈ s, φ a y) x = ∑ a ∈ s, euclidHessianMatrix (φ a) x := by
  let b := (EuclideanSpace.basisFun ι ℝ).toBasis
  rw [euclidHessianMatrix_def, hessianOperator_sum s hφ, ContinuousLinearMap.toLinearMap_sum,
    map_sum (LinearMap.toMatrix b b)]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

end EuclidHessian

/-! ### 2. Separable and stencil-overlap Hessian sparsity and star-coloring AD recovery -/

section StencilGraphDef

/-- Stencil interaction graph on $\iota$: distinct coordinates $i \ne j$ are adjacent whenever they
belong simultaneously to at least one stencil $S_s$. -/
def stencilGraph {ι α : Type*} (S : α → Finset ι) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ∃ s : α, i ∈ S s ∧ j ∈ S s
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨s, hi, hj⟩ := h.2; ⟨s, hj, hi⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =] theorem stencilGraph_adj {ι α : Type*} (S : α → Finset ι) (i j : ι) :
    (stencilGraph S).Adj i j ↔ i ≠ j ∧ ∃ s : α, i ∈ S s ∧ j ∈ S s := by exact Iff.rfl

private lemma fderiv_invariant_outside {ι : Type*} [Finite ι] {φ : EuclideanSpace ℝ ι → ℝ}
    {S : Finset ι} (hφ : ∀ u v : EuclideanSpace ℝ ι, (∀ k ∈ S, u k = v k) → φ u = φ v) :
    ∀ u v : EuclideanSpace ℝ ι, (∀ k ∈ S, u k = v k) → fderiv ℝ φ u = fderiv ℝ φ v := by
  cases nonempty_fintype ι; intro u v huv
  let w : EuclideanSpace ℝ ι := v - u
  have hshift : (fun x ↦ φ (x + w)) = φ := by
    ext x; exact hφ (x + w) x fun k hk ↦ by simp [w, huv k hk]
  calc fderiv ℝ φ u = fderiv ℝ (fun x ↦ φ (x + w)) u := by rw [hshift]
    _ = fderiv ℝ φ (u + w) := fderiv_comp_add_right w
    _ = fderiv ℝ φ v := by simp [w]

private lemma fderiv_single_eq_zero_of_invariant_outside {ι G : Type*} [Finite ι] [DecidableEq ι]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : EuclideanSpace ℝ ι → G} {S : Finset ι}
    (hF : ∀ u v : EuclideanSpace ℝ ι, (∀ k ∈ S, u k = v k) → F u = F v)
    (u : EuclideanSpace ℝ ι) {i : ι} (hi : i ∉ S) :
    fderiv ℝ F u (EuclideanSpace.single i 1) = 0 := by
  cases nonempty_fintype ι
  by_cases hdiff : DifferentiableAt ℝ F u
  · let γ : ℝ → EuclideanSpace ℝ ι := fun t ↦ u + t • EuclideanSpace.single i 1
    have hγ0 : γ 0 = u := by simp [γ]
    have hγ_deriv : HasDerivAt γ (EuclideanSpace.single i 1) 0 := by
      have hd : HasDerivAt (fun t : ℝ ↦ t • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i 1) 0 := by
        simpa only [one_smul, id_eq] using (hasDerivAt_id (0 : ℝ)).smul_const _
      simpa only [γ] using hd.const_add u
    have hF0 : HasFDerivAt F (fderiv ℝ F u) (γ 0) := by rw [hγ0]; exact hdiff.hasFDerivAt
    have hcomp := hF0.comp_hasDerivAt 0 hγ_deriv
    have hconst : F ∘ γ = fun _ ↦ F u := by
      ext t; refine hF (γ t) u fun k hk ↦ ?_
      have hki : k ≠ i := fun h ↦ hi (h ▸ hk); simp [γ, hki]
    rw [hconst] at hcomp; exact hcomp.unique (hasDerivAt_const 0 (F u))
  · rw [fderiv_zero_of_not_differentiableAt hdiff, zero_apply]

end StencilGraphDef

section StencilSparsity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If $\varphi : \mathbb{R}^\iota \to \mathbb{R}$ depends only on coordinates in $S$, then every
Hessian entry $(i, j)$ with $i \notin S$ or $j \notin S$ vanishes. -/
theorem euclidHessianMatrix_eq_zero_of_not_mem_stencil {φ : EuclideanSpace ℝ ι → ℝ}
    {S : Finset ι} (hφ : ∀ u v : EuclideanSpace ℝ ι, (∀ k ∈ S, u k = v k) → φ u = φ v)
    (u : EuclideanSpace ℝ ι) {i j : ι} (hij : i ∉ S ∨ j ∉ S) :
    euclidHessianMatrix φ u i j = 0 := by
  rw [euclidHessianMatrix_apply]
  rcases hij with hi | hj
  · by_cases hd : DifferentiableAt ℝ (fderiv ℝ φ) u
    · let ev : (EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
      have hcomp : HasFDerivAt (fun y ↦ ev (fderiv ℝ φ y)) (ev.comp (fderiv ℝ (fderiv ℝ φ) u)) u :=
        ev.hasFDerivAt.comp u hd.hasFDerivAt
      have hzero : (fun y ↦ ev (fderiv ℝ φ y)) = fun _ ↦ 0 := by
        ext y; exact fderiv_single_eq_zero_of_invariant_outside hφ y hi
      rw [hzero] at hcomp
      simpa [ev] using DFunLike.congr_fun (hcomp.unique (hasFDerivAt_const (0 : ℝ) u))
        (EuclideanSpace.single j 1)
    · rw [fderiv_zero_of_not_differentiableAt hd]; rfl
  · rw [fderiv_single_eq_zero_of_invariant_outside (fderiv_invariant_outside hφ) u hj, zero_apply]

/-- **Separable diagonal Hessian**: any coordinate-separable $f(u) = \sum_k g_k(u_k)$ with $C^2$
components has purely diagonal Hessian (supported on `⊥ : SimpleGraph ι`). -/
theorem isSupportedOn_bot_euclidHessianMatrix_sum {g : ι → ℝ → ℝ} {u : EuclideanSpace ℝ ι}
    (hg : ∀ k : ι, ContDiffAt ℝ 2 (g k) (u k)) :
    (⊥ : SimpleGraph ι).IsSupportedOn (euclidHessianMatrix (fun y ↦ ∑ k : ι, g k (y k)) u) := by
  have hcomp : ∀ k ∈ (Finset.univ : Finset ι),
      ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ ι ↦ g k (y k)) u :=
    fun k _ ↦ (hg k).comp u (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt
  intro i j hij _
  rw [euclidHessianMatrix_sum Finset.univ hcomp, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦
    euclidHessianMatrix_eq_zero_of_not_mem_stencil (S := {k})
      (fun x y hxy ↦ by rw [hxy k (Finset.mem_singleton_self k)]) u ?_
  by_cases hik : i = k
  · exact Or.inr (Finset.mem_singleton.not.mpr fun hjk ↦ hij (hik.trans hjk.symm))
  · exact Or.inl (Finset.mem_singleton.not.mpr hik)

/-- **Stencil-overlap Hessian decomposition**: for $F(u) = \sum_{s \in \alpha} \varphi_s(u)$ with
$C^2$ summands invariant outside stencils $S_s$, entry $(i, j)$ of the Hessian equals the sum over
stencils containing both $i$ and $j$. -/
theorem euclidHessianMatrix_sum_filter_stencil {α : Type*} [Fintype α] (S : α → Finset ι)
    {φ : α → EuclideanSpace ℝ ι → ℝ} {u : EuclideanSpace ℝ ι}
    (hcd : ∀ s : α, ContDiffAt ℝ 2 (φ s) u)
    (hinv : ∀ (s : α) (x y : EuclideanSpace ℝ ι), (∀ k ∈ S s, x k = y k) → φ s x = φ s y)
    (i j : ι) :
    euclidHessianMatrix (fun y ↦ ∑ s : α, φ s y) u i j =
      ∑ s ∈ Finset.univ.filter (fun s : α ↦ i ∈ S s ∧ j ∈ S s),
        euclidHessianMatrix (φ s) u i j := by
  rw [euclidHessianMatrix_sum Finset.univ (fun s _ ↦ hcd s), Matrix.sum_apply,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : α ↦ i ∈ S s ∧ j ∈ S s)]
  suffices ∑ s ∈ Finset.univ.filter (fun s : α ↦ ¬(i ∈ S s ∧ j ∈ S s)),
      euclidHessianMatrix (φ s) u i j = 0 by rw [this, add_zero]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  rw [Finset.mem_filter] at hs
  exact euclidHessianMatrix_eq_zero_of_not_mem_stencil (hinv s) u (by tauto)

/-- The Hessian of any $C^2$ stencil-sum objective is supported on `stencilGraph S`. -/
theorem isSupportedOn_stencilGraph_euclidHessianMatrix {α : Type*} [Fintype α] (S : α → Finset ι)
    {φ : α → EuclideanSpace ℝ ι → ℝ} {u : EuclideanSpace ℝ ι}
    (hcd : ∀ s : α, ContDiffAt ℝ 2 (φ s) u)
    (hinv : ∀ (s : α) (x y : EuclideanSpace ℝ ι), (∀ k ∈ S s, x k = y k) → φ s x = φ s y) :
    (stencilGraph S).IsSupportedOn (euclidHessianMatrix (fun y ↦ ∑ s : α, φ s y) u) := by
  intro i j hij hnadj; rw [euclidHessianMatrix_sum_filter_stencil S hcd hinv i j]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  rw [Finset.mem_filter] at hs; exact (hnadj ⟨hij, s, hs.2⟩).elim

end StencilSparsity

section MidpointCompressedRecovery

/-- Two-point grid stencil $\{k, k + 1\} \subseteq \mathrm{Fin}(n + 1)$ of the midpoint rule. -/
def midpointStencil (n : ℕ) (k : Fin n) : Finset (Fin (n + 1)) := {k.castSucc, k.succ}
theorem midpointStencil_def (n : ℕ) (k : Fin n) :
    midpointStencil n k = {k.castSucc, k.succ} := by rfl

/-- The stencil interaction graph of `midpointStencil n` equals `SimpleGraph.pathGraph (n + 1)`. -/
theorem stencilGraph_midpointStencil_eq_pathGraph (n : ℕ) :
    stencilGraph (midpointStencil n) = SimpleGraph.pathGraph (n + 1) := by
  ext i j; rw [stencilGraph_adj, SimpleGraph.pathGraph_adj]; constructor
  · rintro ⟨hij, k, hi, hj⟩
    simp only [midpointStencil_def, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact (hij rfl).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hij rfl).elim
  · intro hstep
    refine ⟨fun h ↦ by subst h; omega, ?_⟩
    rcases hstep with hij1 | hji1
    · exact ⟨⟨i.1, by omega⟩, by simp [midpointStencil_def],
        by simp [midpointStencil_def, Fin.ext_iff, ← hij1]⟩
    · exact ⟨⟨j.1, by omega⟩, by simp [midpointStencil_def, Fin.ext_iff, ← hji1],
        by simp [midpointStencil_def]⟩

/-- **3-HVP compressed recovery for 1D midpoint-stencil objectives**: for **any** grid size $n + 1$,
the $(n + 1) \times (n + 1)$ symmetric state Hessian of a $C^2$ midpoint-plus-separable objective is
recovered identically from **`3` AD Hessian-vector products** (`Fin 3`). -/
theorem reconstruct_midpoint_hessian_from_three_hvps (n : ℕ)
    {φ : Fin n → EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {g : Fin (n + 1) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin (n + 1))}
    (hφ_cd : ∀ k : Fin n, ContDiffAt ℝ 2 (φ k) u)
    (hφ_inv : ∀ (k : Fin n) (x y : EuclideanSpace ℝ (Fin (n + 1))),
      (∀ m ∈ midpointStencil n k, x m = y m) → φ k x = φ k y)
    (hg_cd : ∀ i : Fin (n + 1), ContDiffAt ℝ 2 (g i) (u i)) :
    let F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
      fun y ↦ (∑ k : Fin n, φ k y) + ∑ i : Fin (n + 1), g i (y i)
    let c := SimpleGraph.pathGraphModThreeColoring (n + 1)
    SimpleGraph.reconstructSymmMatrix (SimpleGraph.pathGraph (n + 1)) c
      (fun α : Fin 3 ↦ (gradient (fun y ↦ inner ℝ (gradient F y)
        (WithLp.toLp 2 (SimpleGraph.colorSeedVec c α))) u).ofLp) =
      euclidHessianMatrix F u := by
  intro F c
  have hcd_model : ContDiffAt ℝ 2 (fun y ↦ ∑ k : Fin n, φ k y) u :=
    ContDiffAt.sum (𝕜 := ℝ) fun k _ ↦ hφ_cd k
  have hcd_sep : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ∑ i : Fin (n + 1), g i (y i)) u :=
    ContDiffAt.sum (𝕜 := ℝ) fun i _ ↦
      (hg_cd i).comp u (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have hF_cd : ContDiffAt ℝ 2 F u := hcd_model.add hcd_sep
  have hH_add : euclidHessianMatrix F u =
      euclidHessianMatrix (fun y ↦ ∑ k : Fin n, φ k y) u +
        euclidHessianMatrix (fun y ↦ ∑ i : Fin (n + 1), g i (y i)) u := by
    ext i j; simp [F, euclidHessianMatrix_def, hessianOperator_add hcd_model hcd_sep]
  have hsupp_model : (SimpleGraph.pathGraph (n + 1)).IsSupportedOn
      (euclidHessianMatrix (fun y ↦ ∑ k : Fin n, φ k y) u) := by
    rw [← stencilGraph_midpointStencil_eq_pathGraph]
    exact isSupportedOn_stencilGraph_euclidHessianMatrix (midpointStencil n) hφ_cd hφ_inv
  have hsupp : (SimpleGraph.pathGraph (n + 1)).IsSupportedOn (euclidHessianMatrix F u) :=
    hH_add ▸ hsupp_model.add ((isSupportedOn_bot_euclidHessianMatrix_sum hg_cd).mono bot_le)
  have hobs : (fun α : Fin 3 ↦ (gradient (fun y ↦ inner ℝ (gradient F y)
      (WithLp.toLp 2 (SimpleGraph.colorSeedVec c α))) u).ofLp) =
      fun α : Fin 3 ↦ euclidHessianMatrix F u *ᵥ SimpleGraph.colorSeedVec c α := by
    ext α i; rw [mulVec_euclidHessianMatrix_eq_gradient_hvp hF_cd]
  rw [hobs]
  exact SimpleGraph.reconstructSymmMatrix_mulVec_colorSeedVec
    (SimpleGraph.isStarColoring_pathGraph_mod_three (n + 1))
    (isSymm_euclidHessianMatrix hF_cd) hsupp

/-- **End-to-end 3-HVP state-Hessian recovery for `discreteSparseHybridLoss`**: for any scalar $C^2$
vector field $x \mapsto f(x, \theta)$ and grid size $n + 1$, the $(n + 1) \times (n + 1)$ state
Hessian of `discreteSparseHybridLoss` is recovered identically from `3` AD HVPs. -/
theorem reconstruct_discreteSparseHybridLoss_scalar_hessian {n p : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin p) → ℝ} (t : Fin (n + 1) → ℝ)
    (D : Finset (Fin (n + 1))) (uhat : Fin (n + 1) → ℝ) (lam r ε : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) (hf : ContDiff ℝ 2 (fun x ↦ f x θ))
    (u : EuclideanSpace ℝ (Fin (n + 1))) :
    let Φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
      fun y ↦ discreteSparseHybridLoss f t D uhat lam r ε θ y.ofLp
    let c := SimpleGraph.pathGraphModThreeColoring (n + 1)
    SimpleGraph.reconstructSymmMatrix (SimpleGraph.pathGraph (n + 1)) c
      (fun α : Fin 3 ↦ (gradient (fun y ↦ inner ℝ (gradient Φ y)
        (WithLp.toLp 2 (SimpleGraph.colorSeedVec c α))) u).ofLp) =
      euclidHessianMatrix Φ u := by
  intro Φ c
  let cPen := (r / (p : ℝ)) * ∑ j : Fin p, (1 - Real.exp (-(θ j) ^ 2 / (2 * ε ^ 2)))
  let φ : Fin n → EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun k y ↦
    (1 / (n + 1 : ℝ)) * (midpointStepResidual f (t k.castSucc) (t k.succ)
      (y k.castSucc) (y k.succ) θ) ^ 2
  let g : Fin (n + 1) → ℝ → ℝ := fun i z ↦
    (if i ∈ D then (lam / (D.card : ℝ)) * (uhat i - z) ^ 2 else 0) + (if i = 0 then cPen else 0)
  have hΦ_eq : Φ = fun y ↦ (∑ k : Fin n, φ k y) + ∑ i : Fin (n + 1), g i (y i) := by
    ext y
    simp only [Φ, discreteSparseHybridLoss_def, midpointTrajectoryResidual_def, φ, g, cPen,
      Real.norm_eq_abs, sq_abs, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_assoc]
  rw [hΦ_eq]
  refine reconstruct_midpoint_hessian_from_three_hvps n (fun k ↦ ?_) (fun k x y hxy ↦ ?_)
    (fun i ↦ ?_)
  · have h0 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ y k.castSucc) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k.castSucc).contDiff
    have h1 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ y k.succ) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k.succ).contDiff
    have hstep : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        midpointStepResidual f (t k.castSucc) (t k.succ) (y k.castSucc) (y k.succ) θ) := by
      simp only [midpointStepResidual_def, smul_eq_mul]
      exact (contDiff_const.mul (h1.sub h0)).sub (hf.comp (contDiff_const.mul (h1.add h0)))
    exact (contDiff_const.mul (hstep.pow 2)).contDiffAt
  · simp only [φ, hxy k.castSucc (by simp [midpointStencil_def]),
      hxy k.succ (by simp [midpointStencil_def])]
  · have hdat : ContDiff ℝ 2 (fun z : ℝ ↦
        if i ∈ D then (lam / (D.card : ℝ)) * (uhat i - z) ^ 2 else 0) := by
      by_cases hi : i ∈ D <;> simp only [hi, ↓reduceIte]
      · exact contDiff_const.mul ((contDiff_const.sub contDiff_id).pow 2)
      · exact contDiff_const
    exact (hdat.add contDiff_const).contDiffAt

/-- Block two-point stencil $\{k, k + 1\} \times \mathrm{Fin}\, d$ for a $d$-component ODE. -/
def midpointBlockStencil (n d : ℕ) (k : Fin n) : Finset (Fin (n + 1) × Fin d) :=
  midpointStencil n k ×ˢ Finset.univ
theorem midpointBlockStencil_def (n d : ℕ) (k : Fin n) :
    midpointBlockStencil n d k = midpointStencil n k ×ˢ Finset.univ := by rfl

/-- Block-tridiagonal simple graph on $\mathrm{Fin}(n + 1) \times \mathrm{Fin}\, d$ connecting
distinct coordinates at the same or adjacent time nodes. -/
def blockPathGraph (n d : ℕ) : SimpleGraph (Fin (n + 1) × Fin d) where
  Adj p q := p ≠ q ∧ (p.1 = q.1 ∨ (SimpleGraph.pathGraph (n + 1)).Adj p.1 q.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm SimpleGraph.Adj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =] theorem blockPathGraph_adj (n d : ℕ) (p q : Fin (n + 1) × Fin d) :
    (blockPathGraph n d).Adj p q ↔
      p ≠ q ∧ (p.1 = q.1 ∨ (SimpleGraph.pathGraph (n + 1)).Adj p.1 q.1) := by exact Iff.rfl

/-- Decidable adjacency on `blockPathGraph n d`. -/
instance instDecidableRelBlockPathGraphAdj (n d : ℕ) : DecidableRel (blockPathGraph n d).Adj :=
  fun p q ↦ by rw [blockPathGraph_adj, SimpleGraph.pathGraph_adj]; exact inferInstance

/-- Every edge of `stencilGraph (midpointBlockStencil n d)` is an edge of `blockPathGraph n d`. -/
theorem stencilGraph_midpointBlockStencil_le_blockPathGraph (n d : ℕ) :
    stencilGraph (midpointBlockStencil n d) ≤ blockPathGraph n d := by
  intro p q hpq; rw [stencilGraph_adj] at hpq; obtain ⟨hne, k, hp, hq⟩ := hpq
  rw [midpointBlockStencil_def, Finset.mem_product] at hp hq
  by_cases h1 : p.1 = q.1
  · exact ⟨hne, Or.inl h1⟩
  · refine ⟨hne, Or.inr ?_⟩
    rw [← stencilGraph_midpointStencil_eq_pathGraph, stencilGraph_adj]; exact ⟨h1, k, hp.1, hq.1⟩

/-- The product map `p ↦ (pathGraphModThreeColoring (n + 1) p.1, p.2)` is a `3d`-color (`Fin 3 ×
Fin d`) star coloring of `blockPathGraph n d` for every grid size $n + 1$. -/
theorem isStarColoring_blockPathGraph (n d : ℕ) :
    (blockPathGraph n d).IsStarColoring
      (fun p : Fin (n + 1) × Fin d ↦ (SimpleGraph.pathGraphModThreeColoring (n + 1) p.1, p.2)) :=
  (SimpleGraph.isStarColoring_pathGraph_mod_three (n + 1)).prodMap_id fun _ _ h ↦ h.2

/-- **`3d`-HVP compressed recovery for multi-component midpoint objectives**: for any state
dimension $d$ and grid size $n + 1$, any symmetric `(blockPathGraph n d)`-supported $C^2$ state
Hessian is recovered identically from **`3 * d` (`Fin 3 × Fin d`) AD HVPs**. -/
theorem reconstruct_block_midpoint_hessian_from_three_mul_d_hvps (n d : ℕ)
    {F : EuclideanSpace ℝ (Fin (n + 1) × Fin d) → ℝ} {U : EuclideanSpace ℝ (Fin (n + 1) × Fin d)}
    (hF : ContDiffAt ℝ 2 F U)
    (hsupp : (blockPathGraph n d).IsSupportedOn (euclidHessianMatrix F U)) :
    let c : Fin (n + 1) × Fin d → Fin 3 × Fin d :=
      fun p ↦ (SimpleGraph.pathGraphModThreeColoring (n + 1) p.1, p.2)
    SimpleGraph.reconstructSymmMatrix (blockPathGraph n d) c
      (fun α : Fin 3 × Fin d ↦ (gradient (fun Y ↦ inner ℝ (gradient F Y)
        (WithLp.toLp 2 (SimpleGraph.colorSeedVec c α))) U).ofLp) =
      euclidHessianMatrix F U := by
  intro c
  have hobs : (fun α : Fin 3 × Fin d ↦ (gradient (fun Y ↦ inner ℝ (gradient F Y)
      (WithLp.toLp 2 (SimpleGraph.colorSeedVec c α))) U).ofLp) =
      fun α : Fin 3 × Fin d ↦ euclidHessianMatrix F U *ᵥ SimpleGraph.colorSeedVec c α := by
    ext α p; rw [mulVec_euclidHessianMatrix_eq_gradient_hvp hF]
  rw [hobs]
  exact SimpleGraph.reconstructSymmMatrix_mulVec_colorSeedVec
    (isStarColoring_blockPathGraph n d) (isSymm_euclidHessianMatrix hF) hsupp

end MidpointCompressedRecovery

/-! ### 3. Appendix B: Generalized Levenberg–Marquardt optimization -/

section LevenbergMarquardt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Levenberg–Marquardt damped Hessian operator $H_\alpha = H + \alpha I$. -/
def lmModifiedHessian (H : E →L[ℝ] E) (α : ℝ) : E →L[ℝ] E := H + α • ContinuousLinearMap.id ℝ E
theorem lmModifiedHessian_def (H : E →L[ℝ] E) (α : ℝ) :
    lmModifiedHessian H α = H + α • ContinuousLinearMap.id ℝ E := by rfl
@[simp, grind =] theorem lmModifiedHessian_apply (H : E →L[ℝ] E) (α : ℝ) (v : E) :
    lmModifiedHessian H α v = H v + α • v := by rfl
@[simp] theorem lmModifiedHessian_zero (H : E →L[ℝ] E) : lmModifiedHessian H 0 = H := by ext v; simp

/-- At $\alpha = 0$, $H_\alpha d = -g$ reduces to the exact Newton equation $H d = -g$. -/
theorem lmModifiedHessian_zero_eq_neg_iff (H : E →L[ℝ] E) (d g : E) :
    lmModifiedHessian H 0 d = -g ↔ H d = -g := by simp

/-- **Asymptotic steepest-descent scaling ($\alpha \to +\infty$)**: if $(H + \alpha I) d(\alpha) =
-g$ eventually, then $\alpha d(\alpha) \to -g$. -/
theorem tendsto_smul_lmStep_atTop (H : E →L[ℝ] E) (g : E) {d : ℝ → E}
    (hd : ∀ᶠ α in atTop, lmModifiedHessian H α (d α) = -g) :
    Tendsto (fun α : ℝ ↦ α • d α) atTop (𝓝 (-g)) := by
  have hd_zero : Tendsto d atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun α : ℝ ↦ ‖g‖ / (α - ‖H‖)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun α : ℝ ↦ α - ‖H‖) atTop atTop := by
        convert tendsto_atTop_add_const_right atTop (-‖H‖) tendsto_id using 1
        ext α; dsimp only [id_eq]; ring
      have hmul := tendsto_const_nhds (x := ‖g‖).mul (tendsto_inv_atTop_zero.comp hsub)
      simpa only [mul_zero, div_eq_mul_inv, Function.comp_def] using hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun α ↦ norm_nonneg (d α)) ?_
    filter_upwards [hd, eventually_gt_atTop (‖H‖ + 1)] with α hα hgt
    have hpos_sub : 0 < α - ‖H‖ := by linarith
    have hpos_α : 0 < α := by linarith [norm_nonneg H]
    have h_eq : α • d α = -g - H (d α) := eq_sub_of_add_eq' (by simpa using hα)
    have hnorm : α * ‖d α‖ ≤ ‖g‖ + ‖H‖ * ‖d α‖ := calc
      α * ‖d α‖ = ‖α • d α‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos_α]
      _ = ‖-g - H (d α)‖ := by rw [h_eq]
      _ ≤ ‖-g‖ + ‖H (d α)‖ := norm_sub_le _ _
      _ ≤ ‖g‖ + ‖H‖ * ‖d α‖ := by rw [norm_neg]; exact add_le_add_right (H.le_opNorm (d α)) _
    exact (le_div_iff₀ hpos_sub).mpr (by linarith)
  have hH_zero : Tendsto (fun α : ℝ ↦ -g - H (d α)) atTop (𝓝 (-g)) := by
    simpa using tendsto_const_nhds.sub (H.continuous.tendsto 0 |>.comp hd_zero)
  refine hH_zero.congr' ?_
  filter_upwards [hd] with α hα
  exact (eq_sub_of_add_eq' (by simpa using hα)).symm

/-- Quadratic model predicted decrease $-\langle g, d \rangle - \frac{1}{2}\langle Hd, d\rangle$. -/
def lmPredictedDecrease (g : E) (H : E →L[ℝ] E) (d : E) : ℝ :=
  -inner ℝ g d - (1 / 2 : ℝ) * inner ℝ (H d) d
theorem lmPredictedDecrease_def (g : E) (H : E →L[ℝ] E) (d : E) :
    lmPredictedDecrease g H d = -inner ℝ g d - (1 / 2 : ℝ) * inner ℝ (H d) d := by rfl

/-- Along $(H + \alpha I) d = -g$, `lmPredictedDecrease` equals
$\frac{1}{2}\langle H_\alpha d, d \rangle + \frac{\alpha}{2}\|d\|^2$. -/
theorem lmPredictedDecrease_eq_of_lmStep {H : E →L[ℝ] E} {α : ℝ} {g d : E}
    (hd : lmModifiedHessian H α d = -g) :
    lmPredictedDecrease g H d =
      (1 / 2 : ℝ) * inner ℝ (lmModifiedHessian H α d) d + (α / 2) * ‖d‖ ^ 2 := by
  have hg : g = -(lmModifiedHessian H α d) := by rw [hd, neg_neg]
  rw [lmPredictedDecrease_def, hg, lmModifiedHessian_apply, inner_neg_left, inner_add_left,
    inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [conj_trivial]; ring

/-- Model-agreement ratio $\rho = (f(x) - f(x + d)) / \mathrm{predicted}(g, H, d)$. -/
def lmAgreementRatio (f : E → ℝ) (x g : E) (H : E →L[ℝ] E) (d : E) : ℝ :=
  (f x - f (x + d)) / lmPredictedDecrease g H d
theorem lmAgreementRatio_def (f : E → ℝ) (x g : E) (H : E →L[ℝ] E) (d : E) :
    lmAgreementRatio f x g H d = (f x - f (x + d)) / lmPredictedDecrease g H d := by rfl

/-- Single adaptive Levenberg–Marquardt state-and-damping transition. -/
def lmStep (f : E → ℝ) (g : E) (H : E →L[ℝ] E) (τ₁ τ₂ αMin αMax : ℝ)
    (x : E) (α : ℝ) (d : E) : E × ℝ :=
  let ρ := lmAgreementRatio f x g H d
  if f (x + d) < f x then
    (x + d, if ρ < 1 / 4 then min (α * τ₂) αMax else if 3 / 4 < ρ then max (α * τ₁) αMin else α)
  else (x, min (α * τ₂) αMax)
theorem lmStep_def (f : E → ℝ) (g : E) (H : E →L[ℝ] E) (τ₁ τ₂ αMin αMax : ℝ)
    (x : E) (α : ℝ) (d : E) :
    lmStep f g H τ₁ τ₂ αMin αMax x α d =
      let ρ := lmAgreementRatio f x g H d
      if f (x + d) < f x then
        (x + d,
          if ρ < 1 / 4 then min (α * τ₂) αMax else if 3 / 4 < ρ then max (α * τ₁) αMin else α)
      else (x, min (α * τ₂) αMax) := by rfl

/-- **Objective monotonicity**: every LM step satisfies $f(x_{\mathrm{next}}) \le f(x)$. -/
theorem lmStep_obj_le (f : E → ℝ) (g : E) (H : E →L[ℝ] E) (τ₁ τ₂ αMin αMax : ℝ)
    (x : E) (α : ℝ) (d : E) : f (lmStep f g H τ₁ τ₂ αMin αMax x α d).1 ≤ f x := by
  rw [lmStep_def]; by_cases h : f (x + d) < f x <;> simp [h, le_of_lt]

/-- **Strict objective decrease**: $f(x_{\mathrm{next}}) < f(x) \iff f(x + d) < f(x)$. -/
theorem lmStep_obj_lt_iff (f : E → ℝ) (g : E) (H : E →L[ℝ] E) (τ₁ τ₂ αMin αMax : ℝ)
    (x : E) (α : ℝ) (d : E) : f (lmStep f g H τ₁ τ₂ αMin αMax x α d).1 < f x ↔ f (x + d) < f x := by
  rw [lmStep_def]; by_cases h : f (x + d) < f x <;> simp [h]

/-- **Damping bracket invariance**: when $0 \le \alpha_{\min}$, $\tau_1 \le 1 \le \tau_2$, and
$\alpha \in [\alpha_{\min}, \alpha_{\max}]$, the new damping stays in that bracket. -/
theorem lmStep_damping_mem_Icc (f : E → ℝ) (g : E) (H : E →L[ℝ] E)
    {τ₁ τ₂ αMin αMax : ℝ} (hMin : 0 ≤ αMin) (hτ₁ : τ₁ ≤ 1) (hτ₂ : 1 ≤ τ₂)
    (x : E) {α : ℝ} (hα : α ∈ Icc αMin αMax) (d : E) :
    (lmStep f g H τ₁ τ₂ αMin αMax x α d).2 ∈ Icc αMin αMax := by
  have hα_nn : 0 ≤ α := hMin.trans hα.1
  have hMinMax : αMin ≤ αMax := hα.1.trans hα.2
  have hinc : min (α * τ₂) αMax ∈ Icc αMin αMax :=
    ⟨le_min (hα.1.trans (le_mul_of_one_le_right hα_nn hτ₂)) hMinMax, min_le_right _ _⟩
  have hdec : max (α * τ₁) αMin ∈ Icc αMin αMax :=
    ⟨le_max_right _ _, max_le ((mul_le_of_le_one_right hα_nn hτ₁).trans hα.2) hMinMax⟩
  rw [lmStep_def]; dsimp only; split_ifs <;> assumption

end LevenbergMarquardt

section LMPosDefComplete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Strict positive-definiteness of $H_\alpha = H + \alpha I$ for a self-adjoint operator $H$. -/
def IsLMPosDef (H : E →L[ℝ] E) (α : ℝ) : Prop :=
  IsSelfAdjoint H ∧ ∀ v : E, v ≠ 0 → 0 < inner ℝ (lmModifiedHessian H α v) v
theorem isLMPosDef_def (H : E →L[ℝ] E) (α : ℝ) :
    IsLMPosDef H α = (IsSelfAdjoint H ∧ ∀ v : E, v ≠ 0 → 0 < inner ℝ (lmModifiedHessian H α v) v) :=
  by rfl
@[simp, grind =] theorem isLMPosDef_iff {H : E →L[ℝ] E} {α : ℝ} :
    IsLMPosDef H α ↔ IsSelfAdjoint H ∧ ∀ v : E, v ≠ 0 → 0 < inner ℝ (lmModifiedHessian H α v) v :=
  by exact Iff.rfl

/-- **Sufficient norm damping**: if $H$ is self-adjoint and $\alpha > \|H\|$, `IsLMPosDef H α`. -/
theorem isLMPosDef_of_norm_lt {H : E →L[ℝ] E} {α : ℝ} (hsa : IsSelfAdjoint H) (hα : ‖H‖ < α) :
    IsLMPosDef H α := by
  refine ⟨hsa, fun v hv ↦ ?_⟩
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hcs : -(‖H‖ * ‖v‖ ^ 2) ≤ inner ℝ (H v) v := neg_le_of_abs_le <| calc
    |inner ℝ (H v) v| ≤ ‖H v‖ * ‖v‖ := abs_real_inner_le_norm (H v) v
    _ ≤ (‖H‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (H.le_opNorm v) (norm_nonneg v)
    _ = ‖H‖ * ‖v‖ ^ 2 := by ring
  have hstrict : ‖H‖ * ‖v‖ ^ 2 < α * ‖v‖ ^ 2 := mul_lt_mul_of_pos_right hα hv_sq
  rw [lmModifiedHessian_apply, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [conj_trivial]; linarith

/-- Under `IsLMPosDef H α`, the damped operator `lmModifiedHessian H α` is injective. -/
theorem injective_lmModifiedHessian {H : E →L[ℝ] E} {α : ℝ} (hpos : IsLMPosDef H α) :
    Function.Injective (lmModifiedHessian H α) := by
  intro u v huv; by_contra hne
  have hgt := hpos.2 (u - v) (sub_ne_zero.mpr hne)
  rw [map_sub, huv, sub_self, inner_zero_left] at hgt; exact lt_irrefl 0 hgt

/-- **Strict descent**: if $g \ne 0$ and $H_\alpha d = -g$, then $\langle g, d \rangle < 0$. -/
theorem inner_grad_lmStep_neg {H : E →L[ℝ] E} {α : ℝ} (hpos : IsLMPosDef H α) {g d : E}
    (hg : g ≠ 0) (hd : lmModifiedHessian H α d = -g) : inner ℝ g d < 0 := by
  have hd0 : d ≠ 0 := by rintro rfl; rw [map_zero, eq_comm, neg_eq_zero] at hd; exact hg hd
  have hgt := hpos.2 d hd0; rw [hd, inner_neg_left] at hgt; linarith

/-- **Positive predicted decrease**: when `IsLMPosDef H α`, $\alpha \ge 0$, and $g \ne 0$, any
solution of $H_\alpha d = -g$ satisfies `0 < lmPredictedDecrease g H d`. -/
theorem lmPredictedDecrease_pos {H : E →L[ℝ] E} {α : ℝ} (hpos : IsLMPosDef H α) (hα : 0 ≤ α)
    {g d : E} (hg : g ≠ 0) (hd : lmModifiedHessian H α d = -g) :
    0 < lmPredictedDecrease g H d := by
  have hd0 : d ≠ 0 := by rintro rfl; rw [map_zero, eq_comm, neg_eq_zero] at hd; exact hg hd
  rw [lmPredictedDecrease_eq_of_lmStep hd]
  linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (hpos.2 d hd0),
    mul_nonneg (div_nonneg hα zero_le_two) (sq_nonneg ‖d‖)]

end LMPosDefComplete

section LMFiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In finite dimensions, `IsLMPosDef H α` implies bijectivity of `lmModifiedHessian H α`. -/
theorem bijective_lmModifiedHessian {H : E →L[ℝ] E} {α : ℝ} (hpos : IsLMPosDef H α) :
    Function.Bijective (lmModifiedHessian H α) :=
  let hinj : Function.Injective (lmModifiedHessian H α).toLinearMap :=
    injective_lmModifiedHessian hpos
  ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Unique solvability of $H_\alpha d = -g$ in finite dimensions under `IsLMPosDef H α`. -/
theorem existsUnique_lmStep {H : E →L[ℝ] E} {α : ℝ} (hpos : IsLMPosDef H α) (g : E) :
    ∃! d : E, lmModifiedHessian H α d = -g :=
  (bijective_lmModifiedHessian hpos).existsUnique (-g)

end LMFiniteDimensional

section NonQuadraticWitness

/-- **Concrete 2D non-quadratic Levenberg–Marquardt witness**: on $\mathbb{R}^2$, the quartic $C^2$
objective $f(x_0, x_1) = x_0^4 + x_0^2 + x_1^2$ at $x_0 = (1, 1)$ with $\alpha = 1$ has nonzero
gradient, positive-definite damped Hessian, positive predicted decrease, and strict decrease. -/
theorem exists_nonquadratic_lm_strict_decrease_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ d : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 2 f ∧
      f ((2 : ℝ) • x₀) - 3 * f x₀ + 3 * f 0 - f (-x₀) ≠ 0 ∧
      gradient f x₀ ≠ 0 ∧
      IsLMPosDef (TauCeti.hessianOperator f x₀) 1 ∧
      lmModifiedHessian (TauCeti.hessianOperator f x₀) 1 d = -gradient f x₀ ∧
      0 < lmPredictedDecrease (gradient f x₀) (TauCeti.hessianOperator f x₀) d ∧
      f (lmStep f (gradient f x₀) (TauCeti.hessianOperator f x₀)
          (1 / 4) 2 (1 / 10) 10 x₀ 1 d).1 < f x₀ ∧
      (lmStep f (gradient f x₀) (TauCeti.hessianOperator f x₀)
          (1 / 4) 2 (1 / 10) 10 x₀ 1 d).2 ∈ Icc (1 / 10 : ℝ) 10 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let ℓ₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := toDual ℝ _ e₀
  let ℓ₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := toDual ℝ _ e₁
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (ℓ₀ x) ^ 4 + (ℓ₀ x) ^ 2 + (ℓ₁ x) ^ 2
  let x₀ : EuclideanSpace ℝ (Fin 2) := e₀ + e₁
  let d : EuclideanSpace ℝ (Fin 2) := (-2 / 5 : ℝ) • e₀ + (-2 / 3 : ℝ) • e₁
  have hℓ₀ : ∀ x : EuclideanSpace ℝ (Fin 2), ℓ₀ x = x 0 :=
    fun x ↦ by simp [ℓ₀, e₀, ← EuclideanSpace.basisFun_apply]
  have hℓ₁ : ∀ x : EuclideanSpace ℝ (Fin 2), ℓ₁ x = x 1 :=
    fun x ↦ by simp [ℓ₁, e₁, ← EuclideanSpace.basisFun_apply]
  have hf_cd : ContDiff ℝ 2 f :=
    ((ℓ₀.contDiff.pow 4).add (ℓ₀.contDiff.pow 2)).add (ℓ₁.contDiff.pow 2)
  have hgrad_all : gradient f = fun y ↦ (4 * (ℓ₀ y) ^ 3 + 2 * ℓ₀ y) • e₀ + (2 * ℓ₁ y) • e₁ := by
    refine gradient_eq fun y ↦ ?_; rw [hasGradientAt_iff_hasFDerivAt]
    have hd1 : HasFDerivAt (fun x ↦ (ℓ₀ x) ^ 4) (((4 : ℝ) * (ℓ₀ y) ^ 3) • ℓ₀) y := by
      simpa using ℓ₀.hasFDerivAt.pow 4
    have hd2 : HasFDerivAt (fun x ↦ (ℓ₀ x) ^ 2) (((2 : ℝ) * ℓ₀ y) • ℓ₀) y := by
      simpa using ℓ₀.hasFDerivAt.pow 2
    have hd3 : HasFDerivAt (fun x ↦ (ℓ₁ x) ^ 2) (((2 : ℝ) * ℓ₁ y) • ℓ₁) y := by
      simpa using ℓ₁.hasFDerivAt.pow 2
    convert (hd1.add hd2).add hd3 using 1; ext w; simp [ℓ₀, ℓ₁]; ring
  have hhess : TauCeti.hessianOperator f x₀ =
      ((14 : ℝ) • ℓ₀).smulRight e₀ + ((2 : ℝ) • ℓ₁).smulRight e₁ := by
    rw [← TauCeti.fderiv_gradient, hgrad_all]
    have h1 : HasFDerivAt (fun y ↦ 4 * (ℓ₀ y) ^ 3 + 2 * ℓ₀ y) ((14 : ℝ) • ℓ₀) x₀ := by
      have hp3 : HasFDerivAt (fun y ↦ 4 * (ℓ₀ y) ^ 3) (((12 : ℝ) * (ℓ₀ x₀) ^ 2) • ℓ₀) x₀ := by
        convert (ℓ₀.hasFDerivAt.pow 3).const_mul (4 : ℝ) using 1; ext w; simp; ring
      convert hp3.add (ℓ₀.hasFDerivAt.const_mul (2 : ℝ)) using 1
      ext w; simp [hℓ₀, x₀, e₀, e₁]; ring
    exact ((h1.smul_const e₀).add ((ℓ₁.hasFDerivAt.const_mul (2 : ℝ)).smul_const e₁)).fderiv
  have hgrad_x₀ : gradient f x₀ = (6 : ℝ) • e₀ + (2 : ℝ) • e₁ := by
    rw [hgrad_all]; ext i; fin_cases i <;> simp [hℓ₀, hℓ₁, x₀, e₀, e₁]; norm_num
  have hgrad_ne : gradient f x₀ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hgrad_x₀.symm.trans h0)
    simp [e₀, e₁] at this
  have hpos : IsLMPosDef (TauCeti.hessianOperator f x₀) 1 := by
    refine ⟨hf_cd.contDiffAt.isSelfAdjoint_hessianOperator, fun v hv ↦ ?_⟩
    have hv_norm : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hv_norm
    have h_inner : inner ℝ (lmModifiedHessian (TauCeti.hessianOperator f x₀) 1 v) v =
        15 * (v 0) ^ 2 + 3 * (v 1) ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [lmModifiedHessian_apply, hhess, hℓ₀, hℓ₁, e₀, e₁]; ring
    rw [h_inner]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hsolve : lmModifiedHessian (TauCeti.hessianOperator f x₀) 1 d = -gradient f x₀ := by
    ext i; fin_cases i <;>
      · simp [lmModifiedHessian_apply, hhess, hgrad_x₀, hℓ₀, hℓ₁, d, e₀, e₁]; norm_num
  have hnonquad : f ((2 : ℝ) • x₀) - 3 * f x₀ + 3 * f 0 - f (-x₀) ≠ 0 := by
    simp [f, hℓ₀, hℓ₁, x₀, e₀, e₁]; norm_num
  have hlt : f (x₀ + d) < f x₀ := by simp [f, hℓ₀, hℓ₁, x₀, d, e₀, e₁]; norm_num
  refine ⟨f, x₀, d, hf_cd, hnonquad, hgrad_ne, hpos, hsolve,
    lmPredictedDecrease_pos hpos zero_le_one hgrad_ne hsolve,
    (lmStep_obj_lt_iff _ _ _ _ _ _ _ _ _ _).mpr hlt,
    lmStep_damping_mem_Icc _ _ _ (by norm_num) (by norm_num) (by norm_num) x₀
      ⟨by norm_num, by norm_num⟩ d⟩

end NonQuadraticWitness

end

end Papers.arxiv_2406_06707
