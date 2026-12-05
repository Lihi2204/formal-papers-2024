module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Zhang, Shangyou Zhang, "Convergent
   finite elements on arbitrary meshes, the WG method", arXiv:2407.19382,
   https://arxiv.org/abs/2407.19382. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.HybridHighOrder.Mesh
public import PaperLib.NumericalAnalysis.FiniteElement.UpwindHDiv
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Weak Galerkin Finite Element Space and Discrete Weak Gradient

This module formalizes the stabilizer-free Weak Galerkin (WG) finite element space $V_h$,
the elementwise discrete weak gradient operator $\nabla_w$, its integration-by-parts
characterization, and the discrete Poisson problem from Section 2 of Ran Zhang and
Shangyou Zhang, *Convergent finite elements on arbitrary meshes, the WG method*
(`arXiv:2407.19382`).

## Main declarations

* `Papers.arxiv_2407_19382.wgBoundarySubmodule`: single-valued boundary polynomial space
  $\{v_b \in \prod_e P_{k+1}(e) : v_b|_{\partial\Omega} = 0\}$.
* `Papers.arxiv_2407_19382.WGSpace`: global WG finite element space
  $V_h = \{v_h = \{v_0, v_b\} : v_0|_T \in P_k(T),\ v_b|_e \in P_{k+1}(e),
  \ v_b|_{\partial\Omega}=0\}$.
* `Papers.arxiv_2407_19382.localWeakGrad`, `Papers.arxiv_2407_19382.weakGradLM`:
  constructive Riesz realization of the weak gradient $\nabla_w v_h|_T \in [P_{k+1}(T)]^d$.
* `Papers.arxiv_2407_19382.inner_localWeakGrad_eq`: defining identity of $\nabla_w$.
* `Papers.arxiv_2407_19382.inner_localWeakGrad_sub_grad_eq`: integration-by-parts form.
* `Papers.arxiv_2407_19382.wgBilinForm`, `Papers.arxiv_2407_19382.IsWGSolution`:
  discrete WG bilinear form and Poisson equation $(\nabla_w u_h, \nabla_w v_h) = (f, v_h)$.

## Source correspondence

* `max_angle.tex` (`arXiv:2407.19382`, Section 2):
  * Equation `\eqref{V-h}` (lines 193–196): `wgBoundarySubmodule`, `WGSpace`.
  * Equation `\eqref{w-g}` (lines 205–208): `localWeakGrad`, `inner_localWeakGrad_eq`.
  * Equation `\eqref{w-g2}` (lines 211–213): `inner_localWeakGrad_sub_grad_eq`.
  * Equation `\eqref{finite}` (line 219): `wgBilinForm`, `wgRhs`, `IsWGSolution`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in Section 2
proof steps.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2407_19382

/-! ### 1. Weak Galerkin Finite Element Space `V_h` (`\eqref{V-h}`) -/

section WGSpaceDef

variable {Cell Face : Type*} [Fintype Face] [DecidableEq Face]
variable {L2Cell : Cell → Type*} [∀ T, AddCommGroup (L2Cell T)] [∀ T, Module ℝ (L2Cell T)]
variable {L2Face : Face → Type*} [∀ e, AddCommGroup (L2Face e)] [∀ e, Module ℝ (L2Face e)]

/-- Single-valued boundary skeleton polynomial submodule
`{v_b ∈ ∏ e, P_{k+1}(e) : ∀ e ∈ M.boundaryFaces, v_b e = 0}` from `\eqref{V-h}`. -/
def wgBoundarySubmodule (M : HybridHighOrder.PolytopalMesh Cell Face)
    (PK1Face : ∀ e : Face, Submodule ℝ (L2Face e)) :
    Submodule ℝ (∀ e : Face, PK1Face e) where
  carrier := { v_b | ∀ e ∈ M.boundaryFaces, v_b e = 0 }
  zero_mem' _ _ := rfl
  add_mem' ha hb e he := by simp [ha e he, hb e he]
  smul_mem' c _ ha e he := by simp [Pi.smul_apply, ha e he]

/-- Definitional unfolding of `wgBoundarySubmodule`. -/
theorem wgBoundarySubmodule_def (M : HybridHighOrder.PolytopalMesh Cell Face)
    (PK1Face : ∀ e : Face, Submodule ℝ (L2Face e)) :
    (wgBoundarySubmodule M PK1Face : Set (∀ e : Face, PK1Face e)) =
      { v_b | ∀ e ∈ M.boundaryFaces, v_b e = 0 } := rfl

@[simp, grind =]
theorem mem_wgBoundarySubmodule_iff {M : HybridHighOrder.PolytopalMesh Cell Face}
    {PK1Face : ∀ e : Face, Submodule ℝ (L2Face e)} {v_b : ∀ e : Face, PK1Face e} :
    v_b ∈ wgBoundarySubmodule M PK1Face ↔ ∀ e ∈ M.boundaryFaces, v_b e = 0 := Iff.rfl

/-- Weak Galerkin finite element space
`V_h = {v_h = {v_0, v_b} : v_0|_T ∈ P_k(T), v_b|_e ∈ P_{k+1}(e), v_b|_{∂Ω} = 0}` (`\eqref{V-h}`). -/
abbrev WGSpace (M : HybridHighOrder.PolytopalMesh Cell Face)
    (PKCell : ∀ T : Cell, Submodule ℝ (L2Cell T))
    (PK1Face : ∀ e : Face, Submodule ℝ (L2Face e)) : Type _ :=
  (∀ T : Cell, PKCell T) × wgBoundarySubmodule M PK1Face

end WGSpaceDef

/-! ### 2. Constructive Weak Gradient `∇_w` (`\eqref{w-g}` and `\eqref{w-g2}`) -/

section WeakGradient

variable {Cell Face : Type*} [Fintype Face] [DecidableEq Face]
variable {L2Cell : Cell → Type*} [∀ T, NormedAddCommGroup (L2Cell T)]
  [∀ T, InnerProductSpace ℝ (L2Cell T)]
variable {L2Vec : Cell → Type*} [∀ T, NormedAddCommGroup (L2Vec T)]
  [∀ T, InnerProductSpace ℝ (L2Vec T)]
variable {L2Face : Face → Type*} [∀ e, NormedAddCommGroup (L2Face e)]
  [∀ e, InnerProductSpace ℝ (L2Face e)]
variable {PKCell : ∀ T : Cell, Submodule ℝ (L2Cell T)}
variable {PK1Vec : ∀ T : Cell, Submodule ℝ (L2Vec T)}
variable {PK1Face : ∀ e : Face, Submodule ℝ (L2Face e)}

/-- Local variational right-hand side functional on `[P_{k+1}(T)]^d` defining `∇_w v_h|_T`
in `\eqref{w-g}`: `q ↦ -(v_0, ∇·q)_T + ∑_{e ∈ ∂T} ⟨v_b, q·n⟩_e`. -/
def localWeakGradFunctional (M : HybridHighOrder.PolytopalMesh Cell Face)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (v : WGSpace M PKCell PK1Face) (T : Cell) : PK1Vec T →ₗ[ℝ] ℝ where
  toFun q :=
    -⟪(v.1 T : L2Cell T), divOp T q⟫_ℝ +
      ∑ e ∈ M.cellFaces T, ⟪(v.2.1 e : L2Face e), normalTrace T e q⟫_ℝ
  map_add' q₁ q₂ := by
    simp only [map_add, inner_add_right, Finset.sum_add_distrib]
    ring
  map_smul' c q := by
    simp only [map_smul, real_inner_smul_right, RingHom.id_apply, ← Finset.mul_sum]
    ring

@[simp]
theorem localWeakGradFunctional_apply (M : HybridHighOrder.PolytopalMesh Cell Face)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (v : WGSpace M PKCell PK1Face) (T : Cell) (q : PK1Vec T) :
    localWeakGradFunctional M divOp normalTrace v T q =
      -⟪(v.1 T : L2Cell T), divOp T q⟫_ℝ +
        ∑ e ∈ M.cellFaces T, ⟪(v.2.1 e : L2Face e), normalTrace T e q⟫_ℝ := rfl

/-- Constructive elementwise discrete weak gradient `∇_w v_h|_T ∈ [P_{k+1}(T)]^d` realized via
finite-dimensional Riesz representation of `localWeakGradFunctional` (`\eqref{w-g}`). -/
def localWeakGrad [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (v : WGSpace M PKCell PK1Face) (T : Cell) : PK1Vec T :=
  (InnerProductSpace.toDual ℝ (PK1Vec T)).symm
    ((localWeakGradFunctional M divOp normalTrace v T).toContinuousLinearMap)

/-- Defining variational identity `\eqref{w-g}` of the discrete weak gradient:
`(∇_w v_h, q)_T = -(v_0, ∇·q)_T + ∑_{e ∈ ∂T} ⟨v_b, q·n⟩_e` for all `q ∈ [P_{k+1}(T)]^d`. -/
theorem inner_localWeakGrad_eq [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (v : WGSpace M PKCell PK1Face) (T : Cell) (q : PK1Vec T) :
    ⟪(localWeakGrad M divOp normalTrace v T : L2Vec T), (q : L2Vec T)⟫_ℝ =
      -⟪(v.1 T : L2Cell T), divOp T q⟫_ℝ +
        ∑ e ∈ M.cellFaces T, ⟪(v.2.1 e : L2Face e), normalTrace T e q⟫_ℝ := by
  have hdual := (InnerProductSpace.toDual ℝ (PK1Vec T)).apply_symm_apply
    ((localWeakGradFunctional M divOp normalTrace v T).toContinuousLinearMap)
  exact congrArg (fun f ↦ f q) hdual

/-- Uniqueness of the elementwise weak gradient characterized by `\eqref{w-g}`. -/
theorem eq_localWeakGrad_of_forall_inner_eq [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (v : WGSpace M PKCell PK1Face) (T : Cell) (w : PK1Vec T)
    (hw : ∀ q : PK1Vec T, ⟪(w : L2Vec T), (q : L2Vec T)⟫_ℝ =
      -⟪(v.1 T : L2Cell T), divOp T q⟫_ℝ +
        ∑ e ∈ M.cellFaces T, ⟪(v.2.1 e : L2Face e), normalTrace T e q⟫_ℝ) :
    w = localWeakGrad M divOp normalTrace v T := by
  apply Subtype.ext
  have hsub : (w : L2Vec T) - (localWeakGrad M divOp normalTrace v T : L2Vec T) ∈ PK1Vec T :=
    Submodule.sub_mem (PK1Vec T) w.2 (localWeakGrad M divOp normalTrace v T).2
  have h3 : ⟪(w : L2Vec T) - (localWeakGrad M divOp normalTrace v T : L2Vec T),
      ((⟨(w : L2Vec T) - (localWeakGrad M divOp normalTrace v T : L2Vec T), hsub⟩ :
        PK1Vec T) : L2Vec T)⟫_ℝ = 0 := by
    rw [inner_sub_left, hw, inner_localWeakGrad_eq, sub_self]
  rw [inner_self_eq_zero] at h3
  exact sub_eq_zero.mp h3

/-- Integration-by-parts reformulation `\eqref{w-g2}` of the weak gradient:
`(∇_w v_h - ∇ v_0, q)_T = ∑_{e ∈ ∂T} ⟨v_b - v_0, q·n⟩_e` for all `q ∈ [P_{k+1}(T)]^d`. -/
theorem inner_localWeakGrad_sub_grad_eq [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (gradOp : ∀ T : Cell, PKCell T →ₗ[ℝ] L2Vec T)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (scalarTrace : ∀ T : Cell, ∀ e : Face, PKCell T →ₗ[ℝ] L2Face e)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (hIBP : ∀ (T : Cell) (p : PKCell T) (q : PK1Vec T),
      ⟪gradOp T p, (q : L2Vec T)⟫_ℝ + ⟪(p : L2Cell T), divOp T q⟫_ℝ =
        ∑ e ∈ M.cellFaces T, ⟪scalarTrace T e p, normalTrace T e q⟫_ℝ)
    (v : WGSpace M PKCell PK1Face) (T : Cell) (q : PK1Vec T) :
    ⟪(localWeakGrad M divOp normalTrace v T : L2Vec T) - gradOp T (v.1 T), (q : L2Vec T)⟫_ℝ =
      ∑ e ∈ M.cellFaces T,
        ⟪(v.2.1 e : L2Face e) - scalarTrace T e (v.1 T), normalTrace T e q⟫_ℝ := by
  rw [inner_sub_left, inner_localWeakGrad_eq]
  have hibp := hIBP T (v.1 T) q
  simp only [inner_sub_left, Finset.sum_sub_distrib]
  linarith

/-- Global linear weak gradient operator `∇_w : V_h →ₗ[ℝ] ∀ T, [P_{k+1}(T)]^d`. -/
def weakGradLM [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e) :
    WGSpace M PKCell PK1Face →ₗ[ℝ] (∀ T : Cell, PK1Vec T) where
  toFun v T := localWeakGrad M divOp normalTrace v T
  map_add' u v := by
    ext T : 1
    symm
    apply eq_localWeakGrad_of_forall_inner_eq
    intro q
    simp only [Pi.add_apply, Submodule.coe_add, inner_add_left, inner_localWeakGrad_eq,
      Prod.fst_add, Prod.snd_add, Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    ext T : 1
    symm
    apply eq_localWeakGrad_of_forall_inner_eq
    intro q
    simp only [Pi.smul_apply, SetLike.val_smul, real_inner_smul_left, inner_localWeakGrad_eq,
      Prod.smul_fst, Prod.smul_snd, ← Finset.mul_sum, RingHom.id_apply]
    ring

@[simp]
theorem weakGradLM_apply [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (v : WGSpace M PKCell PK1Face) (T : Cell) :
    weakGradLM M divOp normalTrace v T = localWeakGrad M divOp normalTrace v T := rfl

/-! ### 3. Discrete WG Bilinear Form and Poisson Equation (`\eqref{finite}`) -/

/-- Discrete Weak Galerkin bilinear form `a_h(u_h, v_h) = (∇_w u_h, ∇_w v_h)_0`. -/
def wgBilinForm [Fintype Cell] [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (u v : WGSpace M PKCell PK1Face) : ℝ :=
  FiniteElement.brokenInner
    (fun T ↦ (weakGradLM M divOp normalTrace u T : L2Vec T))
    (fun T ↦ (weakGradLM M divOp normalTrace v T : L2Vec T))

/-- Definitional unfolding of `wgBilinForm`. -/
theorem wgBilinForm_def [Fintype Cell] [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (u v : WGSpace M PKCell PK1Face) :
    wgBilinForm M divOp normalTrace u v =
      FiniteElement.brokenInner
        (fun T ↦ (weakGradLM M divOp normalTrace u T : L2Vec T))
        (fun T ↦ (weakGradLM M divOp normalTrace v T : L2Vec T)) := rfl

/-- Right-hand side linear functional `(f, v_h)_0 = ∑ T, ⟪f T, v_0 T⟫_ℝ` in `\eqref{finite}`. -/
def wgRhs [Fintype Cell] (M : HybridHighOrder.PolytopalMesh Cell Face)
    (PKCell : ∀ T : Cell, Submodule ℝ (L2Cell T))
    (PK1Face : ∀ e : Face, Submodule ℝ (L2Face e))
    (f : ∀ T : Cell, L2Cell T) (v : WGSpace M PKCell PK1Face) : ℝ :=
  FiniteElement.brokenInner f (fun T ↦ (v.1 T : L2Cell T))

/-- Definitional unfolding of `wgRhs`. -/
theorem wgRhs_def [Fintype Cell] (M : HybridHighOrder.PolytopalMesh Cell Face)
    (PKCell : ∀ T : Cell, Submodule ℝ (L2Cell T))
    (PK1Face : ∀ e : Face, Submodule ℝ (L2Face e))
    (f : ∀ T : Cell, L2Cell T) (v : WGSpace M PKCell PK1Face) :
    wgRhs M PKCell PK1Face f v = FiniteElement.brokenInner f (fun T ↦ (v.1 T : L2Cell T)) := rfl

/-- Discrete Weak Galerkin finite element problem `\eqref{finite}`:
`u_h ∈ V_h` satisfies `(∇_w u_h, ∇_w v_h)_0 = (f, v_h)_0` for all `v_h ∈ V_h`. -/
def IsWGSolution [Fintype Cell] [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (f : ∀ T : Cell, L2Cell T) (u_h : WGSpace M PKCell PK1Face) : Prop :=
  ∀ v_h : WGSpace M PKCell PK1Face,
    wgBilinForm M divOp normalTrace u_h v_h = wgRhs M PKCell PK1Face f v_h

/-- Definitional unfolding of `IsWGSolution`. -/
theorem isWGSolution_def [Fintype Cell] [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (f : ∀ T : Cell, L2Cell T) (u_h : WGSpace M PKCell PK1Face) :
    IsWGSolution M divOp normalTrace f u_h =
      (∀ v_h : WGSpace M PKCell PK1Face,
        wgBilinForm M divOp normalTrace u_h v_h = wgRhs M PKCell PK1Face f v_h) := rfl

@[simp, grind =]
theorem isWGSolution_iff [Fintype Cell] [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (f : ∀ T : Cell, L2Cell T) (u_h : WGSpace M PKCell PK1Face) :
    IsWGSolution M divOp normalTrace f u_h ↔
      ∀ v_h : WGSpace M PKCell PK1Face,
        wgBilinForm M divOp normalTrace u_h v_h = wgRhs M PKCell PK1Face f v_h := Iff.rfl

theorem wgBilinForm_symm [Fintype Cell] [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (u v : WGSpace M PKCell PK1Face) :
    wgBilinForm M divOp normalTrace u v = wgBilinForm M divOp normalTrace v u :=
  FiniteElement.brokenInner_comm _ _

theorem wgBilinForm_add_left [Fintype Cell] [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (u₁ u₂ v : WGSpace M PKCell PK1Face) :
    wgBilinForm M divOp normalTrace (u₁ + u₂) v =
      wgBilinForm M divOp normalTrace u₁ v + wgBilinForm M divOp normalTrace u₂ v := by
  simp only [wgBilinForm_def, map_add, Pi.add_apply, Submodule.coe_add]
  exact FiniteElement.brokenInner_add_left _ _ _

theorem wgBilinForm_smul_left [Fintype Cell] [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (c : ℝ) (u v : WGSpace M PKCell PK1Face) :
    wgBilinForm M divOp normalTrace (c • u) v = c * wgBilinForm M divOp normalTrace u v := by
  simp only [wgBilinForm_def, map_smul, Pi.smul_apply, SetLike.val_smul]
  exact FiniteElement.brokenInner_smul_left c _ _

theorem wgBilinForm_self_nonneg [Fintype Cell] [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (v : WGSpace M PKCell PK1Face) :
    0 ≤ wgBilinForm M divOp normalTrace v v := by
  rw [wgBilinForm_def, FiniteElement.brokenInner_self]
  exact FiniteElement.brokenNormSq_nonneg _

theorem wgBilinForm_self_eq_zero_iff [Fintype Cell] [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (v : WGSpace M PKCell PK1Face) :
    wgBilinForm M divOp normalTrace v v = 0 ↔
      weakGradLM M divOp normalTrace v = 0 := by
  rw [wgBilinForm_def, FiniteElement.brokenInner_self, FiniteElement.brokenNormSq_eq_zero_iff,
    funext_iff, funext_iff]
  simp only [Pi.zero_apply, Subtype.ext_iff, Submodule.coe_zero]

end WeakGradient

end Papers.arxiv_2407_19382
