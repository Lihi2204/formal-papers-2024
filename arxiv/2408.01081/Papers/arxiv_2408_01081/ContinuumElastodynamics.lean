module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Boolakee, Martin Geier, Laura De
   Lorenzis, "Lattice Boltzmann for linear elastodynamics: periodic problems and Dirichlet
   boundary conditions", arXiv:2408.01081, https://arxiv.org/abs/2408.01081, DOI:
   https://doi.org/10.1016/j.cma.2024.117469. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Continuum Linear Elastodynamics and First-Order Hyperbolic Reformulation

standard Lean axioms formalization of Section 2 ("Linear elastodynamics and its reformulation
for LBM") of Oliver Boolakee, Martin Geier, and Laura De Lorenzis, *Lattice Boltzmann for linear
elastodynamics: periodic problems and Dirichlet boundary conditions* (`arXiv:2408.01081`).

## Main declarations

- Spacetime derivatives (`Elastodynamics`): `dirSpaceX`, `dirSpaceY`, `dirX`, `dirY`, `dirT`,
  `partialX`, `partialY`, `partialT`, `spatialX`, `spatialY`, Schwarz symmetries
  `partialX_partialY_eq`, `partialX_partialT_eq`, `partialY_partialT_eq`, `partialT_eq_deriv`,
  `partialX_eq_spatialX`, and `partialY_eq_spatialY`.
- Second-order continuum elastodynamics: `ElasticParams`, `sampleElasticParams`, `cK`, `cMu`,
  `dispGradMat`, `cauchyStress`, `cauchyStressVec`, `stressDiv`, `IsElastodynamicsSol`, and
  `physicalElastodynamics_iff`.
- First-order symmetric hyperbolic system: `dispVel`, `dispVelMat`, `dispVel_eq_toEuclideanLin`,
  `fluxX`, `fluxY`, `fluxMatX`, `fluxMatY`, `isSymm_fluxMatX`, `isSymm_fluxMatY`,
  `fluxX_eq_toEuclideanLin`, `fluxY_eq_toEuclideanLin`, `inner_fluxX_symm`, `inner_fluxY_symm`,
  `forcingVec`, `hyperbolicOfDisp`, `hyperbolicInit`, `stressOfHyperbolic`,
  `stressOfHyperbolic_hyperbolicOfDisp`, `IsFirstOrderSol`, and `isFirstOrderSol_hyperbolicOfDisp`.
- Boundary conditions, nondimensionalization, and non-vacuity: `IsAxisPeriodic`,
  `IsShiftPeriodic`, `exists_isShiftPeriodic_not_isAxisPeriodic`,
  `hyperbolicOfDisp_isShiftPeriodic`, `hyperbolicOfDisp_isAxisPeriodic`, `projUMat`,
  `projPhiMat`, `bcSourceMat`, `bcOperator`, `bcOperator_eq_bcSourceMat_iff`, `NondimScales`,
  `sampleNondimScales`, `nondimDisp`, `nondimState`, `nondimBody`, `nondimForce`, `nondimDomain`,
  `nondimEndTime`, `nondimSpeed`, `nondimState_hyperbolicOfDisp`,
  `isElastodynamicsSol_nondim_iff`, `isFirstOrderSol_nondim_iff`, and
  `exists_nonzero_elastodynamics_and_firstOrder_witness`.

## Source correspondence

- `main.tex`, Section `\label{sec:equation}`:
  - `\label{eq:teq}`: `ElasticParams`, `cK`, `cMu`, `cauchyStress`, `stressDiv`,
    `IsElastodynamicsSol`, `physicalElastodynamics_iff`.
  - `\label{eq:periodic}`, `\label{eq:bc}`, `\label{eq:init_u}`, `\label{eq:init_v}`:
    `IsAxisPeriodic`, `IsShiftPeriodic`, `hyperbolicInit`.
  - `\label{eq:vx}`–`\label{eq:jxy}`, `\label{eq:system}`, `\label{eq:ic_vector}`:
    `dispVel`, `dispVelMat`, `hyperbolicOfDisp`, `fluxX`, `fluxY`, `fluxMatX`, `fluxMatY`,
    `forcingVec`, `IsFirstOrderSol`, `isFirstOrderSol_hyperbolicOfDisp`.
  - `\label{eq:bc_vector}`: `projUMat`, `projPhiMat`, `bcSourceMat`, `bcOperator`,
    `bcOperator_eq_bcSourceMat_iff`.
  - `\label{eq:nondim}`: `NondimScales`, `nondimDisp`, `nondimState`, `nondimBody`, `nondimForce`,
    `nondimDomain`, `nondimEndTime`, `nondimSpeed`, `nondimState_hyperbolicOfDisp`,
    `isElastodynamicsSol_nondim_iff`, `isFirstOrderSol_nondim_iff`.
  - `\label{eq:sigma_num}`: `cauchyStressVec`, `stressOfHyperbolic`,
    `stressOfHyperbolic_hyperbolicOfDisp`.

## Formalization notes

- `\label{eq:periodic}` and its first-order periodic equation print a single diagonal translation
  `u(x + L_x e_x + L_y e_y, t) = u(x, t)` while the surrounding prose specifies independent
  periodicity along each Cartesian axis; we formalize both `IsAxisPeriodic` and `IsShiftPeriodic`
  and separate them via `exists_isShiftPeriodic_not_isAxisPeriodic`.
- `\label{eq:bc_vector}`: the `(5, 1)` entry of `S_{bc}` prints `c_\mu ny`, meaning `c_\mu n_y`,
  consistent with `\label{eq:bc_s}` and `\label{prop:consistency_dbc}`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2408_01081.Elastodynamics

open Filter Set
open scoped ContDiff InnerProductSpace Matrix Topology

/-! ### 1. Spacetime Directions and Partial Derivatives -/

section PartialCalculus

/-- Spatial unit vector along the `x`-axis in `EuclideanSpace ℝ (Fin 2)`. -/
def dirSpaceX : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
/-- Spatial unit vector along the `y`-axis in `EuclideanSpace ℝ (Fin 2)`. -/
def dirSpaceY : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
/-- Spacetime unit direction `(e_x, 0)` along `x`. -/
def dirX : EuclideanSpace ℝ (Fin 2) × ℝ := (dirSpaceX, (0 : ℝ))
/-- Spacetime unit direction `(e_y, 0)` along `y`. -/
def dirY : EuclideanSpace ℝ (Fin 2) × ℝ := (dirSpaceY, (0 : ℝ))
/-- Spacetime unit direction `(0, 1)` along `t`. -/
def dirT : EuclideanSpace ℝ (Fin 2) × ℝ := ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))

theorem dirSpaceX_def : dirSpaceX = EuclideanSpace.single 0 (1 : ℝ) := rfl
theorem dirSpaceY_def : dirSpaceY = EuclideanSpace.single 1 (1 : ℝ) := rfl
theorem dirX_def : dirX = (EuclideanSpace.single 0 (1 : ℝ), (0 : ℝ)) := rfl
theorem dirY_def : dirY = (EuclideanSpace.single 1 (1 : ℝ), (0 : ℝ)) := rfl
theorem dirT_def : dirT = ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) := rfl

@[simp, grind =] theorem dirSpaceX_apply (i : Fin 2) : dirSpaceX i = if i = 0 then 1 else 0 := by
  fin_cases i <;> simp [dirSpaceX_def]
@[simp, grind =] theorem dirSpaceY_apply (i : Fin 2) : dirSpaceY i = if i = 1 then 1 else 0 := by
  fin_cases i <;> simp [dirSpaceY_def]
@[simp, grind =] theorem dirX_fst : dirX.1 = dirSpaceX := rfl
@[simp, grind =] theorem dirX_snd : dirX.2 = 0 := rfl
@[simp, grind =] theorem dirY_fst : dirY.1 = dirSpaceY := rfl
@[simp, grind =] theorem dirY_snd : dirY.2 = 0 := rfl
@[simp, grind =] theorem dirT_fst : dirT.1 = 0 := rfl
@[simp, grind =] theorem dirT_snd : dirT.2 = 1 := rfl

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Spatial partial derivative `∂_x f` at `p`. -/
def partialX (f : EuclideanSpace ℝ (Fin 2) × ℝ → E) (p : EuclideanSpace ℝ (Fin 2) × ℝ) : E :=
  fderiv ℝ f p dirX
/-- Spatial partial derivative `∂_y f` at `p`. -/
def partialY (f : EuclideanSpace ℝ (Fin 2) × ℝ → E) (p : EuclideanSpace ℝ (Fin 2) × ℝ) : E :=
  fderiv ℝ f p dirY
/-- Temporal partial derivative `∂_t f` at `p`. -/
def partialT (f : EuclideanSpace ℝ (Fin 2) × ℝ → E) (p : EuclideanSpace ℝ (Fin 2) × ℝ) : E :=
  fderiv ℝ f p dirT
/-- Purely spatial `x`-partial derivative at `x`. -/
def spatialX (f : EuclideanSpace ℝ (Fin 2) → E) (x : EuclideanSpace ℝ (Fin 2)) : E :=
  fderiv ℝ f x dirSpaceX
/-- Purely spatial `y`-partial derivative at `x`. -/
def spatialY (f : EuclideanSpace ℝ (Fin 2) → E) (x : EuclideanSpace ℝ (Fin 2)) : E :=
  fderiv ℝ f x dirSpaceY

theorem partialX_def (f : EuclideanSpace ℝ (Fin 2) × ℝ → E) :
    partialX f = fun p ↦ fderiv ℝ f p dirX := rfl
theorem partialY_def (f : EuclideanSpace ℝ (Fin 2) × ℝ → E) :
    partialY f = fun p ↦ fderiv ℝ f p dirY := rfl
theorem partialT_def (f : EuclideanSpace ℝ (Fin 2) × ℝ → E) :
    partialT f = fun p ↦ fderiv ℝ f p dirT := rfl
theorem spatialX_def (f : EuclideanSpace ℝ (Fin 2) → E) :
    spatialX f = fun x ↦ fderiv ℝ f x dirSpaceX := rfl
theorem spatialY_def (f : EuclideanSpace ℝ (Fin 2) → E) :
    spatialY f = fun x ↦ fderiv ℝ f x dirSpaceY := rfl

@[simp, grind =] theorem partialX_apply (f : EuclideanSpace ℝ (Fin 2) × ℝ → E)
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : partialX f p = fderiv ℝ f p dirX := rfl
@[simp, grind =] theorem partialY_apply (f : EuclideanSpace ℝ (Fin 2) × ℝ → E)
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : partialY f p = fderiv ℝ f p dirY := rfl
@[simp, grind =] theorem partialT_apply (f : EuclideanSpace ℝ (Fin 2) × ℝ → E)
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : partialT f p = fderiv ℝ f p dirT := rfl
@[simp, grind =] theorem spatialX_apply (f : EuclideanSpace ℝ (Fin 2) → E)
    (x : EuclideanSpace ℝ (Fin 2)) : spatialX f x = fderiv ℝ f x dirSpaceX := rfl
@[simp, grind =] theorem spatialY_apply (f : EuclideanSpace ℝ (Fin 2) → E)
    (x : EuclideanSpace ℝ (Fin 2)) : spatialY f x = fderiv ℝ f x dirSpaceY := rfl

private lemma fderiv_dir_const_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → E} {x v : X} (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (fun y ↦ c • f y) x v = c • fderiv ℝ f x v := by
  change fderiv ℝ (c • f) x v = c • fderiv ℝ f x v
  rw [(hf.hasFDerivAt.const_smul c).fderiv, smul_apply]
private lemma fderiv_dir_comp_clm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : E →L[ℝ] F) {f : X → E} {p v : X} (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (fun q ↦ L (f q)) p v = L (fderiv ℝ f p v) := by
  change fderiv ℝ (L ∘ f) p v = L (fderiv ℝ f p v)
  rw [(L.hasFDerivAt.comp p hf.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]

theorem partialT_add {f g : EuclideanSpace ℝ (Fin 2) × ℝ → E} {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialT (fun q ↦ f q + g q) p = partialT f p + partialT g p := by
  simp only [partialT_apply, fderiv_fun_add hf hg, add_apply]
theorem partialT_sub {f g : EuclideanSpace ℝ (Fin 2) × ℝ → E} {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialT (fun q ↦ f q - g q) p = partialT f p - partialT g p := by
  simp only [partialT_apply, fderiv_fun_sub hf hg, sub_apply]
theorem partialX_neg (f : EuclideanSpace ℝ (Fin 2) × ℝ → E) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    partialX (fun q ↦ -f q) p = -partialX f p := by
  simp only [partialX_apply, fderiv_fun_neg, neg_apply]
theorem partialY_neg (f : EuclideanSpace ℝ (Fin 2) × ℝ → E) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    partialY (fun q ↦ -f q) p = -partialY f p := by
  simp only [partialY_apply, fderiv_fun_neg, neg_apply]
theorem partialX_const_smul {f : EuclideanSpace ℝ (Fin 2) × ℝ → E}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (c : ℝ) (hf : DifferentiableAt ℝ f p) :
    partialX (fun q ↦ c • f q) p = c • partialX f p := fderiv_dir_const_smul c hf
theorem partialY_const_smul {f : EuclideanSpace ℝ (Fin 2) × ℝ → E}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (c : ℝ) (hf : DifferentiableAt ℝ f p) :
    partialY (fun q ↦ c • f q) p = c • partialY f p := fderiv_dir_const_smul c hf
theorem partialT_const_smul {f : EuclideanSpace ℝ (Fin 2) × ℝ → E}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (c : ℝ) (hf : DifferentiableAt ℝ f p) :
    partialT (fun q ↦ c • f q) p = c • partialT f p := fderiv_dir_const_smul c hf
theorem partialX_congr_nhds {f g : EuclideanSpace ℝ (Fin 2) × ℝ → E}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (h : f =ᶠ[𝓝 p] g) :
    partialX f p = partialX g p := by simp only [partialX_apply, h.fderiv_eq]
theorem partialY_congr_nhds {f g : EuclideanSpace ℝ (Fin 2) × ℝ → E}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (h : f =ᶠ[𝓝 p] g) :
    partialY f p = partialY g p := by simp only [partialY_apply, h.fderiv_eq]
theorem partialT_congr_nhds {f g : EuclideanSpace ℝ (Fin 2) × ℝ → E}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (h : f =ᶠ[𝓝 p] g) :
    partialT f p = partialT g p := by simp only [partialT_apply, h.fderiv_eq]
theorem partialX_proj {m : ℕ} {u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin m)}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (k : Fin m) (hu : DifferentiableAt ℝ u p) :
    partialX (fun q ↦ u q k) p = partialX u p k :=
  fderiv_dir_comp_clm (EuclideanSpace.proj (𝕜 := ℝ) k) hu
theorem partialY_proj {m : ℕ} {u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin m)}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (k : Fin m) (hu : DifferentiableAt ℝ u p) :
    partialY (fun q ↦ u q k) p = partialY u p k :=
  fderiv_dir_comp_clm (EuclideanSpace.proj (𝕜 := ℝ) k) hu
theorem partialT_proj {m : ℕ} {u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin m)}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (k : Fin m) (hu : DifferentiableAt ℝ u p) :
    partialT (fun q ↦ u q k) p = partialT u p k :=
  fderiv_dir_comp_clm (EuclideanSpace.proj (𝕜 := ℝ) k) hu

private lemma contDiffAt_fderiv_dir {n m : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin 2) × ℝ → E} {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hf : ContDiffAt ℝ n f p) (hm : m + 1 ≤ n) (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    ContDiffAt ℝ m (fun q ↦ fderiv ℝ f q v) p :=
  (ContinuousLinearMap.apply ℝ E v).contDiff.contDiffAt.comp p (hf.fderiv_right hm)

theorem ContDiffAt.partialX {n m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin 2) × ℝ → E}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hf : ContDiffAt ℝ n f p) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (partialX f) p := contDiffAt_fderiv_dir hf hm dirX
theorem ContDiffAt.partialY {n m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin 2) × ℝ → E}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hf : ContDiffAt ℝ n f p) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (partialY f) p := contDiffAt_fderiv_dir hf hm dirY
theorem ContDiffAt.partialT {n m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin 2) × ℝ → E}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hf : ContDiffAt ℝ n f p) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (partialT f) p := contDiffAt_fderiv_dir hf hm dirT
theorem ContDiffOn.partialX {n m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin 2) × ℝ → E}
    {s : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hf : ContDiffOn ℝ n f s) (hs : IsOpen s)
    (hm : m + 1 ≤ n) : ContDiffOn ℝ m (partialX f) s :=
  fun _ hp ↦ (ContDiffAt.partialX (hf.contDiffAt (hs.mem_nhds hp)) hm).contDiffWithinAt
theorem ContDiffOn.partialY {n m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin 2) × ℝ → E}
    {s : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hf : ContDiffOn ℝ n f s) (hs : IsOpen s)
    (hm : m + 1 ≤ n) : ContDiffOn ℝ m (partialY f) s :=
  fun _ hp ↦ (ContDiffAt.partialY (hf.contDiffAt (hs.mem_nhds hp)) hm).contDiffWithinAt
theorem ContDiffOn.partialT {n m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin 2) × ℝ → E}
    {s : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hf : ContDiffOn ℝ n f s) (hs : IsOpen s)
    (hm : m + 1 ≤ n) : ContDiffOn ℝ m (partialT f) s :=
  fun _ hp ↦ (ContDiffAt.partialT (hf.contDiffAt (hs.mem_nhds hp)) hm).contDiffWithinAt

private lemma fderiv_dir_comm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → E} {p : X} (hf : ContDiffAt ℝ 2 f p) (u v : X) :
    fderiv ℝ (fun q ↦ fderiv ℝ f q v) p u = fderiv ℝ (fun q ↦ fderiv ℝ f q u) p v := by
  have hf' := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : ∀ a b : X, fderiv ℝ (fun q ↦ fderiv ℝ f q b) p a = fderiv ℝ (fderiv ℝ f) p a b :=
    fun a b ↦ by rw [fderiv_clm_apply hf' (differentiableAt_const b)]; simp
  rw [h1 u v, h1 v u, (hf.isSymmSndFDerivAt (by simp)).eq]

/-- **Schwarz symmetry** between `partialX` and `partialY` for `C²` functions. -/
theorem partialX_partialY_eq {f : EuclideanSpace ℝ (Fin 2) × ℝ → E}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    partialX (partialY f) p = partialY (partialX f) p := fderiv_dir_comm hf dirX dirY
/-- **Schwarz symmetry** between `partialX` and `partialT` for `C²` functions. -/
theorem partialX_partialT_eq {f : EuclideanSpace ℝ (Fin 2) × ℝ → E}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    partialX (partialT f) p = partialT (partialX f) p := fderiv_dir_comm hf dirX dirT
/-- **Schwarz symmetry** between `partialY` and `partialT` for `C²` functions. -/
theorem partialY_partialT_eq {f : EuclideanSpace ℝ (Fin 2) × ℝ → E}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    partialY (partialT f) p = partialT (partialY f) p := fderiv_dir_comm hf dirY dirT

/-- Bridge between `partialT` and ordinary 1D time differentiation `deriv`. -/
theorem partialT_eq_deriv {f : EuclideanSpace ℝ (Fin 2) × ℝ → E}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hf : DifferentiableAt ℝ f (x, t)) :
    partialT f (x, t) = deriv (fun s ↦ f (x, s)) t := by
  have hc := hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have h1 : HasDerivAt (fun s ↦ f (x, s)) (fderiv ℝ f (x, t) dirT) t := by
    simpa only [dirT_def, Function.comp_def] using hc
  exact h1.deriv.symm

/-- Bridge between `partialX` and `spatialX` at fixed time. -/
theorem partialX_eq_spatialX {f : EuclideanSpace ℝ (Fin 2) × ℝ → E}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hf : DifferentiableAt ℝ f (x, t)) :
    partialX f (x, t) = spatialX (fun y ↦ f (y, t)) x := by
  change partialX f (x, t) = fderiv ℝ (f ∘ fun e ↦ (e, t)) x dirSpaceX
  rw [(hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)).fderiv]
  simp [ContinuousLinearMap.comp_apply, partialX_apply, dirX_def, dirSpaceX_def]

/-- Bridge between `partialY` and `spatialY` at fixed time. -/
theorem partialY_eq_spatialY {f : EuclideanSpace ℝ (Fin 2) × ℝ → E}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hf : DifferentiableAt ℝ f (x, t)) :
    partialY f (x, t) = spatialY (fun y ↦ f (y, t)) x := by
  change partialY f (x, t) = fderiv ℝ (f ∘ fun e ↦ (e, t)) x dirSpaceY
  rw [(hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)).fderiv]
  simp [ContinuousLinearMap.comp_apply, partialY_apply, dirY_def, dirSpaceY_def]

end PartialCalculus

/-! ### 2. Elastic Material Parameters, Cauchy Stress, and Second-Order PDE -/

section ElasticEquations

/-- Isotropic 2D linear elastic material parameters `(ρ, K, μ)`. -/
@[ext]
structure ElasticParams where
  /-- Constant mass density `ρ > 0`. -/
  ρ : ℝ
  /-- Bulk modulus `K > 0`. -/
  K : ℝ
  /-- Shear modulus `μ > 0`. -/
  μ : ℝ
  ρ_pos : 0 < ρ
  K_pos : 0 < K
  μ_pos : 0 < μ

/-- Representative non-degenerate elastic parameters `(ρ, K, μ) = (1, 11/10, 2/5)`. -/
def sampleElasticParams : ElasticParams where
  ρ := 1; K := 11 / 10; μ := 2 / 5
  ρ_pos := by norm_num
  K_pos := by norm_num
  μ_pos := by norm_num

/-- Compressional wave speed `c_K = √(K / ρ)`. -/
def cK (p : ElasticParams) : ℝ := Real.sqrt (p.K / p.ρ)
/-- Shear wave speed `c_μ = √(μ / ρ)`. -/
def cMu (p : ElasticParams) : ℝ := Real.sqrt (p.μ / p.ρ)
theorem cK_def (p : ElasticParams) : cK p = Real.sqrt (p.K / p.ρ) := rfl
theorem cMu_def (p : ElasticParams) : cMu p = Real.sqrt (p.μ / p.ρ) := rfl
theorem cK_pos (p : ElasticParams) : 0 < cK p := Real.sqrt_pos.mpr (div_pos p.K_pos p.ρ_pos)
theorem cMu_pos (p : ElasticParams) : 0 < cMu p := Real.sqrt_pos.mpr (div_pos p.μ_pos p.ρ_pos)
@[simp, grind =] theorem cK_sq (p : ElasticParams) : cK p ^ 2 = p.K / p.ρ :=
  Real.sq_sqrt (div_pos p.K_pos p.ρ_pos).le
@[simp, grind =] theorem cMu_sq (p : ElasticParams) : cMu p ^ 2 = p.μ / p.ρ :=
  Real.sq_sqrt (div_pos p.μ_pos p.ρ_pos).le

/-- Spatial displacement gradient matrix `(∇ u)_{i j} = ∂_j u_i` in 2D. -/
def dispGradMat (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match j with
    | 0 => partialX (fun q ↦ u q i) p | 1 => partialY (fun q ↦ u q i) p

@[simp, grind =] theorem dispGradMat_apply
    (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) (i j : Fin 2) :
    dispGradMat u p i j = match j with
      | 0 => partialX (fun q ↦ u q i) p | 1 => partialY (fun q ↦ u q i) p := rfl

/-- Density-normalized 2D Cauchy stress tensor
`σ = c_K^2 (∇ · u) I + c_μ^2 (∇ u + (∇ u)^T - (∇ · u) I)`. -/
def cauchyStress (cK cMu : ℝ) (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let ux_x := partialX (fun q ↦ u q 0) p; let uy_y := partialY (fun q ↦ u q 1) p
  let uy_x := partialX (fun q ↦ u q 1) p; let ux_y := partialY (fun q ↦ u q 0) p
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => cK ^ 2 * (ux_x + uy_y) + cMu ^ 2 * (ux_x - uy_y)
    | 0, 1 => cMu ^ 2 * (uy_x + ux_y) | 1, 0 => cMu ^ 2 * (uy_x + ux_y)
    | 1, 1 => cK ^ 2 * (ux_x + uy_y) - cMu ^ 2 * (ux_x - uy_y)

@[simp, grind =] theorem cauchyStress_00 (cK cMu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : cauchyStress cK cMu u p 0 0 =
      cK ^ 2 * (partialX (fun q ↦ u q 0) p + partialY (fun q ↦ u q 1) p) +
        cMu ^ 2 * (partialX (fun q ↦ u q 0) p - partialY (fun q ↦ u q 1) p) := rfl
@[simp, grind =] theorem cauchyStress_01 (cK cMu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : cauchyStress cK cMu u p 0 1 =
      cMu ^ 2 * (partialX (fun q ↦ u q 1) p + partialY (fun q ↦ u q 0) p) := rfl
@[simp, grind =] theorem cauchyStress_10 (cK cMu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : cauchyStress cK cMu u p 1 0 =
      cMu ^ 2 * (partialX (fun q ↦ u q 1) p + partialY (fun q ↦ u q 0) p) := rfl
@[simp, grind =] theorem cauchyStress_11 (cK cMu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : cauchyStress cK cMu u p 1 1 =
      cK ^ 2 * (partialX (fun q ↦ u q 0) p + partialY (fun q ↦ u q 1) p) -
        cMu ^ 2 * (partialX (fun q ↦ u q 0) p - partialY (fun q ↦ u q 1) p) := rfl

/-- Symmetry of `cauchyStress`. -/
theorem isSymm_cauchyStress (cK cMu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : (cauchyStress cK cMu u p).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `cauchyStress` matches `c_K^2 (∇ · u) I + c_μ^2 (∇ u + (∇ u)^T - (∇ · u) I)`. -/
theorem cauchyStress_eq_constitutive (cK cMu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    let divU := partialX (fun q ↦ u q 0) p + partialY (fun q ↦ u q 1) p
    let gradU := dispGradMat u p
    cauchyStress cK cMu u p = (cK ^ 2 * divU) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      cMu ^ 2 • (gradU + gradUᵀ - divU • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  ext i j
  rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) i with rfl | rfl <;>
    rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) j with rfl | rfl <;>
    simp only [cauchyStress_00, cauchyStress_01, cauchyStress_10, cauchyStress_11,
      dispGradMat_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul]
  · simp only [↓reduceIte]; ring
  · simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]; ring
  · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; ring
  · simp only [↓reduceIte]; ring

/-- Vectorized Cauchy stress `(σ_xx, σ_yy, σ_xy) ∈ EuclideanSpace ℝ (Fin 3)`. -/
def cauchyStressVec (cK cMu : ℝ) (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ match i with
    | 0 => cauchyStress cK cMu u p 0 0 | 1 => cauchyStress cK cMu u p 1 1
    | 2 => cauchyStress cK cMu u p 0 1

@[simp, grind =] theorem cauchyStressVec_apply (cK cMu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) (i : Fin 3) : cauchyStressVec cK cMu u p i = match i with
      | 0 => cauchyStress cK cMu u p 0 0 | 1 => cauchyStress cK cMu u p 1 1
      | 2 => cauchyStress cK cMu u p 0 1 := rfl

/-- Spatial divergence `∇ · σ` of the density-normalized Cauchy stress tensor. -/
def stressDiv (cK cMu : ℝ) (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ partialX (fun q ↦ cauchyStress cK cMu u q i 0) p +
    partialY (fun q ↦ cauchyStress cK cMu u q i 1) p

theorem stressDiv_def (cK cMu : ℝ) (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : stressDiv cK cMu u p = WithLp.toLp 2 fun i ↦
      partialX (fun q ↦ cauchyStress cK cMu u q i 0) p +
      partialY (fun q ↦ cauchyStress cK cMu u q i 1) p := rfl

@[simp, grind =] theorem stressDiv_apply (cK cMu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) (i : Fin 2) :
    stressDiv cK cMu u p i = partialX (fun q ↦ cauchyStress cK cMu u q i 0) p +
      partialY (fun q ↦ cauchyStress cK cMu u q i 1) p := rfl

/-- Predicate that `u` satisfies `∂_t^2 u = ∇ · σ + b` on `Ω × (0, t_f)`. -/
def IsElastodynamicsSol (cK cMu : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) (tf : ℝ)
    (b u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ p ∈ Ω ×ˢ Set.Ioo (0 : ℝ) tf, partialT (partialT u) p = stressDiv cK cMu u p + b p

theorem isElastodynamicsSol_def (cK cMu : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) (tf : ℝ)
    (b u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsElastodynamicsSol cK cMu Ω tf b u =
      (∀ p ∈ Ω ×ˢ Set.Ioo (0 : ℝ) tf, partialT (partialT u) p = stressDiv cK cMu u p + b p) := rfl

/-- Equivalence between `ρ ∂_t^2 u = ∇ · (ρ σ) + b̄` and
`IsElastodynamicsSol (cK par) (cMu par) Ω tf (ρ⁻¹ • b̄) u`. -/
theorem physicalElastodynamics_iff (par : ElasticParams)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (tf : ℝ)
    (bBar u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)) :
    (∀ p ∈ Ω ×ˢ Set.Ioo (0 : ℝ) tf,
      par.ρ • partialT (partialT u) p =
        par.ρ • stressDiv (cK par) (cMu par) u p + bBar p) ↔
      IsElastodynamicsSol (cK par) (cMu par) Ω tf (fun p ↦ par.ρ⁻¹ • bBar p) u := by
  have hρ : par.ρ ≠ 0 := par.ρ_pos.ne'
  refine forall₂_congr fun p _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [smul_add, inv_smul_smul₀ hρ] using congrArg (par.ρ⁻¹ • ·) h
  · simpa [smul_add, smul_inv_smul₀ hρ] using congrArg (par.ρ • ·) h

end ElasticEquations

/-! ### 3. Five-Component First-Order Hyperbolic Reformulation -/

section FirstOrderSystem

/-- Velocity projection `(v_x, v_y) ∈ EuclideanSpace ℝ (Fin 2)` of `U`. -/
def dispVel (U : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ match i with | 0 => U 0 | 1 => U 1

theorem dispVel_def (U : EuclideanSpace ℝ (Fin 5)) :
    dispVel U = WithLp.toLp 2 fun i ↦ match i with | 0 => U 0 | 1 => U 1 := rfl
@[simp, grind =] theorem dispVel_apply (U : EuclideanSpace ℝ (Fin 5)) (i : Fin 2) :
    dispVel U i = match i with | 0 => U 0 | 1 => U 1 := rfl
@[simp, grind =] theorem dispVel_apply_zero (U : EuclideanSpace ℝ (Fin 5)) :
    dispVel U 0 = U 0 := rfl
@[simp, grind =] theorem dispVel_apply_one (U : EuclideanSpace ℝ (Fin 5)) :
    dispVel U 1 = U 1 := rfl

/-- `2 × 5` matrix representation of the velocity projection `dispVel`. -/
def dispVelMat : Matrix (Fin 2) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0

@[simp, grind =] theorem dispVelMat_apply (i : Fin 2) (j : Fin 5) :
    dispVelMat i j = if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0 := rfl

/-- `dispVel` equals `dispVelMat.toEuclideanLin U`. -/
theorem dispVel_eq_toEuclideanLin (U : EuclideanSpace ℝ (Fin 5)) :
    dispVel U = dispVelMat.toEuclideanLin U := by
  ext i; fin_cases i <;>
    simp [dispVelMat, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

/-- Hyperbolic `x`-flux `Φ_x(U) = (c_K j_s + c_μ j_d, c_μ j_{xy}, c_K v_x, c_μ v_x, c_μ v_y)`. -/
def fluxX (cK cMu : ℝ) (U : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 fun k ↦ match k with
    | 0 => cK * U 2 + cMu * U 3 | 1 => cMu * U 4 | 2 => cK * U 0
    | 3 => cMu * U 0 | 4 => cMu * U 1

/-- Hyperbolic `y`-flux `Φ_y(U) = (c_μ j_{xy}, c_K j_s - c_μ j_d, c_K v_y, -c_μ v_y, c_μ v_x)`. -/
def fluxY (cK cMu : ℝ) (U : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 fun k ↦ match k with
    | 0 => cMu * U 4 | 1 => cK * U 2 - cMu * U 3 | 2 => cK * U 1
    | 3 => -cMu * U 1 | 4 => cMu * U 0

@[simp, grind =] theorem fluxX_apply (cK cMu : ℝ) (U : EuclideanSpace ℝ (Fin 5)) (k : Fin 5) :
    fluxX cK cMu U k = match k with
      | 0 => cK * U 2 + cMu * U 3 | 1 => cMu * U 4 | 2 => cK * U 0
      | 3 => cMu * U 0 | 4 => cMu * U 1 := rfl
@[simp, grind =] theorem fluxY_apply (cK cMu : ℝ) (U : EuclideanSpace ℝ (Fin 5)) (k : Fin 5) :
    fluxY cK cMu U k = match k with
      | 0 => cMu * U 4 | 1 => cK * U 2 - cMu * U 3 | 2 => cK * U 1
      | 3 => -cMu * U 1 | 4 => cMu * U 0 := rfl

/-- Symmetric `5 × 5` flux matrix `A_x` satisfying `Φ_x(U) = A_x U`. -/
def fluxMatX (cK cMu : ℝ) : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j ↦ match i, j with
  | 0, 2 => cK | 2, 0 => cK | 0, 3 => cMu | 3, 0 => cMu | 1, 4 => cMu | 4, 1 => cMu | _, _ => 0

/-- Symmetric `5 × 5` flux matrix `A_y` satisfying `Φ_y(U) = A_y U`. -/
def fluxMatY (cK cMu : ℝ) : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j ↦ match i, j with
  | 0, 4 => cMu | 4, 0 => cMu | 1, 2 => cK | 2, 1 => cK | 1, 3 => -cMu | 3, 1 => -cMu | _, _ => 0

@[simp, grind =] theorem fluxMatX_apply (cK cMu : ℝ) (i j : Fin 5) :
    fluxMatX cK cMu i j = match i, j with
      | 0, 2 => cK | 2, 0 => cK | 0, 3 => cMu | 3, 0 => cMu
      | 1, 4 => cMu | 4, 1 => cMu | _, _ => 0 := rfl

@[simp, grind =] theorem fluxMatY_apply (cK cMu : ℝ) (i j : Fin 5) :
    fluxMatY cK cMu i j = match i, j with
      | 0, 4 => cMu | 4, 0 => cMu | 1, 2 => cK | 2, 1 => cK
      | 1, 3 => -cMu | 3, 1 => -cMu | _, _ => 0 := rfl

theorem isSymm_fluxMatX (cK cMu : ℝ) : (fluxMatX cK cMu).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fluxMatX]
theorem isSymm_fluxMatY (cK cMu : ℝ) : (fluxMatY cK cMu).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fluxMatY]

/-- `fluxX` equals `(fluxMatX cK cMu).toEuclideanLin U`. -/
theorem fluxX_eq_toEuclideanLin (cK cMu : ℝ) (U : EuclideanSpace ℝ (Fin 5)) :
    fluxX cK cMu U = (fluxMatX cK cMu).toEuclideanLin U := by
  ext i; fin_cases i <;>
    simp [fluxMatX, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

/-- `fluxY` equals `(fluxMatY cK cMu).toEuclideanLin U`. -/
theorem fluxY_eq_toEuclideanLin (cK cMu : ℝ) (U : EuclideanSpace ℝ (Fin 5)) :
    fluxY cK cMu U = (fluxMatY cK cMu).toEuclideanLin U := by
  ext i; (fin_cases i <;>
    simp [fluxMatY, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five]); ring

/-- Symmetry of `fluxX` with respect to the Euclidean inner product. -/
theorem inner_fluxX_symm (cK cMu : ℝ) (U V : EuclideanSpace ℝ (Fin 5)) :
    ⟪U, fluxX cK cMu V⟫_ℝ = ⟪fluxX cK cMu U, V⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_five, fluxX_apply]; ring

/-- Symmetry of `fluxY` with respect to the Euclidean inner product. -/
theorem inner_fluxY_symm (cK cMu : ℝ) (U V : EuclideanSpace ℝ (Fin 5)) :
    ⟪U, fluxY cK cMu V⟫_ℝ = ⟪fluxY cK cMu U, V⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_five, fluxY_apply]; ring

private def fluxXCLM (cK cMu : ℝ) : EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  ((fluxMatX cK cMu).toEuclideanLin).toContinuousLinearMap
private def fluxYCLM (cK cMu : ℝ) : EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  ((fluxMatY cK cMu).toEuclideanLin).toContinuousLinearMap
private lemma fluxX_eq_clm (cK cMu : ℝ) (U : EuclideanSpace ℝ (Fin 5)) :
    fluxX cK cMu U = fluxXCLM cK cMu U := by rw [fluxX_eq_toEuclideanLin]; rfl
private lemma fluxY_eq_clm (cK cMu : ℝ) (U : EuclideanSpace ℝ (Fin 5)) :
    fluxY cK cMu U = fluxYCLM cK cMu U := by rw [fluxY_eq_toEuclideanLin]; rfl

/-- Five-component forcing vector `B = (b_x, b_y, 0, 0, 0)`. -/
def forcingVec (b : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 fun k ↦ match k with | 0 => b 0 | 1 => b 1 | 2 => 0 | 3 => 0 | 4 => 0

@[simp, grind =] theorem forcingVec_apply (b : EuclideanSpace ℝ (Fin 2)) (k : Fin 5) :
    forcingVec b k = match k with | 0 => b 0 | 1 => b 1 | 2 => 0 | 3 => 0 | 4 => 0 := rfl

/-- First-order hyperbolic state `U = (v_x, v_y, j_s, j_d, j_{xy})` induced by `u`. -/
def hyperbolicOfDisp (cK cMu : ℝ) (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 fun k ↦ match k with
    | 0 => partialT (fun q ↦ u q 0) p | 1 => partialT (fun q ↦ u q 1) p
    | 2 => -cK * (partialX (fun q ↦ u q 0) p + partialY (fun q ↦ u q 1) p)
    | 3 => -cMu * (partialX (fun q ↦ u q 0) p - partialY (fun q ↦ u q 1) p)
    | 4 => -cMu * (partialX (fun q ↦ u q 1) p + partialY (fun q ↦ u q 0) p)

@[simp, grind =] theorem hyperbolicOfDisp_apply (cK cMu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) (k : Fin 5) :
    hyperbolicOfDisp cK cMu u p k = match k with
      | 0 => partialT (fun q ↦ u q 0) p | 1 => partialT (fun q ↦ u q 1) p
      | 2 => -cK * (partialX (fun q ↦ u q 0) p + partialY (fun q ↦ u q 1) p)
      | 3 => -cMu * (partialX (fun q ↦ u q 0) p - partialY (fun q ↦ u q 1) p)
      | 4 => -cMu * (partialX (fun q ↦ u q 1) p + partialY (fun q ↦ u q 0) p) := rfl

/-- Initial state `U_0` constructed from initial displacement `u₀` and velocity `v₀`. -/
def hyperbolicInit (cK cMu : ℝ)
    (u₀ v₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 fun k ↦ match k with
    | 0 => v₀ x 0 | 1 => v₀ x 1
    | 2 => -cK * (spatialX (fun y ↦ u₀ y 0) x + spatialY (fun y ↦ u₀ y 1) x)
    | 3 => -cMu * (spatialX (fun y ↦ u₀ y 0) x - spatialY (fun y ↦ u₀ y 1) x)
    | 4 => -cMu * (spatialX (fun y ↦ u₀ y 1) x + spatialY (fun y ↦ u₀ y 0) x)

@[simp, grind =] theorem hyperbolicInit_apply (cK cMu : ℝ)
    (u₀ v₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 5) :
    hyperbolicInit cK cMu u₀ v₀ x k = match k with
      | 0 => v₀ x 0 | 1 => v₀ x 1
      | 2 => -cK * (spatialX (fun y ↦ u₀ y 0) x + spatialY (fun y ↦ u₀ y 1) x)
      | 3 => -cMu * (spatialX (fun y ↦ u₀ y 0) x - spatialY (fun y ↦ u₀ y 1) x)
      | 4 => -cMu * (spatialX (fun y ↦ u₀ y 1) x + spatialY (fun y ↦ u₀ y 0) x) := rfl

/-- Vectorized Cauchy stress `(σ_xx, σ_yy, σ_xy)` recovered from `U`. -/
def stressOfHyperbolic (cK cMu : ℝ) (U : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ match i with
    | 0 => -(cK * U 2 + cMu * U 3) | 1 => -(cK * U 2 - cMu * U 3) | 2 => -(cMu * U 4)

@[simp, grind =] theorem stressOfHyperbolic_apply (cK cMu : ℝ) (U : EuclideanSpace ℝ (Fin 5))
    (i : Fin 3) : stressOfHyperbolic cK cMu U i = match i with
      | 0 => -(cK * U 2 + cMu * U 3) | 1 => -(cK * U 2 - cMu * U 3) | 2 => -(cMu * U 4) := rfl

/-- `stressOfHyperbolic` evaluated on `hyperbolicOfDisp cK cMu u p` recovers
`cauchyStressVec cK cMu u p`. -/
theorem stressOfHyperbolic_hyperbolicOfDisp (cK cMu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    stressOfHyperbolic cK cMu (hyperbolicOfDisp cK cMu u p) = cauchyStressVec cK cMu u p := by
  ext i; fin_cases i <;> simp <;> ring

/-- Predicate that `U` solves `∂_t U + ∂_x Φ_x(U) + ∂_y Φ_y(U) = B` on `Ω × (0, t_f)`. -/
def IsFirstOrderSol (cK cMu : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) (tf : ℝ)
    (B U : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5)) : Prop :=
  ∀ p ∈ Ω ×ˢ Set.Ioo (0 : ℝ) tf,
    partialT U p + partialX (fun q ↦ fluxX cK cMu (U q)) p +
      partialY (fun q ↦ fluxY cK cMu (U q)) p = B p

theorem isFirstOrderSol_def (cK cMu : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) (tf : ℝ)
    (B U : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5)) :
    IsFirstOrderSol cK cMu Ω tf B U =
      (∀ p ∈ Ω ×ˢ Set.Ioo (0 : ℝ) tf,
        partialT U p + partialX (fun q ↦ fluxX cK cMu (U q)) p +
          partialY (fun q ↦ fluxY cK cMu (U q)) p = B p) := rfl

private lemma differentiableAt_hyperbolicOfDisp (cK cMu : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hu : ContDiffAt ℝ 2 u p) :
    DifferentiableAt ℝ (hyperbolicOfDisp cK cMu u) p := by
  have hcomp : ∀ i : Fin 2, ContDiffAt ℝ 2 (fun q ↦ u q i) p := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp p hu
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm.differentiableAt.comp p
    (differentiableAt_pi.mpr fun k ↦ ?_)
  have hx0 := (ContDiffAt.partialX (hcomp 0) (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hx1 := (ContDiffAt.partialX (hcomp 1) (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hy0 := (ContDiffAt.partialY (hcomp 0) (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hy1 := (ContDiffAt.partialY (hcomp 1) (m := 1) (by norm_num)).differentiableAt one_ne_zero
  fin_cases k
  · exact (ContDiffAt.partialT (hcomp 0) (m := 1) (by norm_num)).differentiableAt one_ne_zero
  · exact (ContDiffAt.partialT (hcomp 1) (m := 1) (by norm_num)).differentiableAt one_ne_zero
  · exact (hx0.add hy1).const_mul (-cK)
  · exact (hx0.sub hy1).const_mul (-cMu)
  · exact (hx1.add hy0).const_mul (-cMu)

private lemma hyperbolic_flux_vel_eq (cK cMu : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) {tf : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffOn ℝ 2 u (Ω ×ˢ Set.Ioo (0 : ℝ) tf))
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hp : p ∈ Ω ×ˢ Set.Ioo (0 : ℝ) tf) (i : Fin 2) :
    partialT (hyperbolicOfDisp cK cMu u) p ⟨i.1, by omega⟩ +
        partialX (fun q ↦ fluxX cK cMu (hyperbolicOfDisp cK cMu u q)) p ⟨i.1, by omega⟩ +
        partialY (fun q ↦ fluxY cK cMu (hyperbolicOfDisp cK cMu u q)) p ⟨i.1, by omega⟩ =
      partialT (partialT u) p i - stressDiv cK cMu u p i := by
  have hopen := hΩ.prod (isOpen_Ioo : IsOpen (Set.Ioo (0 : ℝ) tf))
  have hup := hu.contDiffAt (hopen.mem_nhds hp)
  have hU_diff := differentiableAt_hyperbolicOfDisp cK cMu hup
  have hdt_diff := (ContDiffAt.partialT hup (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfx_diff : DifferentiableAt ℝ (fun q ↦ fluxX cK cMu (hyperbolicOfDisp cK cMu u q)) p := by
    simp_rw [fluxX_eq_clm]; exact (fluxXCLM cK cMu).differentiableAt.comp p hU_diff
  have hfy_diff : DifferentiableAt ℝ (fun q ↦ fluxY cK cMu (hyperbolicOfDisp cK cMu u q)) p := by
    simp_rw [fluxY_eq_clm]; exact (fluxYCLM cK cMu).differentiableAt.comp p hU_diff
  have h_pt_proj : ∀ j : Fin 2,
      partialT (fun q ↦ partialT (fun r ↦ u r j) q) p = partialT (partialT u) p j := fun j ↦ by
    rw [← partialT_proj j hdt_diff]
    refine partialT_congr_nhds (Filter.eventually_of_mem (hopen.mem_nhds hp) fun q hq ↦ ?_)
    dsimp only
    exact partialT_proj j ((hu.contDiffAt (hopen.mem_nhds hq)).differentiableAt (by norm_num))
  rw [← partialT_proj ⟨i.1, by omega⟩ hU_diff, ← partialX_proj ⟨i.1, by omega⟩ hfx_diff,
    ← partialY_proj ⟨i.1, by omega⟩ hfy_diff]
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl
  · have h1 : (fun q ↦ cK * hyperbolicOfDisp cK cMu u q 2 + cMu * hyperbolicOfDisp cK cMu u q 3) =
        fun q ↦ -(cauchyStress cK cMu u q 0 0) := by funext q; simp; ring
    have h2 : (fun q ↦ cMu * hyperbolicOfDisp cK cMu u q 4) =
        fun q ↦ -(cauchyStress cK cMu u q 0 1) := by funext q; simp; ring
    change partialT (fun q ↦ partialT (fun r ↦ u r 0) q) p +
        partialX (fun q ↦ cK * hyperbolicOfDisp cK cMu u q 2 +
          cMu * hyperbolicOfDisp cK cMu u q 3) p +
        partialY (fun q ↦ cMu * hyperbolicOfDisp cK cMu u q 4) p =
      partialT (partialT u) p 0 -
        (partialX (fun q ↦ cauchyStress cK cMu u q 0 0) p +
          partialY (fun q ↦ cauchyStress cK cMu u q 0 1) p)
    rw [h_pt_proj 0, h1, partialX_neg, h2, partialY_neg]; ring
  · have h1 : (fun q ↦ cMu * hyperbolicOfDisp cK cMu u q 4) =
        fun q ↦ -(cauchyStress cK cMu u q 1 0) := by funext q; simp; ring
    have h2 : (fun q ↦ cK * hyperbolicOfDisp cK cMu u q 2 - cMu * hyperbolicOfDisp cK cMu u q 3) =
        fun q ↦ -(cauchyStress cK cMu u q 1 1) := by funext q; simp; ring
    change partialT (fun q ↦ partialT (fun r ↦ u r 1) q) p +
        partialX (fun q ↦ cMu * hyperbolicOfDisp cK cMu u q 4) p +
        partialY (fun q ↦ cK * hyperbolicOfDisp cK cMu u q 2 -
          cMu * hyperbolicOfDisp cK cMu u q 3) p =
      partialT (partialT u) p 1 -
        (partialX (fun q ↦ cauchyStress cK cMu u q 1 0) p +
          partialY (fun q ↦ cauchyStress cK cMu u q 1 1) p)
    rw [h_pt_proj 1, h1, partialX_neg, h2, partialY_neg]; ring

/-- **Forward Equivalence Theorem**: If `u` is `C²` on `Ω × (0, t_f)` (with `Ω` open) and solves
`IsElastodynamicsSol cK cMu Ω tf b u`, then `U := hyperbolicOfDisp cK cMu u` solves
`IsFirstOrderSol cK cMu Ω tf (fun p ↦ forcingVec (b p)) U`. -/
theorem isFirstOrderSol_hyperbolicOfDisp {cK cMu : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) {tf : ℝ}
    {b u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffOn ℝ 2 u (Ω ×ˢ Set.Ioo (0 : ℝ) tf))
    (hsol : IsElastodynamicsSol cK cMu Ω tf b u) :
    IsFirstOrderSol cK cMu Ω tf (fun p ↦ forcingVec (b p)) (hyperbolicOfDisp cK cMu u) := by
  intro p hp
  have hopen := hΩ.prod (isOpen_Ioo : IsOpen (Set.Ioo (0 : ℝ) tf))
  have hup := hu.contDiffAt (hopen.mem_nhds hp)
  have hU_diff := differentiableAt_hyperbolicOfDisp cK cMu hup
  have hcomp : ∀ i : Fin 2, ContDiffAt ℝ 2 (fun q ↦ u q i) p := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp p hup
  have hfx_diff : DifferentiableAt ℝ (fun q ↦ fluxX cK cMu (hyperbolicOfDisp cK cMu u q)) p := by
    simp_rw [fluxX_eq_clm]; exact (fluxXCLM cK cMu).differentiableAt.comp p hU_diff
  have hfy_diff : DifferentiableAt ℝ (fun q ↦ fluxY cK cMu (hyperbolicOfDisp cK cMu u q)) p := by
    simp_rw [fluxY_eq_clm]; exact (fluxYCLM cK cMu).differentiableAt.comp p hU_diff
  have hx_i : ∀ i : Fin 2, DifferentiableAt ℝ (partialX (fun q ↦ u q i)) p := fun i ↦
    (ContDiffAt.partialX (hcomp i) (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hy_i : ∀ i : Fin 2, DifferentiableAt ℝ (partialY (fun q ↦ u q i)) p := fun i ↦
    (ContDiffAt.partialY (hcomp i) (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have ht_i : ∀ i : Fin 2, DifferentiableAt ℝ (partialT (fun q ↦ u q i)) p := fun i ↦
    (ContDiffAt.partialT (hcomp i) (m := 1) (by norm_num)).differentiableAt one_ne_zero
  ext k
  fin_cases k <;> dsimp only
  · have h := hyperbolic_flux_vel_eq cK cMu hΩ hu hp 0
    have hs := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hsol p hp)
    change partialT (hyperbolicOfDisp cK cMu u) p 0 +
        partialX (fun q ↦ fluxX cK cMu (hyperbolicOfDisp cK cMu u q)) p 0 +
        partialY (fun q ↦ fluxY cK cMu (hyperbolicOfDisp cK cMu u q)) p 0 =
      partialT (partialT u) p 0 - stressDiv cK cMu u p 0 at h
    change partialT (hyperbolicOfDisp cK cMu u) p 0 +
      partialX (fun q ↦ fluxX cK cMu (hyperbolicOfDisp cK cMu u q)) p 0 +
      partialY (fun q ↦ fluxY cK cMu (hyperbolicOfDisp cK cMu u q)) p 0 = forcingVec (b p) 0
    simp only [PiLp.add_apply, forcingVec_apply] at hs ⊢; linarith
  · have h := hyperbolic_flux_vel_eq cK cMu hΩ hu hp 1
    have hs := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hsol p hp)
    change partialT (hyperbolicOfDisp cK cMu u) p 1 +
        partialX (fun q ↦ fluxX cK cMu (hyperbolicOfDisp cK cMu u q)) p 1 +
        partialY (fun q ↦ fluxY cK cMu (hyperbolicOfDisp cK cMu u q)) p 1 =
      partialT (partialT u) p 1 - stressDiv cK cMu u p 1 at h
    change partialT (hyperbolicOfDisp cK cMu u) p 1 +
      partialX (fun q ↦ fluxX cK cMu (hyperbolicOfDisp cK cMu u q)) p 1 +
      partialY (fun q ↦ fluxY cK cMu (hyperbolicOfDisp cK cMu u q)) p 1 = forcingVec (b p) 1
    simp only [PiLp.add_apply, forcingVec_apply] at hs ⊢; linarith
  · simp only [PiLp.add_apply, ← partialT_proj _ hU_diff, ← partialX_proj _ hfx_diff,
      ← partialY_proj _ hfy_diff]
    simp_rw [fluxX_apply, fluxY_apply, forcingVec_apply, hyperbolicOfDisp_apply, ← smul_eq_mul]
    rw [partialT_const_smul (-cK) ((hx_i 0).fun_add (hy_i 1)), partialT_add (hx_i 0) (hy_i 1),
      partialX_const_smul cK (ht_i 0), partialY_const_smul cK (ht_i 1),
      partialX_partialT_eq (hcomp 0), partialY_partialT_eq (hcomp 1)]
    simp only [smul_eq_mul]; ring
  · simp only [PiLp.add_apply, ← partialT_proj _ hU_diff, ← partialX_proj _ hfx_diff,
      ← partialY_proj _ hfy_diff]
    simp_rw [fluxX_apply, fluxY_apply, forcingVec_apply, hyperbolicOfDisp_apply, ← smul_eq_mul]
    rw [partialT_const_smul (-cMu) ((hx_i 0).fun_sub (hy_i 1)), partialT_sub (hx_i 0) (hy_i 1),
      partialX_const_smul cMu (ht_i 0), partialY_const_smul (-cMu) (ht_i 1),
      partialX_partialT_eq (hcomp 0), partialY_partialT_eq (hcomp 1)]
    simp only [smul_eq_mul]; ring
  · simp only [PiLp.add_apply, ← partialT_proj _ hU_diff, ← partialX_proj _ hfx_diff,
      ← partialY_proj _ hfy_diff]
    simp_rw [fluxX_apply, fluxY_apply, forcingVec_apply, hyperbolicOfDisp_apply, ← smul_eq_mul]
    rw [partialT_const_smul (-cMu) ((hx_i 1).fun_add (hy_i 0)), partialT_add (hx_i 1) (hy_i 0),
      partialX_const_smul cMu (ht_i 1), partialY_const_smul cMu (ht_i 0),
      partialX_partialT_eq (hcomp 1), partialY_partialT_eq (hcomp 0)]
    simp only [smul_eq_mul]; ring

end FirstOrderSystem

/-! ### 4. Periodic and Mixed Dirichlet Boundary Conditions -/

section BoundaryConditions

/-- Independent periodicity along the `x`-axis (period `Lx`) and `y`-axis (period `Ly`). -/
def IsAxisPeriodic {α : Type*} (Lx Ly tf : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) × ℝ → α) : Prop :=
  (∀ x, ∀ t ∈ Set.Ioo (0 : ℝ) tf, f (x + Lx • dirSpaceX, t) = f (x, t)) ∧
    (∀ x, ∀ t ∈ Set.Ioo (0 : ℝ) tf, f (x + Ly • dirSpaceY, t) = f (x, t))

theorem isAxisPeriodic_iff {α : Type*} (Lx Ly tf : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) × ℝ → α) :
    IsAxisPeriodic Lx Ly tf f ↔
      (∀ x, ∀ t ∈ Set.Ioo (0 : ℝ) tf, f (x + Lx • dirSpaceX, t) = f (x, t)) ∧
        (∀ x, ∀ t ∈ Set.Ioo (0 : ℝ) tf, f (x + Ly • dirSpaceY, t) = f (x, t)) := Iff.rfl

/-- Diagonal shift periodicity `f(x + Lx e_x + Ly e_y, t) = f(x, t)`. -/
def IsShiftPeriodic {α : Type*} (Lx Ly tf : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) × ℝ → α) : Prop :=
  ∀ x, ∀ t ∈ Set.Ioo (0 : ℝ) tf, f (x + Lx • dirSpaceX + Ly • dirSpaceY, t) = f (x, t)

theorem isShiftPeriodic_iff {α : Type*} (Lx Ly tf : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) × ℝ → α) :
    IsShiftPeriodic Lx Ly tf f ↔
      ∀ x, ∀ t ∈ Set.Ioo (0 : ℝ) tf, f (x + Lx • dirSpaceX + Ly • dirSpaceY, t) = f (x, t) :=
  Iff.rfl

theorem IsAxisPeriodic.isShiftPeriodic {α : Type*} {Lx Ly tf : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) × ℝ → α} (h : IsAxisPeriodic Lx Ly tf f) :
    IsShiftPeriodic Lx Ly tf f := fun x t ht ↦ by rw [h.2 (x + Lx • dirSpaceX) t ht, h.1 x t ht]

/-- Separation witness: `IsShiftPeriodic` is strictly weaker than `IsAxisPeriodic`. -/
theorem exists_isShiftPeriodic_not_isAxisPeriodic :
    ∃ f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ,
      IsShiftPeriodic 1 1 1 f ∧ ¬ IsAxisPeriodic 1 1 1 f := by
  refine ⟨fun p ↦ p.1 0 - p.1 1, fun x _ _ ↦ by simp, fun h ↦ ?_⟩
  have h1 := h.1 0 (1 / 2) (by norm_num)
  simp at h1

private lemma partial_shift_invariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (shift : EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) × ℝ → E)
    {tf : ℝ} (hper : ∀ x, ∀ t ∈ Set.Ioo (0 : ℝ) tf, f (x + shift, t) = f (x, t))
    (x : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) tf) :
    fderiv ℝ f (x + shift, t) = fderiv ℝ f (x, t) := by
  let τ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun q ↦ (q.1 + shift, q.2)
  have hτ_fd : HasFDerivAt τ (ContinuousLinearMap.id ℝ _) (x, t) := by
    convert (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, t)).add_const shift).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (x, t))) using 1
    ext p <;> simp
  have h_congr : (fun q ↦ f (τ q)) =ᶠ[𝓝 (x, t)] f := by
    filter_upwards [continuousAt_snd.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht)] with q hq
    exact hper q.1 q.2 hq
  by_cases hd : DifferentiableAt ℝ f (x + shift, t)
  · have hc := (hd.hasFDerivAt.comp (x, t) hτ_fd).fderiv
    rw [ContinuousLinearMap.comp_id] at hc
    change fderiv ℝ (f ∘ τ) (x, t) = fderiv ℝ f (x + shift, t) at hc
    rw [← hc]; exact h_congr.fderiv_eq
  · have hnd : ¬DifferentiableAt ℝ f (x, t) := by
      intro hd0; have hd_shift := hd0.congr_of_eventuallyEq h_congr
      let τinv : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
        fun q ↦ (q.1 - shift, q.2)
      have hτinv : HasFDerivAt τinv (ContinuousLinearMap.id ℝ _) (x + shift, t) := by
        convert (hasFDerivAt_fst (𝕜 := ℝ) (p := (x + shift, t)).sub_const shift).prodMk
          (hasFDerivAt_snd (𝕜 := ℝ) (p := (x + shift, t))) using 1
        ext p <;> simp
      have h_inv : ∀ q, τ (τinv q) = q := fun q ↦ by ext <;> simp [τ, τinv]
      have hτinv_at : τinv (x + shift, t) = (x, t) := by ext <;> simp [τinv]
      have hcomp : f = fun q ↦ (f ∘ τ) (τinv q) := by funext q; simp [h_inv q]
      rw [← hτinv_at] at hd_shift
      rw [hcomp] at hd; exact hd (hd_shift.comp (x + shift, t) hτinv.differentiableAt)
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]

/-- Shift periodicity of `u` transfers to `hyperbolicOfDisp cK cMu u`. -/
theorem hyperbolicOfDisp_isShiftPeriodic (cK cMu Lx Ly tf : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : IsShiftPeriodic Lx Ly tf u) :
    IsShiftPeriodic Lx Ly tf (hyperbolicOfDisp cK cMu u) := by
  intro x t ht
  have hper : ∀ i : Fin 2, ∀ y, ∀ s ∈ Set.Ioo (0 : ℝ) tf,
      u (y + (Lx • dirSpaceX + Ly • dirSpaceY), s) i = u (y, s) i := fun i y s hs ↦ by
    simpa only [add_assoc] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (hu y s hs)
  have h_inv : ∀ i : Fin 2, fderiv ℝ (fun q ↦ u q i) (x + Lx • dirSpaceX + Ly • dirSpaceY, t) =
      fderiv ℝ (fun q ↦ u q i) (x, t) := fun i ↦ by
    simpa only [add_assoc] using
      partial_shift_invariant (Lx • dirSpaceX + Ly • dirSpaceY) (fun q ↦ u q i) (hper i) x ht
  ext k; fin_cases k <;> simp [hyperbolicOfDisp_apply, partialT_apply, partialX_apply,
    partialY_apply, h_inv 0, h_inv 1]

/-- Axis periodicity of `u` transfers to `hyperbolicOfDisp cK cMu u`. -/
theorem hyperbolicOfDisp_isAxisPeriodic (cK cMu Lx Ly tf : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : IsAxisPeriodic Lx Ly tf u) :
    IsAxisPeriodic Lx Ly tf (hyperbolicOfDisp cK cMu u) := by
  refine ⟨fun x t ht ↦ ?_, fun x t ht ↦ ?_⟩
  · have h_inv : ∀ i : Fin 2, fderiv ℝ (fun q ↦ u q i) (x + Lx • dirSpaceX, t) =
        fderiv ℝ (fun q ↦ u q i) (x, t) := fun i ↦ partial_shift_invariant (Lx • dirSpaceX)
      (fun q ↦ u q i) (fun y s hs ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i)
        (hu.1 y s hs)) x ht
    ext k; fin_cases k <;> simp [hyperbolicOfDisp_apply, partialT_apply, partialX_apply,
      partialY_apply, h_inv 0, h_inv 1]
  · have h_inv : ∀ i : Fin 2, fderiv ℝ (fun q ↦ u q i) (x + Ly • dirSpaceY, t) =
        fderiv ℝ (fun q ↦ u q i) (x, t) := fun i ↦ partial_shift_invariant (Ly • dirSpaceY)
      (fun q ↦ u q i) (fun y s hs ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i)
        (hu.2 y s hs)) x ht
    ext k; fin_cases k <;> simp [hyperbolicOfDisp_apply, partialT_apply, partialX_apply,
      partialY_apply, h_inv 0, h_inv 1]

/-- Velocity projection matrix `I_u = diag(1, 1, 0, 0, 0)`. -/
def projUMat : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal fun k ↦ match k with
  | 0 => 1 | 1 => 1 | _ => 0

@[simp, grind =] theorem projUMat_apply (i j : Fin 5) :
    projUMat i j = if i = j then (match i with | 0 => 1 | 1 => 1 | _ => 0) else 0 := rfl

/-- Flux projection matrix `I_Φ = diag(0, 0, 1, 1, 1)`. -/
def projPhiMat : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal fun k ↦ match k with
  | 0 => 0 | 1 => 0 | _ => 1

@[simp, grind =] theorem projPhiMat_apply (i j : Fin 5) :
    projPhiMat i j = if i = j then (match i with | 0 => 0 | 1 => 0 | _ => 1) else 0 := rfl

/-- Boundary source matrix `S_{bc}` for outward unit normal `(n_x, n_y)`. -/
def bcSourceMat (cK cMu nx ny : ℝ) : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1
    | 2, 0 => cK * nx | 2, 1 => cK * ny | 3, 0 => cMu * nx | 3, 1 => -cMu * ny
    | 4, 0 => cMu * ny | 4, 1 => cMu * nx

@[simp, grind =] theorem bcSourceMat_apply (cK cMu nx ny : ℝ) (i : Fin 5) (j : Fin 2) :
    bcSourceMat cK cMu nx ny i j = match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1
      | 2, 0 => cK * nx | 2, 1 => cK * ny | 3, 0 => cMu * nx | 3, 1 => -cMu * ny
      | 4, 0 => cMu * ny | 4, 1 => cMu * nx := rfl

/-- Mixed boundary operator `Ψ(U) = I_u U + n_x I_Φ Φ_x(U) + n_y I_Φ Φ_y(U)`. -/
def bcOperator (cK cMu nx ny : ℝ) (U : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  projUMat.toEuclideanLin U + nx • projPhiMat.toEuclideanLin (fluxX cK cMu U) +
    ny • projPhiMat.toEuclideanLin (fluxY cK cMu U)

@[simp, grind =] theorem bcOperator_apply (cK cMu nx ny : ℝ) (U : EuclideanSpace ℝ (Fin 5))
    (k : Fin 5) : bcOperator cK cMu nx ny U k = match k with
      | 0 => U 0 | 1 => U 1 | 2 => nx * (cK * U 0) + ny * (cK * U 1)
      | 3 => nx * (cMu * U 0) + ny * (-cMu * U 1)
      | 4 => nx * (cMu * U 1) + ny * (cMu * U 0) := by
  fin_cases k <;> simp [bcOperator, projUMat, projPhiMat, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_five]

/-- `bcOperator cK cMu nx ny U = S_{bc} v_D` iff `(U 0, U 1) = (v_D 0, v_D 1)`. -/
theorem bcOperator_eq_bcSourceMat_iff (cK cMu nx ny : ℝ)
    (U : EuclideanSpace ℝ (Fin 5)) (vD : EuclideanSpace ℝ (Fin 2)) :
    bcOperator cK cMu nx ny U = (bcSourceMat cK cMu nx ny).toEuclideanLin vD ↔
      U 0 = vD 0 ∧ U 1 = vD 1 := by
  constructor
  · intro h; refine ⟨?_, ?_⟩
    · simpa [bcSourceMat, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using
        congrArg (fun w : EuclideanSpace ℝ (Fin 5) ↦ w 0) h
    · simpa [bcSourceMat, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using
        congrArg (fun w : EuclideanSpace ℝ (Fin 5) ↦ w 1) h
  · rintro ⟨h0, h1⟩; ext k; fin_cases k <;>
      simp [bcOperator_apply, bcSourceMat, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, h0, h1] <;> ring

end BoundaryConditions

/-! ### 5. Nondimensionalization -/

section Nondimensionalization

/-- Reference scales `L, T, V > 0` for nondimensionalization. -/
@[ext]
structure NondimScales where
  /-- Reference length `L > 0`. -/
  L : ℝ
  /-- Reference time `T > 0`. -/
  T : ℝ
  /-- Reference velocity `V > 0`. -/
  V : ℝ
  L_pos : 0 < L
  T_pos : 0 < T
  V_pos : 0 < V

/-- Sample non-degenerate nondimensionalization scales `(L, T, V) = (2, 1/2, 3)`. -/
def sampleNondimScales : NondimScales where
  L := 2; T := 1 / 2; V := 3
  L_pos := by norm_num
  T_pos := by norm_num
  V_pos := by norm_num

/-- Dimensionless displacement `ũ(x̃, t̃) = (V T)⁻¹ • u(L x̃, T t̃)`. -/
def nondimDisp (s : NondimScales) (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (s.V * s.T)⁻¹ • u (s.L • p.1, s.T * p.2)

theorem nondimDisp_def (s : NondimScales)
    (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    nondimDisp s u p = (s.V * s.T)⁻¹ • u (s.L • p.1, s.T * p.2) := rfl

@[simp, grind =] theorem nondimDisp_apply (s : NondimScales)
    (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) (i : Fin 2) :
    nondimDisp s u p i = (s.V * s.T)⁻¹ * u (s.L • p.1, s.T * p.2) i := rfl

/-- Dimensionless first-order state `Ũ(x̃, t̃) = V⁻¹ • U(L x̃, T t̃)`. -/
def nondimState (s : NondimScales) (U : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 5) :=
  s.V⁻¹ • U (s.L • p.1, s.T * p.2)

theorem nondimState_def (s : NondimScales)
    (U : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    nondimState s U p = s.V⁻¹ • U (s.L • p.1, s.T * p.2) := rfl

@[simp, grind =] theorem nondimState_apply (s : NondimScales)
    (U : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) (k : Fin 5) :
    nondimState s U p k = s.V⁻¹ * U (s.L • p.1, s.T * p.2) k := rfl

/-- Dimensionless body load `b̃(x̃, t̃) = (T / V) • b(L x̃, T t̃)`. -/
def nondimBody (s : NondimScales) (b : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (s.T / s.V) • b (s.L • p.1, s.T * p.2)

theorem nondimBody_def (s : NondimScales)
    (b : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    nondimBody s b p = (s.T / s.V) • b (s.L • p.1, s.T * p.2) := rfl

@[simp, grind =] theorem nondimBody_apply (s : NondimScales)
    (b : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) (i : Fin 2) :
    nondimBody s b p i = (s.T / s.V) * b (s.L • p.1, s.T * p.2) i := rfl

/-- Dimensionless first-order forcing `B̃(x̃, t̃) = (T / V) • B(L x̃, T t̃)`. -/
def nondimForce (s : NondimScales) (B : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 5) :=
  (s.T / s.V) • B (s.L • p.1, s.T * p.2)

theorem nondimForce_def (s : NondimScales)
    (B : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    nondimForce s B p = (s.T / s.V) • B (s.L • p.1, s.T * p.2) := rfl

@[simp, grind =] theorem nondimForce_apply (s : NondimScales)
    (B : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) (k : Fin 5) :
    nondimForce s B p k = (s.T / s.V) * B (s.L • p.1, s.T * p.2) k := rfl

/-- Dimensionless spatial domain `Ω̃ = { x̃ | L x̃ ∈ Ω }`. -/
def nondimDomain (s : NondimScales) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) := {x | s.L • x ∈ Ω}

theorem nondimDomain_def (s : NondimScales) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    nondimDomain s Ω = {x | s.L • x ∈ Ω} := rfl

@[simp, grind =] theorem mem_nondimDomain_iff (s : NondimScales)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ nondimDomain s Ω ↔ s.L • x ∈ Ω := Iff.rfl

/-- Dimensionless final time `t̃_f = t_f / T`. -/
def nondimEndTime (s : NondimScales) (tf : ℝ) : ℝ := tf / s.T

theorem nondimEndTime_def (s : NondimScales) (tf : ℝ) : nondimEndTime s tf = tf / s.T := rfl

/-- Dimensionless elastic wave speed `c̃ = (T / L) * c`. -/
def nondimSpeed (s : NondimScales) (c : ℝ) : ℝ := (s.T / s.L) * c

theorem nondimSpeed_def (s : NondimScales) (c : ℝ) :
    nondimSpeed s c = (s.T / s.L) * c := rfl

private def scaleEquiv (s : NondimScales) :
    (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ) where
  toFun p := (s.L • p.1, s.T * p.2)
  invFun p := (s.L⁻¹ • p.1, s.T⁻¹ * p.2)
  left_inv p := by ext <;> simp [s.L_pos.ne', s.T_pos.ne']
  right_inv p := by ext <;> simp [s.L_pos.ne', s.T_pos.ne']
  map_add' p q := by ext <;> simp [smul_add, mul_add]
  map_smul' c p := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, PiLp.smul_apply,
      smul_eq_mul] <;> ring
  continuous_toFun :=
    ((continuous_const_smul s.L).comp continuous_fst).prodMk (continuous_const.mul continuous_snd)
  continuous_invFun :=
    ((continuous_const_smul s.L⁻¹).comp continuous_fst).prodMk (continuous_const.mul continuous_snd)

private lemma scaleEquiv_apply (s : NondimScales) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    scaleEquiv s p = (s.L • p.1, s.T * p.2) := rfl

private lemma scaleEquiv_coe_apply (s : NondimScales) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    (scaleEquiv s : _ →L[ℝ] _) p = (s.L • p.1, s.T * p.2) := rfl

private lemma mem_nondim_prod (s : NondimScales) (Ω : Set (EuclideanSpace ℝ (Fin 2))) (tf : ℝ)
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    p ∈ nondimDomain s Ω ×ˢ Set.Ioo (0 : ℝ) (nondimEndTime s tf) ↔
      scaleEquiv s p ∈ Ω ×ˢ Set.Ioo (0 : ℝ) tf := by
  simp only [Set.mem_prod, nondimDomain_def, nondimEndTime_def, Set.mem_ofPred_eq, Set.mem_Ioo,
    scaleEquiv_apply, lt_div_iff₀ s.T_pos, mul_comm p.2 s.T, mul_pos_iff_of_pos_left s.T_pos]

private lemma partial_const_smul_scale (s : NondimScales) (c : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : EuclideanSpace ℝ (Fin 2) × ℝ → E)
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    (partialX (fun q ↦ c • f (scaleEquiv s q)) p = (c * s.L) • partialX f (scaleEquiv s p)) ∧
    (partialY (fun q ↦ c • f (scaleEquiv s q)) p = (c * s.L) • partialY f (scaleEquiv s p)) ∧
    (partialT (fun q ↦ c • f (scaleEquiv s q)) p = (c * s.T) • partialT f (scaleEquiv s p)) := by
  have hsmul : ∀ (g : EuclideanSpace ℝ (Fin 2) × ℝ → E),
      fderiv ℝ (fun q ↦ c • g q) p = c • fderiv ℝ g p := fun g ↦ by
    by_cases hc : c = 0
    · subst hc; simp
    · let e : E ≃L[ℝ] E :=
        { toFun := (c • ·), invFun := (c⁻¹ • ·),
          left_inv := fun v ↦ inv_smul_smul₀ hc v, right_inv := fun v ↦ smul_inv_smul₀ hc v,
          map_add' := fun u v ↦ smul_add c u v, map_smul' := fun a v ↦ smul_comm c a v,
          continuous_toFun := continuous_const_smul c,
          continuous_invFun := continuous_const_smul c⁻¹ }
      exact e.comp_fderiv
  have hcomp := (scaleEquiv s).comp_right_fderiv (f := f) (x := p)
  have hx : (scaleEquiv s : _ →L[ℝ] _) dirX = s.L • dirX := Prod.ext
    (by ext i; simp [scaleEquiv_coe_apply, dirSpaceX_apply]) (by simp [scaleEquiv_coe_apply])
  have hy : (scaleEquiv s : _ →L[ℝ] _) dirY = s.L • dirY := Prod.ext
    (by ext i; simp [scaleEquiv_coe_apply, dirSpaceY_apply]) (by simp [scaleEquiv_coe_apply])
  have ht : (scaleEquiv s : _ →L[ℝ] _) dirT = s.T • dirT := Prod.ext
    (by ext i; simp [scaleEquiv_coe_apply]) (by simp [scaleEquiv_coe_apply])
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [partialX_apply, partialY_apply, partialT_apply, hsmul, smul_apply,
      show (fun q ↦ f (scaleEquiv s q)) = f ∘ scaleEquiv s from rfl, hcomp,
      ContinuousLinearMap.comp_apply, hx, hy, ht, map_smul, smul_smul]

/-- Nondimensionalizing displacement commutes with `hyperbolicOfDisp`. -/
theorem nondimState_hyperbolicOfDisp (s : NondimScales) (cK cMu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    hyperbolicOfDisp (nondimSpeed s cK) (nondimSpeed s cMu) (nondimDisp s u) p =
      nondimState s (hyperbolicOfDisp cK cMu u) p := by
  have hL := s.L_pos.ne'; have hT := s.T_pos.ne'; have hV := s.V_pos.ne'
  have hpart : ∀ i : Fin 2,
      partialX (fun q ↦ nondimDisp s u q i) p =
        ((s.V * s.T)⁻¹ * s.L) • partialX (fun q ↦ u q i) (scaleEquiv s p) ∧
      partialY (fun q ↦ nondimDisp s u q i) p =
        ((s.V * s.T)⁻¹ * s.L) • partialY (fun q ↦ u q i) (scaleEquiv s p) ∧
      partialT (fun q ↦ nondimDisp s u q i) p =
        ((s.V * s.T)⁻¹ * s.T) • partialT (fun q ↦ u q i) (scaleEquiv s p) := fun i ↦
    partial_const_smul_scale s (s.V * s.T)⁻¹ (fun q ↦ u q i) p
  ext k; rw [hyperbolicOfDisp_apply]; fin_cases k
  · dsimp only; rw [(hpart 0).2.2]
    simp only [nondimState_apply, scaleEquiv_apply, hyperbolicOfDisp_apply,
      smul_eq_mul]; field_simp
  · dsimp only; rw [(hpart 1).2.2]
    simp only [nondimState_apply, scaleEquiv_apply, hyperbolicOfDisp_apply,
      smul_eq_mul]; field_simp
  · dsimp only; rw [(hpart 0).1, (hpart 1).2.1]
    simp only [nondimState_apply, nondimSpeed_def, scaleEquiv_apply, hyperbolicOfDisp_apply,
      smul_eq_mul]; field_simp
  · dsimp only; rw [(hpart 0).1, (hpart 1).2.1]
    simp only [nondimState_apply, nondimSpeed_def, scaleEquiv_apply, hyperbolicOfDisp_apply,
      smul_eq_mul]; field_simp
  · dsimp only; rw [(hpart 1).1, (hpart 0).2.1]
    simp only [nondimState_apply, nondimSpeed_def, scaleEquiv_apply, hyperbolicOfDisp_apply,
      smul_eq_mul]; field_simp

/-- Nondimensionalization equivalence for the second-order elastodynamics equation. -/
theorem isElastodynamicsSol_nondim_iff (s : NondimScales) (cK cMu tf : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (b u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsElastodynamicsSol (nondimSpeed s cK) (nondimSpeed s cMu)
        (nondimDomain s Ω) (nondimEndTime s tf) (nondimBody s b) (nondimDisp s u) ↔
      IsElastodynamicsSol cK cMu Ω tf b u := by
  have hL := s.L_pos.ne'; have hT := s.T_pos.ne'; have hV := s.V_pos.ne'
  have h_pt2 : ∀ p, partialT (partialT (nondimDisp s u)) p =
      (s.T / s.V) • partialT (partialT u) (scaleEquiv s p) := fun p ↦ by
    have h1 : partialT (nondimDisp s u) = fun q ↦ s.V⁻¹ • partialT u (scaleEquiv s q) := by
      funext q
      have h := (partial_const_smul_scale s (s.V * s.T)⁻¹ u q).2.2
      change partialT (nondimDisp s u) q = _ at h
      rw [h, show (s.V * s.T)⁻¹ * s.T = s.V⁻¹ by field_simp]
    have h2 := (partial_const_smul_scale s s.V⁻¹ (partialT u) p).2.2
    rw [h1, h2, show s.V⁻¹ * s.T = s.T / s.V by ring]
  have h_sdiv : ∀ p, stressDiv (nondimSpeed s cK) (nondimSpeed s cMu) (nondimDisp s u) p =
      (s.T / s.V) • stressDiv cK cMu u (scaleEquiv s p) := fun p ↦ by
    have hx : ∀ i : Fin 2, partialX (fun q ↦ nondimDisp s u q i) =
        fun q ↦ ((s.V * s.T)⁻¹ * s.L) • partialX (fun r ↦ u r i) (scaleEquiv s q) :=
      fun i ↦ funext fun q ↦ (partial_const_smul_scale s (s.V * s.T)⁻¹ (fun r ↦ u r i) q).1
    have hy : ∀ i : Fin 2, partialY (fun q ↦ nondimDisp s u q i) =
        fun q ↦ ((s.V * s.T)⁻¹ * s.L) • partialY (fun r ↦ u r i) (scaleEquiv s q) :=
      fun i ↦ funext fun q ↦ (partial_const_smul_scale s (s.V * s.T)⁻¹ (fun r ↦ u r i) q).2.1
    have hcs : ∀ i j : Fin 2,
        (fun q ↦ cauchyStress (nondimSpeed s cK) (nondimSpeed s cMu) (nondimDisp s u) q i j) =
          fun q ↦ (s.T / (s.V * s.L)) • cauchyStress cK cMu u (scaleEquiv s q) i j :=
      fun i j ↦ by
        funext q
        rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) i with rfl | rfl <;>
          rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) j with rfl | rfl
        · rw [cauchyStress_00, cauchyStress_00, hx 0, hy 1]
          simp only [nondimSpeed_def, smul_eq_mul]; field_simp
        · rw [cauchyStress_01, cauchyStress_01, hx 1, hy 0]
          simp only [nondimSpeed_def, smul_eq_mul]; field_simp
        · rw [cauchyStress_10, cauchyStress_10, hx 1, hy 0]
          simp only [nondimSpeed_def, smul_eq_mul]; field_simp
        · rw [cauchyStress_11, cauchyStress_11, hx 0, hy 1]
          simp only [nondimSpeed_def, smul_eq_mul]; field_simp
    ext i
    simp only [stressDiv_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hcs i 0, hcs i 1,
      (partial_const_smul_scale s (s.T / (s.V * s.L))
        (fun r ↦ cauchyStress cK cMu u r i 0) p).1,
      (partial_const_smul_scale s (s.T / (s.V * s.L))
        (fun r ↦ cauchyStress cK cMu u r i 1) p).2.1]
    simp only [smul_eq_mul]; field_simp
  constructor
  · intro h q hq
    have hp := h ((scaleEquiv s).symm q)
      ((mem_nondim_prod s Ω tf _).mpr (by simpa [(scaleEquiv s).apply_symm_apply] using hq))
    have hq' := congrArg ((s.V / s.T) • ·) hp
    have hb : nondimBody s b ((scaleEquiv s).symm q) = (s.T / s.V) • b q := by
      rw [nondimBody_def]
      change (s.T / s.V) • b (scaleEquiv s ((scaleEquiv s).symm q)) = (s.T / s.V) • b q
      rw [(scaleEquiv s).apply_symm_apply]
    rw [h_pt2, h_sdiv, (scaleEquiv s).apply_symm_apply, hb] at hq'
    simpa [smul_add, smul_smul, show (s.V / s.T) * (s.T / s.V) = 1 by field_simp] using hq'
  · intro h p hp; rw [h_pt2, h_sdiv]
    simpa [nondimBody_def, scaleEquiv_apply, smul_add] using congrArg ((s.T / s.V) • ·)
      (h (scaleEquiv s p) ((mem_nondim_prod s Ω tf p).mp hp))

/-- Nondimensionalization equivalence for the first-order hyperbolic system. -/
theorem isFirstOrderSol_nondim_iff (s : NondimScales) (cK cMu tf : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (B U : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5)) :
    IsFirstOrderSol (nondimSpeed s cK) (nondimSpeed s cMu)
        (nondimDomain s Ω) (nondimEndTime s tf) (nondimForce s B) (nondimState s U) ↔
      IsFirstOrderSol cK cMu Ω tf B U := by
  have hL := s.L_pos.ne'; have hT := s.T_pos.ne'; have hV := s.V_pos.ne'
  have h_eq : ∀ p, partialT (nondimState s U) p +
      partialX (fun q ↦ fluxX (nondimSpeed s cK) (nondimSpeed s cMu) (nondimState s U q)) p +
      partialY (fun q ↦ fluxY (nondimSpeed s cK) (nondimSpeed s cMu) (nondimState s U q)) p =
      (s.T / s.V) • (partialT U (scaleEquiv s p) +
        partialX (fun q ↦ fluxX cK cMu (U q)) (scaleEquiv s p) +
        partialY (fun q ↦ fluxY cK cMu (U q)) (scaleEquiv s p)) := fun p ↦ by
    have ht : partialT (nondimState s U) p = (s.T / s.V) • partialT U (scaleEquiv s p) := by
      have h := (partial_const_smul_scale s s.V⁻¹ U p).2.2
      change partialT (nondimState s U) p = _ at h
      rw [h, show s.V⁻¹ * s.T = s.T / s.V by ring]
    have hfx : (fun q ↦ fluxX (nondimSpeed s cK) (nondimSpeed s cMu) (nondimState s U q)) =
        fun q ↦ (s.T / (s.V * s.L)) • fluxX cK cMu (U (scaleEquiv s q)) := by
      funext q; ext k; fin_cases k <;>
        simp only [fluxX_apply, nondimState_apply, nondimSpeed_def, scaleEquiv_apply,
          PiLp.smul_apply, smul_eq_mul] <;> field_simp
    have hfy : (fun q ↦ fluxY (nondimSpeed s cK) (nondimSpeed s cMu) (nondimState s U q)) =
        fun q ↦ (s.T / (s.V * s.L)) • fluxY cK cMu (U (scaleEquiv s q)) := by
      funext q; ext k; fin_cases k <;>
        simp only [fluxY_apply, nondimState_apply, nondimSpeed_def, scaleEquiv_apply,
          PiLp.smul_apply, smul_eq_mul] <;> field_simp
    have hdx := (partial_const_smul_scale s (s.T / (s.V * s.L)) (fun q ↦ fluxX cK cMu (U q)) p).1
    have hdy :=
      (partial_const_smul_scale s (s.T / (s.V * s.L)) (fun q ↦ fluxY cK cMu (U q)) p).2.1
    rw [← hfx] at hdx; rw [← hfy] at hdy
    rw [ht, hdx, hdy, show (s.T / (s.V * s.L)) * s.L = s.T / s.V by field_simp,
      ← smul_add, ← smul_add]
  constructor
  · intro h q hq
    have hp := h ((scaleEquiv s).symm q)
      ((mem_nondim_prod s Ω tf _).mpr (by simpa [(scaleEquiv s).apply_symm_apply] using hq))
    have hB : nondimForce s B ((scaleEquiv s).symm q) = (s.T / s.V) • B q := by
      rw [nondimForce_def]
      change (s.T / s.V) • B (scaleEquiv s ((scaleEquiv s).symm q)) = (s.T / s.V) • B q
      rw [(scaleEquiv s).apply_symm_apply]
    rw [h_eq, (scaleEquiv s).apply_symm_apply, hB] at hp
    simpa [smul_smul, show (s.V / s.T) * (s.T / s.V) = 1 by field_simp] using
      congrArg ((s.V / s.T) • ·) hp
  · intro h p hp; rw [h_eq]
    simpa [nondimForce_def, scaleEquiv_apply] using congrArg ((s.T / s.V) • ·)
      (h (scaleEquiv s p) ((mem_nondim_prod s Ω tf p).mp hp))

end Nondimensionalization

/-! ### 6. Non-Vacuity Witness -/

/-- Non-vacuity witness: explicit smooth non-zero polynomial displacement
`u(x, t) = (x₀² + t²) e_x` solving both `IsElastodynamicsSol` and `IsFirstOrderSol` with
`hyperbolicOfDisp ≠ 0` and `cauchyStress ≠ 0`. -/
theorem exists_nonzero_elastodynamics_and_firstOrder_witness :
    ∃ (u b : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 2 u ∧ IsElastodynamicsSol 1 1 Set.univ 1 b u ∧
        IsFirstOrderSol 1 1 Set.univ 1 (fun p ↦ forcingVec (b p)) (hyperbolicOfDisp 1 1 u) ∧
        hyperbolicOfDisp 1 1 u (dirSpaceX, (1 / 2 : ℝ)) ≠ 0 ∧
        cauchyStress 1 1 u (dirSpaceX, (1 / 2 : ℝ)) ≠ 0 := by
  let u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ (p.1 0 ^ 2 + p.2 ^ 2) • dirSpaceX
  let b : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ (-2 : ℝ) • dirSpaceX
  have hu_cd : ContDiff ℝ 2 u :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst).pow 2).add
      (contDiff_snd.pow 2)).smul contDiff_const
  have hcomp0 : ∀ p, HasFDerivAt (fun q ↦ u q 0)
      ((2 * p.1 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) ∘L
        ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) +
        (2 * p.2) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) p := fun p ↦ by
    have heq : (fun q ↦ u q 0) = fun q ↦ q.1 0 * q.1 0 + q.2 * q.2 := by funext q; simp [u, sq]
    rw [heq]
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp p hasFDerivAt_fst
    have h1 := h0.fun_mul h0
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).fun_mul (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    simpa [two_smul, two_mul, add_smul] using h1.fun_add h2
  have hcomp1 : ∀ q, u q 1 = 0 := fun q ↦ by simp [u]
  have hx0 : ∀ q, partialX (fun r ↦ u r 0) q = 2 * q.1 0 := fun q ↦ by
    rw [partialX_apply, (hcomp0 q).fderiv]; simp [dirSpaceX_apply]
  have hy0 : ∀ q, partialY (fun r ↦ u r 0) q = 0 := fun q ↦ by
    rw [partialY_apply, (hcomp0 q).fderiv]; simp [dirSpaceY_apply]
  have ht0 : ∀ q, partialT (fun r ↦ u r 0) q = 2 * q.2 := fun q ↦ by
    rw [partialT_apply, (hcomp0 q).fderiv]; simp
  have hx1 : ∀ q, partialX (fun r ↦ u r 1) q = 0 := fun q ↦ by
    simp [partialX_apply, hcomp1]
  have hy1 : ∀ q, partialY (fun r ↦ u r 1) q = 0 := fun q ↦ by
    simp [partialY_apply, hcomp1]
  have hsol : IsElastodynamicsSol 1 1 Set.univ 1 b u := by
    intro p _
    have hpt_u : partialT u = fun q ↦ (2 * q.2) • dirSpaceX := by
      funext q; ext i
      rw [← partialT_proj i ((hu_cd.differentiable (by norm_num)) q)]
      rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) i with rfl | rfl
      · rw [ht0 q]; simp
      · simp [hcomp1]
    have hpt2 : partialT (partialT u) p = (2 : ℝ) • dirSpaceX := by
      rw [hpt_u]
      have h2t : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (2 * q.2) • dirSpaceX)
          (((2 : ℝ) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).smulRight dirSpaceX)
          p := by
        simpa [smul_smul] using ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul 2).smul_const
          dirSpaceX
      rw [partialT_apply, h2t.fderiv]; ext i; fin_cases i <;> simp
    have hdiv : stressDiv 1 1 u p = (4 : ℝ) • dirSpaceX := by
      have h00 : (fun q ↦ cauchyStress 1 1 u q 0 0) = fun q ↦ 4 * q.1 0 := by
        funext q; rw [cauchyStress_00, hx0 q, hy1 q]; ring
      have h01 : (fun q ↦ cauchyStress 1 1 u q 0 1) = fun _ ↦ 0 := by
        funext q; rw [cauchyStress_01, hx1 q, hy0 q]; ring
      have h10 : (fun q ↦ cauchyStress 1 1 u q 1 0) = fun _ ↦ 0 := by
        funext q; rw [cauchyStress_10, hx1 q, hy0 q]; ring
      have h11 : (fun q ↦ cauchyStress 1 1 u q 1 1) = fun _ ↦ 0 := by
        funext q; rw [cauchyStress_11, hx0 q, hy1 q]; ring
      have h4x : partialX (fun q ↦ 4 * q.1 0) p = 4 := by
        have hf : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ 4 * q.1 0)
            ((4 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) ∘L
              ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) p :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp p
            hasFDerivAt_fst).const_mul 4
        rw [partialX_apply, hf.fderiv]; simp
      ext i; rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) i with rfl | rfl
      · rw [stressDiv_apply, h00, h01, h4x]; simp
      · rw [stressDiv_apply, h10, h11]; simp
    rw [hpt2, hdiv]; ext i; (fin_cases i <;> simp [b]); norm_num
  refine ⟨u, b, hu_cd, hsol, isFirstOrderSol_hyperbolicOfDisp isOpen_univ hu_cd.contDiffOn hsol,
    ?_, ?_⟩
  · intro h0
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 0) h0
    rw [hyperbolicOfDisp_apply, ht0] at hval; norm_num at hval
  · intro h0
    have hval := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    rw [cauchyStress_00, hx0, hy1] at hval; simp at hval

end Papers.arxiv_2408_01081.Elastodynamics

end
