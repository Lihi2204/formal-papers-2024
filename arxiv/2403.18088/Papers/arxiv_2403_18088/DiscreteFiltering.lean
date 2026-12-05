module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syver Døving Agdestein, Benjamin Sanderse,
   "Discretize first, filter next: learning divergence-consistent closure models for large-eddy
   simulation", arXiv:2403.18088, https://arxiv.org/abs/2403.18088, DOI:
   https://doi.org/10.1016/j.jcp.2024.113577. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18088.StaggeredGrid

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Filtering and Divergence-Consistency on Staggered Grids

Fine-to-coarse filtering on periodic staggered Cartesian finite-volume grids,
divergence-consistency, nested coarsening on non-uniform and uniform grids, the face-averaging
velocity filter $\Phi^{\mathrm{FA}}$ paired with the volume-averaging pressure filter $\Psi$,
weight sharpness and failure of divergence-consistency for the volume-averaging filter
$\Phi^{\mathrm{VA}}$, and the direct differential-algebraic discretize-then-filter commutator
decomposition of Syver Døving Agdestein and Benjamin Sanderse, *Discretize first, filter next:
learning divergence-consistent closure models for large-eddy simulation* (`arXiv:2403.18088v2`).

## Main declarations

- **Divergence-consistency**: `IsDivergenceConsistent`, `isDivergenceConsistent_iff`,
  `isDivergenceConsistent_id`, `isDivergenceConsistent_comp`,
  `isDivergenceConsistent_of_divOp_comp_eq`, `isDivergenceConsistent_of_exists_pressureFilter`,
  `divOp_filter_proj_eq_zero`, `divOp_comp_filter_proj_eq_zero`,
  `isDivergenceConsistent_proj_comp`.
- **Nested coarsening**: `GridCoarsening`, `GridCoarsening.coarseSize_le_size`,
  `GridCoarsening.fineAxisIdx`, `GridCoarsening.axisEquiv`, `GridCoarsening.sum_fineAxisIdx_diff`,
  `GridCoarsening.coarseGrid`, `GridCoarsening.SubcellOffset`, `GridCoarsening.subcellIdx`,
  `GridCoarsening.subcellEquiv`, `GridCoarsening.FaceOffset`, `GridCoarsening.faceCellIdx`,
  `GridCoarsening.subcellEquivProdFace`, `GridCoarsening.coarseGrid_cellVol_eq_sum`,
  `GridCoarsening.coarseGrid_faceArea_eq_sum`, `uniformGridCoarsening`.
- **Face- and volume-averaging filters**: `GridCoarsening.faceWeight`,
  `GridCoarsening.faceWeight_shift`, `GridCoarsening.sum_faceWeight`, `uniform_faceWeight`,
  `GridCoarsening.volWeight`, `GridCoarsening.sum_volWeight`, `uniform_volWeight`,
  `GridCoarsening.faceAvgFilter`, `GridCoarsening.faceAvgFilter_const`,
  `GridCoarsening.pressureVolFilter`, `GridCoarsening.pressureVolFilter_const`,
  `GridCoarsening.divOp_faceAvgFilter_eq_pressureVolFilter_divOp`,
  `GridCoarsening.divOp_comp_faceAvgFilter_eq`,
  `GridCoarsening.isDivergenceConsistent_faceAvgFilter`,
  `uniform2D_threeByThree_faceAvgFilter_apply`, `uniform2D_threeByThree_divOp_faceAvgFilter`,
  `uniformGridCoarsening2D_threeByThree_divOp_faceAvgFilter`.
- **Sharpness & volume-averaging**: `GridCoarsening.weightedFaceFilter`,
  `GridCoarsening.VolAvgOffset`, `GridCoarsening.volAvgCellIdx`, `GridCoarsening.volAvgFilter`,
  `GridCoarsening.volAvgFilter_const`, `uniform2D_fourByFour_volAvg_stencil`, `streamVel2D`,
  `divOp_streamVel2D_eq_zero`, `coarsening2D6to2`, `faceWeights3Filter`, `gaussWeights3`,
  `isDivergenceConsistent_faceWeights3_eq`, `exists_divOp_eq_zero_gaussFaceFilter_ne_zero`,
  `not_isDivergenceConsistent_gaussFaceFilter`, `exists_divOp_eq_zero_volAvgFilter_ne_zero`,
  `not_isDivergenceConsistent_volAvgFilter`.
- **Direct DAE commutators & examples**: `divCommutator`, `unprojectedMomentumCommutator`,
  `pressureGradCommutator`, `projectedMomentumCommutator`, `divOp_filter_eq_divCommutator`,
  `divCommutator_faceAvgFilter_pressureVolFilter`, `filter_momentum_dae_decomposition`,
  `hasDerivAt_filter_momentum_dae`, `divOp_projectedMomentumCommutator_eq_zero`,
  `pressureGradCommutator_faceAvgFilter_ne_zero`, `coarsening3D6to2`, `nonuniformGrid2D4`,
  `coarseningNonuniform2D4to2`, `nonuniformGrid2D4_coarseGrid_cellWidth_ne`,
  `nonuniformGrid2D4_faceWeight_ne`, `isDivergenceConsistent_faceAvgFilter_2D6to2`,
  `isDivergenceConsistent_faceAvgFilter_3D6to2`,
  `isDivergenceConsistent_faceAvgFilter_nonuniform2D4to2`.

## Source correspondence

- Section 3.1–3.3 (`\label{sec:filter}`, `\label{eq:commutator_error}`, `\label{eq:ubar_divfree}`,
  `\label{eq:DPhiP}`, `\label{fig:twofilters}`, `\label{tab:compatibility}`):
  `IsDivergenceConsistent`, `divOp_filter_proj_eq_zero`, `isDivergenceConsistent_proj_comp`,
  `GridCoarsening.faceAvgFilter`, `GridCoarsening.isDivergenceConsistent_faceAvgFilter`,
  `GridCoarsening.volAvgFilter`, `not_isDivergenceConsistent_volAvgFilter`,
  `projectedMomentumCommutator`, `divOp_projectedMomentumCommutator_eq_zero`.
- Appendix C.1 (`\label{sec:divfree_simple}`): `uniform2D_threeByThree_faceAvgFilter_apply`,
  `uniform2D_threeByThree_divOp_faceAvgFilter`,
  `uniformGridCoarsening2D_threeByThree_divOp_faceAvgFilter`.
- Appendix C.2 (`\label{sec:divfree}`, `\label{eq:divfreefilter}`): `GridCoarsening`,
  `GridCoarsening.coarseGrid`, `GridCoarsening.faceWeight`, `GridCoarsening.pressureVolFilter`,
  `GridCoarsening.divOp_faceAvgFilter_eq_pressureVolFilter_divOp`,
  `isDivergenceConsistent_faceWeights3_eq`, `not_isDivergenceConsistent_gaussFaceFilter`.
- Appendix D (`\label{sec:discretize_filter}`): `divCommutator`,
  `unprojectedMomentumCommutator`, `pressureGradCommutator`, `divOp_filter_eq_divCommutator`,
  `filter_momentum_dae_decomposition`, `hasDerivAt_filter_momentum_dae`,
  `pressureGradCommutator_faceAvgFilter_ne_zero`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2403_18088
open scoped BigOperators

private lemma fin_two_cases (α : Fin 2) : α = 0 ∨ α = 1 := by fin_cases α <;> simp

/-! ### Divergence-consistent velocity filters -/

section DivergenceConsistent

/-- A linear velocity filter $\Phi$ is *divergence-consistent* if $D u = 0$ implies
$\bar{D} (\Phi u) = 0$. -/
def IsDivergenceConsistent {d : ℕ} (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField) : Prop :=
  ∀ u : G.VelocityField, G.divOp u = 0 → G_bar.divOp (Φ u) = 0
lemma isDivergenceConsistent_def {d : ℕ} (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField) :
    IsDivergenceConsistent G_bar G Φ ↔
      ∀ u : G.VelocityField, G.divOp u = 0 → G_bar.divOp (Φ u) = 0 := Iff.rfl
@[simp, grind =] lemma isDivergenceConsistent_iff {d : ℕ} (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField) :
    IsDivergenceConsistent G_bar G Φ ↔
      ∀ u : G.VelocityField, G.divOp u = 0 → G_bar.divOp (Φ u) = 0 := Iff.rfl

/-- The identity filter on any staggered grid is divergence-consistent. -/
lemma isDivergenceConsistent_id {d : ℕ} (G : StaggeredGrid d) :
    IsDivergenceConsistent G G (LinearMap.id : G.VelocityField →ₗ[ℝ] G.VelocityField) :=
  fun _ hdiv ↦ hdiv

/-- Composition of divergence-consistent filters across three grids is divergence-consistent. -/
lemma isDivergenceConsistent_comp {d : ℕ} {G_bar G_mid G : StaggeredGrid d}
    {Φ₂ : G_mid.VelocityField →ₗ[ℝ] G_bar.VelocityField}
    {Φ₁ : G.VelocityField →ₗ[ℝ] G_mid.VelocityField}
    (h₂ : IsDivergenceConsistent G_bar G_mid Φ₂) (h₁ : IsDivergenceConsistent G_mid G Φ₁) :
    IsDivergenceConsistent G_bar G (Φ₂.comp Φ₁) := fun u hdiv ↦ h₂ (Φ₁ u) (h₁ u hdiv)

/-- Any velocity filter $\Phi$ intertwined with a pressure filter $\Psi$ via
$\bar{D} \circ \Phi = \Psi \circ D$ is divergence-consistent. -/
lemma isDivergenceConsistent_of_divOp_comp_eq {d : ℕ} {G_bar G : StaggeredGrid d}
    {Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField}
    (Ψ : G.PressureField →ₗ[ℝ] G_bar.PressureField)
    (hinter : G_bar.divOp.comp Φ = Ψ.comp G.divOp) : IsDivergenceConsistent G_bar G Φ := by
  intro u hdiv; have h := DFunLike.congr_fun hinter u
  simp only [LinearMap.comp_apply] at h; rw [h, hdiv, map_zero]

/-- If there exists a linear pressure filter $\Psi$ intertwining the coarse and fine discrete
divergence operators ($\bar{D} \circ \Phi = \Psi \circ D$), then $\Phi$ is
divergence-consistent. -/
theorem isDivergenceConsistent_of_exists_pressureFilter {d : ℕ} {G_bar G : StaggeredGrid d}
    {Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField}
    (h : ∃ Ψ : G.PressureField →ₗ[ℝ] G_bar.PressureField,
      G_bar.divOp.comp Φ = Ψ.comp G.divOp) : IsDivergenceConsistent G_bar G Φ :=
  let ⟨Ψ, hΨ⟩ := h; isDivergenceConsistent_of_divOp_comp_eq Ψ hΨ

/-- For a divergence-consistent filter $\Phi$ and any fine-grid operator $P$ with $D(P u) = 0$,
$\bar{D}(\Phi(P u)) = 0$ identically. -/
theorem divOp_filter_proj_eq_zero {d : ℕ} {G_bar G : StaggeredGrid d}
    {Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField} (hΦ : IsDivergenceConsistent G_bar G Φ)
    (P : G.VelocityField → G.VelocityField) (hP : ∀ u, G.divOp (P u) = 0)
    (u : G.VelocityField) : G_bar.divOp (Φ (P u)) = 0 := hΦ (P u) (hP u)

/-- Linear operator identity $\bar{D} \circ \Phi \circ P = 0$ when $\Phi$ is divergence-consistent
and $D \circ P = 0$. -/
theorem divOp_comp_filter_proj_eq_zero {d : ℕ} {G_bar G : StaggeredGrid d}
    {Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField} (hΦ : IsDivergenceConsistent G_bar G Φ)
    (P : G.VelocityField →ₗ[ℝ] G.VelocityField) (hP : G.divOp.comp P = 0) :
    G_bar.divOp.comp (Φ.comp P) = 0 :=
  LinearMap.ext fun u ↦ divOp_filter_proj_eq_zero hΦ P (fun v ↦ DFunLike.congr_fun hP v) u

/-- Post-composing any velocity filter $\Phi$ with a coarse-grid divergence-free projector
$\bar{P}$ ($\bar{D} \circ \bar{P} = 0$) yields a divergence-consistent filter. -/
theorem isDivergenceConsistent_proj_comp {d : ℕ} {G_bar G : StaggeredGrid d}
    (P_bar : G_bar.VelocityField →ₗ[ℝ] G_bar.VelocityField) (hP : G_bar.divOp.comp P_bar = 0)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField) :
    IsDivergenceConsistent G_bar G (P_bar.comp Φ) := fun u _ ↦ DFunLike.congr_fun hP (Φ u)

end DivergenceConsistent

/-! ### Nested staggered grid coarsening -/

/-- Structured periodic fine-to-coarse staggered grid coarsening merging `ratio α` contiguous fine
volumes per coarse volume along each axis `α`, allowing arbitrary positive fine cell widths. -/
@[ext]
structure GridCoarsening {d : ℕ} (G : StaggeredGrid d) where
  /-- Number of coarse volumes along each coordinate axis. -/
  coarseSize : Fin d → ℕ
  /-- Positive coarse resolution along every axis. -/
  coarseSize_pos : ∀ α : Fin d, 0 < coarseSize α
  /-- Number of fine volumes merged per coarse volume along axis `α`. -/
  ratio : Fin d → ℕ
  /-- Positive coarsening ratio along every axis. -/
  ratio_pos : ∀ α : Fin d, 0 < ratio α
  /-- Fine grid size factors as `ratio α * coarseSize α`. -/
  size_eq : ∀ α : Fin d, G.size α = ratio α * coarseSize α

namespace GridCoarsening

section CoarseningGeometry

variable {d : ℕ} {G : StaggeredGrid d} (C : GridCoarsening G)

/-- Every coarse axis resolution $\bar{N}_\alpha$ is strictly positive. -/
instance instNeZeroCoarseSize (α : Fin d) : NeZero (C.coarseSize α) := ⟨(C.coarseSize_pos α).ne'⟩
/-- Every per-axis coarsening ratio is strictly positive. -/
instance instNeZeroRatio (α : Fin d) : NeZero (C.ratio α) := ⟨(C.ratio_pos α).ne'⟩

/-- Every coarse axis size satisfies $\bar{N}_\alpha \le N_\alpha$. -/
theorem coarseSize_le_size (α : Fin d) : C.coarseSize α ≤ G.size α := by
  rw [C.size_eq α]; exact Nat.le_mul_of_pos_left (C.coarseSize α) (C.ratio_pos α)

/-- First subcell offset `0` along axis `α`. -/
def firstIdx (α : Fin d) : Fin (C.ratio α) := ⟨0, C.ratio_pos α⟩
/-- Last (rightmost) subcell offset `ratio α - 1` along axis `α`. -/
def lastIdx (α : Fin d) : Fin (C.ratio α) :=
  ⟨C.ratio α - 1, Nat.sub_lt (C.ratio_pos α) Nat.zero_lt_one⟩
@[simp, grind =] lemma firstIdx_val (α : Fin d) : (C.firstIdx α).val = 0 := rfl
@[simp, grind =] lemma lastIdx_val (α : Fin d) : (C.lastIdx α).val = C.ratio α - 1 := rfl

/-- Periodic fine-grid coordinate along axis `α` for coarse index `j` and offset `k`. -/
def fineAxisIdx (α : Fin d) (j : ZMod (C.coarseSize α)) (k : Fin (C.ratio α)) :
    ZMod (G.size α) := ((C.ratio α * ZMod.val j + k.val : ℕ) : ZMod (G.size α))
lemma fineAxisIdx_def (α : Fin d) (j : ZMod (C.coarseSize α)) (k : Fin (C.ratio α)) :
    C.fineAxisIdx α j k = ((C.ratio α * ZMod.val j + k.val : ℕ) : ZMod (G.size α)) := rfl

private lemma fineAxisIdx_nat_lt (α : Fin d) (j : ZMod (C.coarseSize α))
    (k : Fin (C.ratio α)) : C.ratio α * ZMod.val j + k.val < G.size α := by
  have hj := ZMod.val_lt j; have hk := k.isLt
  have h1 : C.ratio α * ZMod.val j + k.val < C.ratio α * (ZMod.val j + 1) := by
    calc C.ratio α * ZMod.val j + k.val < C.ratio α * ZMod.val j + C.ratio α := by omega
      _ = C.ratio α * (ZMod.val j + 1) := by ring
  rw [C.size_eq α]; exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ hj)

lemma fineAxisIdx_val (α : Fin d) (j : ZMod (C.coarseSize α)) (k : Fin (C.ratio α)) :
    (C.fineAxisIdx α j k).val = C.ratio α * ZMod.val j + k.val := by
  rw [fineAxisIdx, ZMod.val_natCast, Nat.mod_eq_of_lt (C.fineAxisIdx_nat_lt α j k)]

/-- Bijection between `(coarse coordinate, subcell offset)` pairs and fine coordinates along `α`. -/
def axisEquiv (α : Fin d) : ZMod (C.coarseSize α) × Fin (C.ratio α) ≃ ZMod (G.size α) where
  toFun p := C.fineAxisIdx α p.1 p.2
  invFun i :=
    (((ZMod.val i / C.ratio α : ℕ) : ZMod (C.coarseSize α)),
      ⟨ZMod.val i % C.ratio α, Nat.mod_lt _ (C.ratio_pos α)⟩)
  left_inv p := by
    ext
    · dsimp; rw [C.fineAxisIdx_val, Nat.mul_add_div (C.ratio_pos α),
        Nat.div_eq_of_lt p.2.isLt, add_zero, ZMod.natCast_zmod_val]
    · simp [C.fineAxisIdx_val, Nat.mod_eq_of_lt p.2.isLt]
  right_inv i := by
    have hi : ZMod.val i < C.ratio α * C.coarseSize α := by rw [← C.size_eq α]; exact ZMod.val_lt i
    have hval : (((ZMod.val i / C.ratio α : ℕ) : ZMod (C.coarseSize α))).val =
        ZMod.val i / C.ratio α := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hi)]
    change C.fineAxisIdx α (((ZMod.val i / C.ratio α : ℕ) : ZMod (C.coarseSize α)))
      ⟨ZMod.val i % C.ratio α, Nat.mod_lt _ (C.ratio_pos α)⟩ = i
    rw [fineAxisIdx, hval, Nat.div_add_mod, ZMod.natCast_zmod_val]
@[simp, grind =] lemma axisEquiv_apply (α : Fin d) (p : ZMod (C.coarseSize α) × Fin (C.ratio α)) :
    C.axisEquiv α p = C.fineAxisIdx α p.1 p.2 := rfl
@[simp, grind =] lemma axisEquiv_symm_apply (α : Fin d) (i : ZMod (G.size α)) :
    (C.axisEquiv α).symm i =
      (((ZMod.val i / C.ratio α : ℕ) : ZMod (C.coarseSize α)),
        ⟨ZMod.val i % C.ratio α, Nat.mod_lt _ (C.ratio_pos α)⟩) := rfl

lemma fineAxisIdx_firstIdx_sub_one (α : Fin d) (j : ZMod (C.coarseSize α)) :
    C.fineAxisIdx α j (C.firstIdx α) - 1 = C.fineAxisIdx α (j - 1) (C.lastIdx α) := by
  symm; rw [eq_sub_iff_add_eq]; simp only [fineAxisIdx, firstIdx_val, lastIdx_val, add_zero]
  have hr : 1 ≤ C.ratio α := C.ratio_pos α
  by_cases hj : ZMod.val j = 0
  · have hj0 : j = 0 := by rw [← ZMod.natCast_zmod_val j, hj, Nat.cast_zero]
    subst hj0
    have hm1 : (-1 : ZMod (C.coarseSize α)) =
        ((C.coarseSize α - 1 : ℕ) : ZMod (C.coarseSize α)) := by
      rw [Nat.cast_sub (C.coarseSize_pos α), ZMod.natCast_self, zero_sub, Nat.cast_one]
    have hm1_val : (-1 : ZMod (C.coarseSize α)).val = C.coarseSize α - 1 := by
      rw [hm1, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.sub_lt (C.coarseSize_pos α) Nat.zero_lt_one)]
    have hmul : C.ratio α * (C.coarseSize α - 1) + (C.ratio α - 1) + 1 = G.size α := by
      rw [C.size_eq α]; have hcs : 1 ≤ C.coarseSize α := C.coarseSize_pos α; zify [hr, hcs]; ring
    have hcast : (((C.ratio α * (C.coarseSize α - 1) + (C.ratio α - 1) : ℕ) :
        ZMod (G.size α)) + 1) =
        ((C.ratio α * (C.coarseSize α - 1) + (C.ratio α - 1) + 1 : ℕ) : ZMod (G.size α)) := by
      push_cast; ring
    rw [zero_sub, hm1_val, hcast, hmul, ZMod.natCast_self, ZMod.val_zero, mul_zero, Nat.cast_zero]
  · have hpos : 0 < ZMod.val j := Nat.pos_of_ne_zero hj
    have hlt : 1 < C.coarseSize α := by have := ZMod.val_lt j; omega
    have h1 : (1 : ZMod (C.coarseSize α)).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have hjm1 : ZMod.val (j - 1) = ZMod.val j - 1 := by rw [ZMod.val_sub (by omega), h1]
    have hnat : C.ratio α * (ZMod.val j - 1) + (C.ratio α - 1) + 1 = C.ratio α * ZMod.val j := by
      zify [hr, hpos]; ring
    have hcast : (((C.ratio α * (ZMod.val j - 1) + (C.ratio α - 1) : ℕ) :
        ZMod (G.size α)) + 1) =
        ((C.ratio α * (ZMod.val j - 1) + (C.ratio α - 1) + 1 : ℕ) : ZMod (G.size α)) := by
      push_cast; ring
    rw [hjm1, hcast, hnat]

/-- Exact 1D telescoping identity along axis `α` over the `ratio α` subcells in coarse cell `j`. -/
theorem sum_fineAxisIdx_diff (α : Fin d) (j : ZMod (C.coarseSize α))
    (f : ZMod (G.size α) → ℝ) :
    (∑ k : Fin (C.ratio α), (f (C.fineAxisIdx α j k) - f (C.fineAxisIdx α j k - 1))) =
      f (C.fineAxisIdx α j (C.lastIdx α)) - f (C.fineAxisIdx α (j - 1) (C.lastIdx α)) := by
  let F : ℕ → ℝ := fun m ↦ f (((C.ratio α * ZMod.val j + m : ℕ) : ZMod (G.size α)) - 1)
  have hstep : ∀ k : ℕ,
      f ((C.ratio α * ZMod.val j + k : ℕ) : ZMod (G.size α)) -
        f (((C.ratio α * ZMod.val j + k : ℕ) : ZMod (G.size α)) - 1) = F (k + 1) - F k := by
    intro k
    have hadd : (((C.ratio α * ZMod.val j + (k + 1) : ℕ) : ZMod (G.size α)) - 1) =
        ((C.ratio α * ZMod.val j + k : ℕ) : ZMod (G.size α)) := by push_cast; ring
    simp only [F, hadd]
  have hsum : (∑ k : Fin (C.ratio α), (f (C.fineAxisIdx α j k) - f (C.fineAxisIdx α j k - 1))) =
      ∑ k ∈ Finset.range (C.ratio α), (F (k + 1) - F k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ F (k + 1) - F k) (C.ratio α)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [fineAxisIdx_def, hstep k.val]
  rw [hsum, Finset.sum_range_sub]
  have hF0 : F 0 = f (C.fineAxisIdx α (j - 1) (C.lastIdx α)) := by
    have h0 : ((C.ratio α * ZMod.val j + 0 : ℕ) : ZMod (G.size α)) - 1 =
        C.fineAxisIdx α j (C.firstIdx α) - 1 := rfl
    rw [show F 0 = f (((C.ratio α * ZMod.val j + 0 : ℕ) : ZMod (G.size α)) - 1) from rfl,
      h0, C.fineAxisIdx_firstIdx_sub_one]
  have hFr : F (C.ratio α) = f (C.fineAxisIdx α j (C.lastIdx α)) := by
    have hr : 1 ≤ C.ratio α := C.ratio_pos α
    have heq : ((C.ratio α * ZMod.val j + C.ratio α : ℕ) : ZMod (G.size α)) - 1 =
        C.fineAxisIdx α j (C.lastIdx α) := by
      rw [fineAxisIdx_def, lastIdx_val]
      have hnat : C.ratio α * ZMod.val j + C.ratio α =
          C.ratio α * ZMod.val j + (C.ratio α - 1) + 1 := by omega
      rw [hnat]; push_cast; ring
    exact congrArg f heq
  rw [hF0, hFr]

/-- Induced coarse staggered Cartesian grid merging `ratio α` fine cells along each axis `α`. -/
@[reducible] def coarseGrid : StaggeredGrid d where
  size := C.coarseSize
  size_pos := C.coarseSize_pos
  cellWidth α j := ∑ k : Fin (C.ratio α), G.cellWidth α (C.fineAxisIdx α j k)
  cellWidth_pos α j :=
    Finset.sum_pos (fun k _ ↦ G.cellWidth_pos α (C.fineAxisIdx α j k)) Finset.univ_nonempty
lemma coarseGrid_size : C.coarseGrid.size = C.coarseSize := rfl
lemma coarseGrid_cellWidth (α : Fin d) (j : ZMod (C.coarseGrid.size α)) :
    C.coarseGrid.cellWidth α j = ∑ k : Fin (C.ratio α), G.cellWidth α (C.fineAxisIdx α j k) := rfl

/-- Multi-dimensional subcell offset indexing the fine cells inside each coarse volume. -/
abbrev SubcellOffset : Type := (α : Fin d) → Fin (C.ratio α)

/-- Fine-grid cell multi-index $I \in \mathcal{K}_J$ for coarse cell `J` and offset `sub`. -/
def subcellIdx (J : C.coarseGrid.CellIdx) (sub : C.SubcellOffset) : G.CellIdx :=
  fun α ↦ C.fineAxisIdx α (J α) (sub α)
lemma subcellIdx_def (J : C.coarseGrid.CellIdx) (sub : C.SubcellOffset) :
    C.subcellIdx J sub = fun α ↦ C.fineAxisIdx α (J α) (sub α) := rfl
@[simp, grind =] lemma subcellIdx_apply (J : C.coarseGrid.CellIdx) (sub : C.SubcellOffset)
    (α : Fin d) : C.subcellIdx J sub α = C.fineAxisIdx α (J α) (sub α) := rfl

/-- Bijection between `(coarse cell, subcell offset)` pairs and fine-grid cells. -/
def subcellEquiv : C.coarseGrid.CellIdx × C.SubcellOffset ≃ G.CellIdx where
  toFun p := C.subcellIdx p.1 p.2
  invFun I := (fun α ↦ ((C.axisEquiv α).symm (I α)).1, fun α ↦ ((C.axisEquiv α).symm (I α)).2)
  left_inv p := Prod.ext
    (funext fun α ↦ congrArg Prod.fst ((C.axisEquiv α).left_inv (p.1 α, p.2 α)))
    (funext fun α ↦ congrArg Prod.snd ((C.axisEquiv α).left_inv (p.1 α, p.2 α)))
  right_inv I := by ext α; exact (C.axisEquiv α).apply_symm_apply (I α)
@[simp, grind =] lemma subcellEquiv_apply (p : C.coarseGrid.CellIdx × C.SubcellOffset) :
    C.subcellEquiv p = C.subcellIdx p.1 p.2 := rfl
@[simp, grind =] lemma subcellEquiv_symm_apply (I : G.CellIdx) :
    C.subcellEquiv.symm I =
      (fun α ↦ ((C.axisEquiv α).symm (I α)).1, fun α ↦ ((C.axisEquiv α).symm (I α)).2) := rfl

/-- Transverse subcell offset indexing the fine $\alpha$-faces lying on a coarse $\alpha$-face. -/
abbrev FaceOffset (α : Fin d) : Type := (β : {β : Fin d // β ≠ α}) → Fin (C.ratio β.1)

/-- Fine-grid cell index $I \in \mathcal{F}^\alpha_J$ on the positive $\alpha$-face of `J`. -/
def faceCellIdx (α : Fin d) (J : C.coarseGrid.CellIdx) (τ : C.FaceOffset α) : G.CellIdx :=
  fun β ↦ if h : β = α then h ▸ C.fineAxisIdx α (J α) (C.lastIdx α)
          else C.fineAxisIdx β (J β) (τ ⟨β, h⟩)
lemma faceCellIdx_def (α : Fin d) (J : C.coarseGrid.CellIdx) (τ : C.FaceOffset α) :
    C.faceCellIdx α J τ = fun β ↦ if h : β = α then h ▸ C.fineAxisIdx α (J α) (C.lastIdx α)
      else C.fineAxisIdx β (J β) (τ ⟨β, h⟩) := rfl
@[simp, grind =] lemma faceCellIdx_apply_self (α : Fin d) (J : C.coarseGrid.CellIdx)
    (τ : C.FaceOffset α) : C.faceCellIdx α J τ α = C.fineAxisIdx α (J α) (C.lastIdx α) := by
  simp [faceCellIdx]
@[simp, grind =] lemma faceCellIdx_apply_of_ne {α β : Fin d} (h : β ≠ α)
    (J : C.coarseGrid.CellIdx) (τ : C.FaceOffset α) :
    C.faceCellIdx α J τ β = C.fineAxisIdx β (J β) (τ ⟨β, h⟩) := by simp [faceCellIdx, h]

lemma faceArea_faceCellIdx_shiftNeg (α : Fin d) (J : C.coarseGrid.CellIdx)
    (τ : C.FaceOffset α) :
    G.faceArea α (C.faceCellIdx α (C.coarseGrid.shiftNeg α J) τ) =
      G.faceArea α (C.faceCellIdx α J τ) := by
  rw [G.faceArea_def, G.faceArea_def]
  refine Finset.prod_congr rfl fun β hβ ↦ ?_
  have hβα : β ≠ α := Finset.ne_of_mem_erase hβ
  rw [C.faceCellIdx_apply_of_ne hβα, C.faceCellIdx_apply_of_ne hβα,
    C.coarseGrid.shiftNeg_apply_of_ne hβα]

/-- Equivalence splitting `SubcellOffset` into normal index along `α` and transverse
`FaceOffset α`. -/
def subcellEquivProdFace (α : Fin d) : C.SubcellOffset ≃ Fin (C.ratio α) × C.FaceOffset α where
  toFun sub := (sub α, fun β ↦ sub β.1)
  invFun p β := if h : β = α then h ▸ p.1 else p.2 ⟨β, h⟩
  left_inv sub := by
    ext β; by_cases h : β = α
    · subst h; simp
    · simp [h]
  right_inv p := Prod.ext (by simp) (funext fun β ↦ by simp [β.2])
@[simp, grind =] lemma subcellEquivProdFace_apply (α : Fin d) (sub : C.SubcellOffset) :
    C.subcellEquivProdFace α sub = (sub α, fun (β : {β : Fin d // β ≠ α}) ↦ sub β.1) := rfl
lemma subcellEquivProdFace_symm_apply (α : Fin d) (p : Fin (C.ratio α) × C.FaceOffset α)
    (β : Fin d) :
    (C.subcellEquivProdFace α).symm p β = if h : β = α then h ▸ p.1 else p.2 ⟨β, h⟩ := rfl

/-- Exact coarse control-volume partitioning $|\bar{\Omega}_J| = \sum_{I \in \mathcal{K}_J}
|\Omega_I|$ for arbitrary non-uniform staggered grids. -/
theorem coarseGrid_cellVol_eq_sum (J : C.coarseGrid.CellIdx) :
    C.coarseGrid.cellVol J = ∑ sub : C.SubcellOffset, G.cellVol (C.subcellIdx J sub) := by
  rw [C.coarseGrid.cellVol_def, Fintype.prod_sum]
  exact Finset.sum_congr rfl fun sub _ ↦ (G.cellVol_def _).symm

/-- Exact coarse face-area partitioning $|\bar{\Gamma}^\alpha_J| =
\sum_{I \in \mathcal{F}^\alpha_J} |\Gamma^\alpha_I|$ for arbitrary non-uniform staggered grids. -/
theorem coarseGrid_faceArea_eq_sum (α : Fin d) (J : C.coarseGrid.CellIdx) :
    C.coarseGrid.faceArea α J =
      ∑ τ : C.FaceOffset α, G.faceArea α (C.faceCellIdx α J τ) := by
  rw [C.coarseGrid.faceArea_def,
    Finset.prod_subtype (Finset.univ.erase α) (p := fun β ↦ β ≠ α) (by simp), Fintype.prod_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [G.faceArea_def, Finset.prod_subtype (Finset.univ.erase α) (p := fun β ↦ β ≠ α) (by simp)]
  exact Finset.prod_congr rfl fun β _ ↦ by rw [C.faceCellIdx_apply_of_ne β.2]

end CoarseningGeometry

end GridCoarsening

/-- Canonical grid coarsening of a uniform staggered grid with resolution `r α * m α` into coarse
resolution `m α` with ratios `r α`. -/
def uniformGridCoarsening {d : ℕ} (m : Fin d → ℕ) (hm : ∀ α, 0 < m α)
    (r : Fin d → ℕ) (hr : ∀ α, 0 < r α) (Δ : Fin d → ℝ) (hΔ : ∀ α, 0 < Δ α) :
    GridCoarsening (StaggeredGrid.uniform d (fun α ↦ r α * m α)
      (fun α ↦ Nat.mul_pos (hr α) (hm α)) Δ hΔ) where
  coarseSize := m; coarseSize_pos := hm; ratio := r; ratio_pos := hr; size_eq _ := rfl

lemma uniform_coarseGrid_cellWidth {d : ℕ} {n : Fin d → ℕ} {hn : ∀ α, 0 < n α}
    {Δ : Fin d → ℝ} {hΔ : ∀ α, 0 < Δ α}
    (C : GridCoarsening (StaggeredGrid.uniform d n hn Δ hΔ))
    (α : Fin d) (j : ZMod (C.coarseGrid.size α)) :
    C.coarseGrid.cellWidth α j = (C.ratio α : ℝ) * Δ α := by
  rw [C.coarseGrid_cellWidth]
  simp only [StaggeredGrid.uniform_cellWidth, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

lemma uniform_coarseGrid_cellVol {d : ℕ} {n : Fin d → ℕ} {hn : ∀ α, 0 < n α}
    {Δ : Fin d → ℝ} {hΔ : ∀ α, 0 < Δ α}
    (C : GridCoarsening (StaggeredGrid.uniform d n hn Δ hΔ)) (J : C.coarseGrid.CellIdx) :
    C.coarseGrid.cellVol J = (∏ α : Fin d, (C.ratio α : ℝ)) * ∏ α : Fin d, Δ α := by
  rw [C.coarseGrid.cellVol_def,
    Finset.prod_congr rfl fun α _ ↦ uniform_coarseGrid_cellWidth C α (J α),
    Finset.prod_mul_distrib]

lemma uniform_coarseGrid_faceArea {d : ℕ} {n : Fin d → ℕ} {hn : ∀ α, 0 < n α}
    {Δ : Fin d → ℝ} {hΔ : ∀ α, 0 < Δ α}
    (C : GridCoarsening (StaggeredGrid.uniform d n hn Δ hΔ))
    (α : Fin d) (J : C.coarseGrid.CellIdx) :
    C.coarseGrid.faceArea α J =
      (∏ β ∈ Finset.univ.erase α, (C.ratio β : ℝ)) * ∏ β ∈ Finset.univ.erase α, Δ β := by
  rw [C.coarseGrid.faceArea_def,
    Finset.prod_congr rfl fun β _ ↦ uniform_coarseGrid_cellWidth C β (J β),
    Finset.prod_mul_distrib]

/-! ### Face-averaging velocity filter and volume-averaging pressure filter -/

namespace GridCoarsening

section FaceAndPressureFilters

variable {d : ℕ} {G : StaggeredGrid d} (C : GridCoarsening G)

/-- Face-area weight $\rho^\alpha_{J, I} = |\Gamma^\alpha_I| / |\bar{\Gamma}^\alpha_J|$. -/
def faceWeight (α : Fin d) (J : C.coarseGrid.CellIdx) (I : G.CellIdx) : ℝ :=
  G.faceArea α I / C.coarseGrid.faceArea α J
lemma faceWeight_def (α : Fin d) (J : C.coarseGrid.CellIdx) (I : G.CellIdx) :
    C.faceWeight α J I = G.faceArea α I / C.coarseGrid.faceArea α J := rfl
lemma faceWeight_pos (α : Fin d) (J : C.coarseGrid.CellIdx) (I : G.CellIdx) :
    0 < C.faceWeight α J I := div_pos (G.faceArea_pos α I) (C.coarseGrid.faceArea_pos α J)
lemma faceWeight_ne_zero (α : Fin d) (J : C.coarseGrid.CellIdx) (I : G.CellIdx) :
    C.faceWeight α J I ≠ 0 := (C.faceWeight_pos α J I).ne'

/-- Independence of $\rho^\alpha_{J, I}$ from the normal indices $J_\alpha$ and $I_\alpha$. -/
@[simp, grind =]
theorem faceWeight_shift (α : Fin d) (m n : ℤ) (J : C.coarseGrid.CellIdx) (I : G.CellIdx) :
    C.faceWeight α (C.coarseGrid.shift α m J) (G.shift α n I) = C.faceWeight α J I := by
  rw [faceWeight_def, faceWeight_def, G.faceArea_shift_same, C.coarseGrid.faceArea_shift_same]

/-- Face-area weights on each coarse $\alpha$-face sum to $1$. -/
theorem sum_faceWeight (α : Fin d) (J : C.coarseGrid.CellIdx) :
    (∑ τ : C.FaceOffset α, C.faceWeight α J (C.faceCellIdx α J τ)) = 1 := by
  simp only [faceWeight_def, ← Finset.sum_div, ← C.coarseGrid_faceArea_eq_sum]
  exact div_self (C.coarseGrid.faceArea_ne_zero α J)

/-- Volume weight $|\Omega_I| / |\bar{\Omega}_J|$ entering the pressure filter $\Psi$. -/
def volWeight (J : C.coarseGrid.CellIdx) (I : G.CellIdx) : ℝ :=
  G.cellVol I / C.coarseGrid.cellVol J
lemma volWeight_def (J : C.coarseGrid.CellIdx) (I : G.CellIdx) :
    C.volWeight J I = G.cellVol I / C.coarseGrid.cellVol J := rfl
lemma volWeight_pos (J : C.coarseGrid.CellIdx) (I : G.CellIdx) : 0 < C.volWeight J I :=
  div_pos (G.cellVol_pos I) (C.coarseGrid.cellVol_pos J)
lemma volWeight_ne_zero (J : C.coarseGrid.CellIdx) (I : G.CellIdx) : C.volWeight J I ≠ 0 :=
  (C.volWeight_pos J I).ne'

/-- Volume weights inside each coarse pressure cell sum to $1$. -/
theorem sum_volWeight (J : C.coarseGrid.CellIdx) :
    (∑ sub : C.SubcellOffset, C.volWeight J (C.subcellIdx J sub)) = 1 := by
  simp only [volWeight_def, ← Finset.sum_div, ← C.coarseGrid_cellVol_eq_sum]
  exact div_self (C.coarseGrid.cellVol_ne_zero J)

/-- Discrete face-averaging velocity filter $\Phi^{\mathrm{FA}}$ mapping fine velocities to coarse
velocities via face-area-weighted averages over the coarse volume faces. -/
def faceAvgFilter : G.VelocityField →ₗ[ℝ] C.coarseGrid.VelocityField where
  toFun u α J :=
    ∑ τ : C.FaceOffset α, C.faceWeight α J (C.faceCellIdx α J τ) * u α (C.faceCellIdx α J τ)
  map_add' u v := by ext α J; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext α J; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] lemma faceAvgFilter_apply (u : G.VelocityField) (α : Fin d)
    (J : C.coarseGrid.CellIdx) :
    C.faceAvgFilter u α J =
      ∑ τ : C.FaceOffset α, C.faceWeight α J (C.faceCellIdx α J τ) * u α (C.faceCellIdx α J τ) :=
  rfl

/-- Constant velocity fields are preserved by $\Phi^{\mathrm{FA}}$. -/
theorem faceAvgFilter_const (c : Fin d → ℝ) :
    C.faceAvgFilter (fun α _ ↦ c α) = fun α _ ↦ c α := by
  ext α J; rw [faceAvgFilter_apply, ← Finset.sum_mul, C.sum_faceWeight, one_mul]

/-- Volume-averaging pressure filter $\Psi$ mapping fine pressures to coarse pressures via
control-volume-weighted averages:
$(\Psi p)_J = \sum_{I \in \mathcal{K}_J} (|\Omega_I| / |\bar{\Omega}_J|) p_I$. -/
def pressureVolFilter : G.PressureField →ₗ[ℝ] C.coarseGrid.PressureField where
  toFun p J :=
    ∑ sub : C.SubcellOffset, C.volWeight J (C.subcellIdx J sub) * p (C.subcellIdx J sub)
  map_add' p q := by ext J; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c p := by
    ext J; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] lemma pressureVolFilter_apply (p : G.PressureField) (J : C.coarseGrid.CellIdx) :
    C.pressureVolFilter p J =
      ∑ sub : C.SubcellOffset, C.volWeight J (C.subcellIdx J sub) * p (C.subcellIdx J sub) :=
  rfl

/-- Constant pressure fields are preserved by $\Psi$. -/
theorem pressureVolFilter_const (c : ℝ) : C.pressureVolFilter (fun _ ↦ c) = fun _ ↦ c := by
  ext J; rw [pressureVolFilter_apply, ← Finset.sum_mul, C.sum_volWeight, one_mul]

/-- Exact intertwining theorem $\bar{D}(\Phi^{\mathrm{FA}} u) = \Psi(D u)$ on arbitrary
non-uniform or uniform nested staggered grids. -/
theorem divOp_faceAvgFilter_eq_pressureVolFilter_divOp (u : G.VelocityField) :
    C.coarseGrid.divOp (C.faceAvgFilter u) = C.pressureVolFilter (G.divOp u) := by
  ext J; have hvol_ne := C.coarseGrid.cellVol_ne_zero J
  refine mul_left_cancel₀ hvol_ne ?_; rw [C.coarseGrid.cellVol_mul_divOp]
  have hflux : ∀ α : Fin d,
      C.coarseGrid.faceArea α J *
        (C.faceAvgFilter u α J - C.faceAvgFilter u α (C.coarseGrid.shiftNeg α J)) =
      ∑ sub : C.SubcellOffset, G.faceArea α (C.subcellIdx J sub) *
        (u α (C.subcellIdx J sub) - u α (G.shiftNeg α (C.subcellIdx J sub))) := by
    intro α; have hfa_ne := C.coarseGrid.faceArea_ne_zero α J
    have hmul_pos : C.coarseGrid.faceArea α J * C.faceAvgFilter u α J =
        ∑ τ : C.FaceOffset α, G.faceArea α (C.faceCellIdx α J τ) * u α (C.faceCellIdx α J τ) := by
      rw [faceAvgFilter_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ ↦ by rw [faceWeight_def]; field_simp [hfa_ne]
    have hmul_neg :
        C.coarseGrid.faceArea α J * C.faceAvgFilter u α (C.coarseGrid.shiftNeg α J) =
        ∑ τ : C.FaceOffset α, G.faceArea α (C.faceCellIdx α J τ) *
          u α (C.faceCellIdx α (C.coarseGrid.shiftNeg α J) τ) := by
      rw [faceAvgFilter_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [faceWeight_def, C.coarseGrid.faceArea_shiftNeg_same, C.faceArea_faceCellIdx_shiftNeg]
      field_simp [hfa_ne]
    rw [mul_sub, hmul_pos, hmul_neg, ← Finset.sum_sub_distrib]
    have htel : ∀ τ : C.FaceOffset α,
        G.faceArea α (C.faceCellIdx α J τ) *
            (u α (C.faceCellIdx α J τ) - u α (C.faceCellIdx α (C.coarseGrid.shiftNeg α J) τ)) =
          ∑ k : Fin (C.ratio α),
            G.faceArea α (C.subcellIdx J ((C.subcellEquivProdFace α).symm (k, τ))) *
              (u α (C.subcellIdx J ((C.subcellEquivProdFace α).symm (k, τ))) -
                u α (G.shiftNeg α (C.subcellIdx J ((C.subcellEquivProdFace α).symm (k, τ))))) := by
      intro τ; let base := C.faceCellIdx α J τ
      let f : ZMod (G.size α) → ℝ := fun z ↦ u α (Function.update base α z)
      have hpos : Function.update base α (C.fineAxisIdx α (J α) (C.lastIdx α)) =
          C.faceCellIdx α J τ := by
        ext β; by_cases h : β = α
        · subst h; simp [base]
        · rw [Function.update_of_ne h]
      have hneg : Function.update base α (C.fineAxisIdx α (J α - 1) (C.lastIdx α)) =
          C.faceCellIdx α (C.coarseGrid.shiftNeg α J) τ := by
        ext β; by_cases h : β = α
        · subst h; simp
        · dsimp only [base]; rw [Function.update_of_ne h, C.faceCellIdx_apply_of_ne h,
            C.faceCellIdx_apply_of_ne h, C.coarseGrid.shiftNeg_apply_of_ne h]
      have hsub : ∀ k : Fin (C.ratio α),
          C.subcellIdx J ((C.subcellEquivProdFace α).symm (k, τ)) =
            Function.update base α (C.fineAxisIdx α (J α) k) := fun k ↦ by
        ext β; by_cases h : β = α
        · subst h; simp [subcellEquivProdFace_symm_apply]
        · dsimp only [base]; rw [Function.update_of_ne h, C.subcellIdx_apply]
          simp [subcellEquivProdFace_symm_apply, h]
      have hfa_eq : ∀ k : Fin (C.ratio α),
          G.faceArea α (C.subcellIdx J ((C.subcellEquivProdFace α).symm (k, τ))) =
            G.faceArea α base := fun k ↦ by
        rw [G.faceArea_def, G.faceArea_def]
        exact Finset.prod_congr rfl fun β hβ ↦ by
          rw [hsub k, Function.update_of_ne (Finset.ne_of_mem_erase hβ)]
      simp_rw [hfa_eq, ← Finset.mul_sum]; congr 1
      have hsum_eq : (∑ k : Fin (C.ratio α),
          (u α (C.subcellIdx J ((C.subcellEquivProdFace α).symm (k, τ))) -
            u α (G.shiftNeg α (C.subcellIdx J ((C.subcellEquivProdFace α).symm (k, τ)))))) =
          ∑ k : Fin (C.ratio α),
            (f (C.fineAxisIdx α (J α) k) - f (C.fineAxisIdx α (J α) k - 1)) :=
        Finset.sum_congr rfl fun k _ ↦ by
          have hsn : G.shiftNeg α (Function.update base α (C.fineAxisIdx α (J α) k)) =
              Function.update base α (C.fineAxisIdx α (J α) k - 1) := by
            ext β; by_cases h : β = α
            · subst h; simp
            · rw [G.shiftNeg_apply_of_ne h, Function.update_of_ne h, Function.update_of_ne h]
          simp only [f, hsub k, hsn]
      rw [hsum_eq, C.sum_fineAxisIdx_diff α (J α) f]; simp only [f, hpos, hneg]
    simp_rw [← mul_sub, htel]; rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    exact (C.subcellEquivProdFace α).symm.sum_comp (fun sub ↦
      G.faceArea α (C.subcellIdx J sub) *
        (u α (C.subcellIdx J sub) - u α (G.shiftNeg α (C.subcellIdx J sub))))
  simp_rw [hflux]; rw [Finset.sum_comm]
  have hcell_rhs : C.coarseGrid.cellVol J * C.pressureVolFilter (G.divOp u) J =
      ∑ sub : C.SubcellOffset, G.cellVol (C.subcellIdx J sub) * G.divOp u (C.subcellIdx J sub) := by
    rw [pressureVolFilter_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun sub _ ↦ by rw [volWeight_def]; field_simp [hvol_ne]
  rw [hcell_rhs]
  exact Finset.sum_congr rfl fun sub _ ↦ (G.cellVol_mul_divOp u (C.subcellIdx J sub)).symm

/-- Linear-operator intertwining identity $\bar{D} \circ \Phi^{\mathrm{FA}} = \Psi \circ D$. -/
theorem divOp_comp_faceAvgFilter_eq :
    C.coarseGrid.divOp.comp C.faceAvgFilter = C.pressureVolFilter.comp G.divOp :=
  LinearMap.ext fun u ↦ C.divOp_faceAvgFilter_eq_pressureVolFilter_divOp u

/-- Main divergence-consistency theorem: on any periodic staggered grid and any structured
nested coarsening (uniform or non-uniform), $\Phi^{\mathrm{FA}}$ preserves discrete
divergence-freeness. -/
theorem isDivergenceConsistent_faceAvgFilter :
    IsDivergenceConsistent C.coarseGrid G C.faceAvgFilter :=
  isDivergenceConsistent_of_divOp_comp_eq C.pressureVolFilter C.divOp_comp_faceAvgFilter_eq

end FaceAndPressureFilters

end GridCoarsening

/-- On any coarsening of a uniform staggered grid, every face-area weight equals
$(\prod_{\beta \neq \alpha} r_\beta)^{-1}$. -/
theorem uniform_faceWeight {d : ℕ} {n : Fin d → ℕ} {hn : ∀ α, 0 < n α}
    {Δ : Fin d → ℝ} {hΔ : ∀ α, 0 < Δ α}
    (C : GridCoarsening (StaggeredGrid.uniform d n hn Δ hΔ)) (α : Fin d)
    (J : C.coarseGrid.CellIdx) (I : (StaggeredGrid.uniform d n hn Δ hΔ).CellIdx) :
    C.faceWeight α J I = (∏ β ∈ Finset.univ.erase α, (C.ratio β : ℝ))⁻¹ := by
  rw [C.faceWeight_def, StaggeredGrid.uniform_faceArea, uniform_coarseGrid_faceArea]
  have hΔ_ne : (∏ β ∈ Finset.univ.erase α, Δ β) ≠ 0 := (Finset.prod_pos fun β _ ↦ hΔ β).ne'
  have hr_ne : (∏ β ∈ Finset.univ.erase α, (C.ratio β : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun β _ ↦ Nat.cast_pos.mpr (C.ratio_pos β)).ne'
  field_simp

/-- On any coarsening of a uniform staggered grid, every volume weight equals
$(\prod_\alpha r_\alpha)^{-1}$. -/
theorem uniform_volWeight {d : ℕ} {n : Fin d → ℕ} {hn : ∀ α, 0 < n α}
    {Δ : Fin d → ℝ} {hΔ : ∀ α, 0 < Δ α}
    (C : GridCoarsening (StaggeredGrid.uniform d n hn Δ hΔ))
    (J : C.coarseGrid.CellIdx) (I : (StaggeredGrid.uniform d n hn Δ hΔ).CellIdx) :
    C.volWeight J I = (∏ α : Fin d, (C.ratio α : ℝ))⁻¹ := by
  rw [C.volWeight_def, StaggeredGrid.uniform_cellVol, uniform_coarseGrid_cellVol]
  have hΔ_ne : (∏ α : Fin d, Δ α) ≠ 0 := (Finset.prod_pos fun α _ ↦ hΔ α).ne'
  have hr_ne : (∏ α : Fin d, (C.ratio α : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun α _ ↦ Nat.cast_pos.mpr (C.ratio_pos α)).ne'
  field_simp

/-- Explicit `1 / 3` face-averaging formula on any uniform 2D grid coarsened by a $3 \times 3$
stencil (`ratio = ![3, 3]`). -/
theorem uniform2D_threeByThree_faceAvgFilter_apply
    {n : Fin 2 → ℕ} {hn : ∀ α, 0 < n α} {Δ : Fin 2 → ℝ} {hΔ : ∀ α, 0 < Δ α}
    (C : GridCoarsening (StaggeredGrid.uniform 2 n hn Δ hΔ)) (hr : C.ratio = ![3, 3])
    (u : (StaggeredGrid.uniform 2 n hn Δ hΔ).VelocityField)
    (α : Fin 2) (J : C.coarseGrid.CellIdx) :
    C.faceAvgFilter u α J = (1 / 3 : ℝ) * ∑ τ : C.FaceOffset α, u α (C.faceCellIdx α J τ) := by
  rw [C.faceAvgFilter_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_; rw [uniform_faceWeight]
  have hprod : (∏ β ∈ Finset.univ.erase α, (C.ratio β : ℝ)) = 3 := by
    rcases fin_two_cases α with rfl | rfl
    · rw [show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide, Finset.prod_singleton, hr]
      norm_num
    · rw [show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide, Finset.prod_singleton, hr]
      norm_num
  rw [hprod]; ring

/-- Explicit `1 / 9` nine-cell divergence formula on any uniform 2D grid coarsened by a
$3 \times 3$ stencil (`ratio = ![3, 3]`). -/
theorem uniform2D_threeByThree_divOp_faceAvgFilter
    {n : Fin 2 → ℕ} {hn : ∀ α, 0 < n α} {Δ : Fin 2 → ℝ} {hΔ : ∀ α, 0 < Δ α}
    (C : GridCoarsening (StaggeredGrid.uniform 2 n hn Δ hΔ)) (hr : C.ratio = ![3, 3])
    (u : (StaggeredGrid.uniform 2 n hn Δ hΔ).VelocityField) (J : C.coarseGrid.CellIdx) :
    C.coarseGrid.divOp (C.faceAvgFilter u) J =
      (1 / 9 : ℝ) * ∑ sub : C.SubcellOffset,
        (StaggeredGrid.uniform 2 n hn Δ hΔ).divOp u (C.subcellIdx J sub) := by
  rw [C.divOp_faceAvgFilter_eq_pressureVolFilter_divOp, C.pressureVolFilter_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun sub _ ↦ ?_; rw [uniform_volWeight]
  have hprod : (∏ α : Fin 2, (C.ratio α : ℝ)) = 9 := by rw [Fin.prod_univ_two, hr]; norm_num
  rw [hprod]; ring

/-- Direct `Fin 2 → Fin 3` form of the `1 / 9` nine-cell divergence formula for a canonical
$3 \times 3$ uniform 2D grid coarsening. -/
theorem uniformGridCoarsening2D_threeByThree_divOp_faceAvgFilter
    (m : Fin 2 → ℕ) (hm : ∀ α, 0 < m α) (Δ : Fin 2 → ℝ) (hΔ : ∀ α, 0 < Δ α)
    (u : (StaggeredGrid.uniform 2 (fun α ↦ 3 * m α)
      (fun α ↦ Nat.mul_pos (by decide : 0 < (3 : ℕ)) (hm α)) Δ hΔ).VelocityField)
    (J : (uniformGridCoarsening m hm (fun _ ↦ 3) (fun _ ↦ by decide) Δ hΔ).coarseGrid.CellIdx) :
    let C := uniformGridCoarsening m hm (fun _ ↦ 3) (fun _ ↦ by decide) Δ hΔ
    C.coarseGrid.divOp (C.faceAvgFilter u) J =
      (1 / 9 : ℝ) * ∑ sub : Fin 2 → Fin 3,
        (StaggeredGrid.uniform 2 (fun α ↦ 3 * m α)
          (fun α ↦ Nat.mul_pos (by decide : 0 < (3 : ℕ)) (hm α)) Δ hΔ).divOp u
          (C.subcellIdx J sub) := by
  intro C; refine uniform2D_threeByThree_divOp_faceAvgFilter C ?_ u J
  ext α; rcases fin_two_cases α with rfl | rfl <;> rfl

/-! ### Weighted face filters, volume-averaging filter, and counterexamples -/

namespace GridCoarsening

section WeightedAndVolumeFilters

variable {d : ℕ} {G : StaggeredGrid d} (C : GridCoarsening G)

/-- General face-supported velocity filter using prescribed transverse face weights `w α τ`. -/
def weightedFaceFilter (w : (α : Fin d) → C.FaceOffset α → ℝ) :
    G.VelocityField →ₗ[ℝ] C.coarseGrid.VelocityField where
  toFun u α J := ∑ τ : C.FaceOffset α, w α τ * u α (C.faceCellIdx α J τ)
  map_add' u v := by ext α J; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext α J; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] lemma weightedFaceFilter_apply (w : (α : Fin d) → C.FaceOffset α → ℝ)
    (u : G.VelocityField) (α : Fin d) (J : C.coarseGrid.CellIdx) :
    C.weightedFaceFilter w u α J =
      ∑ τ : C.FaceOffset α, w α τ * u α (C.faceCellIdx α J τ) := rfl
lemma weightedFaceFilter_const (w : (α : Fin d) → C.FaceOffset α → ℝ)
    (hw : ∀ α : Fin d, (∑ τ : C.FaceOffset α, w α τ) = 1) (c : Fin d → ℝ) :
    C.weightedFaceFilter w (fun α _ ↦ c α) = fun α _ ↦ c α := by
  ext α J; rw [weightedFaceFilter_apply, ← Finset.sum_mul, hw α, one_mul]

/-- Normal offset count $2 \lfloor r_\alpha / 2 \rfloor + 1$ for the symmetric volume-averaging
box around coarse $\alpha$-face $J + h_\alpha$. -/
abbrev volAvgNormalCount (α : Fin d) : ℕ := 2 * (C.ratio α / 2) + 1

/-- Symmetric offset type `(normal shift, transverse face offset)` for $\Phi^{\mathrm{VA}}$,
spanning $\{-\lfloor r_\alpha / 2 \rfloor, \dots, +\lfloor r_\alpha / 2 \rfloor\}$ along axis
$\alpha$ and all fine $\alpha$-faces on the coarse face transversely. -/
abbrev VolAvgOffset (α : Fin d) : Type := Fin (C.volAvgNormalCount α) × C.FaceOffset α

/-- Fine-grid velocity cell index inside the symmetric coarse $\alpha$-velocity averaging box
centered at coarse face $J + h_\alpha$. -/
def volAvgCellIdx (α : Fin d) (J : C.coarseGrid.CellIdx) (p : C.VolAvgOffset α) :
    G.CellIdx :=
  G.shift α ((p.1.val : ℤ) - ((C.ratio α / 2 : ℕ) : ℤ)) (C.faceCellIdx α J p.2)

lemma volAvgCellIdx_def (α : Fin d) (J : C.coarseGrid.CellIdx) (p : C.VolAvgOffset α) :
    C.volAvgCellIdx α J p =
      G.shift α ((p.1.val : ℤ) - ((C.ratio α / 2 : ℕ) : ℤ)) (C.faceCellIdx α J p.2) := rfl

lemma card_volAvgOffset (α : Fin d) :
    Fintype.card (C.VolAvgOffset α) =
      (2 * (C.ratio α / 2) + 1) * ∏ β ∈ Finset.univ.erase α, C.ratio β := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi]
  simp only [volAvgNormalCount, Fintype.card_fin]
  congr 1
  exact (Finset.prod_subtype (Finset.univ.erase α) (p := fun β ↦ β ≠ α) (by simp)
    (fun β ↦ C.ratio β)).symm

/-- Uniform-weight discrete volume-averaging velocity filter $\Phi^{\mathrm{VA}}$ averaging
symmetrically over the $(2 \lfloor r_\alpha / 2 \rfloor + 1) \prod_{\beta \neq \alpha} r_\beta$
fine $\alpha$-velocities centered on coarse face $J + h_\alpha$ (e.g. $5 \times 4 = 20$ arrows for
$r = 4$ in 2D, and $3 \times 3 = 9$ for $r = 3$). -/
def volAvgFilter : G.VelocityField →ₗ[ℝ] C.coarseGrid.VelocityField where
  toFun u α J :=
    (Fintype.card (C.VolAvgOffset α) : ℝ)⁻¹ *
      ∑ p : C.VolAvgOffset α, u α (C.volAvgCellIdx α J p)
  map_add' u v := by ext α J; simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' c u := by
    ext α J; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]; ring

@[simp, grind =] lemma volAvgFilter_apply (u : G.VelocityField) (α : Fin d)
    (J : C.coarseGrid.CellIdx) :
    C.volAvgFilter u α J =
      (Fintype.card (C.VolAvgOffset α) : ℝ)⁻¹ *
        ∑ p : C.VolAvgOffset α, u α (C.volAvgCellIdx α J p) := rfl

/-- Constant velocity fields are preserved identically by $\Phi^{\mathrm{VA}}$. -/
theorem volAvgFilter_const (c : Fin d → ℝ) :
    C.volAvgFilter (fun α _ ↦ c α) = fun α _ ↦ c α := by
  ext α J
  rw [volAvgFilter_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (Fintype.card (C.VolAvgOffset α) : ℝ) ≠ 0 := by
    rw [card_volAvgOffset]
    have h1 : 0 < 2 * (C.ratio α / 2) + 1 := Nat.succ_pos _
    have h2 : 0 < ∏ β ∈ Finset.univ.erase α, C.ratio β :=
      Finset.prod_pos fun β _ ↦ C.ratio_pos β
    exact Nat.cast_ne_zero.mpr (Nat.mul_pos h1 h2).ne'
  field_simp

end WeightedAndVolumeFilters

end GridCoarsening

/-- Discrete two-dimensional streamfunction velocity field on any staggered grid
`G : StaggeredGrid 2`, given by the face-area-normalized discrete curl of $\psi$. -/
def streamVel2D (G : StaggeredGrid 2) (ψ : G.CellIdx → ℝ) : G.VelocityField :=
  fun α I ↦
    if α = 0 then (ψ I - ψ (G.shiftNeg 1 I)) / G.faceArea 0 I
    else -(ψ I - ψ (G.shiftNeg 0 I)) / G.faceArea 1 I

private lemma faceArea_two_zero (G : StaggeredGrid 2) (I : G.CellIdx) :
    G.faceArea 0 I = G.cellWidth 1 (I 1) := by
  rw [G.faceArea_def, show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
    Finset.prod_singleton]

private lemma faceArea_two_one (G : StaggeredGrid 2) (I : G.CellIdx) :
    G.faceArea 1 I = G.cellWidth 0 (I 0) := by
  rw [G.faceArea_def, show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide,
    Finset.prod_singleton]

/-- Every discrete streamfunction velocity field `streamVel2D G ψ` is identically discretely
divergence-free ($D u = 0$) on any 2D staggered grid `G`. -/
theorem divOp_streamVel2D_eq_zero (G : StaggeredGrid 2) (ψ : G.CellIdx → ℝ) :
    G.divOp (streamVel2D G ψ) = 0 := by
  ext I; refine mul_left_cancel₀ (G.cellVol_ne_zero I) ?_
  rw [G.cellVol_mul_divOp, Fin.sum_univ_two, Pi.zero_apply, mul_zero]
  have hu0a : streamVel2D G ψ 0 I = (ψ I - ψ (G.shiftNeg 1 I)) / G.faceArea 0 I := rfl
  have hu0b : streamVel2D G ψ 0 (G.shiftNeg 0 I) =
      (ψ (G.shiftNeg 0 I) - ψ (G.shiftNeg 1 (G.shiftNeg 0 I))) /
        G.faceArea 0 (G.shiftNeg 0 I) := rfl
  have hu1a : streamVel2D G ψ 1 I = -(ψ I - ψ (G.shiftNeg 0 I)) / G.faceArea 1 I := by
    simp [streamVel2D]
  have hu1b : streamVel2D G ψ 1 (G.shiftNeg 1 I) =
      -(ψ (G.shiftNeg 1 I) - ψ (G.shiftNeg 0 (G.shiftNeg 1 I))) /
        G.faceArea 1 (G.shiftNeg 1 I) := by simp [streamVel2D]
  have hcomm : G.shiftNeg 1 (G.shiftNeg 0 I) = G.shiftNeg 0 (G.shiftNeg 1 I) := by
    rw [G.shiftNeg_def, G.shiftNeg_def, G.shiftNeg_def, G.shiftNeg_def]
    exact G.shift_comm 1 0 (-1) (-1) I
  have hf0 := G.faceArea_ne_zero 0 I; have hf1 := G.faceArea_ne_zero 1 I
  rw [hu0a, hu0b, hu1a, hu1b, G.faceArea_shiftNeg_same 0 I, G.faceArea_shiftNeg_same 1 I, hcomm]
  field_simp; ring

/-- Concrete $6 \times 6 \to 2 \times 2$ coarsening (`3 × 3` subcells) on `unitUniformGrid2D 6`. -/
@[reducible] def coarsening2D6to2 : GridCoarsening (unitUniformGrid2D 6 (by decide)) where
  coarseSize _ := 2
  coarseSize_pos _ := by decide
  ratio _ := 3
  ratio_pos _ := by decide
  size_eq _ := rfl

private def faceOffset2D6to2Equiv (α : Fin 2) : coarsening2D6to2.FaceOffset α ≃ Fin 3 where
  toFun τ := match α with | 0 => τ ⟨1, by decide⟩ | 1 => τ ⟨0, by decide⟩
  invFun k _ := k
  left_inv τ := by
    ext ⟨β, hβ⟩
    rcases fin_two_cases α with rfl | rfl <;> rcases fin_two_cases β with rfl | rfl
    · exact absurd rfl hβ
    · rfl
    · rfl
    · exact absurd rfl hβ
  right_inv k := by rcases fin_two_cases α with rfl | rfl <;> rfl

/-- Face-supported filter on `coarsening2D6to2` parameterized by 1D weights `w : Fin 3 → ℝ`. -/
def faceWeights3Filter (w : Fin 3 → ℝ) :
    (unitUniformGrid2D 6 (by decide)).VelocityField →ₗ[ℝ]
      coarsening2D6to2.coarseGrid.VelocityField :=
  coarsening2D6to2.weightedFaceFilter fun α τ ↦
    w (match α with | 0 => τ ⟨1, by decide⟩ | 1 => τ ⟨0, by decide⟩)

/-- Gaussian-like center-heavy 3-point stencil weights `(1/4, 1/2, 1/4)`. -/
def gaussWeights3 : Fin 3 → ℝ := fun k ↦ if k = 1 then 1 / 2 else 1 / 4

private def idx2D6 (a b : ZMod 6) : (unitUniformGrid2D 6 (by decide)).CellIdx :=
  fun α ↦ if α = 0 then a else b
private def idx2D2 (a b : ZMod 2) : coarsening2D6to2.coarseGrid.CellIdx :=
  fun α ↦ if α = 0 then a else b
private def ptMask2D6 (a b : ℕ) (I : (unitUniformGrid2D 6 (by decide)).CellIdx) : ℝ :=
  if ZMod.val (I 0) = a ∧ ZMod.val (I 1) = b then 1 else 0
private lemma idx2D6_val0 (a b : ZMod 6) : ZMod.val (idx2D6 a b 0) = ZMod.val a := rfl
private lemma idx2D6_val1 (a b : ZMod 6) : ZMod.val (idx2D6 a b 1) = ZMod.val b := rfl
private lemma grid6_cw (α : Fin 2) (i : ZMod ((unitUniformGrid2D 6 (by decide)).size α)) :
    (unitUniformGrid2D 6 (by decide)).cellWidth α i = 1 / 6 := rfl
private lemma coarse2_cw (α : Fin 2) (j : ZMod (coarsening2D6to2.coarseGrid.size α)) :
    coarsening2D6to2.coarseGrid.cellWidth α j = 1 / 2 := by
  rw [coarsening2D6to2.coarseGrid_cellWidth]
  simp_rw [grid6_cw, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rcases fin_two_cases α with rfl | rfl <;> norm_num
private lemma grid6_fa (α : Fin 2) (I : (unitUniformGrid2D 6 (by decide)).CellIdx) :
    (unitUniformGrid2D 6 (by decide)).faceArea α I = 1 / 6 := by
  rcases fin_two_cases α with rfl | rfl
  · rw [faceArea_two_zero, grid6_cw]
  · rw [faceArea_two_one, grid6_cw]
private lemma z6_eq_of_val {α : Fin 2} {x y : ZMod ((unitUniformGrid2D 6 (by decide)).size α)}
    (h : ZMod.val x = ZMod.val y) : x = y := ZMod.val_injective _ h
private lemma zmod6_vals_all :
    (0 : ZMod 6).val = 0 ∧ (1 : ZMod 6).val = 1 ∧ (2 : ZMod 6).val = 2 ∧
    (3 : ZMod 6).val = 3 ∧ (4 : ZMod 6).val = 4 ∧ (5 : ZMod 6).val = 5 ∧
    ((0 : ZMod 6) - 1).val = 5 ∧ ((1 : ZMod 6) - 1).val = 0 ∧ ((2 : ZMod 6) - 1).val = 1 ∧
    ((3 : ZMod 6) - 1).val = 2 ∧ ((4 : ZMod 6) - 1).val = 3 ∧ ((5 : ZMod 6) - 1).val = 4 := by
  decide
private lemma zmod6_sub_one_val (m : ℕ) : (((m : ZMod 6) - 1).val) = (m + 5) % 6 := by
  have h : (m : ZMod 6) - 1 = ((m + 5 : ℕ) : ZMod 6) := by
    rw [Nat.cast_add, show ((5 : ℕ) : ZMod 6) = -1 by decide]; ring
  rw [h, ZMod.val_natCast]

private lemma coarse2_divOp_00 (u : coarsening2D6to2.coarseGrid.VelocityField) :
    coarsening2D6to2.coarseGrid.divOp u (idx2D2 0 0) =
      2 * (u 0 (idx2D2 0 0) - u 0 (idx2D2 1 0) + u 1 (idx2D2 0 0) - u 1 (idx2D2 0 1)) := by
  rw [coarsening2D6to2.coarseGrid.divOp_apply, Fin.sum_univ_two, coarse2_cw, coarse2_cw]
  have hs0 : coarsening2D6to2.coarseGrid.shiftNeg 0 (idx2D2 0 0) = idx2D2 1 0 := by
    ext α; rcases fin_two_cases α with rfl | rfl
    · rw [coarsening2D6to2.coarseGrid.shiftNeg_apply_self]; exact (by decide : (0 : ZMod 2) - 1 = 1)
    · rw [coarsening2D6to2.coarseGrid.shiftNeg_apply_of_ne (by decide)]; rfl
  have hs1 : coarsening2D6to2.coarseGrid.shiftNeg 1 (idx2D2 0 0) = idx2D2 0 1 := by
    ext α; rcases fin_two_cases α with rfl | rfl
    · rw [coarsening2D6to2.coarseGrid.shiftNeg_apply_of_ne (by decide)]; rfl
    · rw [coarsening2D6to2.coarseGrid.shiftNeg_apply_self]; exact (by decide : (0 : ZMod 2) - 1 = 1)
  rw [hs0, hs1]; ring

private lemma streamVel2D_ptMask_eval (a b : ℕ) (x y : ZMod 6) :
    let G := unitUniformGrid2D 6 (by decide)
    streamVel2D G (ptMask2D6 a b) 0 (idx2D6 x y) =
      6 * ((if x.val = a ∧ y.val = b then (1 : ℝ) else 0) -
        (if x.val = a ∧ (y - 1).val = b then 1 else 0)) ∧
    streamVel2D G (ptMask2D6 a b) 1 (idx2D6 x y) =
      -6 * ((if x.val = a ∧ y.val = b then (1 : ℝ) else 0) -
        (if (x - 1).val = a ∧ y.val = b then 1 else 0)) := by
  intro G
  have hs0 : G.shiftNeg 0 (idx2D6 x y) = idx2D6 (x - 1) y := by
    ext α; rcases fin_two_cases α with rfl | rfl
    · rw [G.shiftNeg_apply_self]; rfl
    · rw [G.shiftNeg_apply_of_ne (by decide)]; rfl
  have hs1 : G.shiftNeg 1 (idx2D6 x y) = idx2D6 x (y - 1) := by
    ext α; rcases fin_two_cases α with rfl | rfl
    · rw [G.shiftNeg_apply_of_ne (by decide)]; rfl
    · rw [G.shiftNeg_apply_self]; rfl
  refine ⟨?_, ?_⟩
  · have h : streamVel2D G (ptMask2D6 a b) 0 (idx2D6 x y) =
        (ptMask2D6 a b (idx2D6 x y) - ptMask2D6 a b (G.shiftNeg 1 (idx2D6 x y))) /
          G.faceArea 0 (idx2D6 x y) := rfl
    rw [h, hs1, grid6_fa]; simp only [ptMask2D6, idx2D6_val0, idx2D6_val1]
    have hl : ∀ p q : ℝ, (p - q) / (1 / 6 : ℝ) = 6 * (p - q) := fun _ _ ↦ by ring
    exact hl _ _
  · have h : streamVel2D G (ptMask2D6 a b) 1 (idx2D6 x y) =
        -(ptMask2D6 a b (idx2D6 x y) - ptMask2D6 a b (G.shiftNeg 0 (idx2D6 x y))) /
          G.faceArea 1 (idx2D6 x y) := by simp [streamVel2D]
    rw [h, hs0, grid6_fa]; simp only [ptMask2D6, idx2D6_val0, idx2D6_val1]
    have hl : ∀ p q : ℝ, -(p - q) / (1 / 6 : ℝ) = -6 * (p - q) := fun _ _ ↦ by ring
    exact hl _ _

private lemma faceCellIdx_2D6to2_eval :
    (∀ k : Fin 3, coarsening2D6to2.faceCellIdx 0 (idx2D2 0 0)
      ((faceOffset2D6to2Equiv 0).symm k) = idx2D6 2 (k.val : ZMod 6)) ∧
    (∀ k : Fin 3, coarsening2D6to2.faceCellIdx 0 (idx2D2 1 0)
      ((faceOffset2D6to2Equiv 0).symm k) = idx2D6 5 (k.val : ZMod 6)) ∧
    (∀ k : Fin 3, coarsening2D6to2.faceCellIdx 1 (idx2D2 0 0)
      ((faceOffset2D6to2Equiv 1).symm k) = idx2D6 (k.val : ZMod 6) 2) ∧
    (∀ k : Fin 3, coarsening2D6to2.faceCellIdx 1 (idx2D2 0 1)
      ((faceOffset2D6to2Equiv 1).symm k) = idx2D6 (k.val : ZMod 6) 5) := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;>
    · ext α; rcases fin_two_cases α with rfl | rfl <;> apply z6_eq_of_val <;>
        fin_cases k <;> decide

private lemma streamVel2D_pt_divOp_faceWeights3 (w : Fin 3 → ℝ) (a b : Fin 3)
    (ha : a = 2) (hb : b = 0 ∨ b = 1) :
    coarsening2D6to2.coarseGrid.divOp
        (faceWeights3Filter w
          (streamVel2D (unitUniformGrid2D 6 (by decide)) (ptMask2D6 a.val b.val)))
        (idx2D2 0 0) = 12 * (w b - w ⟨b.val + 1, by omega⟩) := by
  have heval : ∀ (α : Fin 2) (J : coarsening2D6to2.coarseGrid.CellIdx),
      faceWeights3Filter w
          (streamVel2D (unitUniformGrid2D 6 (by decide)) (ptMask2D6 a.val b.val)) α J =
        ∑ k : Fin 3, w k * streamVel2D (unitUniformGrid2D 6 (by decide)) (ptMask2D6 a.val b.val) α
          (coarsening2D6to2.faceCellIdx α J ((faceOffset2D6to2Equiv α).symm k)) := fun α J ↦ by
    rw [faceWeights3Filter, coarsening2D6to2.weightedFaceFilter_apply,
      ← (faceOffset2D6to2Equiv α).symm.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases fin_two_cases α with rfl | rfl <;> rfl
  obtain ⟨hc00, hc10, hc00_1, hc01_1⟩ := faceCellIdx_2D6to2_eval
  rw [coarse2_divOp_00, heval, heval, heval, heval]
  simp_rw [hc00, hc10, hc00_1, hc01_1, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    fun x y ↦ (streamVel2D_ptMask_eval a.val b.val x y).1,
    fun x y ↦ (streamVel2D_ptMask_eval a.val b.val x y).2]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zmod6_vals_all]
  subst ha; rcases hb with rfl | rfl <;> norm_num <;> ring

/-- Sharpness of the face-area weights on $6 \times 6 \to 2 \times 2$: any normalized 3-point
transverse face filter (`∑ k, w k = 1`) that is divergence-consistent must have
`w = fun _ ↦ 1 / 3`. -/
theorem isDivergenceConsistent_faceWeights3_eq (w : Fin 3 → ℝ) (hw : (∑ k : Fin 3, w k) = 1)
    (hdiv : IsDivergenceConsistent coarsening2D6to2.coarseGrid (unitUniformGrid2D 6 (by decide))
      (faceWeights3Filter w)) : w = fun _ ↦ 1 / 3 := by
  let G := unitUniformGrid2D 6 (by decide)
  have h01 : w 0 = w 1 := by
    have hpt := congrFun (hdiv _ (divOp_streamVel2D_eq_zero G (ptMask2D6 2 0))) (idx2D2 0 0)
    have hst : coarsening2D6to2.coarseGrid.divOp
        (faceWeights3Filter w (streamVel2D G (ptMask2D6 2 0))) (idx2D2 0 0) =
        12 * (w 0 - w 1) :=
      streamVel2D_pt_divOp_faceWeights3 w 2 0 rfl (Or.inl rfl)
    rw [hst] at hpt; change 12 * (w 0 - w 1) = 0 at hpt; linarith
  have h12 : w 1 = w 2 := by
    have hpt := congrFun (hdiv _ (divOp_streamVel2D_eq_zero G (ptMask2D6 2 1))) (idx2D2 0 0)
    have hst : coarsening2D6to2.coarseGrid.divOp
        (faceWeights3Filter w (streamVel2D G (ptMask2D6 2 1))) (idx2D2 0 0) =
        12 * (w 1 - w 2) :=
      streamVel2D_pt_divOp_faceWeights3 w 2 1 rfl (Or.inr rfl)
    rw [hst] at hpt; change 12 * (w 1 - w 2) = 0 at hpt; linarith
  rw [Fin.sum_univ_three] at hw; ext k; fin_cases k <;> dsimp <;> linarith

/-- Non-uniform Gaussian-like face weights `(1/4, 1/2, 1/4)` fail divergence-consistency on the
$6 \times 6 \to 2 \times 2$ uniform 2D grid. -/
theorem exists_divOp_eq_zero_gaussFaceFilter_ne_zero :
    ∃ u : (unitUniformGrid2D 6 (by decide)).VelocityField,
      (unitUniformGrid2D 6 (by decide)).divOp u = 0 ∧
        coarsening2D6to2.coarseGrid.divOp (faceWeights3Filter gaussWeights3 u) ≠ 0 := by
  let G := unitUniformGrid2D 6 (by decide)
  refine ⟨streamVel2D G (ptMask2D6 2 0), divOp_streamVel2D_eq_zero G _, fun h0 ↦ ?_⟩
  have hpt := congrFun h0 (idx2D2 0 0)
  have hst := streamVel2D_pt_divOp_faceWeights3 gaussWeights3 2 0 rfl (Or.inl rfl)
  change coarsening2D6to2.coarseGrid.divOp
      (faceWeights3Filter gaussWeights3 (streamVel2D G (ptMask2D6 2 0))) (idx2D2 0 0) =
      12 * (gaussWeights3 0 - gaussWeights3 1) at hst
  rw [hst] at hpt; norm_num [gaussWeights3] at hpt

/-- The Gaussian-weighted 3-point face filter is not divergence-consistent. -/
theorem not_isDivergenceConsistent_gaussFaceFilter :
    ¬ IsDivergenceConsistent coarsening2D6to2.coarseGrid (unitUniformGrid2D 6 (by decide))
      (faceWeights3Filter gaussWeights3) := fun h ↦
  let ⟨u, hdu, hne⟩ := exists_divOp_eq_zero_gaussFaceFilter_ne_zero; hne (h u hdu)

private def subcell2D6to2 (a b : Fin 3) : coarsening2D6to2.SubcellOffset :=
  fun α ↦ if α = 0 then a else b

private lemma sum_subcell_2D6to2 (f : coarsening2D6to2.SubcellOffset → ℝ) :
    (∑ sub : coarsening2D6to2.SubcellOffset, f sub) =
      ∑ a : Fin 3, ∑ b : Fin 3, f (subcell2D6to2 a b) := by
  let e : Fin 3 × Fin 3 ≃ coarsening2D6to2.SubcellOffset :=
    { toFun := fun p ↦ subcell2D6to2 p.1 p.2, invFun := fun sub ↦ (sub 0, sub 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun sub ↦ by ext α; rcases fin_two_cases α with rfl | rfl <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]; rfl

private lemma sum_volAvg_2D6to2_zero (f : coarsening2D6to2.VolAvgOffset 0 → ℝ) :
    (∑ p : coarsening2D6to2.VolAvgOffset 0, f p) =
      ∑ a : Fin 3, ∑ b : Fin 3, f (a, (faceOffset2D6to2Equiv 0).symm b) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ ↦
    ((faceOffset2D6to2Equiv 0).symm.sum_comp (fun τ ↦ f (a, τ))).symm

private lemma sum_volAvg_2D6to2_one (f : coarsening2D6to2.VolAvgOffset 1 → ℝ) :
    (∑ p : coarsening2D6to2.VolAvgOffset 1, f p) =
      ∑ b : Fin 3, ∑ a : Fin 3, f (b, (faceOffset2D6to2Equiv 1).symm a) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun b _ ↦
    ((faceOffset2D6to2Equiv 1).symm.sum_comp (fun τ ↦ f (b, τ))).symm

private lemma card_volAvg_2D6to2 (α : Fin 2) :
    Fintype.card (coarsening2D6to2.VolAvgOffset α) = 9 := by
  rw [coarsening2D6to2.card_volAvgOffset]
  rcases fin_two_cases α with rfl | rfl <;> decide

/-- Figure 4 (`\label{fig:twofilters}`) stencil verification for an even $4 \times 4$ coarsening:
`volAvgFilter` averages $5 \times 4 = 20$ fine velocities with symmetric normal shifts
$k - 2 \in \{-2, -1, 0, 1, 2\}$ centered at the coarse face $J + h_\alpha$. -/
theorem uniform2D_fourByFour_volAvg_stencil
    (C : GridCoarsening (unitUniformGrid2D 8 (by decide)))
    (hC : C.ratio = fun _ ↦ 4) (α : Fin 2)
    (J : C.coarseGrid.CellIdx) (p : C.VolAvgOffset α) :
    Fintype.card (C.VolAvgOffset α) = 20 ∧
      C.volAvgCellIdx α J p α =
        C.fineAxisIdx α (J α) (C.lastIdx α) + ((p.1.val : ℤ) - 2) := by
  refine ⟨?_, ?_⟩
  · rw [C.card_volAvgOffset, hC]
    rcases fin_two_cases α with rfl | rfl <;> decide
  · simp [GridCoarsening.volAvgCellIdx, StaggeredGrid.shift_apply_self, hC]

/-- The uniform-weight discrete volume-averaging velocity filter $\Phi^{\mathrm{VA}}$ produces a
non-zero coarse divergence from a divergence-free fine velocity on $6 \times 6 \to 2 \times 2$. -/
theorem exists_divOp_eq_zero_volAvgFilter_ne_zero :
    ∃ u : (unitUniformGrid2D 6 (by decide)).VelocityField,
      (unitUniformGrid2D 6 (by decide)).divOp u = 0 ∧
        coarsening2D6to2.coarseGrid.divOp (coarsening2D6to2.volAvgFilter u) ≠ 0 := by
  let G := unitUniformGrid2D 6 (by decide)
  let u := streamVel2D G (ptMask2D6 1 2)
  refine ⟨u, divOp_streamVel2D_eq_zero G _, fun h0 ↦ ?_⟩
  have hpt := congrFun h0 (idx2D2 0 0)
  have hvc00 : ∀ a b : Fin 3,
      coarsening2D6to2.volAvgCellIdx 0 (idx2D2 0 0) (a, (faceOffset2D6to2Equiv 0).symm b) =
        idx2D6 ((a.val + 1 : ℕ) : ZMod 6) (b.val : ZMod 6) := fun a b ↦ by
    ext α; rcases fin_two_cases α with rfl | rfl
    · apply z6_eq_of_val; fin_cases a <;> fin_cases b <;> decide
    · apply z6_eq_of_val; fin_cases a <;> fin_cases b <;> decide
  have hvc10 : ∀ a b : Fin 3,
      coarsening2D6to2.volAvgCellIdx 0 (idx2D2 1 0) (a, (faceOffset2D6to2Equiv 0).symm b) =
        idx2D6 ((a.val + 4 : ℕ) : ZMod 6) (b.val : ZMod 6) := fun a b ↦ by
    ext α; rcases fin_two_cases α with rfl | rfl
    · apply z6_eq_of_val; fin_cases a <;> fin_cases b <;> decide
    · apply z6_eq_of_val; fin_cases a <;> fin_cases b <;> decide
  have hvc00_1 : ∀ b a : Fin 3,
      coarsening2D6to2.volAvgCellIdx 1 (idx2D2 0 0) (b, (faceOffset2D6to2Equiv 1).symm a) =
        idx2D6 (a.val : ZMod 6) ((b.val + 1 : ℕ) : ZMod 6) := fun b a ↦ by
    ext α; rcases fin_two_cases α with rfl | rfl
    · apply z6_eq_of_val; fin_cases a <;> fin_cases b <;> decide
    · apply z6_eq_of_val; fin_cases a <;> fin_cases b <;> decide
  have hvc01_1 : ∀ b a : Fin 3,
      coarsening2D6to2.volAvgCellIdx 1 (idx2D2 0 1) (b, (faceOffset2D6to2Equiv 1).symm a) =
        idx2D6 (a.val : ZMod 6) ((b.val + 4 : ℕ) : ZMod 6) := fun b a ↦ by
    ext α; rcases fin_two_cases α with rfl | rfl
    · apply z6_eq_of_val; fin_cases a <;> fin_cases b <;> decide
    · apply z6_eq_of_val; fin_cases a <;> fin_cases b <;> decide
  rw [coarse2_divOp_00] at hpt
  simp only [coarsening2D6to2.volAvgFilter_apply, card_volAvg_2D6to2, sum_volAvg_2D6to2_zero,
    sum_volAvg_2D6to2_one, hvc00, hvc10, hvc00_1, hvc01_1, Fin.sum_univ_three, Fin.val_zero,
    Fin.val_one, Fin.val_two] at hpt
  dsimp only [u, G] at hpt
  simp_rw [(streamVel2D_ptMask_eval 1 2 _ _).1, (streamVel2D_ptMask_eval 1 2 _ _).2] at hpt
  simp only [ZMod.val_natCast, zmod6_sub_one_val] at hpt
  norm_num at hpt

/-- The discrete volume-averaging velocity filter $\Phi^{\mathrm{VA}}$ is not
divergence-consistent. -/
theorem not_isDivergenceConsistent_volAvgFilter :
    ¬ IsDivergenceConsistent coarsening2D6to2.coarseGrid (unitUniformGrid2D 6 (by decide))
      coarsening2D6to2.volAvgFilter := fun h ↦
  let ⟨u, hdu, hne⟩ := exists_divOp_eq_zero_volAvgFilter_ne_zero; hne (h u hdu)

/-! ### Direct DAE discretize-then-filter commutator decomposition -/

section CommutatorDecomposition

variable {d : ℕ}

/-- Divergence commutator error $c_D(u, \bar{u}) = (\bar{D} \Phi - \Psi D) u$. -/
def divCommutator {G_bar G : StaggeredGrid d}
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (Ψ : G.PressureField →ₗ[ℝ] G_bar.PressureField)
    (u : G.VelocityField) : G_bar.PressureField := G_bar.divOp (Φ u) - Ψ (G.divOp u)
lemma divCommutator_def {G_bar G : StaggeredGrid d}
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (Ψ : G.PressureField →ₗ[ℝ] G_bar.PressureField) (u : G.VelocityField) :
    divCommutator Φ Ψ u = G_bar.divOp (Φ u) - Ψ (G.divOp u) := rfl
@[simp, grind =] lemma divCommutator_apply {G_bar G : StaggeredGrid d}
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (Ψ : G.PressureField →ₗ[ℝ] G_bar.PressureField) (u : G.VelocityField) (J : G_bar.CellIdx) :
    divCommutator Φ Ψ u J = G_bar.divOp (Φ u) J - Ψ (G.divOp u) J := rfl

/-- Unprojected momentum forcing commutator error
$\tilde{c}(u, \bar{u}) = \Phi F(u) - \bar{F}(\Phi u)$. -/
def unprojectedMomentumCommutator {G_bar G : StaggeredGrid d}
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField) (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (u : G.VelocityField) : G_bar.VelocityField := Φ (F u) - F_bar (Φ u)
lemma unprojectedMomentumCommutator_def {G_bar G : StaggeredGrid d}
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField) (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (u : G.VelocityField) :
    unprojectedMomentumCommutator Φ F F_bar u = Φ (F u) - F_bar (Φ u) := rfl
@[simp, grind =] lemma unprojectedMomentumCommutator_apply {G_bar G : StaggeredGrid d}
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField) (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (u : G.VelocityField) (α : Fin d) (J : G_bar.CellIdx) :
    unprojectedMomentumCommutator Φ F F_bar u α J = Φ (F u) α J - F_bar (Φ u) α J := rfl

/-- Pressure-gradient commutator error $c_P(p, \bar{p}) = (\bar{G} \Psi - \Phi G) p$. -/
def pressureGradCommutator (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (Ψ : G.PressureField →ₗ[ℝ] G_bar.PressureField)
    (p : G.PressureField) : G_bar.VelocityField := G_bar.gradOp (Ψ p) - Φ (G.gradOp p)
lemma pressureGradCommutator_def (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (Ψ : G.PressureField →ₗ[ℝ] G_bar.PressureField) (p : G.PressureField) :
    pressureGradCommutator G_bar G Φ Ψ p = G_bar.gradOp (Ψ p) - Φ (G.gradOp p) := rfl
@[simp, grind =] lemma pressureGradCommutator_apply (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (Ψ : G.PressureField →ₗ[ℝ] G_bar.PressureField)
    (p : G.PressureField) (α : Fin d) (J : G_bar.CellIdx) :
    pressureGradCommutator G_bar G Φ Ψ p α J = G_bar.gradOp (Ψ p) α J - Φ (G.gradOp p) α J := rfl

/-- Pressure-projected momentum commutator error
$c(u) = \Phi P F(u) - \bar{P} \bar{F}(\Phi u)$. -/
def projectedMomentumCommutator {G_bar G : StaggeredGrid d}
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (P : G.VelocityField → G.VelocityField) (P_bar : G_bar.VelocityField → G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField) (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (u : G.VelocityField) : G_bar.VelocityField := Φ (P (F u)) - P_bar (F_bar (Φ u))
lemma projectedMomentumCommutator_def {G_bar G : StaggeredGrid d}
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (P : G.VelocityField → G.VelocityField) (P_bar : G_bar.VelocityField → G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField) (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (u : G.VelocityField) :
    projectedMomentumCommutator Φ P P_bar F F_bar u = Φ (P (F u)) - P_bar (F_bar (Φ u)) := rfl
@[simp, grind =] lemma projectedMomentumCommutator_apply {G_bar G : StaggeredGrid d}
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (P : G.VelocityField → G.VelocityField) (P_bar : G_bar.VelocityField → G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField) (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (u : G.VelocityField) (α : Fin d) (J : G_bar.CellIdx) :
    projectedMomentumCommutator Φ P P_bar F F_bar u α J =
      Φ (P (F u)) α J - P_bar (F_bar (Φ u)) α J := rfl

/-- Whenever $D u = 0$, $\bar{D}(\Phi u) = c_D(u, \bar{u})$. -/
theorem divOp_filter_eq_divCommutator {G_bar G : StaggeredGrid d}
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (Ψ : G.PressureField →ₗ[ℝ] G_bar.PressureField)
    {u : G.VelocityField} (hdiv : G.divOp u = 0) :
    G_bar.divOp (Φ u) = divCommutator Φ Ψ u := by
  rw [divCommutator_def, hdiv, map_zero, sub_zero]

/-- For $\Phi^{\mathrm{FA}}$ and $\Psi$, $c_D = 0$ identically. -/
@[simp, grind =]
theorem divCommutator_faceAvgFilter_pressureVolFilter {G : StaggeredGrid d}
    (C : GridCoarsening G) : divCommutator C.faceAvgFilter C.pressureVolFilter = 0 := by
  ext u J
  rw [divCommutator_apply, C.divOp_faceAvgFilter_eq_pressureVolFilter_divOp, sub_self]; rfl

/-- Exact direct-filtering momentum decomposition:
$\Phi(F(u) - G p) = \bar{F}(\Phi u) + \tilde{c}(u, \bar{u}) - \bar{G}(\Psi p) +
c_P(p, \bar{p})$. -/
theorem filter_momentum_dae_decomposition (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (Ψ : G.PressureField →ₗ[ℝ] G_bar.PressureField)
    (F : G.VelocityField → G.VelocityField) (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (u : G.VelocityField) (p : G.PressureField) :
    Φ (F u - G.gradOp p) =
      F_bar (Φ u) + unprojectedMomentumCommutator Φ F F_bar u -
        G_bar.gradOp (Ψ p) + pressureGradCommutator G_bar G Φ Ψ p := by
  rw [map_sub, unprojectedMomentumCommutator_def, pressureGradCommutator_def]
  ext α J; simp only [Pi.add_apply, Pi.sub_apply]; ring

private def velBasis {d : ℕ} (G : StaggeredGrid d) (β : Fin d) (I : G.CellIdx) :
    G.VelocityField := by classical exact fun γ K ↦ if γ = β ∧ K = I then 1 else 0

private lemma velField_eq_sum_velBasis {d : ℕ} (G : StaggeredGrid d) (v : G.VelocityField) :
    v = ∑ β : Fin d, ∑ I : G.CellIdx, v β I • velBasis G β I := by
  classical
  ext γ K
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, velBasis]
  rw [Finset.sum_eq_single γ (fun β _ hβ ↦ by simp [hβ.symm])
    (fun h ↦ absurd (Finset.mem_univ γ) h)]
  rw [Finset.sum_eq_single K (fun I _ hI ↦ by simp [hI.symm])
    (fun h ↦ absurd (Finset.mem_univ K) h)]
  simp

/-- Time-derivative form of the direct discretize-then-filter DAE momentum decomposition. -/
theorem hasDerivAt_filter_momentum_dae (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (Ψ : G.PressureField →ₗ[ℝ] G_bar.PressureField)
    (F : G.VelocityField → G.VelocityField) (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    {u : ℝ → G.VelocityField} {p : ℝ → G.PressureField} {t : ℝ}
    (hderiv : ∀ (β : Fin d) (I : G.CellIdx),
      HasDerivAt (fun s ↦ u s β I) ((F (u t) - G.gradOp (p t)) β I) t)
    (α : Fin d) (J : G_bar.CellIdx) :
    HasDerivAt (fun s ↦ Φ (u s) α J)
      ((F_bar (Φ (u t)) + unprojectedMomentumCommutator Φ F F_bar (u t) -
        G_bar.gradOp (Ψ (p t)) + pressureGradCommutator G_bar G Φ Ψ (p t)) α J) t := by
  have hdecomp : ∀ v : G.VelocityField,
      Φ v α J = ∑ β : Fin d, ∑ I : G.CellIdx, v β I * Φ (velBasis G β I) α J := fun v ↦ by
    conv_lhs => rw [velField_eq_sum_velBasis G v]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : HasDerivAt
      (fun s ↦ ∑ β : Fin d, ∑ I : G.CellIdx, u s β I * Φ (velBasis G β I) α J)
      (∑ β : Fin d, ∑ I : G.CellIdx,
        (F (u t) - G.gradOp (p t)) β I * Φ (velBasis G β I) α J) t :=
    HasDerivAt.fun_sum fun β _ ↦ HasDerivAt.fun_sum fun I _ ↦
      (hderiv β I).mul_const (Φ (velBasis G β I) α J)
  have hfn : (fun s ↦ Φ (u s) α J) =
      fun s ↦ ∑ β : Fin d, ∑ I : G.CellIdx, u s β I * Φ (velBasis G β I) α J := by
    ext s; exact hdecomp (u s)
  rw [← hdecomp (F (u t) - G.gradOp (p t)),
    filter_momentum_dae_decomposition G_bar G Φ Ψ F F_bar (u t) (p t)] at hsum
  rwa [hfn]

/-- When $\Phi$ is divergence-consistent and $P$, $\bar{P}$ project onto divergence-free fields,
$\bar{D} c(u) = 0$. -/
theorem divOp_projectedMomentumCommutator_eq_zero {G_bar G : StaggeredGrid d}
    {Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField} (hΦ : IsDivergenceConsistent G_bar G Φ)
    (P : G.VelocityField → G.VelocityField) (hP : ∀ v, G.divOp (P v) = 0)
    (P_bar : G_bar.VelocityField → G_bar.VelocityField) (hPbar : ∀ w, G_bar.divOp (P_bar w) = 0)
    (F : G.VelocityField → G.VelocityField) (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (u : G.VelocityField) :
    G_bar.divOp (projectedMomentumCommutator Φ P P_bar F F_bar u) = 0 := by
  rw [projectedMomentumCommutator_def, map_sub,
    divOp_filter_proj_eq_zero hΦ P hP (F u), hPbar, sub_self]

end CommutatorDecomposition

/-- Even when $c_D = 0$ (for $\Phi^{\mathrm{FA}}$ and $\Psi$), the pressure-gradient commutator
$c_P = \bar{G} \Psi - \Phi^{\mathrm{FA}} G$ is genuinely non-zero. -/
theorem pressureGradCommutator_faceAvgFilter_ne_zero :
    pressureGradCommutator coarsening2D6to2.coarseGrid (unitUniformGrid2D 6 (by decide))
      coarsening2D6to2.faceAvgFilter coarsening2D6to2.pressureVolFilter ≠ 0 := by
  let G := unitUniformGrid2D 6 (by decide)
  let p : G.PressureField := fun I ↦ if ZMod.val (I 0) = 2 then 1 else 0
  intro h0
  have hat := congrFun (congrFun (congrFun h0 p) 0) (idx2D2 0 0)
  have hsub00 : ∀ a b : Fin 3, coarsening2D6to2.subcellIdx (idx2D2 0 0) (subcell2D6to2 a b) =
      idx2D6 (a.val : ZMod 6) (b.val : ZMod 6) := fun a b ↦ by
    ext α; rcases fin_two_cases α with rfl | rfl <;> apply z6_eq_of_val <;>
      fin_cases a <;> fin_cases b <;> decide
  have hsub10 : ∀ a b : Fin 3, coarsening2D6to2.subcellIdx (idx2D2 1 0) (subcell2D6to2 a b) =
      idx2D6 ((3 + a.val : ℕ) : ZMod 6) (b.val : ZMod 6) := fun a b ↦ by
    ext α; rcases fin_two_cases α with rfl | rfl <;> apply z6_eq_of_val <;>
      fin_cases a <;> fin_cases b <;> decide
  have hvw : ∀ J I, coarsening2D6to2.volWeight J I = 1 / 9 := fun J I ↦ by
    rw [coarsening2D6to2.volWeight_def, coarsening2D6to2.coarseGrid.cellVol_def,
      G.cellVol_def, Fin.prod_univ_two, Fin.prod_univ_two, coarse2_cw, coarse2_cw,
      grid6_cw, grid6_cw]; norm_num
  have hp00 : coarsening2D6to2.pressureVolFilter p (idx2D2 0 0) = 1 / 3 := by
    rw [coarsening2D6to2.pressureVolFilter_apply, sum_subcell_2D6to2]
    simp only [hvw, hsub00, p, idx2D6_val0, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
      Fin.val_two, ZMod.val_natCast]; norm_num
  have hp10 : coarsening2D6to2.pressureVolFilter p (idx2D2 1 0) = 0 := by
    rw [coarsening2D6to2.pressureVolFilter_apply, sum_subcell_2D6to2]
    simp only [hvw, hsub10, p, idx2D6_val0, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
      Fin.val_two, ZMod.val_natCast]; norm_num
  have hshift_c : coarsening2D6to2.coarseGrid.shiftPos 0 (idx2D2 0 0) = idx2D2 1 0 := by
    ext α; rcases fin_two_cases α with rfl | rfl
    · rw [coarsening2D6to2.coarseGrid.shiftPos_apply_self]; rfl
    · rw [coarsening2D6to2.coarseGrid.shiftPos_apply_of_ne (by decide)]; rfl
  have hdw_c : coarsening2D6to2.coarseGrid.dualWidth 0 (idx2D2 0 0 0) = 1 / 2 := by
    rw [coarsening2D6to2.coarseGrid.dualWidth_def, coarse2_cw, coarse2_cw]; norm_num
  have hgrad_c : coarsening2D6to2.coarseGrid.gradOp (coarsening2D6to2.pressureVolFilter p) 0
      (idx2D2 0 0) = -2 / 3 := by
    rw [coarsening2D6to2.coarseGrid.gradOp_apply, hshift_c, hdw_c, hp00, hp10]; norm_num
  have hfw : ∀ J I, coarsening2D6to2.faceWeight 0 J I = 1 / 3 := fun J I ↦ by
    rw [coarsening2D6to2.faceWeight_def, grid6_fa, faceArea_two_zero, coarse2_cw]; norm_num
  have hdw_f : ∀ i : ZMod (G.size 0), G.dualWidth 0 i = 1 / 6 := fun i ↦ by
    rw [G.dualWidth_def, grid6_cw, grid6_cw]; norm_num
  have hface_eval : coarsening2D6to2.faceAvgFilter (G.gradOp p) 0 (idx2D2 0 0) = -6 := by
    rw [coarsening2D6to2.faceAvgFilter_apply, ← (faceOffset2D6to2Equiv 0).symm.sum_comp]
    simp only [hfw, faceCellIdx_2D6to2_eval.1, Fin.sum_univ_three]
    have hgp : ∀ k : Fin 3, G.gradOp p 0 (idx2D6 2 (k.val : ZMod 6)) = -6 := fun k ↦ by
      rw [G.gradOp_apply, hdw_f]
      have hs : G.shiftPos 0 (idx2D6 2 (k.val : ZMod 6)) = idx2D6 3 (k.val : ZMod 6) := by
        ext α; rcases fin_two_cases α with rfl | rfl
        · rw [G.shiftPos_apply_self]; exact (by decide : (2 : ZMod 6) + 1 = 3)
        · rw [G.shiftPos_apply_of_ne (by decide)]; rfl
      rw [hs]; simp only [p, idx2D6_val0, zmod6_vals_all]; norm_num
    rw [hgp 0, hgp 1, hgp 2]; norm_num
  change pressureGradCommutator coarsening2D6to2.coarseGrid G coarsening2D6to2.faceAvgFilter
    coarsening2D6to2.pressureVolFilter p 0 (idx2D2 0 0) = 0 at hat
  rw [pressureGradCommutator_apply, hgrad_c, hface_eval] at hat; norm_num at hat

/-! ### Concrete uniform 2D/3D and genuinely non-uniform coarsening instantiations -/

/-- Divergence-consistency on the uniform $6 \times 6 \to 2 \times 2$ 2D grid coarsening. -/
theorem isDivergenceConsistent_faceAvgFilter_2D6to2 :
    IsDivergenceConsistent coarsening2D6to2.coarseGrid (unitUniformGrid2D 6 (by decide))
      coarsening2D6to2.faceAvgFilter :=
  coarsening2D6to2.isDivergenceConsistent_faceAvgFilter

/-- Concrete $6 \times 6 \times 6 \to 2 \times 2 \times 2$ coarsening (`3 × 3 × 3` subcells) on
the uniform periodic unit cube `unitUniformGrid3D 6`. -/
@[reducible] def coarsening3D6to2 : GridCoarsening (unitUniformGrid3D 6 (by decide)) where
  coarseSize _ := 2
  coarseSize_pos _ := by decide
  ratio _ := 3
  ratio_pos _ := by decide
  size_eq _ := rfl

/-- Divergence-consistency on the uniform $6 \times 6 \times 6 \to 2 \times 2 \times 2$ 3D grid
coarsening. -/
theorem isDivergenceConsistent_faceAvgFilter_3D6to2 :
    IsDivergenceConsistent coarsening3D6to2.coarseGrid (unitUniformGrid3D 6 (by decide))
      coarsening3D6to2.faceAvgFilter :=
  coarsening3D6to2.isDivergenceConsistent_faceAvgFilter

/-- Concrete genuinely non-uniform $4 \times 4$ staggered Cartesian grid on $[0, 1]^2$ with cell
widths `1/10, 2/10, 3/10, 4/10` along each coordinate axis. -/
def nonuniformGrid2D4 : StaggeredGrid 2 where
  size _ := 4
  size_pos _ := by decide
  cellWidth _ i := ((ZMod.val i + 1 : ℕ) : ℝ) / 10
  cellWidth_pos _ i := by positivity

/-- Concrete $4 \times 4 \to 2 \times 2$ coarsening of `nonuniformGrid2D4`. -/
@[reducible] def coarseningNonuniform2D4to2 : GridCoarsening nonuniformGrid2D4 where
  coarseSize _ := 2
  coarseSize_pos _ := by decide
  ratio _ := 2
  ratio_pos _ := by decide
  size_eq _ := rfl

/-- The induced coarse grid of `coarseningNonuniform2D4to2` retains genuinely non-uniform cell
widths (`3/10` versus `7/10`). -/
theorem nonuniformGrid2D4_coarseGrid_cellWidth_ne :
    coarseningNonuniform2D4to2.coarseGrid.cellWidth 0 0 ≠
      coarseningNonuniform2D4to2.coarseGrid.cellWidth 0 1 := by
  rw [coarseningNonuniform2D4to2.coarseGrid_cellWidth,
    coarseningNonuniform2D4to2.coarseGrid_cellWidth]
  simp_rw [Fin.sum_univ_two, coarseningNonuniform2D4to2.fineAxisIdx_def]
  have hw : ∀ i : ZMod (nonuniformGrid2D4.size 0),
      nonuniformGrid2D4.cellWidth 0 i = ((ZMod.val i + 1 : ℕ) : ℝ) / 10 := fun _ ↦ rfl
  have hvals : (0 : ZMod 2).val = 0 ∧ (1 : ZMod 2).val = 1 := by decide
  have hs4 : nonuniformGrid2D4.size 0 = 4 := rfl
  simp only [hw, Fin.val_zero, Fin.val_one, hvals.1, hvals.2, ZMod.val_natCast, hs4]; norm_num

/-- The face-averaging weights on `coarseningNonuniform2D4to2` are genuinely non-uniform
(`1/3` versus `2/3`). -/
theorem nonuniformGrid2D4_faceWeight_ne :
    coarseningNonuniform2D4to2.faceWeight 0 (fun _ ↦ 0) (fun _ ↦ 0) ≠
      coarseningNonuniform2D4to2.faceWeight 0 (fun _ ↦ 0) (fun α ↦ if α = 0 then 0 else 1) := by
  rw [coarseningNonuniform2D4to2.faceWeight_def, coarseningNonuniform2D4to2.faceWeight_def]
  simp_rw [faceArea_two_zero]
  have hcw0 : nonuniformGrid2D4.cellWidth 1 0 = 1 / 10 := by
    change ((ZMod.val (0 : ZMod 4) + 1 : ℕ) : ℝ) / 10 = 1 / 10; norm_num
  have hcw1 : nonuniformGrid2D4.cellWidth 1 1 = 2 / 10 := by
    have h1 : ZMod.val (1 : ZMod 4) = 1 := by decide
    change ((ZMod.val (1 : ZMod 4) + 1 : ℕ) : ℝ) / 10 = 2 / 10; rw [h1]; norm_num
  have hfa : coarseningNonuniform2D4to2.coarseGrid.faceArea 0 (fun _ ↦ 0) ≠ 0 :=
    coarseningNonuniform2D4to2.coarseGrid.faceArea_ne_zero 0 _
  rw [faceArea_two_zero] at hfa
  intro h
  have hnum := (div_left_inj₀ hfa).mp h
  change nonuniformGrid2D4.cellWidth 1 0 = nonuniformGrid2D4.cellWidth 1 1 at hnum
  rw [hcw0, hcw1] at hnum; norm_num at hnum

/-- Divergence-consistency on the genuinely non-uniform $4 \times 4 \to 2 \times 2$ grid coarsening
`coarseningNonuniform2D4to2`. -/
theorem isDivergenceConsistent_faceAvgFilter_nonuniform2D4to2 :
    IsDivergenceConsistent coarseningNonuniform2D4to2.coarseGrid nonuniformGrid2D4
      coarseningNonuniform2D4to2.faceAvgFilter :=
  coarseningNonuniform2D4to2.isDivergenceConsistent_faceAvgFilter

end Papers.arxiv_2403_18088
