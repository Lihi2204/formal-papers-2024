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

public import Papers.arxiv_2407_19382.WellPosedness
public import PaperLib.NumericalAnalysis.FiniteElement.RaviartThomas

/-!
# Superconvergent Error Estimates in Discrete Energy and $L^2$ Norms (Theorem 3.1)

This module formalizes Section 3 (Theorem 3.1) of Ran Zhang and Shangyou Zhang,
*Convergent finite elements on arbitrary meshes, the WG method* (`arXiv:2407.19382`).

## Main declarations

* `Papers.arxiv_2407_19382.wgProj`: local $L^2$-projection operator
  $Q_h w = \{\Pi_k w, \Pi_{k+1}^e w\} \in V_h$.
* `Papers.arxiv_2407_19382.weakGrad_wgProj_eq_projVec_grad`: commuting identity
  $\nabla_w Q_h u = \Pi_{k+1} \nabla u$ (`(3.3)`).
* `Papers.arxiv_2407_19382.consistency_identity`: consistency identity `(3.2)` for
  the Poisson equation $-\Delta u = f$.
* `Papers.arxiv_2407_19382.IsBDMInterpolant`,
  `Papers.arxiv_2407_19382.error_equation_bdm`: BDM interpolant orthogonality and error
  equation `(3.4)` for $e_h = Q_h u - u_h$, chained from `IsWGSolution`, `(3.3)`,
  and `(3.2)`.
* `Papers.arxiv_2407_19382.weakGrad_error_bound`: two-order superconvergent discrete
  weak-gradient estimate $\|\Pi_{k+1}\nabla u - \nabla_w u_h\|_0 \le C h^{k+2}|u|_{k+3}$
  (`(3.5)`), chained from `error_equation_bdm` and Lemma 2.1.
* `Papers.arxiv_2407_19382.l2_duality_identity`,
  `Papers.arxiv_2407_19382.l2_error_bound`,
  `Papers.arxiv_2407_19382.theorem_3_1_convergence`: Aubin–Nitsche $L^2$ duality identity,
  $L^2$ superconvergence estimate (`(3.6)`–`(3.7)`), and Theorem 3.1:
  $h \|\Pi_{k+1}\nabla u - \nabla_w u_h\|_0 + \|Q_h u - u_h\|_0 \le C h^{k+3} |u|_{k+3}$.

## Source correspondence

* `max_angle.tex` (`arXiv:2407.19382`, Section 3):
  * Equation `(3.2)` (lines 309–318): `consistency_identity`.
  * Equation `(3.3)` (lines 319–325): `weakGrad_wgProj_eq_projVec_grad`.
  * Equation `(3.4)` (lines 326–350): `IsBDMInterpolant`, `error_equation_bdm`.
  * Equation `(3.5)` (lines 351–352): `weakGrad_error_bound`.
  * Equations `(3.6)`–`(3.7)` (lines 354–377):
    `l2_duality_identity`, `l2_error_bound`.
  * Theorem 3.1, equation `(3.1)` (lines 297–307): `theorem_3_1_convergence`.

## Formalization Notes

See `README.md#formalization-notes` regarding the elementwise inequality `(2.9)` on
degenerate simplices in Lemma 2.1.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2407_19382

/-! ### 1. Local $L^2$-Projection $Q_h$ and Commuting Property (`(3.3)`) -/

section ProjectionsAndCommuting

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

/-- Local $L^2$-projection operator `Q_h w = {Π_k w, Π_{k+1}^e w} ∈ V_h` for functions
vanishing on `∂Ω` (`(3.1)`, lines 305–306). -/
def wgProj (M : HybridHighOrder.PolytopalMesh Cell Face)
    (PKCell : ∀ T : Cell, Submodule ℝ (L2Cell T))
    (PK1Face : ∀ e : Face, Submodule ℝ (L2Face e))
    (projCell : ∀ T : Cell, L2Cell T →ₗ[ℝ] L2Cell T)
    (hProjCell : ∀ T : Cell, FiniteElement.IsLocalL2Proj (PKCell T) (projCell T))
    (projFace : ∀ e : Face, L2Face e →ₗ[ℝ] L2Face e)
    (hProjFace : ∀ e : Face, FiniteElement.IsLocalL2Proj (PK1Face e) (projFace e))
    (wCell : ∀ T : Cell, L2Cell T)
    (wFace : ∀ e : Face, L2Face e)
    (hwBdry : ∀ e ∈ M.boundaryFaces, projFace e (wFace e) = 0) :
    WGSpace M PKCell PK1Face :=
  (fun T ↦ ⟨projCell T (wCell T), (hProjCell T).mem_range (wCell T)⟩,
   ⟨fun e ↦ ⟨projFace e (wFace e), (hProjFace e).mem_range (wFace e)⟩,
    mem_wgBoundarySubmodule_iff.mpr fun e he ↦ Subtype.ext (hwBdry e he)⟩)

theorem wgProj_fst_apply (M : HybridHighOrder.PolytopalMesh Cell Face)
    (PKCell : ∀ T : Cell, Submodule ℝ (L2Cell T))
    (PK1Face : ∀ e : Face, Submodule ℝ (L2Face e))
    (projCell : ∀ T : Cell, L2Cell T →ₗ[ℝ] L2Cell T)
    (hProjCell : ∀ T : Cell, FiniteElement.IsLocalL2Proj (PKCell T) (projCell T))
    (projFace : ∀ e : Face, L2Face e →ₗ[ℝ] L2Face e)
    (hProjFace : ∀ e : Face, FiniteElement.IsLocalL2Proj (PK1Face e) (projFace e))
    (wCell : ∀ T : Cell, L2Cell T)
    (wFace : ∀ e : Face, L2Face e)
    (hwBdry : ∀ e ∈ M.boundaryFaces, projFace e (wFace e) = 0)
    (T : Cell) :
    ((wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace wCell wFace hwBdry).1 T :
      L2Cell T) = projCell T (wCell T) := by rfl

theorem wgProj_snd_apply (M : HybridHighOrder.PolytopalMesh Cell Face)
    (PKCell : ∀ T : Cell, Submodule ℝ (L2Cell T))
    (PK1Face : ∀ e : Face, Submodule ℝ (L2Face e))
    (projCell : ∀ T : Cell, L2Cell T →ₗ[ℝ] L2Cell T)
    (hProjCell : ∀ T : Cell, FiniteElement.IsLocalL2Proj (PKCell T) (projCell T))
    (projFace : ∀ e : Face, L2Face e →ₗ[ℝ] L2Face e)
    (hProjFace : ∀ e : Face, FiniteElement.IsLocalL2Proj (PK1Face e) (projFace e))
    (wCell : ∀ T : Cell, L2Cell T)
    (wFace : ∀ e : Face, L2Face e)
    (hwBdry : ∀ e ∈ M.boundaryFaces, projFace e (wFace e) = 0)
    (e : Face) :
    ((wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace wCell wFace hwBdry).2.1 e :
      L2Face e) = projFace e (wFace e) := by rfl

/-- **Commuting property `(3.3)`**: for every `u ∈ H^1_0(Ω)` and every cell `T`,
`∇_w (Q_h u)|_T = Π_{k+1} (∇ u)|_T`. -/
theorem weakGrad_wgProj_eq_projVec_grad [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (projCell : ∀ T : Cell, L2Cell T →ₗ[ℝ] L2Cell T)
    (hProjCell : ∀ T : Cell, FiniteElement.IsLocalL2Proj (PKCell T) (projCell T))
    (projFace : ∀ e : Face, L2Face e →ₗ[ℝ] L2Face e)
    (hProjFace : ∀ e : Face, FiniteElement.IsLocalL2Proj (PK1Face e) (projFace e))
    (projVec : ∀ T : Cell, L2Vec T →ₗ[ℝ] L2Vec T)
    (hProjVec : ∀ T : Cell, FiniteElement.IsLocalL2Proj (PK1Vec T) (projVec T))
    (hDivMem : ∀ (T : Cell) (q : PK1Vec T), divOp T q ∈ PKCell T)
    (hNormalMem : ∀ (T : Cell) (e : Face), e ∈ M.cellFaces T → ∀ q : PK1Vec T,
      normalTrace T e q ∈ PK1Face e)
    (uCell : ∀ T : Cell, L2Cell T)
    (uFace : ∀ e : Face, L2Face e)
    (gradU : ∀ T : Cell, L2Vec T)
    (huBdry : ∀ e ∈ M.boundaryFaces, projFace e (uFace e) = 0)
    (hGreenU : ∀ (T : Cell) (q : PK1Vec T),
      ⟪gradU T, (q : L2Vec T)⟫_ℝ + ⟪uCell T, divOp T q⟫_ℝ =
        ∑ e ∈ M.cellFaces T, ⟪uFace e, normalTrace T e q⟫_ℝ)
    (T : Cell) :
    localWeakGrad M divOp normalTrace
      (wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace uCell uFace huBdry) T =
      ⟨projVec T (gradU T), (hProjVec T).mem_range (gradU T)⟩ := by
  symm
  apply eq_localWeakGrad_of_forall_inner_eq
  intro q
  dsimp only [wgProj]
  have h1 : ⟪projVec T (gradU T), (q : L2Vec T)⟫_ℝ = ⟪gradU T, (q : L2Vec T)⟫_ℝ :=
    (hProjVec T).inner_eq (gradU T) q.2
  have h2 : ⟪projCell T (uCell T), divOp T q⟫_ℝ = ⟪uCell T, divOp T q⟫_ℝ :=
    (hProjCell T).inner_eq (uCell T) (hDivMem T q)
  have h3 : ∀ e ∈ M.cellFaces T,
      ⟪projFace e (uFace e), normalTrace T e q⟫_ℝ = ⟪uFace e, normalTrace T e q⟫_ℝ :=
    fun e he ↦ (hProjFace e).inner_eq (uFace e) (hNormalMem T e he q)
  rw [h1, h2, Finset.sum_congr rfl h3]
  have hg := hGreenU T q
  linarith

/-! ### 2. Consistency Identity (`(3.2)`) -/

/-- Inter-element normal-flux cancellation for single-valued `v_b ∈ V_h` (`v_b|_{∂Ω} = 0`):
if a flux `φ T e` is conservative across every interior face (`∑_{T ∋ e} φ T e = 0`), then
`∑ T, ∑_{e ∈ ∂T} ⟪φ T e, v_b e⟫ = 0`. -/
theorem sum_cellFaces_inner_flux_eq_zero [Fintype Cell]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (flux : Cell → ∀ e : Face, L2Face e)
    (hConserv : ∀ e ∈ M.interiorFaces, ∑ T ∈ M.faceCells e, flux T e = 0)
    (v : WGSpace M PKCell PK1Face) :
    ∑ T : Cell, ∑ e ∈ M.cellFaces T, ⟪flux T e, (v.2.1 e : L2Face e)⟫_ℝ = 0 := by
  have hswap :
      (∑ T : Cell, ∑ e ∈ M.cellFaces T, ⟪flux T e, (v.2.1 e : L2Face e)⟫_ℝ) =
        ∑ e : Face, ∑ T ∈ M.faceCells e, ⟪flux T e, (v.2.1 e : L2Face e)⟫_ℝ := by
    simp only [HybridHighOrder.PolytopalMesh.faceCells_def, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← Finset.sum_filter]
    congr 1
    ext e
    simp
  rw [hswap]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  by_cases he : e ∈ M.interiorFaces
  · simp_rw [← sum_inner]
    rw [hConserv e he, inner_zero_left]
  · have heb : e ∈ M.boundaryFaces := (M.mem_boundaryFaces_iff).mpr he
    have hvb0 : (v.2.1 e : L2Face e) = 0 :=
      congrArg Subtype.val ((mem_wgBoundarySubmodule_iff.mp v.2.2) e heb)
    simp [hvb0]

/-- **Consistency identity `(3.2)`**: for any weak solution `u` of `-Δ u = f` and any
`v_h = {v_0, v_b} ∈ V_h`,
`(f, v_h)_0 = (Π_{k+1} ∇ u, ∇_w v_h)_0 +`
`∑_T ∑_{e ∈ ∂T} ⟨(Π_{k+1} ∇ u - ∇ u)·n, v_0 - v_b⟩_e`. -/
theorem consistency_identity [Fintype Cell] [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (gradOp : ∀ T : Cell, PKCell T →ₗ[ℝ] L2Vec T)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (scalarTrace : ∀ T : Cell, ∀ e : Face, PKCell T →ₗ[ℝ] L2Face e)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (projVec : ∀ T : Cell, L2Vec T →ₗ[ℝ] L2Vec T)
    (hProjVec : ∀ T : Cell, FiniteElement.IsLocalL2Proj (PK1Vec T) (projVec T))
    (hGradMem : ∀ (T : Cell) (p : PKCell T), gradOp T p ∈ PK1Vec T)
    (hIBP : ∀ (T : Cell) (p : PKCell T) (q : PK1Vec T),
      ⟪gradOp T p, (q : L2Vec T)⟫_ℝ + ⟪(p : L2Cell T), divOp T q⟫_ℝ =
        ∑ e ∈ M.cellFaces T, ⟪scalarTrace T e p, normalTrace T e q⟫_ℝ)
    (f : ∀ T : Cell, L2Cell T)
    (gradU : ∀ T : Cell, L2Vec T)
    (gradUNormal : Cell → ∀ e : Face, L2Face e)
    (hFluxZero : ∀ v : WGSpace M PKCell PK1Face,
      ∑ T : Cell, ∑ e ∈ M.cellFaces T, ⟪gradUNormal T e, (v.2.1 e : L2Face e)⟫_ℝ = 0)
    (hPDE_IBP : ∀ v : WGSpace M PKCell PK1Face,
      wgRhs M PKCell PK1Face f v =
        FiniteElement.brokenInner gradU (fun T ↦ gradOp T (v.1 T)) -
          ∑ T : Cell, ∑ e ∈ M.cellFaces T, ⟪gradUNormal T e, scalarTrace T e (v.1 T)⟫_ℝ)
    (v : WGSpace M PKCell PK1Face) :
    wgRhs M PKCell PK1Face f v =
      FiniteElement.brokenInner (fun T ↦ projVec T (gradU T))
        (fun T ↦ (weakGradLM M divOp normalTrace v T : L2Vec T)) +
      ∑ T : Cell, ∑ e ∈ M.cellFaces T,
        ⟪normalTrace T e ⟨projVec T (gradU T), (hProjVec T).mem_range (gradU T)⟩ -
            gradUNormal T e,
          scalarTrace T e (v.1 T) - (v.2.1 e : L2Face e)⟫_ℝ := by
  have hpde := hPDE_IBP v
  have hflux := hFluxZero v
  have hproj_grad :
      FiniteElement.brokenInner gradU (fun T ↦ gradOp T (v.1 T)) =
        FiniteElement.brokenInner (fun T ↦ projVec T (gradU T)) (fun T ↦ gradOp T (v.1 T)) := by
    simp only [FiniteElement.brokenInner_def]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    exact ((hProjVec T).inner_eq (gradU T) (hGradMem T (v.1 T))).symm
  have hwg2_sum :
      FiniteElement.brokenInner (fun T ↦ projVec T (gradU T))
        (fun T ↦ (weakGradLM M divOp normalTrace v T : L2Vec T)) -
      FiniteElement.brokenInner (fun T ↦ projVec T (gradU T)) (fun T ↦ gradOp T (v.1 T)) =
        ∑ T : Cell, ∑ e ∈ M.cellFaces T,
          ⟪normalTrace T e ⟨projVec T (gradU T), (hProjVec T).mem_range (gradU T)⟩,
            (v.2.1 e : L2Face e) - scalarTrace T e (v.1 T)⟫_ℝ := by
    simp only [FiniteElement.brokenInner_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    let q : PK1Vec T := ⟨projVec T (gradU T), (hProjVec T).mem_range (gradU T)⟩
    have hibp := inner_localWeakGrad_sub_grad_eq M gradOp divOp scalarTrace normalTrace hIBP v T q
    rw [real_inner_comm] at hibp
    rw [weakGradLM_apply, ← inner_sub_right, hibp]
    refine Finset.sum_congr rfl fun e _ ↦ real_inner_comm _ _
  have hbdry_split :
      (∑ T : Cell, ∑ e ∈ M.cellFaces T,
        ⟪normalTrace T e ⟨projVec T (gradU T), (hProjVec T).mem_range (gradU T)⟩ -
            gradUNormal T e,
          scalarTrace T e (v.1 T) - (v.2.1 e : L2Face e)⟫_ℝ) =
      (∑ T : Cell, ∑ e ∈ M.cellFaces T,
        ⟪normalTrace T e ⟨projVec T (gradU T), (hProjVec T).mem_range (gradU T)⟩,
          scalarTrace T e (v.1 T) - (v.2.1 e : L2Face e)⟫_ℝ) -
      (∑ T : Cell, ∑ e ∈ M.cellFaces T,
        ⟪gradUNormal T e, scalarTrace T e (v.1 T) - (v.2.1 e : L2Face e)⟫_ℝ) := by
    simp only [inner_sub_left, Finset.sum_sub_distrib]
  have hbdry_neg :
      (∑ T : Cell, ∑ e ∈ M.cellFaces T,
        ⟪normalTrace T e ⟨projVec T (gradU T), (hProjVec T).mem_range (gradU T)⟩,
          scalarTrace T e (v.1 T) - (v.2.1 e : L2Face e)⟫_ℝ) =
      -(∑ T : Cell, ∑ e ∈ M.cellFaces T,
        ⟪normalTrace T e ⟨projVec T (gradU T), (hProjVec T).mem_range (gradU T)⟩,
          (v.2.1 e : L2Face e) - scalarTrace T e (v.1 T)⟫_ℝ) := by
    simp only [← Finset.sum_neg_distrib, ← inner_neg_right, neg_sub]
  have hgradU_bdry :
      (∑ T : Cell, ∑ e ∈ M.cellFaces T,
        ⟪gradUNormal T e, scalarTrace T e (v.1 T) - (v.2.1 e : L2Face e)⟫_ℝ) =
      ∑ T : Cell, ∑ e ∈ M.cellFaces T,
        ⟪gradUNormal T e, scalarTrace T e (v.1 T)⟫_ℝ := by
    simp only [inner_sub_right, Finset.sum_sub_distrib, hflux, sub_zero]
  linarith

end ProjectionsAndCommuting

/-! ### 3. BDM Interpolation, Error Equation (`(3.4)`), and Energy Estimate (`(3.5)`) -/

section EnergyAndL2Error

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

/-- Brezzi–Douglas–Marini interpolant `I_{BDM} : [H^1(T)]^d → [P_{k+1}(T)]^d` defined by the
interior gradient and facet normal moments on lines 340–346 of `max_angle.tex`. -/
def IsBDMInterpolant
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (gradOp : ∀ T : Cell, PKCell T →ₗ[ℝ] L2Vec T)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (normalTraceH1 : ∀ T : Cell, ∀ e : Face, L2Vec T →ₗ[ℝ] L2Face e)
    (bdmInterp : ∀ T : Cell, L2Vec T →ₗ[ℝ] L2Vec T) : Prop :=
  ∀ (T : Cell) (w : L2Vec T),
    ∃ hmem : bdmInterp T w ∈ PK1Vec T,
      (∀ p : PKCell T, ⟪bdmInterp T w - w, gradOp T p⟫_ℝ = 0) ∧
      (∀ e ∈ M.cellFaces T, ∀ g : PK1Face e,
        ⟪normalTrace T e ⟨bdmInterp T w, hmem⟩ - normalTraceH1 T e w,
          (g : L2Face e)⟫_ℝ = 0)

omit [Fintype Face] [DecidableEq Face] in
theorem isBDMInterpolant_iff
    {M : HybridHighOrder.PolytopalMesh Cell Face}
    {gradOp : ∀ T : Cell, PKCell T →ₗ[ℝ] L2Vec T}
    {normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e}
    {normalTraceH1 : ∀ T : Cell, ∀ e : Face, L2Vec T →ₗ[ℝ] L2Face e}
    {bdmInterp : ∀ T : Cell, L2Vec T →ₗ[ℝ] L2Vec T} :
    IsBDMInterpolant (PKCell := PKCell) (PK1Vec := PK1Vec) (PK1Face := PK1Face)
        M gradOp normalTrace normalTraceH1 bdmInterp ↔
      ∀ (T : Cell) (w : L2Vec T),
        ∃ hmem : bdmInterp T w ∈ PK1Vec T,
          (∀ p : PKCell T, ⟪bdmInterp T w - w, gradOp T p⟫_ℝ = 0) ∧
          (∀ e ∈ M.cellFaces T, ∀ g : PK1Face e,
            ⟪normalTrace T e ⟨bdmInterp T w, hmem⟩ - normalTraceH1 T e w,
              (g : L2Face e)⟫_ℝ = 0) :=
  Iff.rfl

omit [Fintype Face] [DecidableEq Face] in
theorem IsBDMInterpolant.mem_range
    {M : HybridHighOrder.PolytopalMesh Cell Face}
    {gradOp : ∀ T : Cell, PKCell T →ₗ[ℝ] L2Vec T}
    {normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e}
    {normalTraceH1 : ∀ T : Cell, ∀ e : Face, L2Vec T →ₗ[ℝ] L2Face e}
    {bdmInterp : ∀ T : Cell, L2Vec T →ₗ[ℝ] L2Vec T}
    (hBDM : IsBDMInterpolant (PKCell := PKCell) (PK1Vec := PK1Vec) (PK1Face := PK1Face)
      M gradOp normalTrace normalTraceH1 bdmInterp)
    (T : Cell) (w : L2Vec T) :
    bdmInterp T w ∈ PK1Vec T :=
  (hBDM T w).choose

/-- **Error equation `(3.4)`**: chained directly from `IsWGSolution`,
`weakGrad_wgProj_eq_projVec_grad` (`(3.3)`), `consistency_identity` (`(3.2)`),
BDM facet moment orthogonality, and `(2.3)`:
`(∇_w (Q_h u - u_h), ∇_w v_h)_0 = (Π_{k+1}∇ u - I_{BDM}∇ u, ∇_w v_h - ∇ v_0)_0`. -/
theorem error_equation_bdm [Fintype Cell] [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (gradOp : ∀ T : Cell, PKCell T →ₗ[ℝ] L2Vec T)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (scalarTrace : ∀ T : Cell, ∀ e : Face, PKCell T →ₗ[ℝ] L2Face e)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (normalTraceH1 : ∀ T : Cell, ∀ e : Face, L2Vec T →ₗ[ℝ] L2Face e)
    (projCell : ∀ T : Cell, L2Cell T →ₗ[ℝ] L2Cell T)
    (hProjCell : ∀ T : Cell, FiniteElement.IsLocalL2Proj (PKCell T) (projCell T))
    (projFace : ∀ e : Face, L2Face e →ₗ[ℝ] L2Face e)
    (hProjFace : ∀ e : Face, FiniteElement.IsLocalL2Proj (PK1Face e) (projFace e))
    (projVec : ∀ T : Cell, L2Vec T →ₗ[ℝ] L2Vec T)
    (hProjVec : ∀ T : Cell, FiniteElement.IsLocalL2Proj (PK1Vec T) (projVec T))
    (bdmInterp : ∀ T : Cell, L2Vec T →ₗ[ℝ] L2Vec T)
    (hBDM : IsBDMInterpolant (PKCell := PKCell) (PK1Vec := PK1Vec) (PK1Face := PK1Face)
      M gradOp normalTrace normalTraceH1 bdmInterp)
    (hDivMem : ∀ (T : Cell) (q : PK1Vec T), divOp T q ∈ PKCell T)
    (hNormalMem : ∀ (T : Cell) (e : Face), e ∈ M.cellFaces T → ∀ q : PK1Vec T,
      normalTrace T e q ∈ PK1Face e)
    (hGradMem : ∀ (T : Cell) (p : PKCell T), gradOp T p ∈ PK1Vec T)
    (hScalarMem : ∀ (T : Cell) (e : Face), e ∈ M.cellFaces T → ∀ p : PKCell T,
      scalarTrace T e p ∈ PK1Face e)
    (hIBP : ∀ (T : Cell) (p : PKCell T) (q : PK1Vec T),
      ⟪gradOp T p, (q : L2Vec T)⟫_ℝ + ⟪(p : L2Cell T), divOp T q⟫_ℝ =
        ∑ e ∈ M.cellFaces T, ⟪scalarTrace T e p, normalTrace T e q⟫_ℝ)
    (f : ∀ T : Cell, L2Cell T)
    (uCell : ∀ T : Cell, L2Cell T)
    (uFace : ∀ e : Face, L2Face e)
    (gradU : ∀ T : Cell, L2Vec T)
    (huBdry : ∀ e ∈ M.boundaryFaces, projFace e (uFace e) = 0)
    (hGreenU : ∀ (T : Cell) (q : PK1Vec T),
      ⟪gradU T, (q : L2Vec T)⟫_ℝ + ⟪uCell T, divOp T q⟫_ℝ =
        ∑ e ∈ M.cellFaces T, ⟪uFace e, normalTrace T e q⟫_ℝ)
    (hFluxZero : ∀ v : WGSpace M PKCell PK1Face,
      ∑ T : Cell, ∑ e ∈ M.cellFaces T,
        ⟪normalTraceH1 T e (gradU T), (v.2.1 e : L2Face e)⟫_ℝ = 0)
    (hPDE_IBP : ∀ v : WGSpace M PKCell PK1Face,
      wgRhs M PKCell PK1Face f v =
        FiniteElement.brokenInner gradU (fun T ↦ gradOp T (v.1 T)) -
          ∑ T : Cell, ∑ e ∈ M.cellFaces T,
            ⟪normalTraceH1 T e (gradU T), scalarTrace T e (v.1 T)⟫_ℝ)
    {u_h : WGSpace M PKCell PK1Face}
    (hSol : IsWGSolution M divOp normalTrace f u_h)
    (v : WGSpace M PKCell PK1Face) :
    wgBilinForm M divOp normalTrace
        (wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace uCell uFace huBdry - u_h) v =
      FiniteElement.brokenInner (fun T ↦ projVec T (gradU T) - bdmInterp T (gradU T))
        (fun T ↦ (weakGradLM M divOp normalTrace v T : L2Vec T) - gradOp T (v.1 T)) := by
  let qhU := wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace uCell uFace huBdry
  have hComm : ∀ T : Cell,
      localWeakGrad M divOp normalTrace qhU T =
        ⟨projVec T (gradU T), (hProjVec T).mem_range (gradU T)⟩ :=
    weakGrad_wgProj_eq_projVec_grad M divOp normalTrace projCell hProjCell projFace hProjFace
      projVec hProjVec hDivMem hNormalMem uCell uFace gradU huBdry hGreenU
  have hConsist := consistency_identity M gradOp divOp scalarTrace normalTrace projVec hProjVec
    hGradMem hIBP f gradU (fun T e ↦ normalTraceH1 T e (gradU T)) hFluxZero hPDE_IBP v
  have hwg_comm :
      wgBilinForm M divOp normalTrace qhU v =
        FiniteElement.brokenInner (fun T ↦ projVec T (gradU T))
          (fun T ↦ (weakGradLM M divOp normalTrace v T : L2Vec T)) := by
    simp only [wgBilinForm_def, weakGradLM_apply, hComm]
  have hsub_bilin :
      wgBilinForm M divOp normalTrace (qhU - u_h) v =
        wgBilinForm M divOp normalTrace qhU v - wgBilinForm M divOp normalTrace u_h v := by
    rw [sub_eq_add_neg, wgBilinForm_add_left,
      show -u_h = (-1 : ℝ) • u_h by simp, wgBilinForm_smul_left]
    ring
  rw [hsub_bilin, hwg_comm, (isWGSolution_iff M divOp normalTrace f u_h).mp hSol v, hConsist,
    sub_add_eq_sub_sub, sub_self, zero_sub]
  have hbdm_swap :
      (∑ T : Cell, ∑ e ∈ M.cellFaces T,
        ⟪normalTrace T e ⟨projVec T (gradU T), (hProjVec T).mem_range (gradU T)⟩ -
            normalTraceH1 T e (gradU T),
          scalarTrace T e (v.1 T) - (v.2.1 e : L2Face e)⟫_ℝ) =
      ∑ T : Cell, ∑ e ∈ M.cellFaces T,
        ⟪normalTrace T e ⟨projVec T (gradU T) - bdmInterp T (gradU T),
            Submodule.sub_mem (PK1Vec T) ((hProjVec T).mem_range (gradU T))
              (hBDM T (gradU T)).choose⟩,
          scalarTrace T e (v.1 T) - (v.2.1 e : L2Face e)⟫_ℝ := by
    refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun e he ↦ ?_
    let jump : PK1Face e :=
      ⟨scalarTrace T e (v.1 T) - (v.2.1 e : L2Face e),
        Submodule.sub_mem (PK1Face e) (hScalarMem T e he (v.1 T)) (v.2.1 e).2⟩
    have hmom := (hBDM T (gradU T)).choose_spec.2 e he jump
    have hsplit :
        (⟨projVec T (gradU T) - bdmInterp T (gradU T),
            Submodule.sub_mem (PK1Vec T) ((hProjVec T).mem_range (gradU T))
              (hBDM T (gradU T)).choose⟩ : PK1Vec T) =
          ⟨projVec T (gradU T), (hProjVec T).mem_range (gradU T)⟩ -
            ⟨bdmInterp T (gradU T), (hBDM T (gradU T)).choose⟩ := rfl
    rw [hsplit, map_sub, inner_sub_left, inner_sub_left]
    have hmom' :
        ⟪normalTrace T e ⟨bdmInterp T (gradU T), (hBDM T (gradU T)).choose⟩,
          scalarTrace T e (v.1 T) - (v.2.1 e : L2Face e)⟫_ℝ =
        ⟪normalTraceH1 T e (gradU T),
          scalarTrace T e (v.1 T) - (v.2.1 e : L2Face e)⟫_ℝ := by
      have h0 := hmom
      rw [inner_sub_left] at h0
      linarith
    linarith
  rw [hbdm_swap, ← Finset.sum_neg_distrib]
  simp only [FiniteElement.brokenInner_def]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  let q_err : PK1Vec T :=
    ⟨projVec T (gradU T) - bdmInterp T (gradU T),
      Submodule.sub_mem (PK1Vec T) ((hProjVec T).mem_range (gradU T))
        (hBDM T (gradU T)).choose⟩
  have hibp := inner_localWeakGrad_sub_grad_eq M gradOp divOp scalarTrace normalTrace hIBP v T q_err
  rw [real_inner_comm] at hibp
  have hneg :
      -(∑ e ∈ M.cellFaces T,
        ⟪normalTrace T e q_err, scalarTrace T e (v.1 T) - (v.2.1 e : L2Face e)⟫_ℝ) =
      ∑ e ∈ M.cellFaces T,
        ⟪(v.2.1 e : L2Face e) - scalarTrace T e (v.1 T), normalTrace T e q_err⟫_ℝ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [real_inner_comm, ← neg_sub (v.2.1 e : L2Face e), inner_neg_left, neg_neg]
  rw [hneg, ← hibp, weakGradLM_apply]

/-- **Energy supercloseness estimate `(3.5)`**: chained directly from `IsWGSolution`,
`weakGrad_wgProj_eq_projVec_grad`, `error_equation_bdm`, and Lemma 2.1 (`HasWeakGradGradientBound`):
`‖Π_{k+1}∇ u - ∇_w u_h‖_0 ≤ C_E h^{k+2} |u|_{k+3}`. -/
theorem weakGrad_error_bound [Fintype Cell] [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    {M : HybridHighOrder.PolytopalMesh Cell Face}
    {gradOp : ∀ T : Cell, PKCell T →ₗ[ℝ] L2Vec T}
    {divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T}
    {scalarTrace : ∀ T : Cell, ∀ e : Face, PKCell T →ₗ[ℝ] L2Face e}
    {normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e}
    {normalTraceH1 : ∀ T : Cell, ∀ e : Face, L2Vec T →ₗ[ℝ] L2Face e}
    {projCell : ∀ T : Cell, L2Cell T →ₗ[ℝ] L2Cell T}
    {hProjCell : ∀ T : Cell, FiniteElement.IsLocalL2Proj (PKCell T) (projCell T)}
    {projFace : ∀ e : Face, L2Face e →ₗ[ℝ] L2Face e}
    {hProjFace : ∀ e : Face, FiniteElement.IsLocalL2Proj (PK1Face e) (projFace e)}
    {projVec : ∀ T : Cell, L2Vec T →ₗ[ℝ] L2Vec T}
    {hProjVec : ∀ T : Cell, FiniteElement.IsLocalL2Proj (PK1Vec T) (projVec T)}
    {bdmInterp : ∀ T : Cell, L2Vec T →ₗ[ℝ] L2Vec T}
    (hBDM : IsBDMInterpolant (PKCell := PKCell) (PK1Vec := PK1Vec) (PK1Face := PK1Face)
      M gradOp normalTrace normalTraceH1 bdmInterp)
    (hDivMem : ∀ (T : Cell) (q : PK1Vec T), divOp T q ∈ PKCell T)
    (hNormalMem : ∀ (T : Cell) (e : Face), e ∈ M.cellFaces T → ∀ q : PK1Vec T,
      normalTrace T e q ∈ PK1Face e)
    (hGradMem : ∀ (T : Cell) (p : PKCell T), gradOp T p ∈ PK1Vec T)
    (hScalarMem : ∀ (T : Cell) (e : Face), e ∈ M.cellFaces T → ∀ p : PKCell T,
      scalarTrace T e p ∈ PK1Face e)
    (hIBP : ∀ (T : Cell) (p : PKCell T) (q : PK1Vec T),
      ⟪gradOp T p, (q : L2Vec T)⟫_ℝ + ⟪(p : L2Cell T), divOp T q⟫_ℝ =
        ∑ e ∈ M.cellFaces T, ⟪scalarTrace T e p, normalTrace T e q⟫_ℝ)
    {k : ℕ}
    {C_grad C_approx h semiNormU : ℝ}
    (hGradBound : HasWeakGradGradientBound (PKCell := PKCell) (PK1Face := PK1Face)
      M gradOp divOp normalTrace C_grad)
    (f : ∀ T : Cell, L2Cell T)
    (uCell : ∀ T : Cell, L2Cell T)
    (uFace : ∀ e : Face, L2Face e)
    (gradU : ∀ T : Cell, L2Vec T)
    (huBdry : ∀ e ∈ M.boundaryFaces, projFace e (uFace e) = 0)
    (hGreenU : ∀ (T : Cell) (q : PK1Vec T),
      ⟪gradU T, (q : L2Vec T)⟫_ℝ + ⟪uCell T, divOp T q⟫_ℝ =
        ∑ e ∈ M.cellFaces T, ⟪uFace e, normalTrace T e q⟫_ℝ)
    (hFluxZero : ∀ v : WGSpace M PKCell PK1Face,
      ∑ T : Cell, ∑ e ∈ M.cellFaces T,
        ⟪normalTraceH1 T e (gradU T), (v.2.1 e : L2Face e)⟫_ℝ = 0)
    (hPDE_IBP : ∀ v : WGSpace M PKCell PK1Face,
      wgRhs M PKCell PK1Face f v =
        FiniteElement.brokenInner gradU (fun T ↦ gradOp T (v.1 T)) -
          ∑ T : Cell, ∑ e ∈ M.cellFaces T,
            ⟪normalTraceH1 T e (gradU T), scalarTrace T e (v.1 T)⟫_ℝ)
    (hApproxL2 : FiniteElement.brokenNorm (fun T ↦ projVec T (gradU T) - gradU T) ≤
      C_approx * h ^ (k + 2) * semiNormU)
    (hApproxBDM : FiniteElement.brokenNorm (fun T ↦ gradU T - bdmInterp T (gradU T)) ≤
      C_approx * h ^ (k + 2) * semiNormU)
    {u_h : WGSpace M PKCell PK1Face}
    (hSol : IsWGSolution M divOp normalTrace f u_h) :
    FiniteElement.brokenNorm
        (fun T ↦ projVec T (gradU T) - (weakGradLM M divOp normalTrace u_h T : L2Vec T)) ≤
      (2 * C_approx * (C_grad + 1)) * h ^ (k + 2) * semiNormU := by
  let qhU := wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace uCell uFace huBdry
  let e_h : WGSpace M PKCell PK1Face := qhU - u_h
  have hComm := weakGrad_wgProj_eq_projVec_grad M divOp normalTrace projCell hProjCell
    projFace hProjFace projVec hProjVec hDivMem hNormalMem uCell uFace gradU huBdry hGreenU
  have hErrEq := error_equation_bdm M gradOp divOp scalarTrace normalTrace normalTraceH1
    projCell hProjCell projFace hProjFace projVec hProjVec bdmInterp hBDM hDivMem hNormalMem
    hGradMem hScalarMem hIBP f uCell uFace gradU huBdry hGreenU hFluxZero hPDE_IBP hSol
  have he_wg :
      (fun T ↦ (weakGradLM M divOp normalTrace e_h T : L2Vec T)) =
        fun T ↦ projVec T (gradU T) - (weakGradLM M divOp normalTrace u_h T : L2Vec T) := by
    ext T
    have hmap : weakGradLM M divOp normalTrace (qhU - u_h) T =
        weakGradLM M divOp normalTrace qhU T - weakGradLM M divOp normalTrace u_h T := by
      rw [map_sub, Pi.sub_apply]
    change (weakGradLM M divOp normalTrace (qhU - u_h) T : L2Vec T) = _
    rw [hmap, Submodule.coe_sub, weakGradLM_apply, hComm]
  have hdiff_split :
      (fun T ↦ projVec T (gradU T) - bdmInterp T (gradU T)) =
        (fun T ↦ projVec T (gradU T) - gradU T) +
          (fun T ↦ gradU T - bdmInterp T (gradU T)) := by
    ext T
    simp [sub_add_sub_cancel]
  have hdiff_norm :
      FiniteElement.brokenNorm (fun T ↦ projVec T (gradU T) - bdmInterp T (gradU T)) ≤
        2 * C_approx * h ^ (k + 2) * semiNormU := by
    rw [hdiff_split]
    calc
      FiniteElement.brokenNorm ((fun T ↦ projVec T (gradU T) - gradU T) +
          (fun T ↦ gradU T - bdmInterp T (gradU T)))
          ≤ FiniteElement.brokenNorm (fun T ↦ projVec T (gradU T) - gradU T) +
              FiniteElement.brokenNorm (fun T ↦ gradU T - bdmInterp T (gradU T)) :=
            FiniteElement.brokenNorm_add_le _ _
      _ ≤ C_approx * h ^ (k + 2) * semiNormU + C_approx * h ^ (k + 2) * semiNormU :=
            add_le_add hApproxL2 hApproxBDM
      _ = 2 * C_approx * h ^ (k + 2) * semiNormU := by ring
  have htest_split :
      (fun T ↦ (weakGradLM M divOp normalTrace e_h T : L2Vec T) - gradOp T (e_h.1 T)) =
        (fun T ↦ (weakGradLM M divOp normalTrace e_h T : L2Vec T)) +
          (-1 : ℝ) • (fun T ↦ gradOp T (e_h.1 T)) := by
    ext T
    simp [sub_eq_add_neg]
  have htest_norm :
      FiniteElement.brokenNorm
        (fun T ↦ (weakGradLM M divOp normalTrace e_h T : L2Vec T) - gradOp T (e_h.1 T)) ≤
        (C_grad + 1) *
          FiniteElement.brokenNorm
            (fun T ↦ (weakGradLM M divOp normalTrace e_h T : L2Vec T)) := by
    rw [htest_split]
    calc
      FiniteElement.brokenNorm ((fun T ↦ (weakGradLM M divOp normalTrace e_h T : L2Vec T)) +
          (-1 : ℝ) • (fun T ↦ gradOp T (e_h.1 T)))
          ≤ FiniteElement.brokenNorm
              (fun T ↦ (weakGradLM M divOp normalTrace e_h T : L2Vec T)) +
              FiniteElement.brokenNorm ((-1 : ℝ) • (fun T ↦ gradOp T (e_h.1 T))) :=
            FiniteElement.brokenNorm_add_le _ _
      _ ≤ 1 * FiniteElement.brokenNorm
                (fun T ↦ (weakGradLM M divOp normalTrace e_h T : L2Vec T)) +
              C_grad *
                FiniteElement.brokenNorm
                  (fun T ↦ (weakGradLM M divOp normalTrace e_h T : L2Vec T)) := by
            rw [FiniteElement.brokenNorm_smul, abs_neg, abs_one, one_mul]
            exact add_le_add (le_of_eq (one_mul _).symm) (hGradBound.le e_h)
      _ = (C_grad + 1) *
            FiniteElement.brokenNorm
              (fun T ↦ (weakGradLM M divOp normalTrace e_h T : L2Vec T)) := by ring
  have hnonneg_rhs : 0 ≤ C_approx * h ^ (k + 2) * semiNormU :=
    (FiniteElement.brokenNorm_nonneg _).trans hApproxL2
  have hsq :
      FiniteElement.brokenNorm (fun T ↦ (weakGradLM M divOp normalTrace e_h T : L2Vec T)) ^ 2 ≤
        ((2 * C_approx * (C_grad + 1)) * h ^ (k + 2) * semiNormU) *
          FiniteElement.brokenNorm
            (fun T ↦ (weakGradLM M divOp normalTrace e_h T : L2Vec T)) := by
    rw [FiniteElement.sq_brokenNorm, ← FiniteElement.brokenInner_self, ← wgBilinForm_def,
      hErrEq e_h]
    calc
      FiniteElement.brokenInner (fun T ↦ projVec T (gradU T) - bdmInterp T (gradU T))
          (fun T ↦ (weakGradLM M divOp normalTrace e_h T : L2Vec T) - gradOp T (e_h.1 T))
          ≤ |FiniteElement.brokenInner (fun T ↦ projVec T (gradU T) - bdmInterp T (gradU T))
              (fun T ↦ (weakGradLM M divOp normalTrace e_h T : L2Vec T) -
                gradOp T (e_h.1 T))| :=
            le_abs_self _
      _ ≤ FiniteElement.brokenNorm (fun T ↦ projVec T (gradU T) - bdmInterp T (gradU T)) *
            FiniteElement.brokenNorm (fun T ↦ (weakGradLM M divOp normalTrace e_h T : L2Vec T) -
              gradOp T (e_h.1 T)) :=
            FiniteElement.abs_brokenInner_le _ _
      _ ≤ (2 * C_approx * h ^ (k + 2) * semiNormU) *
            ((C_grad + 1) *
              FiniteElement.brokenNorm
                (fun T ↦ (weakGradLM M divOp normalTrace e_h T : L2Vec T))) :=
            mul_le_mul hdiff_norm htest_norm (FiniteElement.brokenNorm_nonneg _) (by linarith)
      _ = ((2 * C_approx * (C_grad + 1)) * h ^ (k + 2) * semiNormU) *
            FiniteElement.brokenNorm
              (fun T ↦ (weakGradLM M divOp normalTrace e_h T : L2Vec T)) := by ring
  rw [← he_wg]
  by_cases hzero :
      FiniteElement.brokenNorm (fun T ↦ (weakGradLM M divOp normalTrace e_h T : L2Vec T)) = 0
  · rw [hzero]
    have hcg : 0 ≤ C_grad + 1 := by linarith [hGradBound.pos]
    nlinarith
  · have hpos : 0 < FiniteElement.brokenNorm
        (fun T ↦ (weakGradLM M divOp normalTrace e_h T : L2Vec T)) :=
      lt_of_le_of_ne (FiniteElement.brokenNorm_nonneg _) (Ne.symm hzero)
    rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq hpos

/-- **Aubin–Nitsche $L^2$ duality identity** (`max_angle.tex`, lines 362–373): chained directly
from `IsWGSolution`, `weakGrad_wgProj_eq_projVec_grad`, `consistency_identity` (applied to the
dual problem `-Δ w = (Q_h u)_0 - u_0`), and `error_equation_bdm`. -/
theorem l2_duality_identity [Fintype Cell] [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (gradOp : ∀ T : Cell, PKCell T →ₗ[ℝ] L2Vec T)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (scalarTrace : ∀ T : Cell, ∀ e : Face, PKCell T →ₗ[ℝ] L2Face e)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (normalTraceH1 : ∀ T : Cell, ∀ e : Face, L2Vec T →ₗ[ℝ] L2Face e)
    (projCell : ∀ T : Cell, L2Cell T →ₗ[ℝ] L2Cell T)
    (hProjCell : ∀ T : Cell, FiniteElement.IsLocalL2Proj (PKCell T) (projCell T))
    (projFace : ∀ e : Face, L2Face e →ₗ[ℝ] L2Face e)
    (hProjFace : ∀ e : Face, FiniteElement.IsLocalL2Proj (PK1Face e) (projFace e))
    (projVec : ∀ T : Cell, L2Vec T →ₗ[ℝ] L2Vec T)
    (hProjVec : ∀ T : Cell, FiniteElement.IsLocalL2Proj (PK1Vec T) (projVec T))
    (bdmInterp : ∀ T : Cell, L2Vec T →ₗ[ℝ] L2Vec T)
    (hBDM : IsBDMInterpolant (PKCell := PKCell) (PK1Vec := PK1Vec) (PK1Face := PK1Face)
      M gradOp normalTrace normalTraceH1 bdmInterp)
    (hDivMem : ∀ (T : Cell) (q : PK1Vec T), divOp T q ∈ PKCell T)
    (hNormalMem : ∀ (T : Cell) (e : Face), e ∈ M.cellFaces T → ∀ q : PK1Vec T,
      normalTrace T e q ∈ PK1Face e)
    (hGradMem : ∀ (T : Cell) (p : PKCell T), gradOp T p ∈ PK1Vec T)
    (hScalarMem : ∀ (T : Cell) (e : Face), e ∈ M.cellFaces T → ∀ p : PKCell T,
      scalarTrace T e p ∈ PK1Face e)
    (hIBP : ∀ (T : Cell) (p : PKCell T) (q : PK1Vec T),
      ⟪gradOp T p, (q : L2Vec T)⟫_ℝ + ⟪(p : L2Cell T), divOp T q⟫_ℝ =
        ∑ e ∈ M.cellFaces T, ⟪scalarTrace T e p, normalTrace T e q⟫_ℝ)
    (f : ∀ T : Cell, L2Cell T)
    (uCell : ∀ T : Cell, L2Cell T)
    (uFace : ∀ e : Face, L2Face e)
    (gradU : ∀ T : Cell, L2Vec T)
    (huBdry : ∀ e ∈ M.boundaryFaces, projFace e (uFace e) = 0)
    (hGreenU : ∀ (T : Cell) (q : PK1Vec T),
      ⟪gradU T, (q : L2Vec T)⟫_ℝ + ⟪uCell T, divOp T q⟫_ℝ =
        ∑ e ∈ M.cellFaces T, ⟪uFace e, normalTrace T e q⟫_ℝ)
    (hFluxZeroU : ∀ v : WGSpace M PKCell PK1Face,
      ∑ T : Cell, ∑ e ∈ M.cellFaces T,
        ⟪normalTraceH1 T e (gradU T), (v.2.1 e : L2Face e)⟫_ℝ = 0)
    (hPDE_IBP_U : ∀ v : WGSpace M PKCell PK1Face,
      wgRhs M PKCell PK1Face f v =
        FiniteElement.brokenInner gradU (fun T ↦ gradOp T (v.1 T)) -
          ∑ T : Cell, ∑ e ∈ M.cellFaces T,
            ⟪normalTraceH1 T e (gradU T), scalarTrace T e (v.1 T)⟫_ℝ)
    {u_h : WGSpace M PKCell PK1Face}
    (hSol : IsWGSolution M divOp normalTrace f u_h)
    (wCell : ∀ T : Cell, L2Cell T)
    (wFace : ∀ e : Face, L2Face e)
    (gradW : ∀ T : Cell, L2Vec T)
    (hwBdry : ∀ e ∈ M.boundaryFaces, projFace e (wFace e) = 0)
    (hGreenW : ∀ (T : Cell) (q : PK1Vec T),
      ⟪gradW T, (q : L2Vec T)⟫_ℝ + ⟪wCell T, divOp T q⟫_ℝ =
        ∑ e ∈ M.cellFaces T, ⟪wFace e, normalTrace T e q⟫_ℝ)
    (hFluxZeroW : ∀ v : WGSpace M PKCell PK1Face,
      ∑ T : Cell, ∑ e ∈ M.cellFaces T,
        ⟪normalTraceH1 T e (gradW T), (v.2.1 e : L2Face e)⟫_ℝ = 0)
    (hDualPDE_IBP : ∀ v : WGSpace M PKCell PK1Face,
      wgRhs M PKCell PK1Face
          (fun T ↦
            ((wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace uCell uFace huBdry).1
              T : L2Cell T) - (u_h.1 T : L2Cell T)) v =
        FiniteElement.brokenInner gradW (fun T ↦ gradOp T (v.1 T)) -
          ∑ T : Cell, ∑ e ∈ M.cellFaces T,
            ⟪normalTraceH1 T e (gradW T), scalarTrace T e (v.1 T)⟫_ℝ)
    (hCellIBP_W : ∀ (T : Cell) (q : PK1Vec T),
      ⟪gradW T -
          gradOp T
            ((wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace wCell wFace hwBdry).1
              T),
          (q : L2Vec T)⟫_ℝ +
        ⟪wCell T -
          ((wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace wCell wFace hwBdry).1
            T : L2Cell T),
          divOp T q⟫_ℝ =
        ∑ e ∈ M.cellFaces T,
          ⟪wFace e -
              scalarTrace T e
                ((wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace
                  wCell wFace hwBdry).1 T),
            normalTrace T e q⟫_ℝ) :
    let qhU := wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace uCell uFace huBdry
    let qhW := wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace wCell wFace hwBdry
    FiniteElement.brokenInner (fun T ↦ (qhU.1 T : L2Cell T) - (u_h.1 T : L2Cell T))
        (fun T ↦ (qhU.1 T : L2Cell T) - (u_h.1 T : L2Cell T)) =
      FiniteElement.brokenInner
        (fun T ↦ divOp T ⟨projVec T (gradU T) - bdmInterp T (gradU T),
          Submodule.sub_mem (PK1Vec T) ((hProjVec T).mem_range (gradU T))
            (hBDM.mem_range T (gradU T))⟩)
        (fun T ↦ wCell T - (qhW.1 T : L2Cell T)) +
      FiniteElement.brokenInner
        (fun T ↦ projVec T (gradU T) - bdmInterp T (gradU T))
        (fun T ↦ gradW T - gradOp T (qhW.1 T)) +
      FiniteElement.brokenInner
        (fun T ↦ projVec T (gradW T) - bdmInterp T (gradW T))
        (fun T ↦ gradOp T ((qhU - u_h).1 T) -
          (weakGradLM M divOp normalTrace (qhU - u_h) T : L2Vec T)) := by
  dsimp only
  let qhU := wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace uCell uFace huBdry
  let qhW := wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace wCell wFace hwBdry
  let e_h : WGSpace M PKCell PK1Face := qhU - u_h
  have hCommW : ∀ T : Cell,
      localWeakGrad M divOp normalTrace qhW T =
        ⟨projVec T (gradW T), (hProjVec T).mem_range (gradW T)⟩ :=
    weakGrad_wgProj_eq_projVec_grad M divOp normalTrace projCell hProjCell projFace hProjFace
      projVec hProjVec hDivMem hNormalMem wCell wFace gradW hwBdry hGreenW
  have hDualConsist := consistency_identity M gradOp divOp scalarTrace normalTrace projVec hProjVec
    hGradMem hIBP (fun T ↦ (qhU.1 T : L2Cell T) - (u_h.1 T : L2Cell T)) gradW
    (fun T e ↦ normalTraceH1 T e (gradW T)) hFluxZeroW hDualPDE_IBP e_h
  have hPrimalErrEq := error_equation_bdm M gradOp divOp scalarTrace normalTrace normalTraceH1
    projCell hProjCell projFace hProjFace projVec hProjVec bdmInterp hBDM hDivMem hNormalMem
    hGradMem hScalarMem hIBP f uCell uFace gradU huBdry hGreenU hFluxZeroU hPDE_IBP_U hSol qhW
  have hterm12 :
      FiniteElement.brokenInner (fun T ↦ projVec T (gradW T))
        (fun T ↦ (weakGradLM M divOp normalTrace e_h T : L2Vec T)) =
      FiniteElement.brokenInner
        (fun T ↦ divOp T ⟨projVec T (gradU T) - bdmInterp T (gradU T),
          Submodule.sub_mem (PK1Vec T) ((hProjVec T).mem_range (gradU T))
            (hBDM.mem_range T (gradU T))⟩)
        (fun T ↦ wCell T - (qhW.1 T : L2Cell T)) +
      FiniteElement.brokenInner
        (fun T ↦ projVec T (gradU T) - bdmInterp T (gradU T))
        (fun T ↦ gradW T - gradOp T (qhW.1 T)) := by
    have hcomm_symm :
        FiniteElement.brokenInner (fun T ↦ projVec T (gradW T))
          (fun T ↦ (weakGradLM M divOp normalTrace e_h T : L2Vec T)) =
        wgBilinForm M divOp normalTrace e_h qhW := by
      rw [wgBilinForm_symm, wgBilinForm_def]
      simp only [FiniteElement.brokenInner_def, weakGradLM_apply, hCommW]
    rw [hcomm_symm, hPrimalErrEq, FiniteElement.brokenInner_def, FiniteElement.brokenInner_def,
      FiniteElement.brokenInner_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    let q_u : PK1Vec T :=
      ⟨projVec T (gradU T) - bdmInterp T (gradU T),
        Submodule.sub_mem (PK1Vec T) ((hProjVec T).mem_range (gradU T))
          (hBDM.mem_range T (gradU T))⟩
    have hibp_qhw := inner_localWeakGrad_sub_grad_eq M gradOp divOp scalarTrace normalTrace
      hIBP qhW T q_u
    rw [real_inner_comm] at hibp_qhw
    have h1 :
        ⟪(q_u : L2Vec T),
          (weakGradLM M divOp normalTrace qhW T : L2Vec T) - gradOp T (qhW.1 T)⟫_ℝ =
        -(∑ e ∈ M.cellFaces T,
          ⟪normalTrace T e q_u, scalarTrace T e (qhW.1 T) - (qhW.2.1 e : L2Face e)⟫_ℝ) := by
      rw [weakGradLM_apply, hibp_qhw, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [real_inner_comm, ← neg_sub (scalarTrace T e (qhW.1 T)), inner_neg_right]
    have h2 :
        ∑ e ∈ M.cellFaces T,
          ⟪normalTrace T e q_u, scalarTrace T e (qhW.1 T) - (qhW.2.1 e : L2Face e)⟫_ℝ =
        -(∑ e ∈ M.cellFaces T,
          ⟪wFace e - scalarTrace T e (qhW.1 T), normalTrace T e q_u⟫_ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have horth_face :
          ⟪(qhW.2.1 e : L2Face e) - wFace e, normalTrace T e q_u⟫_ℝ = 0 := by
        dsimp only [qhW]
        rw [wgProj_snd_apply]
        exact (hProjFace e).inner_sub_eq_zero (wFace e) (hNormalMem T e he q_u)
      rw [real_inner_comm]
      have hdiff_id :
          scalarTrace T e (qhW.1 T) - (qhW.2.1 e : L2Face e) =
            -((wFace e - scalarTrace T e (qhW.1 T)) + ((qhW.2.1 e : L2Face e) - wFace e)) := by
        abel
      rw [hdiff_id, inner_neg_left, inner_add_left, horth_face, add_zero]
    have hcell := hCellIBP_W T q_u
    change ⟪gradW T - gradOp T (qhW.1 T), (q_u : L2Vec T)⟫_ℝ +
        ⟪wCell T - (qhW.1 T : L2Cell T), divOp T q_u⟫_ℝ =
      ∑ e ∈ M.cellFaces T,
        ⟪wFace e - scalarTrace T e (qhW.1 T), normalTrace T e q_u⟫_ℝ at hcell
    have hcomm1 :
        ⟪divOp T q_u, wCell T - (qhW.1 T : L2Cell T)⟫_ℝ =
          ⟪wCell T - (qhW.1 T : L2Cell T), divOp T q_u⟫_ℝ := real_inner_comm _ _
    have hcomm2 :
        ⟪(q_u : L2Vec T), gradW T - gradOp T (qhW.1 T)⟫_ℝ =
          ⟪gradW T - gradOp T (qhW.1 T), (q_u : L2Vec T)⟫_ℝ := real_inner_comm _ _
    rw [hcomm1, hcomm2]
    change ⟪(q_u : L2Vec T),
        (weakGradLM M divOp normalTrace qhW T : L2Vec T) - gradOp T (qhW.1 T)⟫_ℝ =
      ⟪wCell T - (qhW.1 T : L2Cell T), divOp T q_u⟫_ℝ +
        ⟪gradW T - gradOp T (qhW.1 T), (q_u : L2Vec T)⟫_ℝ
    linarith
  have hterm3 :
      (∑ T : Cell, ∑ e ∈ M.cellFaces T,
        ⟪normalTrace T e ⟨projVec T (gradW T), (hProjVec T).mem_range (gradW T)⟩ -
            normalTraceH1 T e (gradW T),
          scalarTrace T e (e_h.1 T) - (e_h.2.1 e : L2Face e)⟫_ℝ) =
      FiniteElement.brokenInner
        (fun T ↦ projVec T (gradW T) - bdmInterp T (gradW T))
        (fun T ↦ gradOp T (e_h.1 T) - (weakGradLM M divOp normalTrace e_h T : L2Vec T)) := by
    rw [FiniteElement.brokenInner_def]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    let q_w : PK1Vec T :=
      ⟨projVec T (gradW T) - bdmInterp T (gradW T),
        Submodule.sub_mem (PK1Vec T) ((hProjVec T).mem_range (gradW T))
          (hBDM T (gradW T)).choose⟩
    have hibp_eh := inner_localWeakGrad_sub_grad_eq M gradOp divOp scalarTrace normalTrace
      hIBP e_h T q_w
    rw [real_inner_comm] at hibp_eh
    have hswap_bdm :
        (∑ e ∈ M.cellFaces T,
          ⟪normalTrace T e ⟨projVec T (gradW T), (hProjVec T).mem_range (gradW T)⟩ -
              normalTraceH1 T e (gradW T),
            scalarTrace T e (e_h.1 T) - (e_h.2.1 e : L2Face e)⟫_ℝ) =
        ∑ e ∈ M.cellFaces T,
          ⟪normalTrace T e q_w, scalarTrace T e (e_h.1 T) - (e_h.2.1 e : L2Face e)⟫_ℝ := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      let jump : PK1Face e :=
        ⟨scalarTrace T e (e_h.1 T) - (e_h.2.1 e : L2Face e),
          Submodule.sub_mem (PK1Face e) (hScalarMem T e he (e_h.1 T)) (e_h.2.1 e).2⟩
      have hmom := (hBDM T (gradW T)).choose_spec.2 e he jump
      have hsplit : q_w =
          ⟨projVec T (gradW T), (hProjVec T).mem_range (gradW T)⟩ -
            ⟨bdmInterp T (gradW T), (hBDM T (gradW T)).choose⟩ := rfl
      rw [hsplit, map_sub, inner_sub_left, inner_sub_left]
      rw [inner_sub_left] at hmom
      linarith
    rw [hswap_bdm]
    have hsum_eq :
        (∑ e ∈ M.cellFaces T,
          ⟪normalTrace T e q_w, scalarTrace T e (e_h.1 T) - (e_h.2.1 e : L2Face e)⟫_ℝ) =
        -(∑ e ∈ M.cellFaces T,
          ⟪(e_h.2.1 e : L2Face e) - scalarTrace T e (e_h.1 T), normalTrace T e q_w⟫_ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [real_inner_comm, ← neg_sub (e_h.2.1 e : L2Face e), inner_neg_left]
    rw [hsum_eq, ← hibp_eh, ← neg_sub (gradOp T (e_h.1 T)), inner_neg_right, neg_neg,
      weakGradLM_apply]
  have hwgRhs_eq :
      wgRhs M PKCell PK1Face
          (fun T ↦ (qhU.1 T : L2Cell T) - (u_h.1 T : L2Cell T)) e_h =
        FiniteElement.brokenInner (fun T ↦ (qhU.1 T : L2Cell T) - (u_h.1 T : L2Cell T))
          (fun T ↦ (qhU.1 T : L2Cell T) - (u_h.1 T : L2Cell T)) :=
    wgRhs_def M PKCell PK1Face _ e_h
  rw [← hwgRhs_eq, hDualConsist, hterm12, hterm3]

/-- **Aubin–Nitsche $L^2$ superconvergence estimate (`(3.6)`–`(3.7)`)**: chained
directly from `IsWGSolution`, `l2_duality_identity`, `weakGrad_error_bound`,
`HasWeakGradGradientBound`, and elliptic regularity `(3.7)`:
`‖Π_k u - u_0‖_0 ≤ C_{L^2} h^{k+3} |u|_{k+3}`. -/
theorem l2_error_bound [Fintype Cell] [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    {M : HybridHighOrder.PolytopalMesh Cell Face}
    {gradOp : ∀ T : Cell, PKCell T →ₗ[ℝ] L2Vec T}
    {divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T}
    {scalarTrace : ∀ T : Cell, ∀ e : Face, PKCell T →ₗ[ℝ] L2Face e}
    {normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e}
    {normalTraceH1 : ∀ T : Cell, ∀ e : Face, L2Vec T →ₗ[ℝ] L2Face e}
    {projCell : ∀ T : Cell, L2Cell T →ₗ[ℝ] L2Cell T}
    {hProjCell : ∀ T : Cell, FiniteElement.IsLocalL2Proj (PKCell T) (projCell T)}
    {projFace : ∀ e : Face, L2Face e →ₗ[ℝ] L2Face e}
    {hProjFace : ∀ e : Face, FiniteElement.IsLocalL2Proj (PK1Face e) (projFace e)}
    {projVec : ∀ T : Cell, L2Vec T →ₗ[ℝ] L2Vec T}
    {hProjVec : ∀ T : Cell, FiniteElement.IsLocalL2Proj (PK1Vec T) (projVec T)}
    {bdmInterp : ∀ T : Cell, L2Vec T →ₗ[ℝ] L2Vec T}
    (hBDM : IsBDMInterpolant (PKCell := PKCell) (PK1Vec := PK1Vec) (PK1Face := PK1Face)
      M gradOp normalTrace normalTraceH1 bdmInterp)
    (hDivMem : ∀ (T : Cell) (q : PK1Vec T), divOp T q ∈ PKCell T)
    (hNormalMem : ∀ (T : Cell) (e : Face), e ∈ M.cellFaces T → ∀ q : PK1Vec T,
      normalTrace T e q ∈ PK1Face e)
    (hGradMem : ∀ (T : Cell) (p : PKCell T), gradOp T p ∈ PK1Vec T)
    (hScalarMem : ∀ (T : Cell) (e : Face), e ∈ M.cellFaces T → ∀ p : PKCell T,
      scalarTrace T e p ∈ PK1Face e)
    (hIBP : ∀ (T : Cell) (p : PKCell T) (q : PK1Vec T),
      ⟪gradOp T p, (q : L2Vec T)⟫_ℝ + ⟪(p : L2Cell T), divOp T q⟫_ℝ =
        ∑ e ∈ M.cellFaces T, ⟪scalarTrace T e p, normalTrace T e q⟫_ℝ)
    {k : ℕ}
    {C_grad C_approx C1 C2 C3 C_reg h semiNormU semiNormW : ℝ}
    (hh : 0 ≤ h) (hsemiU : 0 ≤ semiNormU) (hsemiW : 0 ≤ semiNormW)
    (hCapprox : 0 ≤ C_approx) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hC3 : 0 ≤ C3) (hCreg : 0 ≤ C_reg)
    (hGradBound : HasWeakGradGradientBound (PKCell := PKCell) (PK1Face := PK1Face)
      M gradOp divOp normalTrace C_grad)
    (f : ∀ T : Cell, L2Cell T)
    (uCell : ∀ T : Cell, L2Cell T)
    (uFace : ∀ e : Face, L2Face e)
    (gradU : ∀ T : Cell, L2Vec T)
    (huBdry : ∀ e ∈ M.boundaryFaces, projFace e (uFace e) = 0)
    (hGreenU : ∀ (T : Cell) (q : PK1Vec T),
      ⟪gradU T, (q : L2Vec T)⟫_ℝ + ⟪uCell T, divOp T q⟫_ℝ =
        ∑ e ∈ M.cellFaces T, ⟪uFace e, normalTrace T e q⟫_ℝ)
    (hFluxZeroU : ∀ v : WGSpace M PKCell PK1Face,
      ∑ T : Cell, ∑ e ∈ M.cellFaces T,
        ⟪normalTraceH1 T e (gradU T), (v.2.1 e : L2Face e)⟫_ℝ = 0)
    (hPDE_IBP_U : ∀ v : WGSpace M PKCell PK1Face,
      wgRhs M PKCell PK1Face f v =
        FiniteElement.brokenInner gradU (fun T ↦ gradOp T (v.1 T)) -
          ∑ T : Cell, ∑ e ∈ M.cellFaces T,
            ⟪normalTraceH1 T e (gradU T), scalarTrace T e (v.1 T)⟫_ℝ)
    {u_h : WGSpace M PKCell PK1Face}
    (hSol : IsWGSolution M divOp normalTrace f u_h)
    (wCell : ∀ T : Cell, L2Cell T)
    (wFace : ∀ e : Face, L2Face e)
    (gradW : ∀ T : Cell, L2Vec T)
    (hwBdry : ∀ e ∈ M.boundaryFaces, projFace e (wFace e) = 0)
    (hGreenW : ∀ (T : Cell) (q : PK1Vec T),
      ⟪gradW T, (q : L2Vec T)⟫_ℝ + ⟪wCell T, divOp T q⟫_ℝ =
        ∑ e ∈ M.cellFaces T, ⟪wFace e, normalTrace T e q⟫_ℝ)
    (hFluxZeroW : ∀ v : WGSpace M PKCell PK1Face,
      ∑ T : Cell, ∑ e ∈ M.cellFaces T,
        ⟪normalTraceH1 T e (gradW T), (v.2.1 e : L2Face e)⟫_ℝ = 0)
    (hDualPDE_IBP : ∀ v : WGSpace M PKCell PK1Face,
      wgRhs M PKCell PK1Face
          (fun T ↦
            ((wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace uCell uFace huBdry).1
              T : L2Cell T) - (u_h.1 T : L2Cell T)) v =
        FiniteElement.brokenInner gradW (fun T ↦ gradOp T (v.1 T)) -
          ∑ T : Cell, ∑ e ∈ M.cellFaces T,
            ⟪normalTraceH1 T e (gradW T), scalarTrace T e (v.1 T)⟫_ℝ)
    (hCellIBP_W : ∀ (T : Cell) (q : PK1Vec T),
      ⟪gradW T -
          gradOp T
            ((wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace wCell wFace hwBdry).1
              T),
          (q : L2Vec T)⟫_ℝ +
        ⟪wCell T -
          ((wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace wCell wFace hwBdry).1
            T : L2Cell T),
          divOp T q⟫_ℝ =
        ∑ e ∈ M.cellFaces T,
          ⟪wFace e -
              scalarTrace T e
                ((wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace wCell wFace
                  hwBdry).1 T),
            normalTrace T e q⟫_ℝ)
    (hDivErr :
      FiniteElement.brokenNorm
        (fun T ↦ divOp T ⟨projVec T (gradU T) - bdmInterp T (gradU T),
          Submodule.sub_mem (PK1Vec T) ((hProjVec T).mem_range (gradU T))
            (hBDM.mem_range T (gradU T))⟩) ≤
        C1 * h ^ (k + 1) * semiNormU)
    (hWErr :
      FiniteElement.brokenNorm
        (fun T ↦ wCell T -
          ((wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace wCell wFace hwBdry).1
            T : L2Cell T)) ≤
        C2 * h ^ 2 * semiNormW)
    (hApproxL2_U : FiniteElement.brokenNorm (fun T ↦ projVec T (gradU T) - gradU T) ≤
      C_approx * h ^ (k + 2) * semiNormU)
    (hApproxBDM_U : FiniteElement.brokenNorm (fun T ↦ gradU T - bdmInterp T (gradU T)) ≤
      C_approx * h ^ (k + 2) * semiNormU)
    (hWGradErr :
      FiniteElement.brokenNorm
        (fun T ↦ gradW T -
          gradOp T
            ((wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace wCell wFace hwBdry).1
              T)) ≤
        C2 * h * semiNormW)
    (hVecErrW :
      FiniteElement.brokenNorm (fun T ↦ projVec T (gradW T) - bdmInterp T (gradW T)) ≤
        C3 * h * semiNormW)
    (hReg : semiNormW ≤
      C_reg *
        FiniteElement.brokenNorm
          (fun T ↦
            ((wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace uCell uFace huBdry).1
              T : L2Cell T) - (u_h.1 T : L2Cell T))) :
    let qhU := wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace uCell uFace huBdry
    FiniteElement.brokenNorm (fun T ↦ (qhU.1 T : L2Cell T) - (u_h.1 T : L2Cell T)) ≤
      ((C1 * C2 + (2 * C_approx) * C2 + C3 * (2 * C_approx * (C_grad + 1) ^ 2)) * C_reg) *
        h ^ (k + 3) * semiNormU := by
  dsimp only
  let qhU := wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace uCell uFace huBdry
  let qhW := wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace wCell wFace hwBdry
  have hDuality := l2_duality_identity M gradOp divOp scalarTrace normalTrace normalTraceH1
    projCell hProjCell projFace hProjFace projVec hProjVec bdmInterp hBDM hDivMem hNormalMem
    hGradMem hScalarMem hIBP f uCell uFace gradU huBdry hGreenU hFluxZeroU hPDE_IBP_U hSol
    wCell wFace gradW hwBdry hGreenW hFluxZeroW hDualPDE_IBP hCellIBP_W
  have hWgProj := weakGrad_error_bound (projCell := projCell) (hProjCell := hProjCell)
    (hProjFace := hProjFace) (hProjVec := hProjVec)
    hBDM hDivMem hNormalMem hGradMem hScalarMem hIBP
    hGradBound f uCell uFace gradU huBdry hGreenU hFluxZeroU hPDE_IBP_U hApproxL2_U
    hApproxBDM_U hSol
  have hCommU := weakGrad_wgProj_eq_projVec_grad M divOp normalTrace projCell hProjCell
    projFace hProjFace projVec hProjVec hDivMem hNormalMem uCell uFace gradU huBdry hGreenU
  have hWgErr :
      FiniteElement.brokenNorm
        (fun T ↦ (weakGradLM M divOp normalTrace (qhU - u_h) T : L2Vec T)) ≤
        (2 * C_approx * (C_grad + 1)) * h ^ (k + 2) * semiNormU := by
    have heq :
        (fun T ↦ (weakGradLM M divOp normalTrace (qhU - u_h) T : L2Vec T)) =
          fun T ↦ projVec T (gradU T) - (weakGradLM M divOp normalTrace u_h T : L2Vec T) := by
      ext T
      have hmap : weakGradLM M divOp normalTrace (qhU - u_h) T =
          weakGradLM M divOp normalTrace qhU T - weakGradLM M divOp normalTrace u_h T := by
        rw [map_sub, Pi.sub_apply]
      change (weakGradLM M divOp normalTrace (qhU - u_h) T : L2Vec T) = _
      rw [hmap, Submodule.coe_sub, weakGradLM_apply, hCommU]
    rwa [heq]
  let e0 : ∀ T : Cell, L2Cell T := fun T ↦ (qhU.1 T : L2Cell T) - (u_h.1 T : L2Cell T)
  let e0Norm : ℝ := FiniteElement.brokenNorm e0
  have he0 : 0 ≤ e0Norm := FiniteElement.brokenNorm_nonneg e0
  have hCg1 : 0 ≤ C_grad + 1 := by linarith [hGradBound.pos]
  have hCwg : 0 ≤ 2 * C_approx * (C_grad + 1) ^ 2 := by positivity
  by_cases he0_zero : e0Norm = 0
  · change e0Norm ≤ _
    rw [he0_zero]
    positivity
  have he0_pos : 0 < e0Norm := lt_of_le_of_ne he0 (Ne.symm he0_zero)
  have hvecErrU :
      FiniteElement.brokenNorm (fun T ↦ projVec T (gradU T) - bdmInterp T (gradU T)) ≤
        (2 * C_approx) * h ^ (k + 2) * semiNormU := by
    have hsplit :
        (fun T ↦ projVec T (gradU T) - bdmInterp T (gradU T)) =
          (fun T ↦ projVec T (gradU T) - gradU T) +
            (fun T ↦ gradU T - bdmInterp T (gradU T)) := by
      ext T; simp [sub_add_sub_cancel]
    rw [hsplit]
    calc
      FiniteElement.brokenNorm ((fun T ↦ projVec T (gradU T) - gradU T) +
          (fun T ↦ gradU T - bdmInterp T (gradU T)))
          ≤ FiniteElement.brokenNorm (fun T ↦ projVec T (gradU T) - gradU T) +
              FiniteElement.brokenNorm (fun T ↦ gradU T - bdmInterp T (gradU T)) :=
            FiniteElement.brokenNorm_add_le _ _
      _ ≤ C_approx * h ^ (k + 2) * semiNormU + C_approx * h ^ (k + 2) * semiNormU :=
            add_le_add hApproxL2_U hApproxBDM_U
      _ = (2 * C_approx) * h ^ (k + 2) * semiNormU := by ring
  have htest_eh :
      FiniteElement.brokenNorm
        (fun T ↦ gradOp T ((qhU - u_h).1 T) -
          (weakGradLM M divOp normalTrace (qhU - u_h) T : L2Vec T)) ≤
        (2 * C_approx * (C_grad + 1) ^ 2) * h ^ (k + 2) * semiNormU := by
    have hsplit :
        (fun T ↦ gradOp T ((qhU - u_h).1 T) -
          (weakGradLM M divOp normalTrace (qhU - u_h) T : L2Vec T)) =
          (fun T ↦ gradOp T ((qhU - u_h).1 T)) +
            (-1 : ℝ) •
              (fun T ↦ (weakGradLM M divOp normalTrace (qhU - u_h) T : L2Vec T)) := by
      ext T; simp [sub_eq_add_neg]
    calc
      FiniteElement.brokenNorm
          (fun T ↦ gradOp T ((qhU - u_h).1 T) -
            (weakGradLM M divOp normalTrace (qhU - u_h) T : L2Vec T))
          ≤ FiniteElement.brokenNorm (fun T ↦ gradOp T ((qhU - u_h).1 T)) +
              FiniteElement.brokenNorm ((-1 : ℝ) •
                (fun T ↦ (weakGradLM M divOp normalTrace (qhU - u_h) T : L2Vec T))) := by
            rw [hsplit]; exact FiniteElement.brokenNorm_add_le _ _
      _ ≤ C_grad *
            FiniteElement.brokenNorm
              (fun T ↦ (weakGradLM M divOp normalTrace (qhU - u_h) T : L2Vec T)) +
            1 *
            FiniteElement.brokenNorm
              (fun T ↦ (weakGradLM M divOp normalTrace (qhU - u_h) T : L2Vec T)) := by
            rw [FiniteElement.brokenNorm_smul, abs_neg, abs_one]
            linarith [hGradBound.le (qhU - u_h)]
      _ = (C_grad + 1) *
            FiniteElement.brokenNorm
              (fun T ↦ (weakGradLM M divOp normalTrace (qhU - u_h) T : L2Vec T)) := by ring
      _ ≤ (C_grad + 1) * ((2 * C_approx * (C_grad + 1)) * h ^ (k + 2) * semiNormU) :=
            mul_le_mul_of_nonneg_left hWgErr hCg1
      _ = (2 * C_approx * (C_grad + 1) ^ 2) * h ^ (k + 2) * semiNormU := by ring
  have h1 :
      FiniteElement.brokenInner
        (fun T ↦ divOp T ⟨projVec T (gradU T) - bdmInterp T (gradU T),
          Submodule.sub_mem (PK1Vec T) ((hProjVec T).mem_range (gradU T))
            (hBDM T (gradU T)).choose⟩)
        (fun T ↦ wCell T - (qhW.1 T : L2Cell T)) ≤
      (C1 * C2 * C_reg) * h ^ (k + 3) * semiNormU * e0Norm := by
    calc
      _ ≤ |FiniteElement.brokenInner _ _| := le_abs_self _
      _ ≤ FiniteElement.brokenNorm _ *
            FiniteElement.brokenNorm (fun T ↦ wCell T - (qhW.1 T : L2Cell T)) :=
            FiniteElement.abs_brokenInner_le _ _
      _ ≤ (C1 * h ^ (k + 1) * semiNormU) * (C2 * h ^ 2 * semiNormW) :=
            mul_le_mul hDivErr hWErr (FiniteElement.brokenNorm_nonneg _) (by positivity)
      _ ≤ (C1 * h ^ (k + 1) * semiNormU) * (C2 * h ^ 2 * (C_reg * e0Norm)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hReg (by positivity)) (by positivity)
      _ = (C1 * C2 * C_reg) * (h ^ (k + 1) * h ^ 2) * semiNormU * e0Norm := by ring
      _ = (C1 * C2 * C_reg) * h ^ (k + 3) * semiNormU * e0Norm := by
            rw [← pow_add, show k + 1 + 2 = k + 3 by omega]
  have h2 :
      FiniteElement.brokenInner
        (fun T ↦ projVec T (gradU T) - bdmInterp T (gradU T))
        (fun T ↦ gradW T - gradOp T (qhW.1 T)) ≤
      ((2 * C_approx) * C2 * C_reg) * h ^ (k + 3) * semiNormU * e0Norm := by
    calc
      _ ≤ |FiniteElement.brokenInner _ _| := le_abs_self _
      _ ≤ FiniteElement.brokenNorm (fun T ↦ projVec T (gradU T) - bdmInterp T (gradU T)) *
            FiniteElement.brokenNorm (fun T ↦ gradW T - gradOp T (qhW.1 T)) :=
            FiniteElement.abs_brokenInner_le _ _
      _ ≤ ((2 * C_approx) * h ^ (k + 2) * semiNormU) * (C2 * h * semiNormW) :=
            mul_le_mul hvecErrU hWGradErr (FiniteElement.brokenNorm_nonneg _) (by positivity)
      _ ≤ ((2 * C_approx) * h ^ (k + 2) * semiNormU) * (C2 * h * (C_reg * e0Norm)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hReg (by positivity)) (by positivity)
      _ = ((2 * C_approx) * C2 * C_reg) * (h ^ (k + 2) * h) * semiNormU * e0Norm := by ring
      _ = ((2 * C_approx) * C2 * C_reg) * h ^ (k + 3) * semiNormU * e0Norm := by
            rw [← pow_succ, show k + 2 + 1 = k + 3 by omega]
  have h3 :
      FiniteElement.brokenInner
        (fun T ↦ projVec T (gradW T) - bdmInterp T (gradW T))
        (fun T ↦ gradOp T ((qhU - u_h).1 T) -
          (weakGradLM M divOp normalTrace (qhU - u_h) T : L2Vec T)) ≤
      (C3 * (2 * C_approx * (C_grad + 1) ^ 2) * C_reg) * h ^ (k + 3) * semiNormU * e0Norm := by
    calc
      _ ≤ |FiniteElement.brokenInner _ _| := le_abs_self _
      _ ≤ FiniteElement.brokenNorm (fun T ↦ projVec T (gradW T) - bdmInterp T (gradW T)) *
            FiniteElement.brokenNorm
              (fun T ↦ gradOp T ((qhU - u_h).1 T) -
                (weakGradLM M divOp normalTrace (qhU - u_h) T : L2Vec T)) :=
            FiniteElement.abs_brokenInner_le _ _
      _ ≤ (C3 * h * semiNormW) *
            ((2 * C_approx * (C_grad + 1) ^ 2) * h ^ (k + 2) * semiNormU) :=
            mul_le_mul hVecErrW htest_eh (FiniteElement.brokenNorm_nonneg _) (by positivity)
      _ ≤ (C3 * h * (C_reg * e0Norm)) *
            ((2 * C_approx * (C_grad + 1) ^ 2) * h ^ (k + 2) * semiNormU) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hReg (by positivity)) (by positivity)
      _ = (C3 * (2 * C_approx * (C_grad + 1) ^ 2) * C_reg) *
            (h * h ^ (k + 2)) * semiNormU * e0Norm := by ring
      _ = (C3 * (2 * C_approx * (C_grad + 1) ^ 2) * C_reg) *
            h ^ (k + 3) * semiNormU * e0Norm := by
            rw [← pow_succ', show k + 2 + 1 = k + 3 by omega]
  have htot :
      e0Norm * e0Norm ≤
        (((C1 * C2 + (2 * C_approx) * C2 + C3 * (2 * C_approx * (C_grad + 1) ^ 2)) * C_reg) *
          h ^ (k + 3) * semiNormU) * e0Norm := by
    calc
      e0Norm * e0Norm = e0Norm ^ 2 := (sq e0Norm).symm
      _ = FiniteElement.brokenInner e0 e0 := by
            rw [FiniteElement.sq_brokenNorm, FiniteElement.brokenInner_self]
      _ ≤ (C1 * C2 * C_reg) * h ^ (k + 3) * semiNormU * e0Norm +
            ((2 * C_approx) * C2 * C_reg) * h ^ (k + 3) * semiNormU * e0Norm +
            (C3 * (2 * C_approx * (C_grad + 1) ^ 2) * C_reg) *
              h ^ (k + 3) * semiNormU * e0Norm := by
            rw [hDuality]; linarith
      _ = (((C1 * C2 + (2 * C_approx) * C2 + C3 * (2 * C_approx * (C_grad + 1) ^ 2)) * C_reg) *
            h ^ (k + 3) * semiNormU) * e0Norm := by ring
  exact le_of_mul_le_mul_right htot he0_pos

/-- **Theorem 3.1**: combined discrete energy and $L^2$ superconvergence estimate
chained end-to-end from `IsWGSolution`, Lemma 2.1 (`lemma_2_1_grad_bound_of_uniform_local`),
energy supercloseness (`weakGrad_error_bound`), and Aubin–Nitsche $L^2$ duality (`l2_error_bound`)
on `V_h = WGSpace M PKCell PK1Face`. -/
theorem theorem_3_1_convergence [Fintype Cell] [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    {M : HybridHighOrder.PolytopalMesh Cell Face}
    {gradOp : ∀ T : Cell, PKCell T →ₗ[ℝ] L2Vec T}
    {divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T}
    {scalarTrace : ∀ T : Cell, ∀ e : Face, PKCell T →ₗ[ℝ] L2Face e}
    {normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e}
    {normalTraceH1 : ∀ T : Cell, ∀ e : Face, L2Vec T →ₗ[ℝ] L2Face e}
    {projCell : ∀ T : Cell, L2Cell T →ₗ[ℝ] L2Cell T}
    {hProjCell : ∀ T : Cell, FiniteElement.IsLocalL2Proj (PKCell T) (projCell T)}
    {projFace : ∀ e : Face, L2Face e →ₗ[ℝ] L2Face e}
    {hProjFace : ∀ e : Face, FiniteElement.IsLocalL2Proj (PK1Face e) (projFace e)}
    {projVec : ∀ T : Cell, L2Vec T →ₗ[ℝ] L2Vec T}
    {hProjVec : ∀ T : Cell, FiniteElement.IsLocalL2Proj (PK1Vec T) (projVec T)}
    {bdmInterp : ∀ T : Cell, L2Vec T →ₗ[ℝ] L2Vec T}
    (hBDM : IsBDMInterpolant (PKCell := PKCell) (PK1Vec := PK1Vec) (PK1Face := PK1Face)
      M gradOp normalTrace normalTraceH1 bdmInterp)
    (hDivMem : ∀ (T : Cell) (q : PK1Vec T), divOp T q ∈ PKCell T)
    (hNormalMem : ∀ (T : Cell) (e : Face), e ∈ M.cellFaces T → ∀ q : PK1Vec T,
      normalTrace T e q ∈ PK1Face e)
    (hGradMem : ∀ (T : Cell) (p : PKCell T), gradOp T p ∈ PK1Vec T)
    (hScalarMem : ∀ (T : Cell) (e : Face), e ∈ M.cellFaces T → ∀ p : PKCell T,
      scalarTrace T e p ∈ PK1Face e)
    (hIBP : ∀ (T : Cell) (p : PKCell T) (q : PK1Vec T),
      ⟪gradOp T p, (q : L2Vec T)⟫_ℝ + ⟪(p : L2Cell T), divOp T q⟫_ℝ =
        ∑ e ∈ M.cellFaces T, ⟪scalarTrace T e p, normalTrace T e q⟫_ℝ)
    {k : ℕ}
    {γ C_approx C1 C2 C3 C_reg h semiNormU semiNormW : ℝ}
    (hγ : γ < 1)
    (hloc : HasLocalWeakGradControl (PKCell := PKCell) (PK1Face := PK1Face)
      M gradOp divOp normalTrace γ)
    (hh : 0 ≤ h) (hsemiU : 0 ≤ semiNormU) (hsemiW : 0 ≤ semiNormW)
    (hCapprox : 0 ≤ C_approx) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hC3 : 0 ≤ C3) (hCreg : 0 ≤ C_reg)
    (f : ∀ T : Cell, L2Cell T)
    (uCell : ∀ T : Cell, L2Cell T)
    (uFace : ∀ e : Face, L2Face e)
    (gradU : ∀ T : Cell, L2Vec T)
    (huBdry : ∀ e ∈ M.boundaryFaces, projFace e (uFace e) = 0)
    (hGreenU : ∀ (T : Cell) (q : PK1Vec T),
      ⟪gradU T, (q : L2Vec T)⟫_ℝ + ⟪uCell T, divOp T q⟫_ℝ =
        ∑ e ∈ M.cellFaces T, ⟪uFace e, normalTrace T e q⟫_ℝ)
    (hFluxZeroU : ∀ v : WGSpace M PKCell PK1Face,
      ∑ T : Cell, ∑ e ∈ M.cellFaces T,
        ⟪normalTraceH1 T e (gradU T), (v.2.1 e : L2Face e)⟫_ℝ = 0)
    (hPDE_IBP_U : ∀ v : WGSpace M PKCell PK1Face,
      wgRhs M PKCell PK1Face f v =
        FiniteElement.brokenInner gradU (fun T ↦ gradOp T (v.1 T)) -
          ∑ T : Cell, ∑ e ∈ M.cellFaces T,
            ⟪normalTraceH1 T e (gradU T), scalarTrace T e (v.1 T)⟫_ℝ)
    {u_h : WGSpace M PKCell PK1Face}
    (hSol : IsWGSolution M divOp normalTrace f u_h)
    (wCell : ∀ T : Cell, L2Cell T)
    (wFace : ∀ e : Face, L2Face e)
    (gradW : ∀ T : Cell, L2Vec T)
    (hwBdry : ∀ e ∈ M.boundaryFaces, projFace e (wFace e) = 0)
    (hGreenW : ∀ (T : Cell) (q : PK1Vec T),
      ⟪gradW T, (q : L2Vec T)⟫_ℝ + ⟪wCell T, divOp T q⟫_ℝ =
        ∑ e ∈ M.cellFaces T, ⟪wFace e, normalTrace T e q⟫_ℝ)
    (hFluxZeroW : ∀ v : WGSpace M PKCell PK1Face,
      ∑ T : Cell, ∑ e ∈ M.cellFaces T,
        ⟪normalTraceH1 T e (gradW T), (v.2.1 e : L2Face e)⟫_ℝ = 0)
    (hDualPDE_IBP : ∀ v : WGSpace M PKCell PK1Face,
      wgRhs M PKCell PK1Face
          (fun T ↦
            ((wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace uCell uFace huBdry).1
              T : L2Cell T) - (u_h.1 T : L2Cell T)) v =
        FiniteElement.brokenInner gradW (fun T ↦ gradOp T (v.1 T)) -
          ∑ T : Cell, ∑ e ∈ M.cellFaces T,
            ⟪normalTraceH1 T e (gradW T), scalarTrace T e (v.1 T)⟫_ℝ)
    (hCellIBP_W : ∀ (T : Cell) (q : PK1Vec T),
      ⟪gradW T -
          gradOp T
            ((wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace wCell wFace hwBdry).1
              T),
          (q : L2Vec T)⟫_ℝ +
        ⟪wCell T -
          ((wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace wCell wFace hwBdry).1
            T : L2Cell T),
          divOp T q⟫_ℝ =
        ∑ e ∈ M.cellFaces T,
          ⟪wFace e -
              scalarTrace T e
                ((wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace wCell wFace
                  hwBdry).1 T),
            normalTrace T e q⟫_ℝ)
    (hDivErr :
      FiniteElement.brokenNorm
        (fun T ↦ divOp T ⟨projVec T (gradU T) - bdmInterp T (gradU T),
          Submodule.sub_mem (PK1Vec T) ((hProjVec T).mem_range (gradU T))
            (hBDM.mem_range T (gradU T))⟩) ≤
        C1 * h ^ (k + 1) * semiNormU)
    (hWErr :
      FiniteElement.brokenNorm
        (fun T ↦ wCell T -
          ((wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace wCell wFace hwBdry).1
            T : L2Cell T)) ≤
        C2 * h ^ 2 * semiNormW)
    (hApproxL2_U : FiniteElement.brokenNorm (fun T ↦ projVec T (gradU T) - gradU T) ≤
      C_approx * h ^ (k + 2) * semiNormU)
    (hApproxBDM_U : FiniteElement.brokenNorm (fun T ↦ gradU T - bdmInterp T (gradU T)) ≤
      C_approx * h ^ (k + 2) * semiNormU)
    (hWGradErr :
      FiniteElement.brokenNorm
        (fun T ↦ gradW T -
          gradOp T
            ((wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace wCell wFace hwBdry).1
              T)) ≤
        C2 * h * semiNormW)
    (hVecErrW :
      FiniteElement.brokenNorm (fun T ↦ projVec T (gradW T) - bdmInterp T (gradW T)) ≤
        C3 * h * semiNormW)
    (hReg : semiNormW ≤
      C_reg *
        FiniteElement.brokenNorm
          (fun T ↦
            ((wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace uCell uFace huBdry).1
              T : L2Cell T) - (u_h.1 T : L2Cell T))) :
    let C_grad := 1 / Real.sqrt (1 - γ)
    let C_wg := 2 * C_approx * (C_grad + 1)
    let C_L2 := (C1 * C2 + (2 * C_approx) * C2 + C3 * (2 * C_approx * (C_grad + 1) ^ 2)) * C_reg
    let qhU := wgProj M PKCell PK1Face projCell hProjCell projFace hProjFace uCell uFace huBdry
    h * FiniteElement.brokenNorm
        (fun T ↦ projVec T (gradU T) - (weakGradLM M divOp normalTrace u_h T : L2Vec T)) +
      FiniteElement.brokenNorm (fun T ↦ (qhU.1 T : L2Cell T) - (u_h.1 T : L2Cell T)) ≤
      (C_wg + C_L2) * h ^ (k + 3) * semiNormU := by
  dsimp only
  have hGradBound := lemma_2_1_grad_bound_of_uniform_local M gradOp divOp normalTrace hγ hloc
  have hWg := weakGrad_error_bound (projCell := projCell) (hProjCell := hProjCell)
    (hProjFace := hProjFace) (hProjVec := hProjVec)
    hBDM hDivMem hNormalMem hGradMem hScalarMem hIBP
    hGradBound f uCell uFace gradU huBdry hGreenU hFluxZeroU hPDE_IBP_U hApproxL2_U
    hApproxBDM_U hSol
  have hL2 := l2_error_bound (hProjVec := hProjVec)
    hBDM hDivMem hNormalMem hGradMem hScalarMem hIBP
    hh hsemiU hsemiW hCapprox hC1 hC2 hC3 hCreg hGradBound f uCell uFace gradU huBdry
    hGreenU hFluxZeroU hPDE_IBP_U hSol wCell wFace gradW hwBdry hGreenW hFluxZeroW
    hDualPDE_IBP hCellIBP_W hDivErr hWErr hApproxL2_U hApproxBDM_U hWGradErr hVecErrW hReg
  have h1 :
      h * FiniteElement.brokenNorm
        (fun T ↦ projVec T (gradU T) - (weakGradLM M divOp normalTrace u_h T : L2Vec T)) ≤
        (2 * C_approx * (1 / Real.sqrt (1 - γ) + 1)) * h ^ (k + 3) * semiNormU := by
    calc
      _ ≤ h * ((2 * C_approx * (1 / Real.sqrt (1 - γ) + 1)) * h ^ (k + 2) * semiNormU) :=
            mul_le_mul_of_nonneg_left hWg hh
      _ = (2 * C_approx * (1 / Real.sqrt (1 - γ) + 1)) * (h * h ^ (k + 2)) * semiNormU := by ring
      _ = (2 * C_approx * (1 / Real.sqrt (1 - γ) + 1)) * h ^ (k + 3) * semiNormU := by
            rw [← pow_succ', show k + 2 + 1 = k + 3 by omega]
  linarith

end EnergyAndL2Error

end Papers.arxiv_2407_19382
