module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Renac, "Maximum principle
   preserving time implicit DGSEM for nonlinear scalar conservation laws", arXiv:2406.14317,
   https://arxiv.org/abs/2406.14317. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14317.Defs
public import Papers.arxiv_2406_14317.FluxLemmas
public import Papers.arxiv_2406_14317.DGSEMAlgebra
public import Papers.arxiv_2406_14317.BackwardEulerCore
public import Papers.arxiv_2406_14317.BackwardEulerUniq

import PaperLib.NumericalAnalysis.SummationByParts.GaussLobattoSBP
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Backward Euler Implicit DGSEM with Graph Viscosity

Formalizes Section 3 of `arXiv:2406.14317` for the backward Euler time-implicit 2D DGSEM with
entropy-conservative (EC) volume fluxes, monotone interface fluxes, and local graph viscosity.
All theorems rely only on standard Lean axioms.

## Main declarations

- **Conservation and unlimited entropy stability**: `backwardEuler_cellAverage_eq`,
  `backwardEuler_cellAverage_eq_of_isECFlux`, `backwardEuler_noGV_entropy_ineq`,
  `backwardEuler_noGV_entropy_ineq_of_mem_Icc`, `backwardEuler_noGV_entropy_ineq_global`,
  `backwardEuler_noGV_entropy_ineq_global_of_mem_Icc`.
- **Existence, uniqueness, and maximum principles**: `exists_backwardEulerDGSEMSolution_mem_Icc`,
  `unique_backwardEulerDGSEMSolution_mem_Icc`, `existsUnique_backwardEulerDGSEMSolution`,
  `backwardEulerDGSEMSolution_mem_Icc_of_sub`, `backwardEulerDGSEMSolution_min_max_fintype`.
- **Fully discrete convex and Kružkov entropy inequalities**:
  `backwardEulerDGSEMSolution_entropy_ineq`, `backwardEulerDGSEMSolution_entropy_ineq_global`,
  `backwardEulerDGSEMSolution_kruzkov_ineq`,
  `backwardEulerDGSEMSolution_kruzkov_ineq_of_consistent`,
  `backwardEulerDGSEMSolution_kruzkov_ineq_global`.
- **Square-entropy and non-EC symmetric-flux remarks**: `backwardEuler_squareEntropy_threshold`,
  `backwardEuler_nonEC_symmFlux_existUnique_and_mp`, `centralFlux`,
  `backwardEuler_centralFlux_existUnique_and_es`.

## Source correspondence

- `article_implicit_DGSEM_scalar_NL_eqn.tex` (`arXiv:2406.14317`):
  - `eq:DGSEM_cell_averaged_2d` (L569), `th:ES_BE_DGSEM_noGV` (L577–588),
  - `th:exist_uniq_sol_BE_GV` (L591–745), `th:corollary_MP_BE_GV` (L750–757),
  - `th:ES_sol_BE_GV` (L764–794), symmetric flux remark (L797–799),
  - `rk:square_entropy2` (L802–804), Kružkov entropy remark (L995–998).
- See `Papers/arxiv-2406.14317/README.md` for formalization notes.
-/

public section

namespace Papers.arxiv_2406_14317

open MeasureTheory Set Filter
open scoped InnerProductSpace RealInnerProductSpace Topology NNReal
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin
open NumericalAnalysis.FiniteVolume

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)
private abbrev DGField (K : Type*) (p : ℕ) := K → Fin (p + 1) → Fin (p + 1) → ℝ

/-! ### 1. Discrete Conservation and Unlimited Entropy Stability (`d_κ = 0`) -/

section ConservationAndNoGV

private lemma backwardEuler_cellAverage_core {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → Vec2} {hEc hIf : ℝ → ℝ → Vec2 → ℝ} {dt : ℝ} {d : K → ℝ}
    {UPrev UNext : DGField K p} (hdt : dt ≠ 0) (κ : K)
    (hEc_symmX : ∀ i k j : Fin (p + 1), hEc (UNext κ i j) (UNext κ k j) (mesh.nXi κ i k j) =
      hEc (UNext κ k j) (UNext κ i j) (mesh.nXi κ k i j))
    (hEc_symmY : ∀ i j k : Fin (p + 1), hEc (UNext κ i j) (UNext κ i k) (mesh.nEta κ i j k) =
      hEc (UNext κ i k) (UNext κ i j) (mesh.nEta κ i k j))
    (hEc_cons : ∀ i j : Fin (p + 1), ∀ n : Vec2,
      hEc (UNext κ i j) (UNext κ i j) n = ⟪f (UNext κ i j), n⟫_ℝ)
    (hSol : IsBackwardEulerDGSEMSolution mesh f hEc hIf dt d UPrev UNext) :
    dgsemCellAverage mesh κ UNext = dgsemCellAverage mesh κ UPrev -
      (dt / dgsemCellMeasure mesh κ) * ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k *
        mesh.faceJac κ e k * hIf (UNext κ (edgeNode p e k).1 (edgeNode p e k).2)
          (outerTrace mesh UNext κ e k) (mesh.faceNormal κ e k) := by
  have hsum : ∑ i, ∑ j, (gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j *
      ((UNext κ i j - UPrev κ i j) / dt) + dgsemResidual mesh f hEc hIf UNext κ i j +
      dgsemGraphViscosity mesh d UNext κ i j) = 0 := Finset.sum_eq_zero fun i _ ↦
    Finset.sum_eq_zero fun j _ ↦ (isBackwardEulerDGSEMSolution_iff _ _ _ _ _ _ _ _).mp hSol κ i j
  simp_rw [Finset.sum_add_distrib] at hsum
  rw [sum_weights_jac_sub_div_dt, sum_dgsemResidual_eq mesh f hEc hIf UNext κ hEc_symmX hEc_symmY
    hEc_cons, sum_dgsemGraphViscosity_eq_zero, add_zero] at hsum
  have hmul := congrArg ((dt / dgsemCellMeasure mesh κ) * ·) hsum
  rw [mul_zero, mul_add, ← mul_assoc, show (dt / dgsemCellMeasure mesh κ) *
    (dgsemCellMeasure mesh κ / dt) = 1 by
      field_simp [hdt, (dgsemCellMeasure_pos mesh κ).ne'], one_mul] at hmul; linarith

/-- Discrete cell-average conservation (`eq:DGSEM_cell_averaged_2d`): summing the backward Euler
DGSEM equations over all nodal points `(i, j)` in element `κ` cancels the volume EC fluxes and local
graph viscosity, leaving only the boundary interface flux sum. -/
theorem backwardEuler_cellAverage_eq
    {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hEc hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {dt : ℝ} {d : K → ℝ} {UPrev UNext : K → Fin (p + 1) → Fin (p + 1) → ℝ} (hdt : dt ≠ 0)
    (hEc_symm : ∀ uL uR : ℝ, ∀ n : EuclideanSpace ℝ (Fin 2), hEc uL uR n = hEc uR uL n)
    (hEc_cons : ∀ u : ℝ, ∀ n : EuclideanSpace ℝ (Fin 2), hEc u u n = ⟪f u, n⟫_ℝ)
    (hSol : IsBackwardEulerDGSEMSolution mesh f hEc hIf dt d UPrev UNext) (κ : K) :
    dgsemCellAverage mesh κ UNext =
      dgsemCellAverage mesh κ UPrev - (dt / dgsemCellMeasure mesh κ) *
        ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
          hIf (UNext κ (edgeNode p e k).1 (edgeNode p e k).2)
            (outerTrace mesh UNext κ e k) (mesh.faceNormal κ e k) :=
  backwardEuler_cellAverage_core mesh hdt κ
    (fun i k j ↦ by rw [mesh.nXi_symm κ i k j, hEc_symm])
    (fun i j k ↦ by rw [mesh.nEta_symm κ i j k, hEc_symm]) (fun _ _ n ↦ hEc_cons _ n) hSol

/-- Conservation identity for backward Euler DGSEM solutions taking values in `[m, M]` with an
entropy-conservative flux predicate `IsECFlux ϑ f m M hEc`. -/
theorem backwardEuler_cellAverage_eq_of_isECFlux
    {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hEc hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ϑ : ℝ → ℝ} {m M dt : ℝ} {d : K → ℝ} {UPrev UNext : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : ContinuousOn f (Set.Icc m M))
    (hIsEC : IsECFlux ϑ f m M hEc) (hdt : dt ≠ 0)
    (hMem : ∀ κ' : K, ∀ i j : Fin (p + 1), UNext κ' i j ∈ Set.Icc m M)
    (hSol : IsBackwardEulerDGSEMSolution mesh f hEc hIf dt d UPrev UNext) (κ : K) :
    dgsemCellAverage mesh κ UNext =
      dgsemCellAverage mesh κ UPrev - (dt / dgsemCellMeasure mesh κ) *
        ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
          hIf (UNext κ (edgeNode p e k).1 (edgeNode p e k).2)
            (outerTrace mesh UNext κ e k) (mesh.faceNormal κ e k) :=
  backwardEuler_cellAverage_core mesh hdt κ
    (fun i k j ↦ by rw [eq_ecFlux_of_isECFlux hϑ hf hIsEC (hMem κ i j) (hMem κ k j),
      eq_ecFlux_of_isECFlux hϑ hf hIsEC (hMem κ k j) (hMem κ i j), mesh.nXi_symm κ i k j,
      ecFlux_symm])
    (fun i j k ↦ by rw [eq_ecFlux_of_isECFlux hϑ hf hIsEC (hMem κ i j) (hMem κ i k),
      eq_ecFlux_of_isECFlux hϑ hf hIsEC (hMem κ i k) (hMem κ i j), mesh.nEta_symm κ i j k,
      ecFlux_symm])
    (fun i j n ↦ ((isECFlux_iff ϑ f m M hEc).mp hIsEC).1 _ (hMem κ i j) n) hSol

private lemma noGV_entropy_ineq_core {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → Vec2} {hIf : ℝ → ℝ → Vec2 → ℝ} {ϑ : ℝ → ℝ} {dt : ℝ}
    {UPrev UNext : DGField K p} (hϑ : IsStrictConvexEntropy ϑ) (hf : Continuous f) (hdt : 0 < dt)
    (hSol : IsBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt (fun _ ↦ 0) UPrev UNext)
    (κ : K) (hBdry : ∀ e : EdgeSide, ∀ k : Fin (p + 1),
      0 ≤ (entropyVar ϑ (outerTrace mesh UNext κ e k) -
          entropyVar ϑ (UNext κ (edgeNode p e k).1 (edgeNode p e k).2)) *
        (ecFlux ϑ f (UNext κ (edgeNode p e k).1 (edgeNode p e k).2)
            (outerTrace mesh UNext κ e k) (mesh.faceNormal κ e k) -
          hIf (UNext κ (edgeNode p e k).1 (edgeNode p e k).2)
            (outerTrace mesh UNext κ e k) (mesh.faceNormal κ e k))) :
    dgsemCellAverage mesh κ (fun κ' i j ↦ ϑ (UNext κ' i j)) ≤
      dgsemCellAverage mesh κ (fun κ' i j ↦ ϑ (UPrev κ' i j)) - (dt / dgsemCellMeasure mesh κ) *
        ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
          ecNumEntropyFlux ϑ f hIf (UNext κ (edgeNode p e k).1 (edgeNode p e k).2)
            (outerTrace mesh UNext κ e k) (mesh.faceNormal κ e k) := by
  have hsum : ∑ i, ∑ j, entropyVar ϑ (UNext κ i j) * (gllRefWeights p i * gllRefWeights p j *
      mesh.jac κ i j * ((UNext κ i j - UPrev κ i j) / dt) +
      dgsemResidual mesh f (ecFlux ϑ f) hIf UNext κ i j) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      have h := (isBackwardEulerDGSEMSolution_iff _ _ _ _ _ _ _ _).mp hSol κ i j
      simp only [dgsemGraphViscosity_def, zero_mul, add_zero] at h; rw [h, mul_zero]
  have hRes := sum_entropyVar_mul_dgsemResidual_eq mesh f (ecFlux ϑ f) hIf UNext κ
    (entropyVar ϑ) (fluxPotential ϑ f) (fun i k j ↦ by rw [mesh.nXi_symm κ i k j, ecFlux_symm])
    (fun i j k ↦ by rw [mesh.nEta_symm κ i j k, ecFlux_symm]) (fun _ _ n ↦ ecFlux_self hϑ f _ n)
    (fun _ _ _ ↦ ecFlux_eq_fluxPotential_sub hϑ hf _ _ _)
    (fun _ _ _ ↦ ecFlux_eq_fluxPotential_sub hϑ hf _ _ _)
  simp_rw [mul_add, Finset.sum_add_distrib, hRes] at hsum
  have hTime : (dgsemCellMeasure mesh κ / dt) * (dgsemCellAverage mesh κ
      (fun κ' i j ↦ ϑ (UNext κ' i j)) - dgsemCellAverage mesh κ (fun κ' i j ↦ ϑ (UPrev κ' i j))) ≤
      ∑ i, ∑ j, entropyVar ϑ (UNext κ i j) * (gllRefWeights p i * gllRefWeights p j *
        mesh.jac κ i j * ((UNext κ i j - UPrev κ i j) / dt)) := by
    rw [← sum_weights_jac_sub_div_dt]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hnn : 0 ≤ gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j / dt :=
      div_nonneg (mul_nonneg (mul_nonneg (gllRefWeights_pos mesh.hp i).le
        (gllRefWeights_pos mesh.hp j).le) (dgsemCellJac_pos mesh κ i j).le) hdt.le
    exact ((mul_le_mul_of_nonneg_left (show ϑ (UNext κ i j) - ϑ (UPrev κ i j) ≤
      entropyVar ϑ (UNext κ i j) * (UNext κ i j - UPrev κ i j) by
        linarith [entropy_sub_ge_mul hϑ (UNext κ i j) (UPrev κ i j)]) hnn).trans_eq
      (by ring)).trans_eq' (by ring)
  let uB (e : EdgeSide) (k : Fin (p + 1)) := UNext κ (edgeNode p e k).1 (edgeNode p e k).2
  let uO := outerTrace mesh UNext κ; let nB := mesh.faceNormal κ
  have hSurf : ∑ e, ∑ k, gllRefWeights p k * mesh.faceJac κ e k *
        ecNumEntropyFlux ϑ f hIf (uB e k) (uO e k) (nB e k) ≤
      ∑ e, ∑ k, gllRefWeights p k * mesh.faceJac κ e k * (entropyVar ϑ (uB e k) *
        hIf (uB e k) (uO e k) (nB e k) - ⟪fluxPotential ϑ f (uB e k), nB e k⟫_ℝ) :=
    Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (by
      have hpot := ecFlux_eq_fluxPotential_sub hϑ hf (uB e k) (uO e k) (nB e k)
      have hcmp := hBdry e k; rw [ecNumEntropyFlux_apply]
      simp only [inner_sub_left, inner_add_left, mul_sub, sub_mul] at hpot hcmp ⊢; linarith)
      (mul_nonneg (gllRefWeights_pos mesh.hp k).le (mesh.faceJac_pos κ e k).le)
  have hK := dgsemCellMeasure_pos mesh κ
  have hmul := mul_le_mul_of_nonneg_left (show (dgsemCellMeasure mesh κ / dt) *
      (dgsemCellAverage mesh κ (fun κ' i j ↦ ϑ (UNext κ' i j)) -
        dgsemCellAverage mesh κ (fun κ' i j ↦ ϑ (UPrev κ' i j))) ≤
      -(∑ e, ∑ k, gllRefWeights p k * mesh.faceJac κ e k *
        ecNumEntropyFlux ϑ f hIf (uB e k) (uO e k) (nB e k)) by linarith) (div_nonneg hdt.le hK.le)
  rw [← mul_assoc, show (dt / dgsemCellMeasure mesh κ) * (dgsemCellMeasure mesh κ / dt) = 1 by
    field_simp [hdt.ne', hK.ne'], one_mul, mul_neg] at hmul; linarith

/-- Elementwise discrete entropy inequality for the unlimited (`d = 0`) backward Euler DGSEM
(`th:ES_BE_DGSEM_noGV`) with a globally consistent, monotone interface flux `hIf`. -/
theorem backwardEuler_noGV_entropy_ineq
    {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ϑ : ℝ → ℝ} {dt : ℝ} {UPrev UNext : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : Continuous f)
    (hIf_cons : ∀ u : ℝ, ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 → hIf u u n = ⟪f u, n⟫_ℝ)
    (hIf_monoL : ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 → ∀ uR : ℝ,
      Monotone (fun uL ↦ hIf uL uR n))
    (hIf_antiR : ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 → ∀ uL : ℝ,
      Antitone (fun uR ↦ hIf uL uR n))
    (hdt : 0 < dt)
    (hSol : IsBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt (fun _ ↦ 0) UPrev UNext)
    (κ : K) :
    dgsemCellAverage mesh κ (fun κ' i j ↦ ϑ (UNext κ' i j)) ≤
      dgsemCellAverage mesh κ (fun κ' i j ↦ ϑ (UPrev κ' i j)) -
        (dt / dgsemCellMeasure mesh κ) *
          ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
            ecNumEntropyFlux ϑ f hIf (UNext κ (edgeNode p e k).1 (edgeNode p e k).2)
              (outerTrace mesh UNext κ e k) (mesh.faceNormal κ e k) := by
  refine noGV_entropy_ineq_core mesh hϑ hf hdt hSol κ fun e k ↦ ?_
  set uL := UNext κ (edgeNode p e k).1 (edgeNode p e k).2; set uR := outerTrace mesh UNext κ e k
  have hn := mesh.faceNormal_norm κ e k
  exact ecFlux_sub_interfaceFlux_mul_nonneg_of_mono hϑ hf.continuousOn (mesh.faceNormal κ e k)
    (fun u _ ↦ hIf_cons u _ hn) (fun v _ ↦ (hIf_monoL _ hn v).monotoneOn _)
    (fun v _ ↦ (hIf_antiR _ hn v).antitoneOn _)
    ⟨min_le_left uL uR, le_max_left uL uR⟩ ⟨min_le_right uL uR, le_max_right uL uR⟩

/-- Bounded-range variant of `backwardEuler_noGV_entropy_ineq` for an interface flux satisfying
`IsMonotoneInterfaceFlux f m M L₁ L₂ hIf` when `UNext` lies in `[m, M]`. -/
theorem backwardEuler_noGV_entropy_ineq_of_mem_Icc
    {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ϑ : ℝ → ℝ} {m M L₁ L₂ dt : ℝ} {UPrev UNext : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : Continuous f)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hdt : 0 < dt)
    (hMem : ∀ κ' : K, ∀ i j : Fin (p + 1), UNext κ' i j ∈ Set.Icc m M)
    (hSol : IsBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt (fun _ ↦ 0) UPrev UNext)
    (κ : K) :
    dgsemCellAverage mesh κ (fun κ' i j ↦ ϑ (UNext κ' i j)) ≤
      dgsemCellAverage mesh κ (fun κ' i j ↦ ϑ (UPrev κ' i j)) -
        (dt / dgsemCellMeasure mesh κ) *
          ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
            ecNumEntropyFlux ϑ f hIf (UNext κ (edgeNode p e k).1 (edgeNode p e k).2)
              (outerTrace mesh UNext κ e k) (mesh.faceNormal κ e k) :=
  noGV_entropy_ineq_core mesh hϑ hf hdt hSol κ fun e k ↦
    ecFlux_sub_interfaceFlux_mul_nonneg hϑ hf.continuousOn hMono (mesh.faceNormal_norm κ e k)
      (hMem κ _ _) (by rw [outerTrace_def]; exact hMem _ _ _)

private lemma global_sum_of_cell_ineq {K : Type*} [Fintype K] {p : ℕ} (mesh : DGSEMMesh K p)
    {dt : ℝ} {η : ℝ → ℝ} {QIf : ℝ → ℝ → Vec2 → ℝ} {UPrev UNext : DGField K p}
    (hCell : ∀ κ : K, dgsemCellAverage mesh κ (fun κ' i j ↦ η (UNext κ' i j)) ≤
      dgsemCellAverage mesh κ (fun κ' i j ↦ η (UPrev κ' i j)) - (dt / dgsemCellMeasure mesh κ) *
        ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
          QIf (UNext κ (edgeNode p e k).1 (edgeNode p e k).2) (outerTrace mesh UNext κ e k)
            (mesh.faceNormal κ e k))
    (hCons : ∀ κ e k, QIf (outerTrace mesh UNext κ e k) (UNext κ (edgeNode p e k).1
        (edgeNode p e k).2) (-mesh.faceNormal κ e k) = -QIf (UNext κ (edgeNode p e k).1
        (edgeNode p e k).2) (outerTrace mesh UNext κ e k) (mesh.faceNormal κ e k)) :
    ∑ κ : K, dgsemCellMeasure mesh κ * dgsemCellAverage mesh κ (fun κ' i j ↦ η (UNext κ' i j)) ≤
      ∑ κ : K, dgsemCellMeasure mesh κ *
        dgsemCellAverage mesh κ (fun κ' i j ↦ η (UPrev κ' i j)) := by
  have hsum := Finset.sum_le_sum fun κ (_ : κ ∈ Finset.univ) ↦ by
    have hm := mul_le_mul_of_nonneg_left (hCell κ) (dgsemCellMeasure_pos mesh κ).le
    rwa [mul_sub, ← mul_assoc, mul_div_cancel₀ _ (dgsemCellMeasure_pos mesh κ).ne'] at hm
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  let g (t : K × EdgeSide × Fin (p + 1)) := gllRefWeights p t.2.2 * mesh.faceJac t.1 t.2.1 t.2.2 *
    QIf (UNext t.1 (edgeNode p t.2.1 t.2.2).1 (edgeNode p t.2.1 t.2.2).2)
      (outerTrace mesh UNext t.1 t.2.1 t.2.2) (mesh.faceNormal t.1 t.2.1 t.2.2)
  have hswap : ∑ t, g t = ∑ t, -g t := by
    conv_lhs => rw [← Equiv.sum_comp (Function.Involutive.toPerm mesh.opp mesh.opp_involutive) g]
    refine Finset.sum_congr rfl fun ⟨κ, e, k⟩ _ ↦ ?_
    simp only [Function.Involutive.coe_toPerm, g, mesh.opp_weight, mesh.opp_faceJac,
      mesh.opp_faceNormal, show outerTrace mesh UNext (mesh.opp (κ, e, k)).1
        (mesh.opp (κ, e, k)).2.1 (mesh.opp (κ, e, k)).2.2 = UNext κ (edgeNode p e k).1
        (edgeNode p e k).2 by rw [outerTrace_def, mesh.opp_involutive],
      show UNext (mesh.opp (κ, e, k)).1 (edgeNode p (mesh.opp (κ, e, k)).2.1
        (mesh.opp (κ, e, k)).2.2).1 (edgeNode p (mesh.opp (κ, e, k)).2.1
        (mesh.opp (κ, e, k)).2.2).2 = outerTrace mesh UNext κ e k from
        (outerTrace_def mesh UNext κ e k).symm, hCons κ e k]; ring
  have h0 : ∑ t : K × EdgeSide × Fin (p + 1), g t = 0 := by
    rw [Finset.sum_neg_distrib] at hswap; linarith
  simp_rw [Fintype.sum_prod_type] at h0
  change _ ≤ _ -
    dt * (∑ t1, ∑ t2, ∑ t3, g (t1, t2, t3)) at hsum; rwa [h0, mul_zero, sub_zero] at hsum

/-- Global discrete entropy stability for the unlimited (`d = 0`) backward Euler DGSEM on a
finite watertight mesh (`th:ES_BE_DGSEM_noGV`). -/
theorem backwardEuler_noGV_entropy_ineq_global
    {K : Type*} [Fintype K] {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ϑ : ℝ → ℝ} {dt : ℝ} {UPrev UNext : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : Continuous f)
    (hIf_cons : ∀ u : ℝ, ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 → hIf u u n = ⟪f u, n⟫_ℝ)
    (hIf_sym : ∀ uL uR : ℝ, ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 →
      hIf uL uR n = -hIf uR uL (-n))
    (hIf_monoL : ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 → ∀ uR : ℝ,
      Monotone (fun uL ↦ hIf uL uR n))
    (hIf_antiR : ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 → ∀ uL : ℝ,
      Antitone (fun uR ↦ hIf uL uR n))
    (hdt : 0 < dt)
    (hSol : IsBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt (fun _ ↦ 0) UPrev UNext) :
    ∑ κ : K, dgsemCellMeasure mesh κ * dgsemCellAverage mesh κ (fun κ' i j ↦ ϑ (UNext κ' i j)) ≤
      ∑ κ : K, dgsemCellMeasure mesh κ *
        dgsemCellAverage mesh κ (fun κ' i j ↦ ϑ (UPrev κ' i j)) :=
  global_sum_of_cell_ineq mesh
    (backwardEuler_noGV_entropy_ineq mesh hϑ hf hIf_cons hIf_monoL hIf_antiR hdt hSol)
    fun κ e k ↦ by
      have hs := hIf_sym (UNext κ (edgeNode p e k).1 (edgeNode p e k).2)
        (outerTrace mesh UNext κ e k) (mesh.faceNormal κ e k) (mesh.faceNormal_norm κ e k)
      rw [ecNumEntropyFlux_apply, ecNumEntropyFlux_apply,
        show hIf (outerTrace mesh UNext κ e k) _ (-mesh.faceNormal κ e k) = -hIf _
          (outerTrace mesh UNext κ e k) (mesh.faceNormal κ e k) by linarith,
        inner_neg_right, add_comm (fluxPotential ϑ f (outerTrace mesh UNext κ e k))]; ring

/-- Bounded-range global discrete entropy stability for the unlimited (`d = 0`) backward Euler
DGSEM on a finite watertight mesh when `UNext` takes values in `[m, M]`. -/
theorem backwardEuler_noGV_entropy_ineq_global_of_mem_Icc
    {K : Type*} [Fintype K] {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ϑ : ℝ → ℝ} {m M L₁ L₂ dt : ℝ} {UPrev UNext : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : Continuous f)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hdt : 0 < dt)
    (hMem : ∀ κ' : K, ∀ i j : Fin (p + 1), UNext κ' i j ∈ Set.Icc m M)
    (hSol : IsBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt (fun _ ↦ 0) UPrev UNext) :
    ∑ κ : K, dgsemCellMeasure mesh κ * dgsemCellAverage mesh κ (fun κ' i j ↦ ϑ (UNext κ' i j)) ≤
      ∑ κ : K, dgsemCellMeasure mesh κ *
        dgsemCellAverage mesh κ (fun κ' i j ↦ ϑ (UPrev κ' i j)) :=
  global_sum_of_cell_ineq mesh
    (backwardEuler_noGV_entropy_ineq_of_mem_Icc mesh hϑ hf hMono hdt hMem hSol)
    fun κ e k ↦ ecNumEntropyFlux_conservative (ϑ := ϑ) hMono (mesh.faceNormal_norm κ e k)
      (hMem κ _ _) (by rw [outerTrace_def]; exact hMem _ _ _)

end ConservationAndNoGV

/-! ### 2. Section 3 Existence, Uniqueness, Maximum Principles, and Entropy Inequalities -/

section MainTheorems

private lemma dgsemCellAverage_congr {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p) (κ : K)
    {U V : DGField K p} (h : ∀ i j, U κ i j = V κ i j) :
    dgsemCellAverage mesh κ U = dgsemCellAverage mesh κ V := by
  simp only [dgsemCellAverage_def, h]

private lemma outerTrace_mem_Icc {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p) {m M : ℝ}
    {U : DGField K p} (hU : ∀ κ i j, U κ i j ∈ Set.Icc m M) (κ : K) (e : EdgeSide)
    (k : Fin (p + 1)) : outerTrace mesh U κ e k ∈ Set.Icc m M :=
  outerTrace_def (mesh := mesh) (U := U) (κ := κ) (e := e) (k := k) ▸ hU _ _ _

private lemma qEC_const_on_Icc {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {q : ℝ → Vec2} {m M uL uR : ℝ} (hq : ∀ w ∈ Set.Icc m M, q w = q uL)
    (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) (n : Vec2) :
    qEC ϑ q uL uR n = ⟪q uL, n⟫_ℝ := by
  rw [qEC_eq_ecFlux, ecFlux_apply]
  calc ∫ θ in (0 : ℝ)..1,
        ⟪q (entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL)), n⟫_ℝ
      = ∫ _ in (0 : ℝ)..1, ⟪q uL, n⟫_ℝ := intervalIntegral.integral_congr fun θ hθ ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hθ
          rw [hq _ (Set.uIcc_subset_Icc huL huR (entropyInv_mem_uIcc hϑ hθ))]
    _ = ⟪q uL, n⟫_ℝ := by simp

private lemma beTwoPt_vol_exist {K : Type*} (p : ℕ)
    {f : ℝ → Vec2} {ϑ : ℝ → ℝ} {m M Lf dt βMin : ℝ} {d : K → ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hmM : m ≤ M) (hdt : 0 < dt) (hβ_pos : 0 < βMin)
    (hβ_min : ∀ a ∈ Set.Icc m M, ∀ b ∈ Set.Icc m M, βMin ≤ betaEC ϑ a b)
    (hd_nn : ∀ κ, 0 ≤ d κ) (hd0 : m < M → ∀ κ, d κ = 0 → Lf = 0)
    (hCFL_ec : m < M → ∀ κ uL uR ωk D, uL ∈ Set.Icc m M → uR ∈ Set.Icc m M → 0 < ωk →
      |D| ≤ maxOffDiagDiffRatio p * ωk → Lf * (8 * betaEC ϑ uL uR * |D|) ≤ d κ * ωk)
    (κ : K) (J ωk D : ℝ) (n : Vec2) (hJ : 0 < J) (hωk : 0 < ωk) (hn : n ≠ 0)
    (hD : |D| ≤ maxOffDiagDiffRatio p * ωk) (uL : ℝ) (huL : uL ∈ Set.Icc m M)
    (uR : ℝ) (huR : uR ∈ Set.Icc m M) :
    ∃ a b uStar : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = beCoeffDir dt J (d κ) ωk βMin ‖n‖ ∧
      uStar ∈ Set.Icc m M ∧
      a * uL + b * uStar = beTermDir f (ecFlux ϑ f) dt J (d κ) ωk βMin D n uL uR := by
  obtain ⟨a, b, uStar, ha, hb, hab, huS, hEq, _⟩ := ecTwoPt_vol (η := fun _ ↦ (0 : ℝ))
    (q := fun _ ↦ (0 : Vec2)) (qEc := fun _ _ _ ↦ (0 : ℝ)) hϑ hf hmM hdt hJ hωk hn (hd_nn κ)
    hβ_pos (hβ_min uL huL uR huR) (fun hm ↦ hCFL_ec hm κ uL uR ωk D huL huR hωk hD)
    (fun hm ↦ hd0 hm κ) (convexOn_const _ (convex_Icc m M)) continuousOn_const
    (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ _ _ _ _ _ ↦ by simp) huL huR
  exact ⟨a, b, uStar, ha, hb, hab, huS, hEq⟩

/-- **Theorem 3.2 (Existence, `th:exist_uniq_sol_BE_GV`)**: under the graph-viscosity threshold
`d κ ≥ 4 L_f L_u max_{k ≠ l} |D^p_{kl}| / ω_l`, the backward Euler implicit DGSEM admits a
solution `U` taking all nodal values in `[m, M]`. -/
theorem exists_backwardEulerDGSEMSolution_mem_Icc
    {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ϑ : ℝ → ℝ} {m M Lf L₁ L₂ dt : ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hdt : 0 < dt)
    (d : K → ℝ) (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * maxOffDiagDiffRatio p ≤ d κ)
    (UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M) :
    ∃ U : K → Fin (p + 1) → Fin (p + 1) → ℝ,
      (∀ κ i j, U κ i j ∈ Set.Icc m M) ∧
        IsBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt d UPrev U := by
  by_cases hK : Nonempty K
  swap
  · exact ⟨fun _ _ _ ↦ 0, fun κ ↦ False.elim (hK ⟨κ⟩),
      (isBackwardEulerDGSEMSolution_iff _ _ _ _ _ _ _ _).mpr fun κ ↦ False.elim (hK ⟨κ⟩)⟩
  obtain ⟨κ₀⟩ := hK; have hmM : m ≤ M := (hUPrev κ₀ 0 0).1.trans (hUPrev κ₀ 0 0).2
  obtain ⟨βMin, hβ_pos, _, hβ_min⟩ := exists_betaEC_pos_lower_bound hϑ hmM
  let αIf : ℝ := max 1 ((L₁ + L₂) / 2)
  have hα_pos : 0 < αIf := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hCFL_if : L₁ + L₂ ≤ 2 * αIf := by linarith [le_max_right (1 : ℝ) ((L₁ + L₂) / 2)]
  have hLf_nn := ((isFluxLipschitzOn_iff f m M Lf).mp hf).1
  have hd_nn : ∀ κ, 0 ≤ d κ := fun κ ↦ le_trans (by
    have := entropyRatioBound_nonneg hϑ m M; positivity [maxOffDiagDiffRatio_nonneg p]) (hd κ)
  have hd0 : m < M → ∀ κ, d κ = 0 → Lf = 0 := fun hm κ h0 ↦ by
    have hLu := one_le_entropyRatioBound hϑ hm
    have hp := maxOffDiagDiffRatio_gt_zero mesh.hp
    have h4 := hd κ; rw [h0] at h4; nlinarith [mul_pos (zero_lt_one.trans_le hLu) hp]
  have hf_cont := continuousOn_of_isFluxLipschitzOn hf
  refine exists_backwardEuler_gen mesh hmM hdt hd_nn hα_pos hβ_pos hf_cont
    (fun n ↦ ecFlux_continuousOn hϑ hf_cont n) (fun u _ n ↦ ecFlux_self hϑ f u n) hMono hCFL_if
    (beTwoPt_vol_exist p hϑ hf hmM hdt hβ_pos hβ_min hd_nn hd0
      (fun hm κ uL uR ωk D _ _ hωk hD ↦ by
        have hLu := one_le_entropyRatioBound hϑ hm
        have hβ2 := (betaEC_pos_and_le_half hϑ uL uR).2
        have hbd1 : 8 * betaEC ϑ uL uR * |D| ≤ 4 * maxOffDiagDiffRatio p * ωk := by
          nlinarith [abs_nonneg D]
        have hbd2 : 4 * Lf * maxOffDiagDiffRatio p ≤ d κ := by
          nlinarith [mul_nonneg hLf_nn (maxOffDiagDiffRatio_nonneg p), hd κ]
        nlinarith [mul_le_mul_of_nonneg_left hbd1 hLf_nn, mul_le_mul_of_nonneg_right hbd2 hωk.le])
      ) hUPrev

/-- **Theorem 3.2 (Uniqueness, `th:exist_uniq_sol_BE_GV`)**: bounded `[m, M]`-valued solutions to
the backward Euler implicit DGSEM with `d κ ≥ 4 L_f L_u max_{k ≠ l} |D^p_{kl}| / ω_l` are
unique on arbitrary (possibly infinite) watertight regular meshes. -/
theorem unique_backwardEulerDGSEMSolution_mem_Icc
    {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ϑ : ℝ → ℝ} {m M Lf L₁ L₂ dt : ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hdt : 0 < dt)
    (d : K → ℝ) (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * maxOffDiagDiffRatio p ≤ d κ)
    (U W UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (hU_mem : ∀ κ i j, U κ i j ∈ Set.Icc m M)
    (hW_mem : ∀ κ i j, W κ i j ∈ Set.Icc m M)
    (hU_sol : IsBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt d UPrev U)
    (hW_sol : IsBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt d UPrev W) : U = W :=
  unique_backwardEuler_gen mesh
    (mul_nonneg ((isFluxLipschitzOn_iff f m M Lf).mp hf).1 (entropyRatioBound_nonneg hϑ m M))
    (ecFlux_symm ϑ f) (fun u _ n ↦ ecFlux_self hϑ f u n)
    (fun b hb a₁ ha₁ a₂ ha₂ n ↦ abs_ecFlux_sub_left_le hϑ hf ha₁ ha₂ hb n)
    hMono hdt d (fun κ ↦ by simpa [mul_assoc] using hd κ) U W UPrev hU_mem hW_mem hU_sol hW_sol

/-- **Theorem 3.2 (Existence and Uniqueness, `th:exist_uniq_sol_BE_GV`)**: there exists a unique
`[m, M]`-valued solution to the backward Euler implicit DGSEM with graph viscosity `hd`. -/
theorem existsUnique_backwardEulerDGSEMSolution
    {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ϑ : ℝ → ℝ} {m M Lf L₁ L₂ dt : ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hdt : 0 < dt)
    (d : K → ℝ) (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * maxOffDiagDiffRatio p ≤ d κ)
    (UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M) :
    ∃! U : K → Fin (p + 1) → Fin (p + 1) → ℝ,
      (∀ κ i j, U κ i j ∈ Set.Icc m M) ∧
        IsBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt d UPrev U := by
  obtain ⟨U, hU_mem, hU_sol⟩ :=
    exists_backwardEulerDGSEMSolution_mem_Icc mesh hϑ hf hMono hdt d hd UPrev hUPrev
  exact ⟨U, ⟨hU_mem, hU_sol⟩, fun W ⟨hW_mem, hW_sol⟩ ↦
    unique_backwardEulerDGSEMSolution_mem_Icc mesh hϑ hf hMono hdt d hd W U UPrev
      hW_mem hU_mem hW_sol hU_sol⟩

/-- **Corollary 3.3 (`th:corollary_MP_BE_GV`)**: if `UPrev` lies in a subinterval
`[m', M'] ⊆ [m, M]`, then any `[m, M]`-valued backward Euler solution satisfies the sharp invariant
domain `U κ i j ∈ [m', M']`. -/
theorem backwardEulerDGSEMSolution_mem_Icc_of_sub
    {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ϑ : ℝ → ℝ} {m m' M' M Lf L₁ L₂ dt : ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hdt : 0 < dt)
    (d : K → ℝ) (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * maxOffDiagDiffRatio p ≤ d κ)
    (hsub : Set.Icc m' M' ⊆ Set.Icc m M)
    {UPrev U : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m' M')
    (hU_mem : ∀ κ i j, U κ i j ∈ Set.Icc m M)
    (hU_sol : IsBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt d UPrev U) :
    ∀ κ i j, U κ i j ∈ Set.Icc m' M' := by
  have hLf_nn := ((isFluxLipschitzOn_iff f m M Lf).mp hf).1
  have hd' : ∀ κ, 4 * Lf * entropyRatioBound ϑ m' M' * maxOffDiagDiffRatio p ≤ d κ := fun κ ↦ by
    have hrm := entropyRatioBound_mono hϑ hsub
    nlinarith [mul_nonneg hLf_nn (maxOffDiagDiffRatio_nonneg p), hd κ]
  obtain ⟨W, hW_mem, hW_sol⟩ := exists_backwardEulerDGSEMSolution_mem_Icc mesh hϑ
    (isFluxLipschitzOn_mono_Icc hf hsub) (isMonotoneInterfaceFlux_mono_Icc hMono hsub)
    hdt d hd' UPrev hUPrev
  have hEq := unique_backwardEulerDGSEMSolution_mem_Icc mesh hϑ hf hMono hdt d hd U W UPrev
    hU_mem (fun κ i j ↦ hsub (hW_mem κ i j)) hU_sol hW_sol
  simpa [hEq] using hW_mem

/-- **Corollary 3.3 (`th:corollary_MP_BE_GV`, finite-mesh min/max form)**: on a finite nonempty
mesh, every `[m, M]`-valued backward Euler solution satisfies the global discrete maximum principle
between the minimum and maximum nodal values of `UPrev`. -/
theorem backwardEulerDGSEMSolution_min_max_fintype
    {K : Type*} [Fintype K] [Nonempty K] {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ϑ : ℝ → ℝ} {m M Lf L₁ L₂ dt : ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hdt : 0 < dt)
    (d : K → ℝ) (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * maxOffDiagDiffRatio p ≤ d κ)
    {UPrev U : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    (hU_mem : ∀ κ i j, U κ i j ∈ Set.Icc m M)
    (hU_sol : IsBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt d UPrev U)
    (κ : K) (i j : Fin (p + 1)) :
    (Finset.univ.inf' Finset.univ_nonempty
        fun t : K × Fin (p + 1) × Fin (p + 1) ↦ UPrev t.1 t.2.1 t.2.2) ≤ U κ i j ∧
      U κ i j ≤ Finset.univ.sup' Finset.univ_nonempty
        fun t : K × Fin (p + 1) × Fin (p + 1) ↦ UPrev t.1 t.2.1 t.2.2 := by
  let val (t : K × Fin (p + 1) × Fin (p + 1)) := UPrev t.1 t.2.1 t.2.2
  let m' := Finset.univ.inf' Finset.univ_nonempty val
  let M' := Finset.univ.sup' Finset.univ_nonempty val
  have hsub : Set.Icc m' M' ⊆ Set.Icc m M := by
    have hm_ge : m ≤ m' := Finset.le_inf' Finset.univ_nonempty val fun t _ ↦
      (hUPrev t.1 t.2.1 t.2.2).1
    have hM_le : M' ≤ M := Finset.sup'_le Finset.univ_nonempty val fun t _ ↦
      (hUPrev t.1 t.2.1 t.2.2).2
    exact Set.Icc_subset_Icc hm_ge hM_le
  have hUP' : ∀ κ' i' j', UPrev κ' i' j' ∈ Set.Icc m' M' := fun κ' i' j' ↦
    ⟨Finset.inf'_le val (Finset.mem_univ (κ', i', j')),
      Finset.le_sup' val (Finset.mem_univ (κ', i', j'))⟩
  exact backwardEulerDGSEMSolution_mem_Icc_of_sub mesh hϑ hf hMono hdt d hd hsub hUP' hU_mem
    hU_sol κ i j

private lemma sum_ec_volume_flux_diff {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p) (q : ℝ → Vec2)
    (qEc : ℝ → ℝ → Vec2 → ℝ) (U : DGField K p) (κ : K)
    (hqEc_symm : ∀ a b n, qEc a b n = qEc b a n) (hqEc_cons : ∀ a n, qEc a a n = ⟪q a, n⟫_ℝ) :
    ∑ i, ∑ j, 2 * gllRefWeights p i * gllRefWeights p j *
        (∑ k, gllDiffMatrix p i k * (qEc (U κ i j) (U κ k j) (mesh.nXi κ i k j) -
            ⟪q (U κ i j), mesh.nXi κ i k j⟫_ℝ) +
          ∑ k, gllDiffMatrix p j k * (qEc (U κ i j) (U κ i k) (mesh.nEta κ i j k) -
            ⟪q (U κ i j), mesh.nEta κ i j k⟫_ℝ)) =
      ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
        ⟪q (U κ (edgeNode p e k).1 (edgeNode p e k).2), mesh.faceNormal κ e k⟫_ℝ := by
  rw [← sum_dgsemResidual_eq mesh q qEc (fun a _ n ↦ ⟪q a, n⟫_ℝ) U κ
    (fun i k j ↦ by rw [mesh.nXi_symm κ i k j, hqEc_symm])
    (fun i j k ↦ by rw [mesh.nEta_symm κ i j k, hqEc_symm]) (fun i j n ↦ hqEc_cons (U κ i j) n)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hMet := congrArg (fun v ↦ ⟪q (U κ i j), v⟫_ℝ) (mesh.metric_id κ i j)
  simp only [inner_add_right, inner_zero_right, inner_sum, inner_smul_right] at hMet
  rw [dgsemResidual_def]; simp only [sub_self, mul_zero, Finset.sum_const_zero, ite_self,
    add_zero, stiffnessMatrix_apply, mul_sub, Finset.sum_sub_distrib]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  linear_combination -2 * gllRefWeights p i * gllRefWeights p j * hMet

private lemma sum_face_const_flux_eq_zero {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p) (v : Vec2)
    (κ : K) : ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
      ⟪v, mesh.faceNormal κ e k⟫_ℝ = 0 := by
  simpa using (sum_ec_volume_flux_diff mesh (fun _ ↦ v) (fun _ _ n ↦ ⟪v, n⟫_ℝ)
    (fun _ _ _ ↦ 0) κ (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)).symm

private lemma backwardEuler_convex_entropy_of_threshold {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f qFlux : ℝ → Vec2} {hIf QIf : ℝ → ℝ → Vec2 → ℝ} {ϑ η : ℝ → ℝ} {m M Lf L₁ L₂ dt : ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hdt : 0 < dt) (d : K → ℝ)
    (hd_nn : ∀ κ, 0 ≤ d κ) (hd0 : m < M → ∀ κ, d κ = 0 → Lf = 0)
    (hCFL_ec : m < M → ∀ κ uL uR ωk D, uL ∈ Set.Icc m M → uR ∈ Set.Icc m M → 0 < ωk →
      |D| ≤ maxOffDiagDiffRatio p * ωk → Lf * (8 * betaEC ϑ uL uR * |D|) ≤ d κ * ωk)
    (hη_conv : ConvexOn ℝ (Set.Icc m M) η) (hη_cont : ContinuousOn η (Set.Icc m M))
    (hq_const : Lf = 0 → ∀ u ∈ Set.Icc m M, ∀ w ∈ Set.Icc m M, qFlux w = qFlux u)
    (hQIf_self : ∀ u ∈ Set.Icc m M, ∀ n : Vec2, ‖n‖ = 1 → QIf u u n = ⟪qFlux u, n⟫_ℝ)
    (hFan : ∀ uL ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M, ∀ α > 0, Lf ≤ α → ∀ n : Vec2, n ≠ 0 →
      η (calU ϑ f uL uR n α) ≤ (η uL + olEta ϑ η uL uR) / 2 -
        (qEC ϑ qFlux uL uR n - ⟪qFlux uL, n⟫_ℝ) / (2 * α * ‖n‖))
    (hBdry : ∀ u ∈ Set.Icc m M, ∀ uExt ∈ Set.Icc m M, ∀ α > 0, L₁ + L₂ ≤ 2 * α → ∀ n : Vec2,
      ‖n‖ = 1 → η (threePointStep hIf u u uExt n α) ≤ η u - (QIf u uExt n - QIf u u n) / (2 * α))
    {UPrev U : DGField K p}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M) (hU : ∀ κ i j, U κ i j ∈ Set.Icc m M)
    (hSol : IsBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt d UPrev U) (κ : K) :
    dgsemCellAverage mesh κ (fun κ' i j ↦ η (U κ' i j)) ≤
      dgsemCellAverage mesh κ (fun κ' i j ↦ η (UPrev κ' i j)) -
        (dt / dgsemCellMeasure mesh κ) *
          ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
            QIf (U κ (edgeNode p e k).1 (edgeNode p e k).2)
              (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) := by
  have hmM : m ≤ M := (hUPrev κ 0 0).1.trans (hUPrev κ 0 0).2
  obtain ⟨βMin, hβ_pos, _, hβ_min⟩ := exists_betaEC_pos_lower_bound hϑ hmM
  let αIf : ℝ := max 1 ((L₁ + L₂) / 2)
  have hα_pos : 0 < αIf := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hCFL_if : L₁ + L₂ ≤ 2 * αIf := by linarith [le_max_right (1 : ℝ) ((L₁ + L₂) / 2)]
  refine backwardEuler_entropy_gen mesh (q := qFlux) (Q := QIf) (qEc := qEC ϑ qFlux)
    hdt hd_nn hα_pos hβ_pos (fun u _ n ↦ ecFlux_self hϑ f u n) hMono hCFL_if hη_conv
    (qEC_symm ϑ qFlux) (fun u _ n ↦ qEC_self hϑ qFlux u n) ?_ ?_ hUPrev hU hSol κ
  · intro κ' J ωk D n hJ hωk hn hD uL huL uR huR
    exact ecTwoPt_vol hϑ hf hmM hdt hJ hωk hn (hd_nn κ') hβ_pos (hβ_min uL huL uR huR)
      (fun hm ↦ hCFL_ec hm κ' uL uR ωk D huL huR hωk hD) (fun hm ↦ hd0 hm κ')
      hη_conv hη_cont (fun _ h0 ↦ qEC_const_on_Icc hϑ (hq_const h0 uL huL) huL huR n)
      (fun c ↦ by rw [qEC_eq_ecFlux, ecFlux_smul_dir]) (fun u ↦ qEC_self hϑ qFlux u n)
      (fun α hα hL nEff hnEff _ ↦ hFan uL huL uR huR α hα hL nEff hnEff) huL huR
  · intro uL huL uR huR n hn
    simpa only [hQIf_self uL huL n hn] using hBdry uL huL uR huR αIf hα_pos hCFL_if n hn

private lemma smoothEntropy_self_ibp {f qFlux : ℝ → Vec2} {η : ℝ → ℝ} {m M : ℝ}
    (hf : ContinuousOn f (Set.Icc m M)) (hPair : IsSmoothEntropyPair f m M η qFlux)
    {u : ℝ} (hu : u ∈ Set.Icc m M) (n : Vec2) :
    ⟪qFlux u - qFlux m, n⟫_ℝ = deriv η u * ⟪f u, n⟫_ℝ - deriv η m * ⟪f m, n⟫_ℝ -
      ∫ w in m..u, deriv (deriv η) w * ⟪f w, n⟫_ℝ := by
  obtain ⟨hcd, _, hq_ibp⟩ := (isSmoothEntropyPair_iff f m M η qFlux).mp hPair
  have hcd1 : ContDiff ℝ 1 (deriv η) := (contDiff_succ_iff_deriv.mp hcd).2.2
  have hη''_cont : ContinuousOn (deriv (deriv η)) (Set.Icc m M) :=
    (hcd1.continuous_deriv le_rfl).continuousOn
  have hint : IntervalIntegrable (fun w ↦ deriv (deriv η) w • f w) volume m u :=
    ((hη''_cont.smul hf).mono (Set.uIcc_subset_Icc ⟨le_rfl, hu.1.trans hu.2⟩ hu)).intervalIntegrable
  have hlin : ⟪∫ w in m..u, deriv (deriv η) w • f w, n⟫_ℝ =
      ∫ w in m..u, deriv (deriv η) w * ⟪f w, n⟫_ℝ := by
    have hcomp := (innerSL ℝ n).intervalIntegral_comp_comm hint
    simp only [innerSL_apply_apply] at hcomp; rw [real_inner_comm, ← hcomp]
    exact intervalIntegral.integral_congr fun _ _ ↦ by rw [real_inner_smul_right, real_inner_comm n]
  rw [hq_ibp m ⟨le_rfl, hu.1.trans hu.2⟩ u hu, inner_sub_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, hlin]

private lemma backwardEuler_smooth_entropy_of_threshold {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f qFlux : ℝ → Vec2} {hIf : ℝ → ℝ → Vec2 → ℝ} {ϑ η : ℝ → ℝ} {m M Lf L₁ L₂ dt : ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hPair : IsSmoothEntropyPair f m M η qFlux)
    (hdt : 0 < dt) (d : K → ℝ) (hd_nn : ∀ κ, 0 ≤ d κ) (hd0 : m < M → ∀ κ, d κ = 0 → Lf = 0)
    (hCFL_ec : m < M → ∀ κ uL uR ωk D, uL ∈ Set.Icc m M → uR ∈ Set.Icc m M → 0 < ωk →
      |D| ≤ maxOffDiagDiffRatio p * ωk → Lf * (8 * betaEC ϑ uL uR * |D|) ≤ d κ * ωk)
    {UPrev U : DGField K p}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M) (hU : ∀ κ i j, U κ i j ∈ Set.Icc m M)
    (hSol : IsBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt d UPrev U) (κ : K) :
    dgsemCellAverage mesh κ (fun κ' i j ↦ η (U κ' i j)) ≤
      dgsemCellAverage mesh κ (fun κ' i j ↦ η (UPrev κ' i j)) -
        (dt / dgsemCellMeasure mesh κ) *
          ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
            numericalEntropyFlux f qFlux hIf η m M
              (U κ (edgeNode p e k).1 (edgeNode p e k).2)
              (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) := by
  obtain ⟨hη_conv, hη_cont⟩ := convexOn_of_isSmoothEntropyPair hPair
  obtain ⟨hcd, hη''_nn, _⟩ := (isSmoothEntropyPair_iff f m M η qFlux).mp hPair
  have hcd1 : ContDiff ℝ 1 (deriv η) := (contDiff_succ_iff_deriv.mp hcd).2.2
  have hη''_cont : ContinuousOn (deriv (deriv η)) (Set.Icc m M) :=
    (hcd1.continuous_deriv le_rfl).continuousOn
  exact backwardEuler_convex_entropy_of_threshold mesh hϑ hf hMono hdt d hd_nn hd0 hCFL_ec
    hη_conv hη_cont (fun h0 u hu w hw ↦ smoothEntropy_q_eq_of_lipschitz_zero (h0 ▸ hf) hPair hw hu)
    (fun u hu n hn ↦ numericalEntropyFlux_self_of_ibp (hMono.toScalar hn)
      (fun x _ ↦ (hcd1.differentiable one_ne_zero).differentiableAt.hasDerivAt.hasDerivWithinAt)
      hη''_cont hu (smoothEntropy_self_ibp (continuousOn_of_isFluxLipschitzOn hf) hPair hu n))
    (fun uL huL uR huR α hα hL n hn ↦ hec_over_fan_entropy hϑ hf hPair hn hα hL huL huR)
    (fun u hu uExt huExt α hα hCFL n hn ↦ threePointStep_entropy_le_of_contDiff
      (hMono.toScalar hn) hα hCFL hcd hη''_nn hu hu huExt) hUPrev hU hSol κ

/-- **Theorem 3.4 (`th:ES_sol_BE_GV`)**: every `[m, M]`-valued backward Euler DGSEM solution
under graph viscosity `hd` satisfies the discrete cellwise entropy inequality for every smooth
convex entropy pair `(η, qFlux)` on `[m, M]`. -/
theorem backwardEulerDGSEMSolution_entropy_ineq
    {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ϑ η : ℝ → ℝ} {qFlux : ℝ → EuclideanSpace ℝ (Fin 2)} {m M Lf L₁ L₂ dt : ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    (hPair : IsSmoothEntropyPair f m M η qFlux) (hdt : 0 < dt)
    (d : K → ℝ) (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * maxOffDiagDiffRatio p ≤ d κ)
    {UPrev U : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    (hU : ∀ κ i j, U κ i j ∈ Set.Icc m M)
    (hSol : IsBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt d UPrev U) (κ : K) :
    dgsemCellAverage mesh κ (fun κ' i j ↦ η (U κ' i j)) ≤
      dgsemCellAverage mesh κ (fun κ' i j ↦ η (UPrev κ' i j)) -
        (dt / dgsemCellMeasure mesh κ) *
          ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
            numericalEntropyFlux f qFlux hIf η m M
              (U κ (edgeNode p e k).1 (edgeNode p e k).2)
              (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) := by
  have hLf_nn := ((isFluxLipschitzOn_iff f m M Lf).mp hf).1
  have hd_nn : ∀ κ', 0 ≤ d κ' := fun κ' ↦ le_trans (by
    have := entropyRatioBound_nonneg hϑ m M; positivity [maxOffDiagDiffRatio_nonneg p]) (hd κ')
  have hd0 : m < M → ∀ κ', d κ' = 0 → Lf = 0 := fun hm κ' h0 ↦ by
    have hLu := one_le_entropyRatioBound hϑ hm
    have hp := maxOffDiagDiffRatio_gt_zero mesh.hp
    have h4 := hd κ'; rw [h0] at h4; nlinarith [mul_pos (zero_lt_one.trans_le hLu) hp]
  exact backwardEuler_smooth_entropy_of_threshold mesh hϑ hf hMono hPair hdt d hd_nn hd0
    (fun hm κ' uL uR ωk D _ _ hωk hD ↦ by
      have hLu := one_le_entropyRatioBound hϑ hm
      have hβ2 := (betaEC_pos_and_le_half hϑ uL uR).2
      have hbd1 : 8 * betaEC ϑ uL uR * |D| ≤ 4 * maxOffDiagDiffRatio p * ωk := by
        nlinarith [abs_nonneg D]
      have hbd2 : 4 * Lf * maxOffDiagDiffRatio p ≤ d κ' := by
        nlinarith [mul_nonneg hLf_nn (maxOffDiagDiffRatio_nonneg p), hd κ']
      nlinarith [mul_le_mul_of_nonneg_left hbd1 hLf_nn, mul_le_mul_of_nonneg_right hbd2 hωk.le])
    hUPrev hU hSol κ

/-- Global discrete entropy stability for every smooth convex entropy pair `(η, qFlux)` on any
finite watertight mesh `[Fintype K]`. -/
theorem backwardEulerDGSEMSolution_entropy_ineq_global
    {K : Type*} [Fintype K] {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ϑ η : ℝ → ℝ} {qFlux : ℝ → EuclideanSpace ℝ (Fin 2)} {m M Lf L₁ L₂ dt : ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    (hPair : IsSmoothEntropyPair f m M η qFlux) (hdt : 0 < dt)
    (d : K → ℝ) (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * maxOffDiagDiffRatio p ≤ d κ)
    {UPrev U : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    (hU : ∀ κ i j, U κ i j ∈ Set.Icc m M)
    (hSol : IsBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt d UPrev U) :
    ∑ κ : K, dgsemCellMeasure mesh κ * dgsemCellAverage mesh κ (fun κ' i j ↦ η (U κ' i j)) ≤
      ∑ κ : K, dgsemCellMeasure mesh κ *
        dgsemCellAverage mesh κ (fun κ' i j ↦ η (UPrev κ' i j)) :=
  global_sum_of_cell_ineq mesh
    (backwardEulerDGSEMSolution_entropy_ineq mesh hϑ hf hMono hPair hdt d hd hUPrev hU hSol)
    fun κ e k ↦ numericalEntropyFlux_conservative (hMono.toScalar (mesh.faceNormal_norm κ e k))
      (hU _ _ _) (outerTrace_mem_Icc mesh hU κ e k)

/-- **Kružkov entropy inequality (Section 3 remark, L995–998)**: for `Kval ∈ [m, M]`, any
`[m, M]`-valued backward Euler solution with graph viscosity `hd` satisfies the discrete cellwise
Kružkov entropy inequality for `kruzkovEntropy Kval`. -/
theorem backwardEulerDGSEMSolution_kruzkov_ineq
    {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ϑ : ℝ → ℝ} {m M Lf L₁ L₂ dt : ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hdt : 0 < dt)
    (d : K → ℝ) (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * maxOffDiagDiffRatio p ≤ d κ)
    {UPrev U : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    (hU : ∀ κ i j, U κ i j ∈ Set.Icc m M)
    (hSol : IsBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt d UPrev U)
    {Kval : ℝ} (hK : Kval ∈ Set.Icc m M) (κ : K) :
    dgsemCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (U κ' i j)) ≤
      dgsemCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (UPrev κ' i j)) -
        (dt / dgsemCellMeasure mesh κ) *
          ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
            kruzkovNumericalFlux hIf Kval (U κ (edgeNode p e k).1 (edgeNode p e k).2)
              (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) := by
  have hLf_nn := ((isFluxLipschitzOn_iff f m M Lf).mp hf).1
  have hd_nn : ∀ κ', 0 ≤ d κ' := fun κ' ↦ le_trans (by
    have := entropyRatioBound_nonneg hϑ m M; positivity [maxOffDiagDiffRatio_nonneg p]) (hd κ')
  have hd0 : m < M → ∀ κ', d κ' = 0 → Lf = 0 := fun hm κ' h0 ↦ by
    have hLu := one_le_entropyRatioBound hϑ hm
    have hp := maxOffDiagDiffRatio_gt_zero mesh.hp
    have h4 := hd κ'; rw [h0] at h4; nlinarith [mul_pos (zero_lt_one.trans_le hLu) hp]
  obtain ⟨hconv, hcont⟩ := convexOn_kruzkovEntropy m M Kval
  refine backwardEuler_convex_entropy_of_threshold mesh hϑ hf hMono hdt d hd_nn hd0
    (fun hm κ' uL uR ωk D _ _ hωk hD ↦ by
      have hLu := one_le_entropyRatioBound hϑ hm
      have hβ2 := (betaEC_pos_and_le_half hϑ uL uR).2
      have hbd1 : 8 * betaEC ϑ uL uR * |D| ≤ 4 * maxOffDiagDiffRatio p * ωk := by
        nlinarith [abs_nonneg D]
      have hbd2 : 4 * Lf * maxOffDiagDiffRatio p ≤ d κ' := by
        nlinarith [mul_nonneg hLf_nn (maxOffDiagDiffRatio_nonneg p), hd κ']
      nlinarith [mul_le_mul_of_nonneg_left hbd1 hLf_nn, mul_le_mul_of_nonneg_right hbd2 hωk.le])
    hconv hcont
    (fun h0 u hu w hw ↦ by
      simp only [kruzkovFlux_apply, flux_eq_of_lipschitz_zero (h0 ▸ hf) hw hK,
        flux_eq_of_lipschitz_zero (h0 ▸ hf) hu hK, sub_self, smul_zero])
    (fun u hu n hn ↦ by
      simpa only [kruzkovFlux_apply] using kruzkovNumericalFlux_self (hMono.toScalar hn) hu hK)
    (fun uL huL uR huR α hα hL n hn ↦ hec_over_fan_kruzkov hϑ hf hn hα hL huL huR Kval)
    (fun u hu uExt huExt α hα hCFL n hn ↦ by
      simpa only [kruzkovEntropy_apply] using
        threePointStep_kruzkov_le (hMono.toScalar hn) hα hCFL hu hu huExt Kval) hUPrev hU hSol κ

private lemma kruzkov_outside_props (hIf : ℝ → ℝ → Vec2 → ℝ) {m M Kval : ℝ} (hmM : m ≤ M)
    (hK : Kval ∉ Set.Icc m M) : let c : ℝ := if Kval < m then 1 else -1
    (∀ u ∈ Set.Icc m M, kruzkovEntropy Kval u = c * (u - Kval)) ∧ (∀ u₁ ∈ Set.Icc m M,
      ∀ u₂ ∈ Set.Icc m M, ∀ n : Vec2, kruzkovNumericalFlux hIf Kval u₁ u₂ n =
        c * (hIf u₁ u₂ n - hIf Kval Kval n)) := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hK; rcases hK with hKm | hMK
  · simp only [hKm, ↓reduceIte, kruzkovEntropy_apply, kruzkovNumericalFlux_apply]
    refine ⟨fun u hu ↦ by rw [abs_of_nonneg (by linarith [hu.1]), one_mul],
      fun u₁ h1 u₂ h2 n ↦ ?_⟩
    rw [max_eq_left (by linarith [h1.1]), max_eq_left (by linarith [h2.1]),
      min_eq_right (by linarith [h1.1]), min_eq_right (by linarith [h2.1]), one_mul]
  · have hnot : ¬Kval < m := fun h ↦ by linarith
    simp only [hnot, ↓reduceIte, kruzkovEntropy_apply, kruzkovNumericalFlux_apply]
    refine ⟨fun u hu ↦ by rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.2])]; ring,
      fun u₁ h1 u₂ h2 n ↦ ?_⟩
    rw [max_eq_right (by linarith [h1.2]), max_eq_right (by linarith [h2.2]),
      min_eq_left (by linarith [h1.2]), min_eq_left (by linarith [h2.2])]; ring

private lemma backwardEuler_kruzkov_outside_Icc {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → Vec2} {hIf QIf : ℝ → ℝ → Vec2 → ℝ} {ϑ : ℝ → ℝ} {m M dt : ℝ} {d : K → ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hdt : 0 < dt) {UPrev U : DGField K p}
    (hSol : IsBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt d UPrev U)
    (κ : K) (Kval c : ℝ) (v : Vec2)
    (hK_ord : ∀ u ∈ Set.Icc m M, kruzkovEntropy Kval u = c * (u - Kval))
    (hUPrev : ∀ κ' i j, UPrev κ' i j ∈ Set.Icc m M) (hU : ∀ κ' i j, U κ' i j ∈ Set.Icc m M)
    (hQ_eq : ∀ e k, QIf (U κ (edgeNode p e k).1 (edgeNode p e k).2)
        (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) =
      c * hIf (U κ (edgeNode p e k).1 (edgeNode p e k).2)
        (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) - ⟪v, mesh.faceNormal κ e k⟫_ℝ) :
    dgsemCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (U κ' i j)) ≤
      dgsemCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (UPrev κ' i j)) -
        (dt / dgsemCellMeasure mesh κ) *
          ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
            QIf (U κ (edgeNode p e k).1 (edgeNode p e k).2)
              (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) := by
  have hcell := backwardEuler_cellAverage_eq mesh hdt.ne' (ecFlux_symm ϑ f) (ecFlux_self hϑ f)
    hSol κ
  have havg : ∀ A : DGField K p, (∀ i j, A κ i j ∈ Set.Icc m M) → dgsemCellAverage mesh κ
      (fun κ' i j ↦ kruzkovEntropy Kval (A κ' i j)) = c * (dgsemCellAverage mesh κ A - Kval) :=
    fun A hA ↦ by
      rw [dgsemCellAverage_congr mesh κ (U := fun κ' i j ↦ kruzkovEntropy Kval (A κ' i j))
          (V := c • (A - fun _ _ _ ↦ Kval)) fun i j ↦ (hK_ord _ (hA i j)).trans (by simp),
        dgsemCellAverage_smul, dgsemCellAverage_sub, dgsemCellAverage_const]
  rw [havg U (fun i j ↦ hU κ i j), havg UPrev (fun i j ↦ hUPrev κ i j), hcell]
  simp_rw [hQ_eq, mul_sub, Finset.sum_sub_distrib, sum_face_const_flux_eq_zero mesh v κ,
    sub_zero, mul_left_comm (gllRefWeights p _ * mesh.faceJac κ _ _) c, ← Finset.mul_sum]
  exact le_of_eq (by ring)

/-- Arbitrary-threshold cellwise Kružkov entropy inequality for any `Kval : ℝ`, assuming diagonal
consistency of `hIf` at `Kval`. -/
theorem backwardEulerDGSEMSolution_kruzkov_ineq_of_consistent
    {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ϑ : ℝ → ℝ} {m M Lf L₁ L₂ dt : ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hdt : 0 < dt)
    (d : K → ℝ) (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * maxOffDiagDiffRatio p ≤ d κ)
    {UPrev U : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    (hU : ∀ κ i j, U κ i j ∈ Set.Icc m M)
    (hSol : IsBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt d UPrev U)
    (Kval : ℝ)
    (hKcons : ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 → hIf Kval Kval n = ⟪f Kval, n⟫_ℝ)
    (κ : K) :
    dgsemCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (U κ' i j)) ≤
      dgsemCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (UPrev κ' i j)) -
        (dt / dgsemCellMeasure mesh κ) *
          ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
            kruzkovNumericalFlux hIf Kval (U κ (edgeNode p e k).1 (edgeNode p e k).2)
              (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) := by
  by_cases hK : Kval ∈ Set.Icc m M
  · exact backwardEulerDGSEMSolution_kruzkov_ineq mesh hϑ hf hMono hdt d hd hUPrev hU hSol hK κ
  obtain ⟨hk1, hk2⟩ := kruzkov_outside_props hIf ((hUPrev κ 0 0).1.trans (hUPrev κ 0 0).2) hK
  refine backwardEuler_kruzkov_outside_Icc mesh hϑ hdt hSol κ Kval (if Kval < m then 1 else -1)
    ((if Kval < m then (1 : ℝ) else -1) • f Kval) hk1 hUPrev hU fun e k ↦ ?_
  rw [hk2 _ (hU κ _ _) _ (outerTrace_mem_Icc mesh hU κ e k),
    hKcons _ (mesh.faceNormal_norm κ e k), real_inner_smul_left]; ring

/-- Global Kružkov entropy stability for any threshold `Kval : ℝ` on any finite watertight mesh
`[Fintype K]`, without requiring diagonal consistency outside `[m, M]`. -/
theorem backwardEulerDGSEMSolution_kruzkov_ineq_global
    {K : Type*} [Fintype K] {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ϑ : ℝ → ℝ} {m M Lf L₁ L₂ dt : ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hdt : 0 < dt)
    (d : K → ℝ) (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * maxOffDiagDiffRatio p ≤ d κ)
    {UPrev U : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    (hU : ∀ κ i j, U κ i j ∈ Set.Icc m M)
    (hSol : IsBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt d UPrev U)
    (Kval : ℝ) :
    ∑ κ : K, dgsemCellMeasure mesh κ *
        dgsemCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (U κ' i j)) ≤
      ∑ κ : K, dgsemCellMeasure mesh κ *
        dgsemCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (UPrev κ' i j)) := by
  by_cases hK_ne : Nonempty K
  swap
  · have : IsEmpty K := not_nonempty_iff.mp hK_ne
    simp
  obtain ⟨κ₀⟩ := hK_ne
  have hmM : m ≤ M := (hUPrev κ₀ 0 0).1.trans (hUPrev κ₀ 0 0).2
  by_cases hK : Kval ∈ Set.Icc m M
  · exact global_sum_of_cell_ineq mesh
      (backwardEulerDGSEMSolution_kruzkov_ineq mesh hϑ hf hMono hdt d hd hUPrev hU hSol hK)
      fun κ e k ↦ kruzkovNumericalFlux_conservative (hMono.toScalar (mesh.faceNormal_norm κ e k))
        (hU _ _ _) (outerTrace_mem_Icc mesh hU κ e k) hK
  · let c : ℝ := if Kval < m then 1 else -1
    let QOut : ℝ → ℝ → Vec2 → ℝ := fun a b n ↦ c * hIf a b n
    have hCell : ∀ κ : K, dgsemCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (U κ' i j)) ≤
        dgsemCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (UPrev κ' i j)) -
          (dt / dgsemCellMeasure mesh κ) * ∑ e : EdgeSide, ∑ k : Fin (p + 1),
            gllRefWeights p k * mesh.faceJac κ e k *
              QOut (U κ (edgeNode p e k).1 (edgeNode p e k).2)
                (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) := fun κ ↦
      backwardEuler_kruzkov_outside_Icc mesh hϑ hdt hSol κ Kval c 0
        (kruzkov_outside_props hIf hmM hK).1 hUPrev hU
        fun _ _ ↦ by dsimp only [QOut]; rw [inner_zero_left, sub_zero]
    have hCons : ∀ κ e k, QOut (outerTrace mesh U κ e k)
          (U κ (edgeNode p e k).1 (edgeNode p e k).2) (-mesh.faceNormal κ e k) =
        -QOut (U κ (edgeNode p e k).1 (edgeNode p e k).2)
          (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) := fun κ e k ↦ by
      dsimp only [QOut]
      rw [(hMono.toScalar (mesh.faceNormal_norm κ e k)).conservative (hU _ _ _)
        (outerTrace_mem_Icc mesh hU κ e k)]; ring
    exact global_sum_of_cell_ineq mesh hCell hCons

end MainTheorems

/-! ### 3. Square-Entropy Relaxation and Non-EC Symmetric Flux Remarks -/

section Remarks

/-- **Remark `rk:square_entropy2` (L802–804)**: for the square entropy `ϑ = halfSq`
(`u ↦ u² / 2`), existence, uniqueness, maximum-principle preservation, and cellwise discrete
entropy stability for every smooth convex entropy pair `(η, qFlux)` hold under the relaxed
graph-viscosity threshold `d κ ≥ 2 L_f max_{k ≠ l} |D^p_{kl}| / ω_l`. -/
theorem backwardEuler_squareEntropy_threshold
    {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {m M Lf L₁ L₂ dt : ℝ} (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hdt : 0 < dt)
    (d : K → ℝ) (hd : ∀ κ, 2 * Lf * maxOffDiagDiffRatio p ≤ d κ)
    (UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M) :
    (∃! U : K → Fin (p + 1) → Fin (p + 1) → ℝ,
      (∀ κ i j, U κ i j ∈ Set.Icc m M) ∧
        IsBackwardEulerDGSEMSolution mesh f (ecFlux halfSq f) hIf dt d UPrev U) ∧
      ∀ U : K → Fin (p + 1) → Fin (p + 1) → ℝ,
        (∀ κ i j, U κ i j ∈ Set.Icc m M) →
        IsBackwardEulerDGSEMSolution mesh f (ecFlux halfSq f) hIf dt d UPrev U →
        ∀ (η : ℝ → ℝ) (qFlux : ℝ → EuclideanSpace ℝ (Fin 2)),
          IsSmoothEntropyPair f m M η qFlux → ∀ κ : K,
            dgsemCellAverage mesh κ (fun κ' i j ↦ η (U κ' i j)) ≤
              dgsemCellAverage mesh κ (fun κ' i j ↦ η (UPrev κ' i j)) -
                (dt / dgsemCellMeasure mesh κ) *
                  ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
                    numericalEntropyFlux f qFlux hIf η m M
                      (U κ (edgeNode p e k).1 (edgeNode p e k).2)
                      (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) := by
  have hϑ := isStrictConvexEntropy_halfSq
  have hLf_nn := ((isFluxLipschitzOn_iff f m M Lf).mp hf).1
  have hd_nn : ∀ κ, 0 ≤ d κ := fun κ ↦
    le_trans (by positivity [maxOffDiagDiffRatio_nonneg p]) (hd κ)
  have hd0 : m < M → ∀ κ, d κ = 0 → Lf = 0 := fun _ κ h0 ↦ by
    have hp := maxOffDiagDiffRatio_gt_zero mesh.hp
    have h2 := hd κ; rw [h0] at h2; nlinarith
  have hCFL_ec : m < M → ∀ κ uL uR ωk D, uL ∈ Set.Icc m M → uR ∈ Set.Icc m M → 0 < ωk →
      |D| ≤ maxOffDiagDiffRatio p * ωk → Lf * (8 * betaEC halfSq uL uR * |D|) ≤ d κ * ωk :=
    fun _ κ uL uR ωk D _ _ hωk hD ↦ by
      rw [betaEC_halfSq uL uR]
      have h1 : 8 * (1 / 4 : ℝ) * |D| ≤ 2 * maxOffDiagDiffRatio p * ωk := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h1 hLf_nn, mul_le_mul_of_nonneg_right (hd κ) hωk.le]
  have hUniq : ∀ U W : DGField K p, (∀ κ i j, U κ i j ∈ Set.Icc m M) →
      (∀ κ i j, W κ i j ∈ Set.Icc m M) →
      IsBackwardEulerDGSEMSolution mesh f (ecFlux halfSq f) hIf dt d UPrev U →
      IsBackwardEulerDGSEMSolution mesh f (ecFlux halfSq f) hIf dt d UPrev W → U = W :=
    fun U W hU hW hUs hWs ↦ unique_backwardEuler_gen mesh (by positivity) (ecFlux_symm halfSq f)
      (fun u _ n ↦ ecFlux_self hϑ f u n)
      (fun b hb a₁ ha₁ a₂ ha₂ n ↦ ecFlux_halfSq_sub_le hf ha₁ ha₂ hb n) hMono hdt d
      (fun κ ↦ by simpa [show 4 * (Lf / 2) = 2 * Lf by ring] using hd κ)
      U W UPrev hU hW hUs hWs
  refine ⟨?_, fun U hU hSol η qFlux hPair κ ↦ backwardEuler_smooth_entropy_of_threshold mesh hϑ hf
    hMono hPair hdt d hd_nn hd0 hCFL_ec hUPrev hU hSol κ⟩
  by_cases hK : Nonempty K
  swap
  · refine ⟨fun _ _ _ ↦ 0, ⟨fun κ ↦ False.elim (hK ⟨κ⟩),
      (isBackwardEulerDGSEMSolution_iff _ _ _ _ _ _ _ _).mpr fun κ ↦ False.elim (hK ⟨κ⟩)⟩,
      fun W ⟨hW, _⟩ ↦ funext fun κ ↦ False.elim (hK ⟨κ⟩)⟩
  obtain ⟨κ₀⟩ := hK; have hmM : m ≤ M := (hUPrev κ₀ 0 0).1.trans (hUPrev κ₀ 0 0).2
  let αIf : ℝ := max 1 ((L₁ + L₂) / 2)
  have hα_pos : 0 < αIf := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hCFL_if : L₁ + L₂ ≤ 2 * αIf := by linarith [le_max_right (1 : ℝ) ((L₁ + L₂) / 2)]
  have hf_cont := continuousOn_of_isFluxLipschitzOn hf
  obtain ⟨U, hU_mem, hU_sol⟩ := exists_backwardEuler_gen mesh hmM hdt hd_nn hα_pos
    (by norm_num : (0 : ℝ) < 1 / 4) hf_cont (fun n ↦ ecFlux_continuousOn hϑ hf_cont n)
    (fun u _ n ↦ ecFlux_self hϑ f u n) hMono hCFL_if
    (beTwoPt_vol_exist p hϑ hf hmM hdt (by norm_num : (0 : ℝ) < 1 / 4)
      (fun a _ b _ ↦ by rw [betaEC_halfSq]) hd_nn hd0 hCFL_ec) hUPrev
  exact ⟨U, ⟨hU_mem, hU_sol⟩, fun W ⟨hW_mem, hW_sol⟩ ↦ hUniq W U hW_mem hU_mem hW_sol hU_sol⟩

private lemma symmFlux_continuousOn {m M Ls : ℝ} {hS : ℝ → ℝ → Vec2 → ℝ}
    (hS_symm : ∀ a b n, hS a b n = hS b a n)
    (hS_lip : 0 ≤ Ls ∧ ∀ b ∈ Set.Icc m M, ∀ a₁ ∈ Set.Icc m M, ∀ a₂ ∈ Set.Icc m M, ∀ n : Vec2,
      |hS a₁ b n - hS a₂ b n| ≤ Ls * ‖n‖ * |a₁ - a₂|)
    (n : Vec2) : ContinuousOn (fun x : ℝ × ℝ ↦ hS x.1 x.2 n) (Set.Icc m M ×ˢ Set.Icc m M) := by
  rw [Metric.continuousOn_iff]; intro x hx ε hε
  have hL : 0 < 2 * Ls * ‖n‖ + 1 := by positivity [hS_lip.1, norm_nonneg n]
  refine ⟨ε / (2 * Ls * ‖n‖ + 1), div_pos hε hL, fun {y} hy hdist ↦ ?_⟩
  have hd1 : |y.1 - x.1| ≤ dist y x := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have hd2 : |y.2 - x.2| ≤ dist y x := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
  have h1 := hS_lip.2 y.2 hy.2 y.1 hy.1 x.1 hx.1 n
  have h2 : |hS x.1 y.2 n - hS x.1 x.2 n| ≤ Ls * ‖n‖ * |y.2 - x.2| := by
    rw [hS_symm x.1 y.2 n, hS_symm x.1 x.2 n]; exact hS_lip.2 x.1 hx.1 y.2 hy.2 x.2 hx.2 n
  have htri := (abs_sub_le (hS y.1 y.2 n) (hS x.1 y.2 n) (hS x.1 x.2 n)).trans (add_le_add h1 h2)
  have hlt := (mul_lt_mul_of_pos_right (lt_add_one (2 * Ls * ‖n‖)) (div_pos hε hL)).trans_eq
    (mul_div_cancel₀ ε hL.ne')
  have h1d : Ls * ‖n‖ * |y.1 - x.1| ≤ Ls * ‖n‖ * dist y x :=
    mul_le_mul_of_nonneg_left hd1 (mul_nonneg hS_lip.1 (norm_nonneg n))
  have h2d : Ls * ‖n‖ * |y.2 - x.2| ≤ Ls * ‖n‖ * dist y x :=
    mul_le_mul_of_nonneg_left hd2 (mul_nonneg hS_lip.1 (norm_nonneg n))
  have h3 : 2 * Ls * ‖n‖ * dist y x ≤ 2 * Ls * ‖n‖ * (ε / (2 * Ls * ‖n‖ + 1)) :=
    mul_le_mul_of_nonneg_left hdist.le (by positivity [hS_lip.1, norm_nonneg n])
  rw [Real.dist_eq]; linarith

private lemma symmFlux_twoPt_vol {p : ℕ} (hp : 1 ≤ p) {f : ℝ → Vec2} {hS : ℝ → ℝ → Vec2 → ℝ}
    {m M Ls dt J dk ωk D : ℝ} {n : Vec2}
    (hdt : 0 < dt) (hJ : 0 < J) (hωk : 0 < ωk) (hn : n ≠ 0) (hdk_nn : 0 ≤ dk)
    (hD : |D| ≤ maxOffDiagDiffRatio p * ωk) (hCFL_s : 4 * Ls * maxOffDiagDiffRatio p ≤ dk)
    (hS_symm : ∀ a b n, hS a b n = hS b a n)
    (hS_cons : ∀ u ∈ Set.Icc m M, ∀ n, hS u u n = ⟪f u, n⟫_ℝ)
    (hS_lip : 0 ≤ Ls ∧ ∀ b ∈ Set.Icc m M, ∀ a₁ ∈ Set.Icc m M, ∀ a₂ ∈ Set.Icc m M, ∀ n : Vec2,
      |hS a₁ b n - hS a₂ b n| ≤ Ls * ‖n‖ * |a₁ - a₂|)
    {uL uR : ℝ} (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    ∃ a b uStar : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = beCoeffDir dt J dk ωk (1 / 2) ‖n‖ ∧
      uStar ∈ Set.Icc m M ∧ a * uL + b * uStar = beTermDir f hS dt J dk ωk (1 / 2) D n uL uR := by
  set C := beCoeffDir dt J dk ωk (1 / 2) ‖n‖
  have hC_nn : 0 ≤ C := by dsimp only [C]; rw [beCoeffDir_def]; positivity [norm_nonneg n]
  have hC_eq : C = (dt / J) * dk * ωk * ‖n‖ := by dsimp only [C]; rw [beCoeffDir_def]; ring
  have hp_pos := maxOffDiagDiffRatio_gt_zero hp
  by_cases hdk0 : dk = 0
  · have hLs0 : Ls = 0 := by rw [hdk0] at hCFL_s; nlinarith [hS_lip.1, hp_pos]
    have hs0 : hS uL uR n = ⟪f uL, n⟫_ℝ := by
      have h := hS_lip.2 uL huL uR huR uL huL n
      rw [hS_symm uR uL n, hS_symm uL uL n, hS_cons uL huL n, hLs0, zero_mul, zero_mul,
        abs_nonpos_iff, sub_eq_zero] at h
      exact h
    exact ⟨0, 0, uL, le_rfl, le_rfl, by simp [C, hdk0], huL,
      by simp [beTermDir_apply, hdk0, hs0]⟩
  have hdk_pos : 0 < dk := lt_of_le_of_ne hdk_nn (Ne.symm hdk0)
  have hnn := norm_ne_zero_iff.mpr hn
  set uStar : ℝ := (uL + uR) / 2 - (2 * D / (ωk * dk * ‖n‖)) * (hS uL uR n - ⟪f uL, n⟫_ℝ)
  have huS_bd : |uStar - (uL + uR) / 2| ≤ (1 / 2 : ℝ) * |uR - uL| := by
    have hs_bd : |hS uL uR n - ⟪f uL, n⟫_ℝ| ≤ Ls * ‖n‖ * |uR - uL| := by
      rw [← hS_cons uL huL n, hS_symm uL uR n]; exact hS_lip.2 uL huL uR huR uL huL n
    have hcoeff_bd : 2 * |D| * Ls / (ωk * dk) ≤ 1 / 2 := by
      rw [div_le_iff₀ (mul_pos hωk hdk_pos)]
      calc 2 * |D| * Ls = (1 / 2 : ℝ) * (4 * Ls * |D|) := by ring
        _ ≤ (1 / 2 : ℝ) * (4 * Ls * (maxOffDiagDiffRatio p * ωk)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD (by positivity [hS_lip.1]))
              (by norm_num)
        _ = (1 / 2 : ℝ) * ((4 * Ls * maxOffDiagDiffRatio p) * ωk) := by ring
        _ ≤ (1 / 2 : ℝ) * (dk * ωk) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCFL_s hωk.le) (by norm_num)
        _ = 1 / 2 * (ωk * dk) := by ring
    calc |uStar - (uL + uR) / 2|
        = (2 * |D| / (ωk * dk * ‖n‖)) * |hS uL uR n - ⟪f uL, n⟫_ℝ| := by
            rw [show uStar - (uL + uR) / 2 = -((2 * D / (ωk * dk * ‖n‖)) *
              (hS uL uR n - ⟪f uL, n⟫_ℝ)) by dsimp only [uStar]; ring,
              abs_neg, abs_mul, abs_div, abs_mul, abs_two, abs_of_pos (by positivity :
                0 < ωk * dk * ‖n‖)]
      _ ≤ (2 * |D| / (ωk * dk * ‖n‖)) * (Ls * ‖n‖ * |uR - uL|) :=
            mul_le_mul_of_nonneg_left hs_bd (by positivity)
      _ = (2 * |D| * Ls / (ωk * dk)) * |uR - uL| := by field_simp [hωk.ne', hdk_pos.ne', hnn]
      _ ≤ (1 / 2 : ℝ) * |uR - uL| := mul_le_mul_of_nonneg_right hcoeff_bd (abs_nonneg _)
  have huS_mem : uStar ∈ Set.Icc m M := by
    have h1 := abs_le.mp huS_bd
    have hmin_le : min uL uR ≤ uStar := by
      rcases le_total uL uR with h | h
      · rw [min_eq_left h]; rw [abs_of_nonneg (sub_nonneg.mpr h)] at h1; linarith
      · rw [min_eq_right h]; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at h1; linarith
    have hle_max : uStar ≤ max uL uR := by
      rcases le_total uL uR with h | h
      · rw [max_eq_right h]; rw [abs_of_nonneg (sub_nonneg.mpr h)] at h1; linarith
      · rw [max_eq_left h]; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at h1; linarith
    exact ⟨(le_min huL.1 huR.1).trans hmin_le, hle_max.trans (max_le huL.2 huR.2)⟩
  refine ⟨0, C, uStar, le_rfl, hC_nn, zero_add C, huS_mem, ?_⟩
  have hC_def : beCoeffDir dt J dk ωk (1 / 2) ‖n‖ = C := rfl
  rw [zero_mul, zero_add, beTermDir_apply, hC_def, hC_eq]; dsimp only [uStar]
  field_simp [hJ.ne', hωk.ne', hdk_pos.ne', hnn]; ring

/-- **Symmetric non-EC flux remark (L797–799)**: existence, uniqueness, and maximum-principle
preservation hold for any symmetric, consistent, `Ls`-Lipschitz two-point volume flux `hS` under
`d κ ≥ 4 L_s max_{k ≠ l} |D^p_{kl}| / ω_l` (without requiring `hS` to be entropy-conservative).
-/
theorem backwardEuler_nonEC_symmFlux_existUnique_and_mp
    {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hS hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {m M Ls L₁ L₂ dt : ℝ} (hf_cont : ContinuousOn f (Set.Icc m M))
    (hS_symm : ∀ a b : ℝ, ∀ n : EuclideanSpace ℝ (Fin 2), hS a b n = hS b a n)
    (hS_cons : ∀ u ∈ Set.Icc m M, ∀ n : EuclideanSpace ℝ (Fin 2), hS u u n = ⟪f u, n⟫_ℝ)
    (hS_lip : 0 ≤ Ls ∧ ∀ b ∈ Set.Icc m M, ∀ a₁ ∈ Set.Icc m M, ∀ a₂ ∈ Set.Icc m M,
      ∀ n : EuclideanSpace ℝ (Fin 2), |hS a₁ b n - hS a₂ b n| ≤ Ls * ‖n‖ * |a₁ - a₂|)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hdt : 0 < dt)
    (d : K → ℝ) (hd : ∀ κ, 4 * Ls * maxOffDiagDiffRatio p ≤ d κ)
    (UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M) :
    ∃! U : K → Fin (p + 1) → Fin (p + 1) → ℝ,
      (∀ κ i j, U κ i j ∈ Set.Icc m M) ∧
        IsBackwardEulerDGSEMSolution mesh f hS hIf dt d UPrev U := by
  have hUniq : ∀ U W : DGField K p, (∀ κ i j, U κ i j ∈ Set.Icc m M) →
      (∀ κ i j, W κ i j ∈ Set.Icc m M) →
      IsBackwardEulerDGSEMSolution mesh f hS hIf dt d UPrev U →
      IsBackwardEulerDGSEMSolution mesh f hS hIf dt d UPrev W → U = W :=
    fun U W hU hW hUs hWs ↦ unique_backwardEuler_gen mesh hS_lip.1 hS_symm hS_cons hS_lip.2
      hMono hdt d hd U W UPrev hU hW hUs hWs
  by_cases hK : Nonempty K
  swap
  · refine ⟨fun _ _ _ ↦ 0, ⟨fun κ ↦ False.elim (hK ⟨κ⟩),
      (isBackwardEulerDGSEMSolution_iff _ _ _ _ _ _ _ _).mpr fun κ ↦ False.elim (hK ⟨κ⟩)⟩,
      fun W ⟨hW, _⟩ ↦ funext fun κ ↦ False.elim (hK ⟨κ⟩)⟩
  obtain ⟨κ₀⟩ := hK; have hmM : m ≤ M := (hUPrev κ₀ 0 0).1.trans (hUPrev κ₀ 0 0).2
  have hd_nn : ∀ κ, 0 ≤ d κ := fun κ ↦
    le_trans (by positivity [hS_lip.1, maxOffDiagDiffRatio_nonneg p]) (hd κ)
  let αIf : ℝ := max 1 ((L₁ + L₂) / 2)
  have hα_pos : 0 < αIf := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hCFL_if : L₁ + L₂ ≤ 2 * αIf := by linarith [le_max_right (1 : ℝ) ((L₁ + L₂) / 2)]
  obtain ⟨U, hU_mem, hU_sol⟩ := exists_backwardEuler_gen mesh hmM hdt hd_nn hα_pos
    (by norm_num : (0 : ℝ) < 1 / 2) hf_cont (symmFlux_continuousOn hS_symm hS_lip) hS_cons hMono
    hCFL_if (fun κ J ωk D n hJ hωk hn hD uL huL uR huR ↦ symmFlux_twoPt_vol mesh.hp hdt hJ hωk hn
      (hd_nn κ) hD (hd κ) hS_symm hS_cons hS_lip huL huR)
    hUPrev
  exact ⟨U, ⟨hU_mem, hU_sol⟩, fun W ⟨hW_mem, hW_sol⟩ ↦ hUniq W U hW_mem hU_mem hW_sol hU_sol⟩

/-- Central symmetric two-point numerical flux `((f uL + f uR) / 2) · n`. -/
noncomputable def centralFlux (f : ℝ → EuclideanSpace ℝ (Fin 2)) (uL uR : ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ⟪f uL + f uR, n⟫_ℝ

theorem centralFlux_def (f : ℝ → EuclideanSpace ℝ (Fin 2)) :
    centralFlux f = fun uL uR n ↦ (1 / 2 : ℝ) * ⟪f uL + f uR, n⟫_ℝ := by rfl

@[simp, grind =]
theorem centralFlux_apply (f : ℝ → EuclideanSpace ℝ (Fin 2)) (uL uR : ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) :
    centralFlux f uL uR n = (1 / 2 : ℝ) * ⟪f uL + f uR, n⟫_ℝ := by rfl

private lemma centralFlux_symm (f : ℝ → Vec2) (uL uR : ℝ) (n : Vec2) :
    centralFlux f uL uR n = centralFlux f uR uL n := by
  simp only [centralFlux_apply, add_comm]

private lemma centralFlux_self (f : ℝ → Vec2) (u : ℝ) (n : Vec2) :
    centralFlux f u u n = ⟪f u, n⟫_ℝ := by
  simp only [centralFlux_apply, inner_add_left]; ring

private lemma centralFlux_sub_left_le {f : ℝ → Vec2} {m M Lf : ℝ}
    (hf : IsFluxLipschitzOn f m M Lf) {a₁ a₂ b : ℝ}
    (ha₁ : a₁ ∈ Set.Icc m M) (ha₂ : a₂ ∈ Set.Icc m M) (n : Vec2) :
    |centralFlux f a₁ b n - centralFlux f a₂ b n| ≤ (Lf / 2) * ‖n‖ * |a₁ - a₂| := by
  rw [centralFlux_apply, centralFlux_apply, show (1 / 2 : ℝ) * ⟪f a₁ + f b, n⟫_ℝ -
      (1 / 2 : ℝ) * ⟪f a₂ + f b, n⟫_ℝ = (1 / 2 : ℝ) * ⟪f a₁ - f a₂, n⟫_ℝ by
      rw [inner_add_left, inner_add_left, inner_sub_left]; ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact (mul_le_mul_of_nonneg_left (abs_inner_flux_sub_le_of_isFluxLipschitzOn hf ha₂ ha₁ n)
    (by norm_num)).trans_eq (by ring)

private lemma centralFlux_twoPt_vol {p : ℕ} (hp : 1 ≤ p) {f qFlux : ℝ → Vec2} {η : ℝ → ℝ}
    {m M Lf dt J dk ωk D : ℝ} {n : Vec2}
    (hf : IsFluxLipschitzOn f m M Lf) (hmM : m ≤ M) (hdt : 0 < dt) (hJ : 0 < J) (hωk : 0 < ωk)
    (hn : n ≠ 0) (hdk_nn : 0 ≤ dk) (hD : |D| ≤ maxOffDiagDiffRatio p * ωk)
    (hCFL_c : 2 * Lf * maxOffDiagDiffRatio p ≤ dk)
    (hη_conv : ConvexOn ℝ (Set.Icc m M) η)
    (hq_const : m < M → Lf = 0 → ∀ w ∈ Set.Icc m M, qFlux w = qFlux m)
    {uL uR : ℝ} (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M)
    (hFan_pair : ∀ α > 0, Lf ≤ α → ∀ nEff : Vec2, nEff ≠ 0 → ‖nEff‖ = ‖n‖ →
      η (riemannFanAvg f uL uR nEff (α * ‖nEff‖)) ≤
        (η uL + η uR) / 2 - ⟪qFlux uR - qFlux uL, nEff⟫_ℝ / (2 * (α * ‖nEff‖))) :
    ∃ a b uStar : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = beCoeffDir dt J dk ωk (1 / 2) ‖n‖ ∧
      uStar ∈ Set.Icc m M ∧
      a * uL + b * uStar = beTermDir f (centralFlux f) dt J dk ωk (1 / 2) D n uL uR ∧
      a * η uL + b * η uStar - beCoeffDir dt J dk ωk (1 / 2) ‖n‖ * η uL ≤
        (dt / J) * ((ωk * dk * ‖n‖ / 2) * (η uR - η uL) -
          2 * D * (centralFlux qFlux uL uR n - ⟪qFlux uL, n⟫_ℝ)) := by
  set C := beCoeffDir dt J dk ωk (1 / 2) ‖n‖
  have hC_def : beCoeffDir dt J dk ωk (1 / 2) ‖n‖ = C := rfl
  have hC_nn : 0 ≤ C := by dsimp only [C]; rw [beCoeffDir_def]; positivity [norm_nonneg n]
  have hC_eq : C = (dt / J) * dk * ωk * ‖n‖ := by dsimp only [C]; rw [beCoeffDir_def]; ring
  have hLf_nn := ((isFluxLipschitzOn_iff f m M Lf).mp hf).1
  by_cases hm_eq : m = M
  · subst hm_eq; have hL := le_antisymm huL.2 huL.1; have hR := le_antisymm huR.2 huR.1
    exact ⟨0, C, uL, le_rfl, hC_nn, zero_add C, huL,
      by rw [hL, hR]; simp only [beTermDir_apply, hC_def, centralFlux_self, hC_eq]; ring,
      by rw [hL, hR]; simp only [centralFlux_self]; ring_nf; exact le_rfl⟩
  have hm_lt : m < M := lt_of_le_of_ne hmM hm_eq
  by_cases hdk0 : dk = 0
  · have hp_pos := maxOffDiagDiffRatio_gt_zero hp
    have hLf0 : Lf = 0 := by rw [hdk0] at hCFL_c; nlinarith
    have hf0 : f uR = f uL := flux_eq_of_lipschitz_zero (hLf0 ▸ hf) huR huL
    have hq0 : qFlux uR = qFlux uL := by
      rw [hq_const hm_lt hLf0 uR huR, hq_const hm_lt hLf0 uL huL]
    exact ⟨0, 0, uL, le_rfl, le_rfl, by simp [C, hdk0], huL,
      by simp only [beTermDir_apply, beCoeffDir_apply, hdk0, centralFlux_apply, hf0,
        inner_add_left]; ring,
      by dsimp only [C]; simp only [beCoeffDir_apply, hdk0, centralFlux_apply, hq0,
        inner_add_left]; ring_nf; exact le_rfl⟩
  have hdk_pos : 0 < dk := lt_of_le_of_ne hdk_nn (Ne.symm hdk0)
  by_cases hD0 : D = 0
  · set uStar := (uL + uR) / 2
    have huS_mem : uStar ∈ Set.Icc m M := by
      have hmin : min uL uR ≤ uStar := by
        dsimp only [uStar]; rcases le_total uL uR with h | h <;> simp [h] <;> linarith
      have hmax : uStar ≤ max uL uR := by
        dsimp only [uStar]; rcases le_total uL uR with h | h <;> simp [h] <;> linarith
      exact ⟨(le_min huL.1 huR.1).trans hmin, hmax.trans (max_le huL.2 huR.2)⟩
    have hconv_mid : η uStar ≤ (η uL + η uR) / 2 := by
      have hc := hη_conv.2 huL huR (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
      rw [show (1 / 2 : ℝ) • uL + (1 / 2 : ℝ) • uR = uStar by
        dsimp only [uStar]; simp [smul_eq_mul]; ring] at hc
      exact hc.trans_eq (by simp [smul_eq_mul]; ring)
    refine ⟨0, C, uStar, le_rfl, hC_nn, zero_add C, huS_mem, ?_, ?_⟩
    · rw [zero_mul, zero_add, beTermDir_apply, hC_def, hC_eq, hD0]; dsimp only [uStar]; ring
    · rw [zero_mul, zero_add, hD0]
      have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hconv_mid (η uL)) hC_nn
      rw [hC_eq] at hmul
      rw [show C * η uStar - C * η uL = ((dt / J) * dk * ωk * ‖n‖) * (η uStar - η uL) by
        rw [hC_eq]; ring]
      exact hmul.trans_eq (by ring)
  obtain ⟨hsgnD, hnEff_ne, hnEff_norm⟩ := sgn_smul_props D hn
  set sgn := if 0 ≤ D then (1 : ℝ) else -1
  set α := dk * ωk / (2 * |D|)
  have hα_pos : 0 < α := by positivity [abs_pos.mpr hD0]
  have hLf_le : Lf ≤ α := (le_div_iff₀ (by positivity [abs_pos.mpr hD0])).mpr <| by
    calc Lf * (2 * |D|) = 2 * Lf * |D| := by ring
      _ ≤ 2 * Lf * (maxOffDiagDiffRatio p * ωk) := mul_le_mul_of_nonneg_left hD (by positivity)
      _ = (2 * Lf * maxOffDiagDiffRatio p) * ωk := by ring
      _ ≤ dk * ωk := mul_le_mul_of_nonneg_right hCFL_c hωk.le
  obtain ⟨hLf_nn', hLip⟩ := isFluxLipschitzOn_iff_lipschitzOnWith.mp hf
  have hCFL' : (Lf.toNNReal : ℝ) * ‖sgn • n‖ ≤ α * ‖n‖ := by
    rw [Real.coe_toNNReal Lf hLf_nn', hnEff_norm]
    exact mul_le_mul_of_nonneg_right hLf_le (norm_nonneg n)
  set uStar := riemannFanAvg f uL uR (sgn • n) (α * ‖n‖)
  have huS_mem : uStar ∈ Set.Icc m M := by
    simpa only [hnEff_norm] using
      riemannFanAvg_mem_Icc_of_mul_le hLip (mul_pos hα_pos (norm_pos_iff.mpr hn)) hCFL' huL huR
  have hnn := norm_ne_zero_iff.mpr hn
  have h2α : C / (2 * (α * ‖n‖)) = (dt / J) * |D| := by
    rw [hC_eq]; dsimp only [α]; field_simp [hJ.ne', hωk.ne', hdk_pos.ne', hnn, abs_ne_zero.mpr hD0]
  have hsgn_abs : sgn * (C / (2 * (α * ‖n‖))) = (dt / J) * D := by
    rw [h2α]
    calc sgn * ((dt / J) * |D|) = (dt / J) * (sgn * |D|) := by ring
      _ = (dt / J) * D := by rw [hsgnD]
  refine ⟨0, C, uStar, le_rfl, hC_nn, zero_add C, huS_mem, ?_, ?_⟩
  · rw [zero_mul, zero_add, beTermDir_apply, hC_def, centralFlux_apply]
    dsimp only [uStar]; rw [riemannFanAvg_def, real_inner_smul_right, inner_sub_left]
    rw [show C * ((uL + uR) / 2 - sgn * (⟪f uR, n⟫_ℝ - ⟪f uL, n⟫_ℝ) / (2 * (α * ‖n‖))) =
        C * ((uL + uR) / 2) - sgn * (C / (2 * (α * ‖n‖))) * (⟪f uR, n⟫_ℝ - ⟪f uL, n⟫_ℝ) by ring,
      hsgn_abs, hC_eq, inner_add_left]
    ring
  · have hFan1 := hFan_pair α hα_pos hLf_le (sgn • n) hnEff_ne hnEff_norm
    rw [hnEff_norm, real_inner_smul_right, inner_sub_left] at hFan1
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hFan1 (η uL)) hC_nn
    rw [show C * ((η uL + η uR) / 2 - sgn * (⟪qFlux uR, n⟫_ℝ - ⟪qFlux uL, n⟫_ℝ) /
          (2 * (α * ‖n‖)) - η uL) =
        C * ((η uR - η uL) / 2) - sgn * (C / (2 * (α * ‖n‖))) *
          (⟪qFlux uR, n⟫_ℝ - ⟪qFlux uL, n⟫_ℝ) by ring,
      hsgn_abs, hC_eq] at hmul
    rw [zero_mul, zero_add, centralFlux_apply, inner_add_left]
    calc C * η uStar - C * η uL = ((dt / J) * dk * ωk * ‖n‖) * (η uStar - η uL) := by
          rw [hC_eq]; ring
      _ ≤ (dt / J) * dk * ωk * ‖n‖ * ((η uR - η uL) / 2) -
            (dt / J) * D * (⟪qFlux uR, n⟫_ℝ - ⟪qFlux uL, n⟫_ℝ) := hmul
      _ = (dt / J) * ((ωk * dk * ‖n‖ / 2) * (η uR - η uL) -
            2 * D * ((1 / 2 : ℝ) * (⟪qFlux uL, n⟫_ℝ + ⟪qFlux uR, n⟫_ℝ) - ⟪qFlux uL, n⟫_ℝ)) := by
          ring

/-- **Central-flux concrete remark (L797–799)**: with the non-EC central symmetric volume flux
`centralFlux f uL uR n = (1 / 2) * ⟪f uL + f uR, n⟫_ℝ`, existence, uniqueness, maximum-principle
preservation, AND the discrete cellwise entropy inequality for every smooth convex entropy pair
`(η, qFlux)` hold under the halved viscosity threshold `d κ ≥ 2 L_f max_{k ≠ l} |D^p_{kl}| / ω_l`.
-/
theorem backwardEuler_centralFlux_existUnique_and_es
    {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {m M Lf L₁ L₂ dt : ℝ} (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hdt : 0 < dt)
    (d : K → ℝ) (hd : ∀ κ, 2 * Lf * maxOffDiagDiffRatio p ≤ d κ)
    (UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M) :
    (∃! U : K → Fin (p + 1) → Fin (p + 1) → ℝ,
      (∀ κ i j, U κ i j ∈ Set.Icc m M) ∧
        IsBackwardEulerDGSEMSolution mesh f (centralFlux f) hIf dt d UPrev U) ∧
      ∀ U : K → Fin (p + 1) → Fin (p + 1) → ℝ,
        (∀ κ i j, U κ i j ∈ Set.Icc m M) →
        IsBackwardEulerDGSEMSolution mesh f (centralFlux f) hIf dt d UPrev U →
        ∀ (η : ℝ → ℝ) (qFlux : ℝ → EuclideanSpace ℝ (Fin 2)),
          IsSmoothEntropyPair f m M η qFlux → ∀ κ : K,
            dgsemCellAverage mesh κ (fun κ' i j ↦ η (U κ' i j)) ≤
              dgsemCellAverage mesh κ (fun κ' i j ↦ η (UPrev κ' i j)) -
                (dt / dgsemCellMeasure mesh κ) *
                  ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
                    numericalEntropyFlux f qFlux hIf η m M
                      (U κ (edgeNode p e k).1 (edgeNode p e k).2)
                      (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) := by
  have hLf_nn := ((isFluxLipschitzOn_iff f m M Lf).mp hf).1
  have hS_lip : 0 ≤ Lf / 2 ∧ ∀ b ∈ Set.Icc m M, ∀ a₁ ∈ Set.Icc m M, ∀ a₂ ∈ Set.Icc m M,
      ∀ n : Vec2, |centralFlux f a₁ b n - centralFlux f a₂ b n| ≤ (Lf / 2) * ‖n‖ * |a₁ - a₂| :=
    ⟨by linarith, fun _ _ a₁ ha₁ a₂ ha₂ n ↦ centralFlux_sub_left_le hf ha₁ ha₂ n⟩
  have hd4 : ∀ κ, 4 * (Lf / 2) * maxOffDiagDiffRatio p ≤ d κ := fun κ ↦ by
    simpa [show 4 * (Lf / 2) = 2 * Lf by ring] using hd κ
  have hEU := backwardEuler_nonEC_symmFlux_existUnique_and_mp mesh
    (continuousOn_of_isFluxLipschitzOn hf) (centralFlux_symm f) (fun u _ n ↦ centralFlux_self f u n)
    hS_lip hMono hdt d hd4 UPrev hUPrev
  refine ⟨hEU, fun U hU hSol η qFlux hPair κ ↦ ?_⟩
  have hmM : m ≤ M := (hUPrev κ 0 0).1.trans (hUPrev κ 0 0).2
  have hd_nn : ∀ κ', 0 ≤ d κ' := fun κ' ↦
    le_trans (by positivity [maxOffDiagDiffRatio_nonneg p]) (hd κ')
  let αIf : ℝ := max 1 ((L₁ + L₂) / 2)
  have hα_pos : 0 < αIf := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hCFL_if : L₁ + L₂ ≤ 2 * αIf := by linarith [le_max_right (1 : ℝ) ((L₁ + L₂) / 2)]
  obtain ⟨hη_conv, _⟩ := convexOn_of_isSmoothEntropyPair hPair
  obtain ⟨hcd, hη''_nn, _⟩ := (isSmoothEntropyPair_iff f m M η qFlux).mp hPair
  have hcd1 : ContDiff ℝ 1 (deriv η) := (contDiff_succ_iff_deriv.mp hcd).2.2
  have hη''_cont : ContinuousOn (deriv (deriv η)) (Set.Icc m M) :=
    (hcd1.continuous_deriv le_rfl).continuousOn
  have hLip := (isFluxLipschitzOn_iff_lipschitzOnWith.mp hf).2
  refine backwardEuler_entropy_gen mesh (q := qFlux) (Q := numericalEntropyFlux f qFlux hIf η m M)
    (qEc := centralFlux qFlux) hdt hd_nn hα_pos (by norm_num : (0 : ℝ) < 1 / 2)
    (fun u _ n ↦ centralFlux_self f u n) hMono hCFL_if hη_conv (centralFlux_symm qFlux)
    (fun u _ n ↦ centralFlux_self qFlux u n) ?_ ?_ hUPrev hU hSol κ
  · intro κ' J ωk D n hJ hωk hn hD uL huL uR huR
    refine centralFlux_twoPt_vol mesh.hp hf hmM hdt hJ hωk hn (hd_nn κ') hD (hd κ') hη_conv
      (fun _ h0 w hw ↦ smoothEntropy_q_eq_of_lipschitz_zero (h0 ▸ hf) hPair hw ⟨le_rfl, hmM⟩)
      huL huR fun α hα hL nEff hnEff _ ↦ ?_
    have hCFL' : (Lf.toNNReal : ℝ) * ‖nEff‖ ≤ α * ‖nEff‖ := by
      rw [Real.coe_toNNReal Lf hLf_nn]; exact mul_le_mul_of_nonneg_right hL (norm_nonneg nEff)
    have hibp : ∀ u ∈ Set.Icc m M, ⟪qFlux u - qFlux m, nEff⟫_ℝ = deriv η u * ⟪f u, nEff⟫_ℝ -
        deriv η m * ⟪f m, nEff⟫_ℝ - ∫ w in m..u, deriv (deriv η) w * ⟪f w, nEff⟫_ℝ :=
      fun u hu ↦ smoothEntropy_self_ibp (continuousOn_of_isFluxLipschitzOn hf) hPair hu nEff
    exact riemannFanAvg_entropy_le_of_ibp hLip (mul_pos hα (norm_pos_iff.mpr hnEff)) hCFL'
      (fun u _ ↦ ((hcd.differentiable (by norm_num)).differentiableAt).hasDerivAt.hasDerivWithinAt)
      (fun u _ ↦ (hcd1.differentiable one_ne_zero).differentiableAt.hasDerivAt.hasDerivWithinAt)
      hη''_cont hη''_nn hibp huL huR
  · intro uL huL uR huR n hn
    rw [← numericalEntropyFlux_self_of_ibp (hMono.toScalar hn)
      (fun x _ ↦ (hcd1.differentiable one_ne_zero).differentiableAt.hasDerivAt.hasDerivWithinAt)
      hη''_cont huL (smoothEntropy_self_ibp (continuousOn_of_isFluxLipschitzOn hf) hPair huL n)]
    exact threePointStep_entropy_le_of_contDiff (hMono.toScalar hn) hα_pos hCFL_if hcd hη''_nn
      huL huL huR

end Remarks

end Papers.arxiv_2406_14317
