module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tobias Breiten, Shubhaditya Burela, and
Philipp Schulze, "Optimal control for a class of linear transport-dominated systems via the
shifted proper orthogonal decomposition", arXiv:2412.18950 (arXiv:2412.18950v1, 2024-12-25),
https://arxiv.org/abs/2412.18950v1. Original paper copyright (c) 2024 Tobias Breiten,
Shubhaditya Burela, and Philipp Schulze, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors or licensor is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2412_18950.SpodTensorCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First-Reduce-Then-Optimize (FRTO) Lagrangian and Adjoint System for sPOD-Galerkin

Formalization of the first-reduce-then-optimize (FRTO) Lagrangian, integration-by-parts identity,
`2 × 2` block adjoint differential-algebraic system, terminal boundary conditions, and necessary
optimality conditions in Section 3.2 (`\label{ssec:sPOD-G}`, lines 409–492) of Breiten, Burela,
and Schulze (`arXiv:2412.18950v1`). Variational stationarity equivalences and constrained
first-order necessity are proved in `SpodFrtoVariational.lean`, and source-discrepancy
counterexamples, non-degenerate witnesses, and Remark 3.3 non-commutativity are proved in
`SpodCommutativity.lean`.

## Main declarations

- Lagrangian & IBP: `spodFrtoLagrangian`, `spodFrtoLagrangian_eq_spodCost_of_ode`,
  `spodFrtoIbpBoundary`, `spodFrtoIbpIntegrand`, `spodFrtoLagrangian_ibp_eq`.
- Adjoint & optimality: `spodFrtoE11`–`spodFrtoE22`, `spodFrtoBlockE`, `spodFrtoAdjointMatrix`,
  `spodFrtoAdjoint1Lhs`, `spodFrtoAdjoint2Lhs`, `IsSpodFrtoAdjoint1At`, `IsSpodFrtoTerminal1`,
  `IsSpodFrtoAdjoint2At`, `IsSpodFrtoTerminal2`, `IsSpodFrtoAdjointODEAt`,
  `IsSpodFrtoAdjointTerminal`, `IsSpodFrtoAdjointSol`, `spodFrtoGrad`, `IsSpodFrtoOptimality`,
  `isSpodFrtoAdjointODEAt_iff_components`, `isSpodFrtoAdjointODEAt_iff_spodMassMatrix`,
  `isSpodFrtoAdjointTerminal_iff_components`,
  `isSpodFrtoOptimality_iff_printed_init_of_subsingleton`.

## Source correspondence

Anchored to `template.tex` (`arXiv:2412.18950v1`, lines 409–488):
- `\label{eq_def:sPOD_galerkin_linear_Lagr}` & line 423: `spodFrtoLagrangian`,
  `spodFrtoLagrangian_eq_spodCost_of_ode`, `spodFrtoIbpBoundary`, `spodFrtoIbpIntegrand`,
  `spodFrtoLagrangian_ibp_eq`.
- `\label{eq_def:sPOD_galerkin_linear_adjoint_1}`, lines 456–473: `spodFrtoE11`–`spodFrtoE22`,
  `spodFrtoBlockE`, `spodFrtoAdjointMatrix`, `IsSpodFrtoAdjoint1At`, `IsSpodFrtoTerminal1`,
  `IsSpodFrtoAdjoint2At`, `IsSpodFrtoTerminal2`, `IsSpodFrtoAdjointODEAt`,
  `IsSpodFrtoAdjointTerminal`, `IsSpodFrtoAdjointSol`.
- `\label{eq_def:sPOD_galerkin_linear_dldu}` &
  `\label{eq_def:OC_FRTO_sPODG_1}`–`\label{eq_def:OC_FRTO_sPODG_5}`: `spodFrtoGrad`,
  `IsSpodFrtoOptimality`, `isSpodFrtoOptimality_iff_printed_init_of_subsingleton`.

## Formalization Notes

In `spodFrtoE12` (line 460), the fifth term uses the shift velocity `dz_s` matching line 433
rather than un-dotted `z_s`; in `spodFrtoAdjoint2Lhs`, line 444 is represented via `spodFrtoE21` and
`spodFrtoE22` matching lines 440, 463, and 466; and in `IsSpodFrtoOptimality`,
`\label{eq_def:OC_FRTO_sPODG_2}` uses the general Gram initial condition `IsSpodGalerkinInit`
(line 362), which reduces to `a_s 0 = V_s(z_s 0)ᵀ q₀` for `K = 1`
(`isSpodFrtoOptimality_iff_printed_init_of_subsingleton`). Counterexamples are proved in
`SpodCommutativity.lean`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix BigOperators

namespace Papers.arxiv_2412_18950

/-! ### 0. Continuity and Product-Rule Helpers -/

private lemma cDot {X ι : Type*} [TopologicalSpace X] [Fintype ι] {f g : X → ι → ℝ} {s : Set X}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun p ↦ dotProduct (f p) (g p)) s := by
  simp only [dotProduct]
  exact continuousOn_finsetSum _ fun i _ ↦
    ((continuousOn_pi.mp hf) i).mul ((continuousOn_pi.mp hg) i)

private lemma cMatTr {X α β : Type*} [TopologicalSpace X] {M : X → Matrix α β ℝ} {s : Set X}
    (hM : ContinuousOn M s) : ContinuousOn (fun p ↦ (M p)ᵀ) s :=
  continuousOn_pi.mpr fun j ↦ continuousOn_pi.mpr fun i ↦
    (continuousOn_pi.mp ((continuousOn_pi.mp hM) i)) j

private lemma cMatMul {X α β γ : Type*} [TopologicalSpace X] [Fintype β]
    {M : X → Matrix α β ℝ} {N : X → Matrix β γ ℝ} {s : Set X}
    (hM : ContinuousOn M s) (hN : ContinuousOn N s) : ContinuousOn (fun p ↦ M p * N p) s :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun k ↦ by
    simp only [Matrix.mul_apply]
    exact continuousOn_finsetSum _ fun j _ ↦
      ((continuousOn_pi.mp ((continuousOn_pi.mp hM) i)) j).mul
        ((continuousOn_pi.mp ((continuousOn_pi.mp hN) j)) k)

private lemma cMulVec {X α β : Type*} [TopologicalSpace X] [Fintype β]
    {M : X → Matrix α β ℝ} {v : X → β → ℝ} {s : Set X}
    (hM : ContinuousOn M s) (hv : ContinuousOn v s) : ContinuousOn (fun p ↦ M p *ᵥ v p) s :=
  continuousOn_pi.mpr fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact continuousOn_finsetSum _ fun j _ ↦
      ((continuousOn_pi.mp ((continuousOn_pi.mp hM) i)) j).mul ((continuousOn_pi.mp hv) j)

private lemma cSpodBasis {X m κ : Type*} {ρ : κ → Type*} [TopologicalSpace X] [Fintype m]
    (T_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ) {z : X → κ → ℝ} {s : Set X}
    (hT : ∀ k x y, Continuous (fun ξ ↦ T_bar k ξ x y)) (hz : ContinuousOn z s) :
    ContinuousOn (fun p ↦ spodBasisMatrix T_bar U (z p)) s :=
  continuousOn_pi.mpr fun x ↦ continuousOn_pi.mpr fun idx ↦ by
    simp only [spodBasisMatrix_apply, Matrix.mulVec, dotProduct]
    exact continuousOn_finsetSum _ fun y _ ↦
      ((hT idx.1 x y).comp_continuousOn ((continuousOn_pi.mp hz) idx.1)).mul continuousOn_const

private lemma cAmpDiag {X κ : Type*} {ρ : κ → Type*} [TopologicalSpace X] [DecidableEq κ]
    {a : X → Sigma ρ → ℝ} {s : Set X} (ha : ContinuousOn a s) :
    ContinuousOn (fun p ↦ spodAmpBlockDiag (a p)) s :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun k ↦ by
    simp only [spodAmpBlockDiag_apply]
    split_ifs <;> [exact (continuousOn_pi.mp ha) i; exact continuousOn_const]

private lemma cContractParam {X α β γ : Type*} [TopologicalSpace X] [Fintype γ]
    {C' : X → α → β → γ → ℝ} {w : X → γ → ℝ} {s : Set X}
    (hC : ∀ i j k, ContinuousOn (fun p ↦ C' p i j k) s) (hw : ContinuousOn w s) :
    ContinuousOn (fun p ↦ spodTensorContractParam (C' p) (w p)) s :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ by
    simp only [spodTensorContractParam_apply]
    exact continuousOn_finsetSum _ fun k _ ↦ (hC i j k).mul ((continuousOn_pi.mp hw) k)

private lemma cBilinEntry {X m κ : Type*} {ρ : κ → Type*} [TopologicalSpace X] [Fintype m]
    [DecidableEq κ] {L L' R R' : X → Matrix m (Sigma ρ) ℝ} {s : Set X}
    (hL : ContinuousOn L s) (hL' : ContinuousOn L' s)
    (hR : ContinuousOn R s) (hR' : ContinuousOn R' s) (i j : Sigma ρ) (k : κ) :
    ContinuousOn (fun p ↦ spodBilinDerivTensor (L p) (L' p) (R p) (R' p) i j k) s := by
  simp only [spodBilinDerivTensor_apply]
  refine ContinuousOn.add ?_ ?_ <;> split_ifs
  · exact (continuousOn_pi.mp ((continuousOn_pi.mp (cMatMul (cMatTr hL') hR)) i)) j
  · exact continuousOn_const
  · exact (continuousOn_pi.mp ((continuousOn_pi.mp (cMatMul (cMatTr hL) hR')) i)) j
  · exact continuousOn_const

private lemma hasDerivAt_dotProduct {ι : Type*} [Fintype ι] {f g : ℝ → ι → ℝ}
    {df dg : ι → ℝ} {t : ℝ} (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s ↦ dotProduct (f s) (g s)) (dotProduct df (g t) + dotProduct (f t) dg) t := by
  simp only [dotProduct]
  convert HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) ↦
    (hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg i)) using 1
  rw [Finset.sum_add_distrib]

private lemma hasDerivAt_dynBilin {α β : Type*} [Fintype β]
    {M : ℝ → Matrix α β ℝ} {dM : Matrix α β ℝ} {v : ℝ → β → ℝ} {dv : β → ℝ} {t : ℝ}
    (hM : ∀ v₀ : β → ℝ, HasDerivAt (fun s ↦ M s *ᵥ v₀) (dM *ᵥ v₀) t)
    (hv : HasDerivAt v dv t) :
    HasDerivAt (fun s ↦ M s *ᵥ v s) (dM *ᵥ v t + M t *ᵥ dv) t := by
  rw [hasDerivAt_pi]; intro i
  have hentry : ∀ j : β, HasDerivAt (fun s ↦ M s i j) (dM i j) t := fun j ↦ by
    classical
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using
      hasDerivAt_pi.mp (hM (Pi.single j 1)) i
  rw [show (fun s ↦ (M s *ᵥ v s) i) = fun s ↦ ∑ j : β, M s i j * v s j by
    ext s; simp [Matrix.mulVec, dotProduct]]
  convert HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.univ) ↦
    (hentry j).mul (hasDerivAt_pi.mp hv j)) using 1
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

private lemma ibp_boundary_deriv_algebra {m n_c r κ : Type*} [Fintype m] [Fintype n_c]
    [Fintype r] [Fintype κ]
    (M1 dM1 N dN dNt M2 dM2 A1 A2 : Matrix r r ℝ)
    (V W : Matrix m r ℝ) (B : Matrix m n_c ℝ) (D dD : Matrix r κ ℝ) (dDt : Matrix κ r ℝ)
    (u : n_c → ℝ) (a da a_sa da_sa : r → ℝ) (z dz z_sa dz_sa : κ → ℝ) :
    (dotProduct da_sa (M1 *ᵥ a + N *ᵥ (D *ᵥ z)) +
        dotProduct a_sa ((dM1 *ᵥ a + M1 *ᵥ da) + (dN *ᵥ (D *ᵥ z) + N *ᵥ (dD *ᵥ z + D *ᵥ dz)))) +
      (dotProduct dz_sa (Dᵀ *ᵥ (Nᵀ *ᵥ a) + Dᵀ *ᵥ (M2 *ᵥ (D *ᵥ z))) +
        dotProduct z_sa
          ((dDt *ᵥ (Nᵀ *ᵥ a) + Dᵀ *ᵥ (dNt *ᵥ a + Nᵀ *ᵥ da)) +
            (dDt *ᵥ (M2 *ᵥ (D *ᵥ z)) +
              Dᵀ *ᵥ (dM2 *ᵥ (D *ᵥ z) + M2 *ᵥ (dD *ᵥ z + D *ᵥ dz))))) =
    (dotProduct a_sa (M1 *ᵥ da + (N * D) *ᵥ dz - A1 *ᵥ a - Vᵀ *ᵥ (B *ᵥ u)) +
        dotProduct z_sa ((Dᵀ * Nᵀ) *ᵥ da + (Dᵀ * M2 * D) *ᵥ dz -
          (Dᵀ * A2) *ᵥ a - Dᵀ *ᵥ (Wᵀ *ᵥ (B *ᵥ u)))) +
      (dotProduct da_sa (M1 *ᵥ a) + dotProduct a_sa (dM1 *ᵥ a) +
        dotProduct dz_sa ((Dᵀ * Nᵀ) *ᵥ a) + dotProduct z_sa ((dDt * Nᵀ) *ᵥ a) +
        dotProduct z_sa ((Dᵀ * dNt) *ᵥ a) + dotProduct da_sa ((N * D) *ᵥ z) +
        dotProduct a_sa ((dN * D) *ᵥ z) + dotProduct a_sa ((N * dD) *ᵥ z) +
        dotProduct dz_sa ((Dᵀ * M2 * D) *ᵥ z) + dotProduct z_sa ((dDt * M2 * D) *ᵥ z) +
        dotProduct z_sa ((Dᵀ * dM2 * D) *ᵥ z) + dotProduct z_sa ((Dᵀ * M2 * dD) *ᵥ z) +
        dotProduct a_sa (A1 *ᵥ a) + dotProduct z_sa ((Dᵀ * A2) *ᵥ a) +
        dotProduct a_sa (Vᵀ *ᵥ (B *ᵥ u)) + dotProduct z_sa (Dᵀ *ᵥ (Wᵀ *ᵥ (B *ᵥ u)))) := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    dotProduct_add, dotProduct_sub]
  abel

/-! ### 1. FRTO Lagrangian and First Integration-by-Parts Identity -/

section FrtoLagrangian

variable {m n_c p κ : Type*} {ρ : κ → Type*}
  [Fintype m] [Fintype n_c] [Fintype p] [Fintype κ] [∀ k, Fintype (ρ k)] [DecidableEq κ]
  (C : Matrix p m ℝ) (T_bar dT_bar ddT_bar : κ → ℝ → Matrix m m ℝ)
  (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ) (q_d : ℝ → m → ℝ) (μ : ℝ)

/-- First-reduce-then-optimize (FRTO) Lagrangian functional pairing `spodCost` with the nonlinear
sPOD-Galerkin state equations against adjoint multipliers `(a_sa, z_sa)`. -/
noncomputable def spodFrtoLagrangian (t_f : ℝ)
    (a_s da_s : ℝ → Sigma ρ → ℝ) (z_s dz_s : ℝ → κ → ℝ) (u : ℝ → n_c → ℝ)
    (a_sa : ℝ → Sigma ρ → ℝ) (z_sa : ℝ → κ → ℝ) : ℝ :=
  spodCost C T_bar U q_d μ t_f a_s z_s u -
    ∫ t in (0 : ℝ)..t_f,
      (let V := spodBasisMatrix T_bar U (z_s t)
       let W := spodDerivBasisMatrix dT_bar U (z_s t)
       let D := spodAmpBlockDiag (a_s t)
       dotProduct (a_sa t) (spodM1 V *ᵥ da_s t + (spodN V W * D) *ᵥ dz_s t -
          spodA1 A V *ᵥ a_s t - Vᵀ *ᵥ (B *ᵥ u t)) +
        dotProduct (z_sa t) ((Dᵀ * (spodN V W)ᵀ) *ᵥ da_s t + (Dᵀ * spodM2 W * D) *ᵥ dz_s t -
          (Dᵀ * spodA2 A V W) *ᵥ a_s t - Dᵀ *ᵥ (Wᵀ *ᵥ (B *ᵥ u t))))

theorem spodFrtoLagrangian_def (t_f : ℝ)
    (a_s da_s : ℝ → Sigma ρ → ℝ) (z_s dz_s : ℝ → κ → ℝ) (u : ℝ → n_c → ℝ)
    (a_sa : ℝ → Sigma ρ → ℝ) (z_sa : ℝ → κ → ℝ) :
    spodFrtoLagrangian C T_bar dT_bar U A B q_d μ t_f a_s da_s z_s dz_s u a_sa z_sa =
      spodCost C T_bar U q_d μ t_f a_s z_s u -
        ∫ t in (0 : ℝ)..t_f,
          (let V := spodBasisMatrix T_bar U (z_s t)
           let W := spodDerivBasisMatrix dT_bar U (z_s t)
           let D := spodAmpBlockDiag (a_s t)
           dotProduct (a_sa t) (spodM1 V *ᵥ da_s t + (spodN V W * D) *ᵥ dz_s t -
              spodA1 A V *ᵥ a_s t - Vᵀ *ᵥ (B *ᵥ u t)) +
            dotProduct (z_sa t) ((Dᵀ * (spodN V W)ᵀ) *ᵥ da_s t + (Dᵀ * spodM2 W * D) *ᵥ dz_s t -
              (Dᵀ * spodA2 A V W) *ᵥ a_s t - Dᵀ *ᵥ (Wᵀ *ᵥ (B *ᵥ u t)))) := rfl

/-- Along any trajectory satisfying `IsSpodGalerkinODEAt` on `Icc 0 t_f` (`0 ≤ t_f`),
`spodFrtoLagrangian` equals `spodCost`. -/
theorem spodFrtoLagrangian_eq_spodCost_of_ode {t_f : ℝ} (htf : 0 ≤ t_f)
    {a_s da_s : ℝ → Sigma ρ → ℝ} {z_s dz_s : ℝ → κ → ℝ} {u : ℝ → n_c → ℝ}
    (hode : ∀ t ∈ Icc 0 t_f,
      IsSpodGalerkinODEAt T_bar dT_bar U A B (u t) (a_s t) (da_s t) (z_s t) (dz_s t))
    (a_sa : ℝ → Sigma ρ → ℝ) (z_sa : ℝ → κ → ℝ) :
    spodFrtoLagrangian C T_bar dT_bar U A B q_d μ t_f a_s da_s z_s dz_s u a_sa z_sa =
      spodCost C T_bar U q_d μ t_f a_s z_s u := by
  rw [spodFrtoLagrangian_def]
  suffices h0 : ∫ t in (0 : ℝ)..t_f,
      (let V := spodBasisMatrix T_bar U (z_s t)
       let W := spodDerivBasisMatrix dT_bar U (z_s t)
       let D := spodAmpBlockDiag (a_s t)
       dotProduct (a_sa t) (spodM1 V *ᵥ da_s t + (spodN V W * D) *ᵥ dz_s t -
          spodA1 A V *ᵥ a_s t - Vᵀ *ᵥ (B *ᵥ u t)) +
        dotProduct (z_sa t) ((Dᵀ * (spodN V W)ᵀ) *ᵥ da_s t + (Dᵀ * spodM2 W * D) *ᵥ dz_s t -
          (Dᵀ * spodA2 A V W) *ᵥ a_s t - Dᵀ *ᵥ (Wᵀ *ᵥ (B *ᵥ u t)))) = 0 by rw [h0, sub_zero]
  trans ∫ _ in (0 : ℝ)..t_f, (0 : ℝ)
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have h := hode t (uIcc_of_le htf ▸ ht); rw [isSpodGalerkinODEAt_iff] at h
    dsimp only; rw [sub_sub, h.1, sub_self, sub_sub, h.2, sub_self]; simp
  · exact intervalIntegral.integral_zero

/-- Boundary pairing bracket
`⟨a_sa, M_{1,s} a_s + N_s D_s z_s⟩ + ⟨z_sa, D_sᵀ N_sᵀ a_s + D_sᵀ M_{2,s} D_s z_s⟩`. -/
def spodFrtoIbpBoundary (V_s W_s : Matrix m (Sigma ρ) ℝ) (a_s : Sigma ρ → ℝ) (z_s : κ → ℝ)
    (a_sa : Sigma ρ → ℝ) (z_sa : κ → ℝ) : ℝ :=
  let D := spodAmpBlockDiag a_s
  dotProduct a_sa (spodM1 V_s *ᵥ a_s + (spodN V_s W_s * D) *ᵥ z_s) +
    dotProduct z_sa ((Dᵀ * (spodN V_s W_s)ᵀ) *ᵥ a_s + (Dᵀ * spodM2 W_s * D) *ᵥ z_s)

theorem spodFrtoIbpBoundary_def (V_s W_s : Matrix m (Sigma ρ) ℝ) (a_s : Sigma ρ → ℝ)
    (z_s : κ → ℝ) (a_sa : Sigma ρ → ℝ) (z_sa : κ → ℝ) :
    spodFrtoIbpBoundary V_s W_s a_s z_s a_sa z_sa =
      let D := spodAmpBlockDiag a_s
      dotProduct a_sa (spodM1 V_s *ᵥ a_s + (spodN V_s W_s * D) *ᵥ z_s) +
        dotProduct z_sa ((Dᵀ * (spodN V_s W_s)ᵀ) *ᵥ a_s + (Dᵀ * spodM2 W_s * D) *ᵥ z_s) := rfl

/-- Sum of all 16 inner-product terms in the bulk integrand after applying the first integration
by parts to `spodFrtoLagrangian`. -/
def spodFrtoIbpIntegrand [∀ k, DecidableEq (ρ k)]
    (V_s W_s X_s : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (u : n_c → ℝ) (a_s da_s : Sigma ρ → ℝ) (z_s dz_s : κ → ℝ)
    (a_sa da_sa : Sigma ρ → ℝ) (z_sa dz_sa : κ → ℝ) : ℝ :=
  let D := spodAmpBlockDiag a_s; let N := spodN V_s W_s
  dotProduct da_sa (spodM1 V_s *ᵥ a_s) +
    dotProduct a_sa (spodTensorContractParam (spodM1DerivTensor V_s W_s) dz_s *ᵥ a_s) +
    dotProduct dz_sa ((Dᵀ * Nᵀ) *ᵥ a_s) +
    dotProduct z_sa ((spodTensorContractParam spodAmpTransposeDerivTensor da_s * Nᵀ) *ᵥ a_s) +
    dotProduct z_sa
      ((Dᵀ * spodTensorContractParam (spodNTransposeDerivTensor V_s W_s X_s) dz_s) *ᵥ a_s) +
    dotProduct da_sa ((N * D) *ᵥ z_s) +
    dotProduct a_sa ((spodTensorContractParam (spodNDerivTensor V_s W_s X_s) dz_s * D) *ᵥ z_s) +
    dotProduct a_sa ((N * spodTensorContractParam spodAmpDerivTensor da_s) *ᵥ z_s) +
    dotProduct dz_sa ((Dᵀ * spodM2 W_s * D) *ᵥ z_s) +
    dotProduct z_sa
      ((spodTensorContractParam spodAmpTransposeDerivTensor da_s * spodM2 W_s * D) *ᵥ z_s) +
    dotProduct z_sa
      ((Dᵀ * spodTensorContractParam (spodM2DerivTensor W_s X_s) dz_s * D) *ᵥ z_s) +
    dotProduct z_sa
      ((Dᵀ * spodM2 W_s * spodTensorContractParam spodAmpDerivTensor da_s) *ᵥ z_s) +
    dotProduct a_sa (spodA1 A V_s *ᵥ a_s) + dotProduct z_sa ((Dᵀ * spodA2 A V_s W_s) *ᵥ a_s) +
    dotProduct a_sa (V_sᵀ *ᵥ (B *ᵥ u)) + dotProduct z_sa (Dᵀ *ᵥ (W_sᵀ *ᵥ (B *ᵥ u)))

theorem spodFrtoIbpIntegrand_def [∀ k, DecidableEq (ρ k)]
    (V_s W_s X_s : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (u : n_c → ℝ) (a_s da_s : Sigma ρ → ℝ) (z_s dz_s : κ → ℝ)
    (a_sa da_sa : Sigma ρ → ℝ) (z_sa dz_sa : κ → ℝ) :
    spodFrtoIbpIntegrand V_s W_s X_s A B u a_s da_s z_s dz_s a_sa da_sa z_sa dz_sa =
      let D := spodAmpBlockDiag a_s; let N := spodN V_s W_s
      dotProduct da_sa (spodM1 V_s *ᵥ a_s) +
        dotProduct a_sa (spodTensorContractParam (spodM1DerivTensor V_s W_s) dz_s *ᵥ a_s) +
        dotProduct dz_sa ((Dᵀ * Nᵀ) *ᵥ a_s) +
        dotProduct z_sa ((spodTensorContractParam spodAmpTransposeDerivTensor da_s * Nᵀ) *ᵥ a_s) +
        dotProduct z_sa
          ((Dᵀ * spodTensorContractParam (spodNTransposeDerivTensor V_s W_s X_s) dz_s) *ᵥ a_s) +
        dotProduct da_sa ((N * D) *ᵥ z_s) +
        dotProduct a_sa
          ((spodTensorContractParam (spodNDerivTensor V_s W_s X_s) dz_s * D) *ᵥ z_s) +
        dotProduct a_sa ((N * spodTensorContractParam spodAmpDerivTensor da_s) *ᵥ z_s) +
        dotProduct dz_sa ((Dᵀ * spodM2 W_s * D) *ᵥ z_s) +
        dotProduct z_sa
          ((spodTensorContractParam spodAmpTransposeDerivTensor da_s * spodM2 W_s * D) *ᵥ z_s) +
        dotProduct z_sa
          ((Dᵀ * spodTensorContractParam (spodM2DerivTensor W_s X_s) dz_s * D) *ᵥ z_s) +
        dotProduct z_sa
          ((Dᵀ * spodM2 W_s * spodTensorContractParam spodAmpDerivTensor da_s) *ᵥ z_s) +
        dotProduct a_sa (spodA1 A V_s *ᵥ a_s) + dotProduct z_sa ((Dᵀ * spodA2 A V_s W_s) *ᵥ a_s) +
        dotProduct a_sa (V_sᵀ *ᵥ (B *ᵥ u)) + dotProduct z_sa (Dᵀ *ᵥ (W_sᵀ *ᵥ (B *ᵥ u))) := rfl

private lemma continuousOn_spodFrtoVel
    {a_s da_s : ℝ → Sigma ρ → ℝ} {z_s dz_s : ℝ → κ → ℝ} {u : ℝ → n_c → ℝ}
    {a_sa : ℝ → Sigma ρ → ℝ} {z_sa : ℝ → κ → ℝ} {s : Set ℝ}
    (hT_c : ∀ k x y, Continuous (fun z ↦ T_bar k z x y))
    (hdT_c : ∀ k x y, Continuous (fun z ↦ dT_bar k z x y))
    (ha_c : ContinuousOn a_s s) (hda_c : ContinuousOn da_s s)
    (hz_c : ContinuousOn z_s s) (hdz_c : ContinuousOn dz_s s)
    (hu_c : ContinuousOn u s) (hasa_c : ContinuousOn a_sa s) (hzsa_c : ContinuousOn z_sa s) :
    ContinuousOn (fun t ↦
      let V := spodBasisMatrix T_bar U (z_s t)
      let W := spodDerivBasisMatrix dT_bar U (z_s t)
      let D := spodAmpBlockDiag (a_s t)
      dotProduct (a_sa t) (spodM1 V *ᵥ da_s t + (spodN V W * D) *ᵥ dz_s t -
          spodA1 A V *ᵥ a_s t - Vᵀ *ᵥ (B *ᵥ u t)) +
        dotProduct (z_sa t) ((Dᵀ * (spodN V W)ᵀ) *ᵥ da_s t + (Dᵀ * spodM2 W * D) *ᵥ dz_s t -
          (Dᵀ * spodA2 A V W) *ᵥ a_s t - Dᵀ *ᵥ (Wᵀ *ᵥ (B *ᵥ u t)))) s := by
  have hVc := cSpodBasis T_bar U hT_c hz_c
  have hWc := cSpodBasis dT_bar U hdT_c hz_c
  have hDc := cAmpDiag ha_c
  have hM1c : ContinuousOn (fun t ↦ spodM1 (spodBasisMatrix T_bar U (z_s t))) s :=
    cMatMul (cMatTr hVc) hVc
  have hM2c : ContinuousOn (fun t ↦ spodM2 (spodDerivBasisMatrix dT_bar U (z_s t))) s :=
    cMatMul (cMatTr hWc) hWc
  have hNc : ContinuousOn (fun t ↦ spodN (spodBasisMatrix T_bar U (z_s t))
      (spodDerivBasisMatrix dT_bar U (z_s t))) s := cMatMul (cMatTr hVc) hWc
  have hA1c : ContinuousOn (fun t ↦ spodA1 A (spodBasisMatrix T_bar U (z_s t))) s :=
    cMatMul (cMatMul (cMatTr hVc) (continuousOn_const (c := A))) hVc
  have hA2c : ContinuousOn (fun t ↦ spodA2 A (spodBasisMatrix T_bar U (z_s t))
      (spodDerivBasisMatrix dT_bar U (z_s t))) s :=
    cMatMul (cMatMul (cMatTr hWc) (continuousOn_const (c := A))) hVc
  have hBuc := cMulVec (continuousOn_const (c := B)) hu_c
  exact (cDot hasa_c ((((cMulVec hM1c hda_c).add (cMulVec (cMatMul hNc hDc) hdz_c)).sub
    (cMulVec hA1c ha_c)).sub (cMulVec (cMatTr hVc) hBuc))).add
    (cDot hzsa_c ((((cMulVec (cMatMul (cMatTr hDc) (cMatTr hNc)) hda_c).add
      (cMulVec (cMatMul (cMatMul (cMatTr hDc) hM2c) hDc) hdz_c)).sub
      (cMulVec (cMatMul (cMatTr hDc) hA2c) ha_c)).sub
      (cMulVec (cMatTr hDc) (cMulVec (cMatTr hWc) hBuc))))

private lemma continuousOn_spodFrtoIbpIntegrand [∀ k, DecidableEq (ρ k)]
    {a_s da_s : ℝ → Sigma ρ → ℝ} {z_s dz_s : ℝ → κ → ℝ} {u : ℝ → n_c → ℝ}
    {a_sa da_sa : ℝ → Sigma ρ → ℝ} {z_sa dz_sa : ℝ → κ → ℝ} {s : Set ℝ}
    (hT_c : ∀ k x y, Continuous (fun z ↦ T_bar k z x y))
    (hdT_c : ∀ k x y, Continuous (fun z ↦ dT_bar k z x y))
    (hddT_c : ∀ k x y, Continuous (fun z ↦ ddT_bar k z x y))
    (ha_c : ContinuousOn a_s s) (hda_c : ContinuousOn da_s s)
    (hz_c : ContinuousOn z_s s) (hdz_c : ContinuousOn dz_s s)
    (hu_c : ContinuousOn u s)
    (hasa_c : ContinuousOn a_sa s) (hdasa_c : ContinuousOn da_sa s)
    (hzsa_c : ContinuousOn z_sa s) (hdzsa_c : ContinuousOn dz_sa s) :
    ContinuousOn (fun t ↦
      spodFrtoIbpIntegrand (spodBasisMatrix T_bar U (z_s t))
        (spodDerivBasisMatrix dT_bar U (z_s t)) (spodSecondDerivBasisMatrix ddT_bar U (z_s t))
        A B (u t) (a_s t) (da_s t) (z_s t) (dz_s t)
        (a_sa t) (da_sa t) (z_sa t) (dz_sa t)) s := by
  have hVc := cSpodBasis T_bar U hT_c hz_c
  have hWc := cSpodBasis dT_bar U hdT_c hz_c
  have hXc := cSpodBasis ddT_bar U hddT_c hz_c
  have hDc := cAmpDiag ha_c
  have hDac := cAmpDiag hda_c
  have hM1c : ContinuousOn (fun t ↦ spodM1 (spodBasisMatrix T_bar U (z_s t))) s :=
    cMatMul (cMatTr hVc) hVc
  have hM2c : ContinuousOn (fun t ↦ spodM2 (spodDerivBasisMatrix dT_bar U (z_s t))) s :=
    cMatMul (cMatTr hWc) hWc
  have hNc : ContinuousOn (fun t ↦ spodN (spodBasisMatrix T_bar U (z_s t))
      (spodDerivBasisMatrix dT_bar U (z_s t))) s := cMatMul (cMatTr hVc) hWc
  have hA1c : ContinuousOn (fun t ↦ spodA1 A (spodBasisMatrix T_bar U (z_s t))) s :=
    cMatMul (cMatMul (cMatTr hVc) (continuousOn_const (c := A))) hVc
  have hA2c : ContinuousOn (fun t ↦ spodA2 A (spodBasisMatrix T_bar U (z_s t))
      (spodDerivBasisMatrix dT_bar U (z_s t))) s :=
    cMatMul (cMatMul (cMatTr hWc) (continuousOn_const (c := A))) hVc
  have hBuc := cMulVec (continuousOn_const (c := B)) hu_c
  have hM1' : ContinuousOn (fun t ↦ spodTensorContractParam
      (spodM1DerivTensor (spodBasisMatrix T_bar U (z_s t))
        (spodDerivBasisMatrix dT_bar U (z_s t))) (dz_s t)) s :=
    cContractParam (cBilinEntry hVc hWc hVc hWc) hdz_c
  have hM2' : ContinuousOn (fun t ↦ spodTensorContractParam
      (spodM2DerivTensor (spodDerivBasisMatrix dT_bar U (z_s t))
        (spodSecondDerivBasisMatrix ddT_bar U (z_s t))) (dz_s t)) s :=
    cContractParam (cBilinEntry hWc hXc hWc hXc) hdz_c
  have hN' : ContinuousOn (fun t ↦ spodTensorContractParam
      (spodNDerivTensor (spodBasisMatrix T_bar U (z_s t))
        (spodDerivBasisMatrix dT_bar U (z_s t))
        (spodSecondDerivBasisMatrix ddT_bar U (z_s t))) (dz_s t)) s :=
    cContractParam (cBilinEntry hVc hWc hWc hXc) hdz_c
  have hNt' : ContinuousOn (fun t ↦ spodTensorContractParam
      (spodNTransposeDerivTensor (spodBasisMatrix T_bar U (z_s t))
        (spodDerivBasisMatrix dT_bar U (z_s t))
        (spodSecondDerivBasisMatrix ddT_bar U (z_s t))) (dz_s t)) s :=
    cContractParam (cBilinEntry hWc hXc hVc hWc) hdz_c
  have hD' : ContinuousOn
      (fun t ↦ spodTensorContractParam (spodAmpDerivTensor (ρ := ρ)) (da_s t)) s := by
    simpa only [spodTensorContractParam_spodAmpDerivTensor] using hDac
  have hDt' : ContinuousOn
      (fun t ↦ spodTensorContractParam (spodAmpTransposeDerivTensor (ρ := ρ)) (da_s t)) s := by
    simpa only [spodTensorContractParam_spodAmpTransposeDerivTensor] using cMatTr hDac
  unfold spodFrtoIbpIntegrand
  refine ContinuousOn.add ?_ (cDot hzsa_c (cMulVec (cMatTr hDc) (cMulVec (cMatTr hWc) hBuc)))
  refine ContinuousOn.add ?_ (cDot hasa_c (cMulVec (cMatTr hVc) hBuc))
  refine ContinuousOn.add ?_ (cDot hzsa_c (cMulVec (cMatMul (cMatTr hDc) hA2c) ha_c))
  refine ContinuousOn.add ?_ (cDot hasa_c (cMulVec hA1c ha_c))
  refine ContinuousOn.add ?_ (cDot hzsa_c (cMulVec (cMatMul (cMatMul (cMatTr hDc) hM2c) hD') hz_c))
  refine ContinuousOn.add ?_ (cDot hzsa_c (cMulVec (cMatMul (cMatMul (cMatTr hDc) hM2') hDc) hz_c))
  refine ContinuousOn.add ?_ (cDot hzsa_c (cMulVec (cMatMul (cMatMul hDt' hM2c) hDc) hz_c))
  refine ContinuousOn.add ?_ (cDot hdzsa_c (cMulVec (cMatMul (cMatMul (cMatTr hDc) hM2c) hDc) hz_c))
  refine ContinuousOn.add ?_ (cDot hasa_c (cMulVec (cMatMul hNc hD') hz_c))
  refine ContinuousOn.add ?_ (cDot hasa_c (cMulVec (cMatMul hN' hDc) hz_c))
  refine ContinuousOn.add ?_ (cDot hdasa_c (cMulVec (cMatMul hNc hDc) hz_c))
  refine ContinuousOn.add ?_ (cDot hzsa_c (cMulVec (cMatMul (cMatTr hDc) hNt') ha_c))
  refine ContinuousOn.add ?_ (cDot hzsa_c (cMulVec (cMatMul hDt' (cMatTr hNc)) ha_c))
  refine ContinuousOn.add ?_ (cDot hdzsa_c (cMulVec (cMatMul (cMatTr hDc) (cMatTr hNc)) ha_c))
  exact (cDot hdasa_c (cMulVec hM1c ha_c)).add (cDot hasa_c (cMulVec hM1' ha_c))

private lemma hasDerivAt_spodFrtoIbpBoundary [∀ k, DecidableEq (ρ k)]
    {a_s : ℝ → Sigma ρ → ℝ} {da_s : Sigma ρ → ℝ} {z_s : ℝ → κ → ℝ} {dz_s : κ → ℝ}
    {u : n_c → ℝ} {a_sa : ℝ → Sigma ρ → ℝ} {da_sa : Sigma ρ → ℝ}
    {z_sa : ℝ → κ → ℝ} {dz_sa : κ → ℝ} {t : ℝ}
    (hT : ∀ k x y, HasDerivAt (fun ξ ↦ T_bar k ξ x y) (dT_bar k (z_s t k) x y) (z_s t k))
    (hdT : ∀ k x y, HasDerivAt (fun ξ ↦ dT_bar k ξ x y) (ddT_bar k (z_s t k) x y) (z_s t k))
    (ha : HasDerivAt a_s da_s t) (hz : HasDerivAt z_s dz_s t)
    (hasa : HasDerivAt a_sa da_sa t) (hzsa : HasDerivAt z_sa dz_sa t) :
    let V := spodBasisMatrix T_bar U (z_s t)
    let W := spodDerivBasisMatrix dT_bar U (z_s t)
    let X := spodSecondDerivBasisMatrix ddT_bar U (z_s t)
    let D := spodAmpBlockDiag (a_s t)
    HasDerivAt (fun s ↦ spodFrtoIbpBoundary (spodBasisMatrix T_bar U (z_s s))
        (spodDerivBasisMatrix dT_bar U (z_s s)) (a_s s) (z_s s) (a_sa s) (z_sa s))
      ((dotProduct (a_sa t) (spodM1 V *ᵥ da_s + (spodN V W * D) *ᵥ dz_s -
            spodA1 A V *ᵥ a_s t - Vᵀ *ᵥ (B *ᵥ u)) +
          dotProduct (z_sa t) ((Dᵀ * (spodN V W)ᵀ) *ᵥ da_s + (Dᵀ * spodM2 W * D) *ᵥ dz_s -
            (Dᵀ * spodA2 A V W) *ᵥ a_s t - Dᵀ *ᵥ (Wᵀ *ᵥ (B *ᵥ u)))) +
        spodFrtoIbpIntegrand V W X A B u (a_s t) da_s (z_s t) dz_s
          (a_sa t) da_sa (z_sa t) dz_sa) t := by
  intro V W X D
  let dD := spodTensorContractParam (spodAmpDerivTensor (ρ := ρ)) da_s
  let dDt := spodTensorContractParam (spodAmpTransposeDerivTensor (ρ := ρ)) da_s
  have hdDz : HasDerivAt (fun s ↦ spodAmpBlockDiag (a_s s) *ᵥ z_s s)
      (dD *ᵥ z_s t + D *ᵥ dz_s) t := by
    have hdD_eq : spodAmpBlockDiag da_s = dD :=
      (spodTensorContractParam_spodAmpDerivTensor da_s).symm
    rw [← hdD_eq]
    exact hasDerivAt_dynBilin (fun v₀ ↦ hasDerivAt_spodAmpBlockDiag_mulVec ha v₀) hz
  have hDt_mv : ∀ v₀ : Sigma ρ → ℝ,
      HasDerivAt (fun s ↦ (spodAmpBlockDiag (a_s s))ᵀ *ᵥ v₀) (dDt *ᵥ v₀) t := fun v₀ ↦ by
    have hdDt_eq : (spodAmpBlockDiag da_s)ᵀ = dDt :=
      (spodTensorContractParam_spodAmpTransposeDerivTensor da_s).symm
    rw [← hdDt_eq]; exact hasDerivAt_transpose_spodAmpBlockDiag_mulVec ha v₀
  have hM1a := hasDerivAt_dynBilin (hasDerivAt_spodM1_mulVec T_bar dT_bar U hz hT) ha
  have hNDz := hasDerivAt_dynBilin (hasDerivAt_spodN_mulVec T_bar dT_bar ddT_bar U hz hT hdT) hdDz
  have hNta := hasDerivAt_dynBilin
    (hasDerivAt_spodN_transpose_mulVec T_bar dT_bar ddT_bar U hz hT hdT) ha
  have hDNta := hasDerivAt_dynBilin hDt_mv hNta
  have hM2Dz := hasDerivAt_dynBilin (hasDerivAt_spodM2_mulVec dT_bar ddT_bar U hz hdT) hdDz
  have hDM2Dz := hasDerivAt_dynBilin hDt_mv hM2Dz
  have hfn : (fun s ↦ spodFrtoIbpBoundary (spodBasisMatrix T_bar U (z_s s))
        (spodDerivBasisMatrix dT_bar U (z_s s)) (a_s s) (z_s s) (a_sa s) (z_sa s)) =
      fun s ↦ dotProduct (a_sa s) (spodM1 (spodBasisMatrix T_bar U (z_s s)) *ᵥ a_s s +
          spodN (spodBasisMatrix T_bar U (z_s s)) (spodDerivBasisMatrix dT_bar U (z_s s)) *ᵥ
            (spodAmpBlockDiag (a_s s) *ᵥ z_s s)) +
        dotProduct (z_sa s) ((spodAmpBlockDiag (a_s s))ᵀ *ᵥ
            ((spodN (spodBasisMatrix T_bar U (z_s s)) (spodDerivBasisMatrix dT_bar U (z_s s)))ᵀ *ᵥ
              a_s s) +
          (spodAmpBlockDiag (a_s s))ᵀ *ᵥ
            (spodM2 (spodDerivBasisMatrix dT_bar U (z_s s)) *ᵥ
              (spodAmpBlockDiag (a_s s) *ᵥ z_s s))) := by
    ext s; simp only [spodFrtoIbpBoundary, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hfn]
  exact ((hasDerivAt_dotProduct hasa (hM1a.add hNDz)).add
    (hasDerivAt_dotProduct hzsa (hDNta.add hDM2Dz))).congr_deriv
    (ibp_boundary_deriv_algebra (spodM1 V)
      (spodTensorContractParam (spodM1DerivTensor V W) dz_s) (spodN V W)
      (spodTensorContractParam (spodNDerivTensor V W X) dz_s)
      (spodTensorContractParam (spodNTransposeDerivTensor V W X) dz_s)
      (spodM2 W) (spodTensorContractParam (spodM2DerivTensor W X) dz_s)
      (spodA1 A V) (spodA2 A V W) V W B D dD dDt
      u (a_s t) da_s (a_sa t) da_sa (z_s t) dz_s (z_sa t) dz_sa)

/-- **First Integration-by-Parts Identity for the sPOD-G FRTO Lagrangian**: exact equality between
`spodFrtoLagrangian` and `spodCost` minus the `[0, t_f]` boundary bracket `spodFrtoIbpBoundary`
plus the integral of all 16 inner-product terms of `spodFrtoIbpIntegrand`. -/
theorem spodFrtoLagrangian_ibp_eq [∀ k, DecidableEq (ρ k)] {t_f : ℝ} (htf : 0 ≤ t_f)
    {a_s da_s : ℝ → Sigma ρ → ℝ} {z_s dz_s : ℝ → κ → ℝ} {u : ℝ → n_c → ℝ}
    {a_sa da_sa : ℝ → Sigma ρ → ℝ} {z_sa dz_sa : ℝ → κ → ℝ}
    (hT_c : ∀ k x y, Continuous (fun z ↦ T_bar k z x y))
    (hdT_c : ∀ k x y, Continuous (fun z ↦ dT_bar k z x y))
    (hddT_c : ∀ k x y, Continuous (fun z ↦ ddT_bar k z x y))
    (hT : ∀ k z x y, HasDerivAt (fun ξ ↦ T_bar k ξ x y) (dT_bar k z x y) z)
    (hdT : ∀ k z x y, HasDerivAt (fun ξ ↦ dT_bar k ξ x y) (ddT_bar k z x y) z)
    (ha_c : ContinuousOn a_s (Icc 0 t_f)) (hda_c : ContinuousOn da_s (Icc 0 t_f))
    (hz_c : ContinuousOn z_s (Icc 0 t_f)) (hdz_c : ContinuousOn dz_s (Icc 0 t_f))
    (hu_c : ContinuousOn u (Icc 0 t_f))
    (hasa_c : ContinuousOn a_sa (Icc 0 t_f)) (hdasa_c : ContinuousOn da_sa (Icc 0 t_f))
    (hzsa_c : ContinuousOn z_sa (Icc 0 t_f)) (hdzsa_c : ContinuousOn dz_sa (Icc 0 t_f))
    (ha : ∀ t ∈ Icc 0 t_f, HasDerivAt a_s (da_s t) t)
    (hz : ∀ t ∈ Icc 0 t_f, HasDerivAt z_s (dz_s t) t)
    (hasa : ∀ t ∈ Icc 0 t_f, HasDerivAt a_sa (da_sa t) t)
    (hzsa : ∀ t ∈ Icc 0 t_f, HasDerivAt z_sa (dz_sa t) t) :
    spodFrtoLagrangian C T_bar dT_bar U A B q_d μ t_f a_s da_s z_s dz_s u a_sa z_sa =
      spodCost C T_bar U q_d μ t_f a_s z_s u -
        (spodFrtoIbpBoundary (spodBasisMatrix T_bar U (z_s t_f))
            (spodDerivBasisMatrix dT_bar U (z_s t_f)) (a_s t_f) (z_s t_f) (a_sa t_f) (z_sa t_f) -
          spodFrtoIbpBoundary (spodBasisMatrix T_bar U (z_s 0))
            (spodDerivBasisMatrix dT_bar U (z_s 0)) (a_s 0) (z_s 0) (a_sa 0) (z_sa 0)) +
        ∫ t in (0 : ℝ)..t_f,
          spodFrtoIbpIntegrand (spodBasisMatrix T_bar U (z_s t))
            (spodDerivBasisMatrix dT_bar U (z_s t)) (spodSecondDerivBasisMatrix ddT_bar U (z_s t))
            A B (u t) (a_s t) (da_s t) (z_s t) (dz_s t)
            (a_sa t) (da_sa t) (z_sa t) (dz_sa t) := by
  have hVel_i := (continuousOn_spodFrtoVel T_bar dT_bar U A B hT_c hdT_c ha_c hda_c hz_c hdz_c
    hu_c hasa_c hzsa_c).intervalIntegrable_of_Icc (μ := volume) htf
  have hIbp_i := (continuousOn_spodFrtoIbpIntegrand T_bar dT_bar ddT_bar U A B hT_c hdT_c hddT_c
    ha_c hda_c hz_c hdz_c hu_c hasa_c hdasa_c hzsa_c hdzsa_c).intervalIntegrable_of_Icc
    (μ := volume) htf
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_spodFrtoIbpBoundary T_bar dT_bar ddT_bar U A B
      (fun k ↦ hT k (z_s t k)) (fun k ↦ hdT k (z_s t k))
      (ha t (uIcc_of_le htf ▸ ht)) (hz t (uIcc_of_le htf ▸ ht))
      (hasa t (uIcc_of_le htf ▸ ht)) (hzsa t (uIcc_of_le htf ▸ ht)))
    (hVel_i.add hIbp_i)
  rw [intervalIntegral.integral_add hVel_i hIbp_i] at hftc
  rw [spodFrtoLagrangian_def]
  exact sub_eq_iff_eq_add.mp (by rw [← hftc]; ring)

end FrtoLagrangian

/-! ### 2. Block Adjoint Coefficient Matrices, Adjoint System, and `IsSpodFrtoOptimality` -/

section FrtoSystem

variable {m n_c p κ : Type*} {ρ : κ → Type*}

/-- Top-left `(r × r)` FRTO adjoint coefficient block
`E_{11} = M'_{1,s} dz_s - N_s (D'_s dz_s) + A_{1,s}`. -/
def spodFrtoE11 [Fintype m] [Fintype κ] [∀ k, Fintype (ρ k)]
    [DecidableEq κ] [∀ k, DecidableEq (ρ k)]
    (V_s W_s : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ) (dz_s : κ → ℝ) :
    Matrix (Sigma ρ) (Sigma ρ) ℝ :=
  spodTensorContractParam (spodM1DerivTensor V_s W_s) dz_s -
    spodN V_s W_s * spodTensorContractMid (spodAmpDerivTensor (ρ := ρ)) dz_s + spodA1 A V_s

theorem spodFrtoE11_def [Fintype m] [Fintype κ] [∀ k, Fintype (ρ k)]
    [DecidableEq κ] [∀ k, DecidableEq (ρ k)]
    (V_s W_s : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ) (dz_s : κ → ℝ) :
    spodFrtoE11 V_s W_s A dz_s =
      spodTensorContractParam (spodM1DerivTensor V_s W_s) dz_s -
        spodN V_s W_s * spodTensorContractMid (spodAmpDerivTensor (ρ := ρ)) dz_s +
        spodA1 A V_s := rfl

/-- Cross `(K × r)` FRTO adjoint coefficient block `E_{12}` (with shift velocity `dz_s` in the
fifth term `- D_sᵀ M_{2,s} (D'_s dz_s)`). -/
def spodFrtoE12 [Fintype m] [Fintype n_c] [Fintype κ] [∀ k, Fintype (ρ k)]
    [DecidableEq κ] [∀ k, DecidableEq (ρ k)]
    (V_s W_s X_s : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (u : n_c → ℝ) (a_s da_s : Sigma ρ → ℝ) (dz_s : κ → ℝ) : Matrix κ (Sigma ρ) ℝ :=
  let D := spodAmpBlockDiag a_s; let N := spodN V_s W_s
  spodTensorContractParam spodAmpTransposeDerivTensor da_s * Nᵀ +
    Dᵀ * spodTensorContractParam (spodNTransposeDerivTensor V_s W_s X_s) dz_s -
    spodTensorContractMid spodAmpTransposeDerivTensor (Nᵀ *ᵥ da_s) -
    spodTensorContractMid spodAmpTransposeDerivTensor (spodM2 W_s *ᵥ (D *ᵥ dz_s)) -
    Dᵀ * spodM2 W_s * spodTensorContractMid (spodAmpDerivTensor (ρ := ρ)) dz_s +
    spodTensorContractMid spodAmpTransposeDerivTensor (spodA2 A V_s W_s *ᵥ a_s) +
    Dᵀ * spodA2 A V_s W_s + spodTensorContractMid spodAmpTransposeDerivTensor (W_sᵀ *ᵥ (B *ᵥ u))

theorem spodFrtoE12_def [Fintype m] [Fintype n_c] [Fintype κ] [∀ k, Fintype (ρ k)]
    [DecidableEq κ] [∀ k, DecidableEq (ρ k)]
    (V_s W_s X_s : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (u : n_c → ℝ) (a_s da_s : Sigma ρ → ℝ) (dz_s : κ → ℝ) :
    spodFrtoE12 V_s W_s X_s A B u a_s da_s dz_s =
      let D := spodAmpBlockDiag a_s; let N := spodN V_s W_s
      spodTensorContractParam spodAmpTransposeDerivTensor da_s * Nᵀ +
        Dᵀ * spodTensorContractParam (spodNTransposeDerivTensor V_s W_s X_s) dz_s -
        spodTensorContractMid spodAmpTransposeDerivTensor (Nᵀ *ᵥ da_s) -
        spodTensorContractMid spodAmpTransposeDerivTensor (spodM2 W_s *ᵥ (D *ᵥ dz_s)) -
        Dᵀ * spodM2 W_s * spodTensorContractMid (spodAmpDerivTensor (ρ := ρ)) dz_s +
        spodTensorContractMid spodAmpTransposeDerivTensor (spodA2 A V_s W_s *ᵥ a_s) +
        Dᵀ * spodA2 A V_s W_s +
        spodTensorContractMid spodAmpTransposeDerivTensor (W_sᵀ *ᵥ (B *ᵥ u)) := rfl

/-- Cross `(r × K)` FRTO adjoint coefficient block `E_{21}`. -/
def spodFrtoE21 [Fintype m] [Fintype n_c] [Fintype κ] [∀ k, Fintype (ρ k)]
    [DecidableEq κ] [∀ k, DecidableEq (ρ k)]
    (V_s W_s X_s : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (u : n_c → ℝ) (a_s da_s : Sigma ρ → ℝ) (dz_s : κ → ℝ) : Matrix (Sigma ρ) κ ℝ :=
  let D := spodAmpBlockDiag a_s
  spodTensorContractParam (spodNDerivTensor V_s W_s X_s) dz_s * D +
    spodN V_s W_s * spodTensorContractParam spodAmpDerivTensor da_s -
    spodTensorContractMid (spodM1DerivTensor V_s W_s) da_s -
    spodTensorContractMid (spodNDerivTensor V_s W_s X_s) (D *ᵥ dz_s) +
    spodTensorContractMid (spodA1DerivTensor A V_s W_s) a_s +
    spodTensorContractMid (spodBasisTransposeDerivTensor W_s) (B *ᵥ u)

theorem spodFrtoE21_def [Fintype m] [Fintype n_c] [Fintype κ] [∀ k, Fintype (ρ k)]
    [DecidableEq κ] [∀ k, DecidableEq (ρ k)]
    (V_s W_s X_s : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (u : n_c → ℝ) (a_s da_s : Sigma ρ → ℝ) (dz_s : κ → ℝ) :
    spodFrtoE21 V_s W_s X_s A B u a_s da_s dz_s =
      let D := spodAmpBlockDiag a_s
      spodTensorContractParam (spodNDerivTensor V_s W_s X_s) dz_s * D +
        spodN V_s W_s * spodTensorContractParam spodAmpDerivTensor da_s -
        spodTensorContractMid (spodM1DerivTensor V_s W_s) da_s -
        spodTensorContractMid (spodNDerivTensor V_s W_s X_s) (D *ᵥ dz_s) +
        spodTensorContractMid (spodA1DerivTensor A V_s W_s) a_s +
        spodTensorContractMid (spodBasisTransposeDerivTensor W_s) (B *ᵥ u) := rfl

/-- Bottom-right `(K × K)` FRTO adjoint coefficient block `E_{22}`. -/
def spodFrtoE22 [Fintype m] [Fintype n_c] [Fintype κ] [∀ k, Fintype (ρ k)]
    [DecidableEq κ] [∀ k, DecidableEq (ρ k)]
    (V_s W_s X_s : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (u : n_c → ℝ) (a_s da_s : Sigma ρ → ℝ) (dz_s : κ → ℝ) : Matrix κ κ ℝ :=
  let D := spodAmpBlockDiag a_s
  spodTensorContractParam spodAmpTransposeDerivTensor da_s * spodM2 W_s * D +
    Dᵀ * spodTensorContractParam (spodM2DerivTensor W_s X_s) dz_s * D +
    Dᵀ * spodM2 W_s * spodTensorContractParam spodAmpDerivTensor da_s -
    Dᵀ * spodTensorContractMid (spodNTransposeDerivTensor V_s W_s X_s) da_s -
    Dᵀ * spodTensorContractMid (spodM2DerivTensor W_s X_s) (D *ᵥ dz_s) +
    Dᵀ * spodTensorContractMid (spodA2DerivTensor A V_s W_s X_s) a_s +
    Dᵀ * spodTensorContractMid (spodDerivBasisTransposeDerivTensor X_s) (B *ᵥ u)

theorem spodFrtoE22_def [Fintype m] [Fintype n_c] [Fintype κ] [∀ k, Fintype (ρ k)]
    [DecidableEq κ] [∀ k, DecidableEq (ρ k)]
    (V_s W_s X_s : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (u : n_c → ℝ) (a_s da_s : Sigma ρ → ℝ) (dz_s : κ → ℝ) :
    spodFrtoE22 V_s W_s X_s A B u a_s da_s dz_s =
      let D := spodAmpBlockDiag a_s
      spodTensorContractParam spodAmpTransposeDerivTensor da_s * spodM2 W_s * D +
        Dᵀ * spodTensorContractParam (spodM2DerivTensor W_s X_s) dz_s * D +
        Dᵀ * spodM2 W_s * spodTensorContractParam spodAmpDerivTensor da_s -
        Dᵀ * spodTensorContractMid (spodNTransposeDerivTensor V_s W_s X_s) da_s -
        Dᵀ * spodTensorContractMid (spodM2DerivTensor W_s X_s) (D *ᵥ dz_s) +
        Dᵀ * spodTensorContractMid (spodA2DerivTensor A V_s W_s X_s) a_s +
        Dᵀ * spodTensorContractMid (spodDerivBasisTransposeDerivTensor X_s) (B *ᵥ u) := rfl

/-- Primal `2 × 2` linearized state block matrix `[[E_{11}, E_{21}], [E_{12}, E_{22}]]` on
`Sigma ρ ⊕ κ`, whose matrix transpose equals `spodFrtoAdjointMatrix`. -/
def spodFrtoBlockE [Fintype m] [Fintype n_c] [Fintype κ] [∀ k, Fintype (ρ k)]
    [DecidableEq κ] [∀ k, DecidableEq (ρ k)]
    (V_s W_s X_s : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (u : n_c → ℝ) (a_s da_s : Sigma ρ → ℝ) (dz_s : κ → ℝ) :
    Matrix (Sigma ρ ⊕ κ) (Sigma ρ ⊕ κ) ℝ :=
  Matrix.fromBlocks (spodFrtoE11 V_s W_s A dz_s)
    (spodFrtoE21 V_s W_s X_s A B u a_s da_s dz_s)
    (spodFrtoE12 V_s W_s X_s A B u a_s da_s dz_s)
    (spodFrtoE22 V_s W_s X_s A B u a_s da_s dz_s)

theorem spodFrtoBlockE_def [Fintype m] [Fintype n_c] [Fintype κ] [∀ k, Fintype (ρ k)]
    [DecidableEq κ] [∀ k, DecidableEq (ρ k)]
    (V_s W_s X_s : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (u : n_c → ℝ) (a_s da_s : Sigma ρ → ℝ) (dz_s : κ → ℝ) :
    spodFrtoBlockE V_s W_s X_s A B u a_s da_s dz_s =
      Matrix.fromBlocks (spodFrtoE11 V_s W_s A dz_s)
        (spodFrtoE21 V_s W_s X_s A B u a_s da_s dz_s)
        (spodFrtoE12 V_s W_s X_s A B u a_s da_s dz_s)
        (spodFrtoE22 V_s W_s X_s A B u a_s da_s dz_s) := rfl

/-- Block FRTO adjoint coefficient matrix `[[E_{11}ᵀ, E_{12}ᵀ], [E_{21}ᵀ, E_{22}ᵀ]]` acting on
`Sum.elim a_sa z_sa`. -/
def spodFrtoAdjointMatrix [Fintype m] [Fintype n_c] [Fintype κ] [∀ k, Fintype (ρ k)]
    [DecidableEq κ] [∀ k, DecidableEq (ρ k)]
    (V_s W_s X_s : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (u : n_c → ℝ) (a_s da_s : Sigma ρ → ℝ) (dz_s : κ → ℝ) :
    Matrix (Sigma ρ ⊕ κ) (Sigma ρ ⊕ κ) ℝ :=
  Matrix.fromBlocks (spodFrtoE11 V_s W_s A dz_s)ᵀ
    (spodFrtoE12 V_s W_s X_s A B u a_s da_s dz_s)ᵀ
    (spodFrtoE21 V_s W_s X_s A B u a_s da_s dz_s)ᵀ
    (spodFrtoE22 V_s W_s X_s A B u a_s da_s dz_s)ᵀ

theorem spodFrtoAdjointMatrix_def [Fintype m] [Fintype n_c] [Fintype κ] [∀ k, Fintype (ρ k)]
    [DecidableEq κ] [∀ k, DecidableEq (ρ k)]
    (V_s W_s X_s : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (u : n_c → ℝ) (a_s da_s : Sigma ρ → ℝ) (dz_s : κ → ℝ) :
    spodFrtoAdjointMatrix V_s W_s X_s A B u a_s da_s dz_s =
      Matrix.fromBlocks (spodFrtoE11 V_s W_s A dz_s)ᵀ
        (spodFrtoE12 V_s W_s X_s A B u a_s da_s dz_s)ᵀ
        (spodFrtoE21 V_s W_s X_s A B u a_s da_s dz_s)ᵀ
        (spodFrtoE22 V_s W_s X_s A B u a_s da_s dz_s)ᵀ := rfl

@[simp, grind =]
theorem spodFrtoBlockE_transpose [Fintype m] [Fintype n_c] [Fintype κ] [∀ k, Fintype (ρ k)]
    [DecidableEq κ] [∀ k, DecidableEq (ρ k)]
    (V_s W_s X_s : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (u : n_c → ℝ) (a_s da_s : Sigma ρ → ℝ) (dz_s : κ → ℝ) :
    (spodFrtoBlockE V_s W_s X_s A B u a_s da_s dz_s)ᵀ =
      spodFrtoAdjointMatrix V_s W_s X_s A B u a_s da_s dz_s := by
  ext (_ | _) (_ | _) <;> rfl

/-- Pointwise FRTO reduced control gradient
`μ • u t + Bᵀ *ᵥ (V_s(z_s t) *ᵥ a_sa t) + Bᵀ *ᵥ (W_s(z_s t) *ᵥ (D_s(a_s t) *ᵥ z_sa t))`. -/
def spodFrtoGrad [Fintype m] [Fintype κ] [∀ k, Fintype (ρ k)] [DecidableEq κ]
    (T_bar dT_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ)
    (B : Matrix m n_c ℝ) (μ : ℝ) (a_s : ℝ → Sigma ρ → ℝ) (z_s : ℝ → κ → ℝ) (u : ℝ → n_c → ℝ)
    (a_sa : ℝ → Sigma ρ → ℝ) (z_sa : ℝ → κ → ℝ) (t : ℝ) : n_c → ℝ :=
  μ • u t + Bᵀ *ᵥ (spodBasisMatrix T_bar U (z_s t) *ᵥ a_sa t) +
    Bᵀ *ᵥ (spodDerivBasisMatrix dT_bar U (z_s t) *ᵥ (spodAmpBlockDiag (a_s t) *ᵥ z_sa t))

@[simp, grind =]
theorem spodFrtoGrad_apply [Fintype m] [Fintype κ] [∀ k, Fintype (ρ k)] [DecidableEq κ]
    (T_bar dT_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ)
    (B : Matrix m n_c ℝ) (μ : ℝ) (a_s : ℝ → Sigma ρ → ℝ) (z_s : ℝ → κ → ℝ) (u : ℝ → n_c → ℝ)
    (a_sa : ℝ → Sigma ρ → ℝ) (z_sa : ℝ → κ → ℝ) (t : ℝ) :
    spodFrtoGrad T_bar dT_bar U B μ a_s z_s u a_sa z_sa t =
      μ • u t + Bᵀ *ᵥ (spodBasisMatrix T_bar U (z_s t) *ᵥ a_sa t) +
        Bᵀ *ᵥ (spodDerivBasisMatrix dT_bar U (z_s t) *ᵥ (spodAmpBlockDiag (a_s t) *ᵥ z_sa t)) :=
  rfl

section AdjointPredicates

variable [Fintype m] [Fintype κ] [∀ k, Fintype (ρ k)] [DecidableEq κ]
  (C : Matrix p m ℝ) (T_bar dT_bar ddT_bar : κ → ℝ → Matrix m m ℝ)
  (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)

/-- First terminal boundary condition `M_{1,s}(t_f)ᵀ a_sa(t_f) = - N_s(t_f) D_s(t_f) z_sa(t_f)`. -/
def IsSpodFrtoTerminal1 (a_s : Sigma ρ → ℝ) (z_s : κ → ℝ)
    (a_sa : Sigma ρ → ℝ) (z_sa : κ → ℝ) : Prop :=
  (spodM1 (spodBasisMatrix T_bar U z_s))ᵀ *ᵥ a_sa =
    -((spodN (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s) *
        spodAmpBlockDiag a_s) *ᵥ z_sa)

@[simp, grind =]
theorem isSpodFrtoTerminal1_iff (a_s : Sigma ρ → ℝ) (z_s : κ → ℝ)
    (a_sa : Sigma ρ → ℝ) (z_sa : κ → ℝ) :
    IsSpodFrtoTerminal1 T_bar dT_bar U a_s z_s a_sa z_sa ↔
      (spodM1 (spodBasisMatrix T_bar U z_s))ᵀ *ᵥ a_sa =
        -((spodN (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s) *
            spodAmpBlockDiag a_s) *ᵥ z_sa) := Iff.rfl

/-- Second terminal boundary condition
`D_s(t_f)ᵀ N_s(t_f)ᵀ a_sa(t_f) = - D_s(t_f)ᵀ M_{2,s}(t_f)ᵀ D_s(t_f) z_sa(t_f)`. -/
def IsSpodFrtoTerminal2 (a_s : Sigma ρ → ℝ) (z_s : κ → ℝ)
    (a_sa : Sigma ρ → ℝ) (z_sa : κ → ℝ) : Prop :=
  ((spodAmpBlockDiag a_s)ᵀ *
      (spodN (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s))ᵀ) *ᵥ a_sa =
    -(((spodAmpBlockDiag a_s)ᵀ * (spodM2 (spodDerivBasisMatrix dT_bar U z_s))ᵀ *
        spodAmpBlockDiag a_s) *ᵥ z_sa)

@[simp, grind =]
theorem isSpodFrtoTerminal2_iff (a_s : Sigma ρ → ℝ) (z_s : κ → ℝ)
    (a_sa : Sigma ρ → ℝ) (z_sa : κ → ℝ) :
    IsSpodFrtoTerminal2 T_bar dT_bar U a_s z_s a_sa z_sa ↔
      ((spodAmpBlockDiag a_s)ᵀ *
          (spodN (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s))ᵀ) *ᵥ a_sa =
        -(((spodAmpBlockDiag a_s)ᵀ * (spodM2 (spodDerivBasisMatrix dT_bar U z_s))ᵀ *
            spodAmpBlockDiag a_s) *ᵥ z_sa) := Iff.rfl

/-- Consolidated `2 × 2` block terminal condition for `(a_sa(t_f), z_sa(t_f))`. -/
def IsSpodFrtoAdjointTerminal (a_s : Sigma ρ → ℝ) (z_s : κ → ℝ)
    (a_sa : Sigma ρ → ℝ) (z_sa : κ → ℝ) : Prop :=
  Matrix.fromBlocks (spodM1 (spodBasisMatrix T_bar U z_s))ᵀ
      (spodN (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s) *
        spodAmpBlockDiag a_s)
      ((spodAmpBlockDiag a_s)ᵀ *
        (spodN (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s))ᵀ)
      ((spodAmpBlockDiag a_s)ᵀ * (spodM2 (spodDerivBasisMatrix dT_bar U z_s))ᵀ *
        spodAmpBlockDiag a_s) *ᵥ Sum.elim a_sa z_sa = 0

theorem isSpodFrtoAdjointTerminal_iff (a_s : Sigma ρ → ℝ) (z_s : κ → ℝ)
    (a_sa : Sigma ρ → ℝ) (z_sa : κ → ℝ) :
    IsSpodFrtoAdjointTerminal T_bar dT_bar U a_s z_s a_sa z_sa ↔
      Matrix.fromBlocks (spodM1 (spodBasisMatrix T_bar U z_s))ᵀ
          (spodN (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s) *
            spodAmpBlockDiag a_s)
          ((spodAmpBlockDiag a_s)ᵀ *
            (spodN (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s))ᵀ)
          ((spodAmpBlockDiag a_s)ᵀ * (spodM2 (spodDerivBasisMatrix dT_bar U z_s))ᵀ *
            spodAmpBlockDiag a_s) *ᵥ Sum.elim a_sa z_sa = 0 := Iff.rfl

/-- Equivalence between `IsSpodFrtoAdjointTerminal` and `IsSpodFrtoTerminal1 ∧ IsSpodFrtoTerminal2`.
-/
theorem isSpodFrtoAdjointTerminal_iff_components
    (a_s : Sigma ρ → ℝ) (z_s : κ → ℝ) (a_sa : Sigma ρ → ℝ) (z_sa : κ → ℝ) :
    IsSpodFrtoAdjointTerminal T_bar dT_bar U a_s z_s a_sa z_sa ↔
      IsSpodFrtoTerminal1 T_bar dT_bar U a_s z_s a_sa z_sa ∧
        IsSpodFrtoTerminal2 T_bar dT_bar U a_s z_s a_sa z_sa := by
  rw [isSpodFrtoAdjointTerminal_iff, isSpodFrtoTerminal1_iff, isSpodFrtoTerminal2_iff,
    Matrix.fromBlocks_mulVec]
  have h1 : (Sum.elim a_sa z_sa) ∘ Sum.inl = a_sa := rfl
  have h2 : (Sum.elim a_sa z_sa) ∘ Sum.inr = z_sa := rfl
  rw [h1, h2]
  constructor
  · intro h
    refine ⟨funext fun i ↦ ?_, funext fun k ↦ ?_⟩
    · have hi := congrFun h (Sum.inl i); simp at hi ⊢; linarith
    · have hk := congrFun h (Sum.inr k); simp at hk ⊢; linarith
  · rintro ⟨ht1, ht2⟩; ext (i | k)
    · have hi := congrFun ht1 i; simp at hi ⊢; linarith
    · have hk := congrFun ht2 k; simp at hk ⊢; linarith

variable [Fintype n_c] [Fintype p] [∀ k, DecidableEq (ρ k)]

/-- Left-hand residual vector of the first sPOD-G FRTO adjoint equation. -/
def spodFrtoAdjoint1Lhs (q_d : m → ℝ) (u : n_c → ℝ)
    (a_s da_s : Sigma ρ → ℝ) (z_s dz_s : κ → ℝ)
    (a_sa da_sa : Sigma ρ → ℝ) (z_sa dz_sa : κ → ℝ) : Sigma ρ → ℝ :=
  let V := spodBasisMatrix T_bar U z_s; let W := spodDerivBasisMatrix dT_bar U z_s
  (spodM1 V)ᵀ *ᵥ da_sa + (spodN V W * spodAmpBlockDiag a_s) *ᵥ dz_sa +
    (spodFrtoE11 V W A dz_s)ᵀ *ᵥ a_sa +
    (spodFrtoE12 V W (spodSecondDerivBasisMatrix ddT_bar U z_s) A B u a_s da_s dz_s)ᵀ *ᵥ z_sa +
    Vᵀ *ᵥ (Cᵀ *ᵥ (C *ᵥ (spodLift V a_s - q_d)))

theorem spodFrtoAdjoint1Lhs_def (q_d : m → ℝ) (u : n_c → ℝ)
    (a_s da_s : Sigma ρ → ℝ) (z_s dz_s : κ → ℝ)
    (a_sa da_sa : Sigma ρ → ℝ) (z_sa dz_sa : κ → ℝ) :
    spodFrtoAdjoint1Lhs C T_bar dT_bar ddT_bar U A B q_d u a_s da_s z_s dz_s a_sa da_sa z_sa dz_sa =
      let V := spodBasisMatrix T_bar U z_s; let W := spodDerivBasisMatrix dT_bar U z_s
      (spodM1 V)ᵀ *ᵥ da_sa + (spodN V W * spodAmpBlockDiag a_s) *ᵥ dz_sa +
        (spodFrtoE11 V W A dz_s)ᵀ *ᵥ a_sa +
        (spodFrtoE12 V W (spodSecondDerivBasisMatrix ddT_bar U z_s) A B u a_s da_s dz_s)ᵀ *ᵥ
          z_sa +
        Vᵀ *ᵥ (Cᵀ *ᵥ (C *ᵥ (spodLift V a_s - q_d))) := rfl

/-- Left-hand residual vector of the second sPOD-G FRTO adjoint equation. -/
def spodFrtoAdjoint2Lhs (q_d : m → ℝ) (u : n_c → ℝ)
    (a_s da_s : Sigma ρ → ℝ) (z_s dz_s : κ → ℝ)
    (a_sa da_sa : Sigma ρ → ℝ) (z_sa dz_sa : κ → ℝ) : κ → ℝ :=
  let V := spodBasisMatrix T_bar U z_s; let W := spodDerivBasisMatrix dT_bar U z_s
  let X := spodSecondDerivBasisMatrix ddT_bar U z_s; let D := spodAmpBlockDiag a_s
  (Dᵀ * (spodN V W)ᵀ) *ᵥ da_sa + (Dᵀ * (spodM2 W)ᵀ * D) *ᵥ dz_sa +
    (spodFrtoE21 V W X A B u a_s da_s dz_s)ᵀ *ᵥ a_sa +
    (spodFrtoE22 V W X A B u a_s da_s dz_s)ᵀ *ᵥ z_sa +
    (C * spodTensorContractMid (spodBasisDerivTensor W) a_s)ᵀ *ᵥ (C *ᵥ (spodLift V a_s - q_d))

theorem spodFrtoAdjoint2Lhs_def (q_d : m → ℝ) (u : n_c → ℝ)
    (a_s da_s : Sigma ρ → ℝ) (z_s dz_s : κ → ℝ)
    (a_sa da_sa : Sigma ρ → ℝ) (z_sa dz_sa : κ → ℝ) :
    spodFrtoAdjoint2Lhs C T_bar dT_bar ddT_bar U A B q_d u a_s da_s z_s dz_s a_sa da_sa z_sa dz_sa =
      let V := spodBasisMatrix T_bar U z_s; let W := spodDerivBasisMatrix dT_bar U z_s
      let X := spodSecondDerivBasisMatrix ddT_bar U z_s; let D := spodAmpBlockDiag a_s
      (Dᵀ * (spodN V W)ᵀ) *ᵥ da_sa + (Dᵀ * (spodM2 W)ᵀ * D) *ᵥ dz_sa +
        (spodFrtoE21 V W X A B u a_s da_s dz_s)ᵀ *ᵥ a_sa +
        (spodFrtoE22 V W X A B u a_s da_s dz_s)ᵀ *ᵥ z_sa +
        (C * spodTensorContractMid (spodBasisDerivTensor W) a_s)ᵀ *ᵥ
          (C *ᵥ (spodLift V a_s - q_d)) := rfl

/-- Pointwise first sPOD-G FRTO adjoint equation `spodFrtoAdjoint1Lhs ... = 0`. -/
def IsSpodFrtoAdjoint1At (q_d : m → ℝ) (u : n_c → ℝ)
    (a_s da_s : Sigma ρ → ℝ) (z_s dz_s : κ → ℝ)
    (a_sa da_sa : Sigma ρ → ℝ) (z_sa dz_sa : κ → ℝ) : Prop :=
  spodFrtoAdjoint1Lhs C T_bar dT_bar ddT_bar U A B q_d u a_s da_s z_s dz_s a_sa da_sa z_sa dz_sa = 0

@[simp, grind =]
theorem isSpodFrtoAdjoint1At_iff (q_d : m → ℝ) (u : n_c → ℝ)
    (a_s da_s : Sigma ρ → ℝ) (z_s dz_s : κ → ℝ)
    (a_sa da_sa : Sigma ρ → ℝ) (z_sa dz_sa : κ → ℝ) :
    IsSpodFrtoAdjoint1At C T_bar dT_bar ddT_bar U A B q_d u a_s da_s z_s dz_s
        a_sa da_sa z_sa dz_sa ↔
      spodFrtoAdjoint1Lhs C T_bar dT_bar ddT_bar U A B q_d u a_s da_s z_s dz_s
        a_sa da_sa z_sa dz_sa = 0 := Iff.rfl

/-- Pointwise second sPOD-G FRTO adjoint equation `spodFrtoAdjoint2Lhs ... = 0`. -/
def IsSpodFrtoAdjoint2At (q_d : m → ℝ) (u : n_c → ℝ)
    (a_s da_s : Sigma ρ → ℝ) (z_s dz_s : κ → ℝ)
    (a_sa da_sa : Sigma ρ → ℝ) (z_sa dz_sa : κ → ℝ) : Prop :=
  spodFrtoAdjoint2Lhs C T_bar dT_bar ddT_bar U A B q_d u a_s da_s z_s dz_s a_sa da_sa z_sa dz_sa = 0

@[simp, grind =]
theorem isSpodFrtoAdjoint2At_iff (q_d : m → ℝ) (u : n_c → ℝ)
    (a_s da_s : Sigma ρ → ℝ) (z_s dz_s : κ → ℝ)
    (a_sa da_sa : Sigma ρ → ℝ) (z_sa dz_sa : κ → ℝ) :
    IsSpodFrtoAdjoint2At C T_bar dT_bar ddT_bar U A B q_d u a_s da_s z_s dz_s
        a_sa da_sa z_sa dz_sa ↔
      spodFrtoAdjoint2Lhs C T_bar dT_bar ddT_bar U A B q_d u a_s da_s z_s dz_s
        a_sa da_sa z_sa dz_sa = 0 := Iff.rfl

/-- Consolidated `2 × 2` block sPOD-G FRTO adjoint ODE at a single time point. -/
def IsSpodFrtoAdjointODEAt (q_d : m → ℝ) (u : n_c → ℝ)
    (a_s da_s : Sigma ρ → ℝ) (z_s dz_s : κ → ℝ)
    (a_sa da_sa : Sigma ρ → ℝ) (z_sa dz_sa : κ → ℝ) : Prop :=
  Matrix.fromBlocks (spodM1 (spodBasisMatrix T_bar U z_s))ᵀ
      (spodN (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s) *
        spodAmpBlockDiag a_s)
      ((spodAmpBlockDiag a_s)ᵀ *
        (spodN (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s))ᵀ)
      ((spodAmpBlockDiag a_s)ᵀ * (spodM2 (spodDerivBasisMatrix dT_bar U z_s))ᵀ *
        spodAmpBlockDiag a_s) *ᵥ Sum.elim da_sa dz_sa =
    -(spodFrtoAdjointMatrix (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s)
        (spodSecondDerivBasisMatrix ddT_bar U z_s) A B u a_s da_s dz_s *ᵥ Sum.elim a_sa z_sa) -
      Sum.elim
        ((spodBasisMatrix T_bar U z_s)ᵀ *ᵥ
          (Cᵀ *ᵥ (C *ᵥ (spodLift (spodBasisMatrix T_bar U z_s) a_s - q_d))))
        ((C * spodTensorContractMid
            (spodBasisDerivTensor (spodDerivBasisMatrix dT_bar U z_s)) a_s)ᵀ *ᵥ
          (C *ᵥ (spodLift (spodBasisMatrix T_bar U z_s) a_s - q_d)))

theorem isSpodFrtoAdjointODEAt_iff (q_d : m → ℝ) (u : n_c → ℝ)
    (a_s da_s : Sigma ρ → ℝ) (z_s dz_s : κ → ℝ)
    (a_sa da_sa : Sigma ρ → ℝ) (z_sa dz_sa : κ → ℝ) :
    IsSpodFrtoAdjointODEAt C T_bar dT_bar ddT_bar U A B q_d u a_s da_s z_s dz_s
        a_sa da_sa z_sa dz_sa ↔
      Matrix.fromBlocks (spodM1 (spodBasisMatrix T_bar U z_s))ᵀ
          (spodN (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s) *
            spodAmpBlockDiag a_s)
          ((spodAmpBlockDiag a_s)ᵀ *
            (spodN (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s))ᵀ)
          ((spodAmpBlockDiag a_s)ᵀ * (spodM2 (spodDerivBasisMatrix dT_bar U z_s))ᵀ *
            spodAmpBlockDiag a_s) *ᵥ Sum.elim da_sa dz_sa =
        -(spodFrtoAdjointMatrix (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s)
            (spodSecondDerivBasisMatrix ddT_bar U z_s) A B u a_s da_s dz_s *ᵥ Sum.elim a_sa z_sa) -
          Sum.elim
            ((spodBasisMatrix T_bar U z_s)ᵀ *ᵥ
              (Cᵀ *ᵥ (C *ᵥ (spodLift (spodBasisMatrix T_bar U z_s) a_s - q_d))))
            ((C * spodTensorContractMid
                (spodBasisDerivTensor (spodDerivBasisMatrix dT_bar U z_s)) a_s)ᵀ *ᵥ
              (C *ᵥ (spodLift (spodBasisMatrix T_bar U z_s) a_s - q_d))) := Iff.rfl

/-- Equivalence between `IsSpodFrtoAdjointODEAt` and `IsSpodFrtoAdjoint1At ∧ IsSpodFrtoAdjoint2At`.
-/
theorem isSpodFrtoAdjointODEAt_iff_components (q_d : m → ℝ) (u : n_c → ℝ)
    (a_s da_s : Sigma ρ → ℝ) (z_s dz_s : κ → ℝ)
    (a_sa da_sa : Sigma ρ → ℝ) (z_sa dz_sa : κ → ℝ) :
    IsSpodFrtoAdjointODEAt C T_bar dT_bar ddT_bar U A B q_d u a_s da_s z_s dz_s
        a_sa da_sa z_sa dz_sa ↔
      IsSpodFrtoAdjoint1At C T_bar dT_bar ddT_bar U A B q_d u a_s da_s z_s dz_s
          a_sa da_sa z_sa dz_sa ∧
        IsSpodFrtoAdjoint2At C T_bar dT_bar ddT_bar U A B q_d u a_s da_s z_s dz_s
          a_sa da_sa z_sa dz_sa := by
  rw [IsSpodFrtoAdjointODEAt, IsSpodFrtoAdjoint1At, IsSpodFrtoAdjoint2At, spodFrtoAdjoint1Lhs,
    spodFrtoAdjoint2Lhs, spodFrtoAdjointMatrix, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
  have h1 : (Sum.elim da_sa dz_sa) ∘ Sum.inl = da_sa := rfl
  have h2 : (Sum.elim da_sa dz_sa) ∘ Sum.inr = dz_sa := rfl
  have h3 : (Sum.elim a_sa z_sa) ∘ Sum.inl = a_sa := rfl
  have h4 : (Sum.elim a_sa z_sa) ∘ Sum.inr = z_sa := rfl
  rw [h1, h2, h3, h4]
  constructor
  · intro h
    refine ⟨funext fun i ↦ ?_, funext fun k ↦ ?_⟩
    · have hi := congrFun h (Sum.inl i); simp at hi ⊢; linarith
    · have hk := congrFun h (Sum.inr k); simp at hk ⊢; linarith
  · rintro ⟨ha1, ha2⟩; ext (i | k)
    · have hi := congrFun ha1 i; simp at hi ⊢; linarith
    · have hk := congrFun ha2 k; simp at hk ⊢; linarith

/-- Symmetric mass-matrix form of `IsSpodFrtoAdjointODEAt` via `M_{1,s}ᵀ = M_{1,s}` and
`M_{2,s}ᵀ = M_{2,s}`. -/
theorem isSpodFrtoAdjointODEAt_iff_spodMassMatrix (q_d : m → ℝ) (u : n_c → ℝ)
    (a_s da_s : Sigma ρ → ℝ) (z_s dz_s : κ → ℝ)
    (a_sa da_sa : Sigma ρ → ℝ) (z_sa dz_sa : κ → ℝ) :
    IsSpodFrtoAdjointODEAt C T_bar dT_bar ddT_bar U A B q_d u a_s da_s z_s dz_s
        a_sa da_sa z_sa dz_sa ↔
      spodMassMatrix (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s) a_s *ᵥ
          Sum.elim da_sa dz_sa =
        -(spodFrtoAdjointMatrix (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s)
            (spodSecondDerivBasisMatrix ddT_bar U z_s) A B u a_s da_s dz_s *ᵥ Sum.elim a_sa z_sa) -
          Sum.elim
            ((spodBasisMatrix T_bar U z_s)ᵀ *ᵥ
              (Cᵀ *ᵥ (C *ᵥ (spodLift (spodBasisMatrix T_bar U z_s) a_s - q_d))))
            ((C * spodTensorContractMid
                (spodBasisDerivTensor (spodDerivBasisMatrix dT_bar U z_s)) a_s)ᵀ *ᵥ
              (C *ᵥ (spodLift (spodBasisMatrix T_bar U z_s) a_s - q_d))) := by
  rw [IsSpodFrtoAdjointODEAt, spodMassMatrix_def, (spodM1_isSymm _).eq, (spodM2_isSymm _).eq]

/-- Trajectory solution predicate for the backward sPOD-G FRTO adjoint terminal-value problem on
`[0, t_f]`. -/
def IsSpodFrtoAdjointSol (q_d : ℝ → m → ℝ) (u : ℝ → n_c → ℝ) (t_f : ℝ)
    (a_s : ℝ → Sigma ρ → ℝ) (z_s : ℝ → κ → ℝ)
    (a_sa : ℝ → Sigma ρ → ℝ) (z_sa : ℝ → κ → ℝ) : Prop :=
  (∀ t ∈ Icc 0 t_f, DifferentiableAt ℝ a_sa t ∧ DifferentiableAt ℝ z_sa t ∧
      IsSpodFrtoAdjointODEAt C T_bar dT_bar ddT_bar U A B (q_d t) (u t)
        (a_s t) (deriv a_s t) (z_s t) (deriv z_s t)
        (a_sa t) (deriv a_sa t) (z_sa t) (deriv z_sa t)) ∧
    IsSpodFrtoAdjointTerminal T_bar dT_bar U (a_s t_f) (z_s t_f) (a_sa t_f) (z_sa t_f)

@[simp, grind =]
theorem isSpodFrtoAdjointSol_iff (q_d : ℝ → m → ℝ) (u : ℝ → n_c → ℝ) (t_f : ℝ)
    (a_s : ℝ → Sigma ρ → ℝ) (z_s : ℝ → κ → ℝ)
    (a_sa : ℝ → Sigma ρ → ℝ) (z_sa : ℝ → κ → ℝ) :
    IsSpodFrtoAdjointSol C T_bar dT_bar ddT_bar U A B q_d u t_f a_s z_s a_sa z_sa ↔
      (∀ t ∈ Icc 0 t_f, DifferentiableAt ℝ a_sa t ∧ DifferentiableAt ℝ z_sa t ∧
          IsSpodFrtoAdjointODEAt C T_bar dT_bar ddT_bar U A B (q_d t) (u t)
            (a_s t) (deriv a_s t) (z_s t) (deriv z_s t)
            (a_sa t) (deriv a_sa t) (z_sa t) (deriv z_sa t)) ∧
        IsSpodFrtoAdjointTerminal T_bar dT_bar U (a_s t_f) (z_s t_f) (a_sa t_f) (z_sa t_f) :=
  Iff.rfl

/-- Constructor for `IsSpodFrtoAdjointSol` from explicit `HasDerivAt` certificates. -/
theorem isSpodFrtoAdjointSol_of_hasDerivAt
    {C : Matrix p m ℝ} {T_bar dT_bar ddT_bar : κ → ℝ → Matrix m m ℝ}
    {U : ∀ k, Matrix m (ρ k) ℝ} {A : Matrix m m ℝ} {B : Matrix m n_c ℝ}
    {q_d : ℝ → m → ℝ} {u : ℝ → n_c → ℝ} {t_f : ℝ}
    {a_s a_sa : ℝ → Sigma ρ → ℝ} {z_s z_sa : ℝ → κ → ℝ}
    (da_s da_sa : ℝ → Sigma ρ → ℝ) (dz_s dz_sa : ℝ → κ → ℝ)
    (ha : ∀ t ∈ Icc 0 t_f, HasDerivAt a_s (da_s t) t)
    (hz : ∀ t ∈ Icc 0 t_f, HasDerivAt z_s (dz_s t) t)
    (hasa : ∀ t ∈ Icc 0 t_f, HasDerivAt a_sa (da_sa t) t)
    (hzsa : ∀ t ∈ Icc 0 t_f, HasDerivAt z_sa (dz_sa t) t)
    (hode : ∀ t ∈ Icc 0 t_f, IsSpodFrtoAdjointODEAt C T_bar dT_bar ddT_bar U A B (q_d t) (u t)
      (a_s t) (da_s t) (z_s t) (dz_s t) (a_sa t) (da_sa t) (z_sa t) (dz_sa t))
    (hterm : IsSpodFrtoAdjointTerminal T_bar dT_bar U (a_s t_f) (z_s t_f) (a_sa t_f) (z_sa t_f)) :
    IsSpodFrtoAdjointSol C T_bar dT_bar ddT_bar U A B q_d u t_f a_s z_s a_sa z_sa := by
  refine ⟨fun t ht ↦ ⟨(hasa t ht).differentiableAt, (hzsa t ht).differentiableAt, ?_⟩, hterm⟩
  rw [(ha t ht).deriv, (hz t ht).deriv, (hasa t ht).deriv, (hzsa t ht).deriv]; exact hode t ht

/-- Complete sPOD-Galerkin FRTO first-order necessary optimality system, bundling
`IsSpodGalerkinSol`, `IsSpodFrtoAdjointSol`, and vanishing `spodFrtoGrad` on `[0, t_f]`. -/
def IsSpodFrtoOptimality (q₀ : m → ℝ) (z₀ : κ → ℝ) (q_d : ℝ → m → ℝ) (μ t_f : ℝ)
    (a_s : ℝ → Sigma ρ → ℝ) (z_s : ℝ → κ → ℝ) (u : ℝ → n_c → ℝ)
    (a_sa : ℝ → Sigma ρ → ℝ) (z_sa : ℝ → κ → ℝ) : Prop :=
  IsSpodGalerkinSol T_bar dT_bar U A B q₀ z₀ u t_f a_s z_s ∧
    IsSpodFrtoAdjointSol C T_bar dT_bar ddT_bar U A B q_d u t_f a_s z_s a_sa z_sa ∧
    ∀ t ∈ Icc 0 t_f, spodFrtoGrad T_bar dT_bar U B μ a_s z_s u a_sa z_sa t = 0

@[simp, grind =]
theorem isSpodFrtoOptimality_iff (q₀ : m → ℝ) (z₀ : κ → ℝ) (q_d : ℝ → m → ℝ) (μ t_f : ℝ)
    (a_s : ℝ → Sigma ρ → ℝ) (z_s : ℝ → κ → ℝ) (u : ℝ → n_c → ℝ)
    (a_sa : ℝ → Sigma ρ → ℝ) (z_sa : ℝ → κ → ℝ) :
    IsSpodFrtoOptimality C T_bar dT_bar ddT_bar U A B q₀ z₀ q_d μ t_f a_s z_s u a_sa z_sa ↔
      IsSpodGalerkinSol T_bar dT_bar U A B q₀ z₀ u t_f a_s z_s ∧
        IsSpodFrtoAdjointSol C T_bar dT_bar ddT_bar U A B q_d u t_f a_s z_s a_sa z_sa ∧
        ∀ t ∈ Icc 0 t_f, spodFrtoGrad T_bar dT_bar U B μ a_s z_s u a_sa z_sa t = 0 :=
  Iff.rfl

/-- Single-frame (`[Subsingleton κ]`) isometric/orthonormal specialization of
`IsSpodFrtoOptimality` to the printed `a_s 0 = V_s(z_s 0)ᵀ q₀` initial condition. -/
theorem isSpodFrtoOptimality_iff_printed_init_of_subsingleton [DecidableEq m] [Subsingleton κ]
    (q₀ : m → ℝ) (z₀ : κ → ℝ) (q_d : ℝ → m → ℝ) (μ t_f : ℝ)
    (a_s : ℝ → Sigma ρ → ℝ) (z_s : ℝ → κ → ℝ) (u : ℝ → n_c → ℝ)
    (a_sa : ℝ → Sigma ρ → ℝ) (z_sa : ℝ → κ → ℝ)
    (hT : ∀ k, (T_bar k (z₀ k))ᵀ * T_bar k (z₀ k) = 1) (hU : ∀ k, (U k)ᵀ * U k = 1) :
    IsSpodFrtoOptimality C T_bar dT_bar ddT_bar U A B q₀ z₀ q_d μ t_f a_s z_s u a_sa z_sa ↔
      (∀ t ∈ Icc 0 t_f, DifferentiableAt ℝ a_s t ∧ DifferentiableAt ℝ z_s t ∧
          IsSpodGalerkinODEAt T_bar dT_bar U A B (u t) (a_s t) (deriv a_s t) (z_s t)
            (deriv z_s t)) ∧
        (a_s 0 = (spodBasisMatrix T_bar U (z_s 0))ᵀ *ᵥ q₀ ∧ z_s 0 = z₀) ∧
        IsSpodFrtoAdjointSol C T_bar dT_bar ddT_bar U A B q_d u t_f a_s z_s a_sa z_sa ∧
        ∀ t ∈ Icc 0 t_f, spodFrtoGrad T_bar dT_bar U B μ a_s z_s u a_sa z_sa t = 0 := by
  rw [IsSpodFrtoOptimality, isSpodGalerkinSol_iff,
    isSpodGalerkinInit_iff_eq_transpose_mulVec_of_subsingleton T_bar U q₀ z₀ (a_s 0) (z_s 0) hT hU]
  exact ⟨fun ⟨⟨hode, ha0, hz0⟩, hadj, hgrad⟩ ↦ ⟨hode, ⟨hz0 ▸ ha0, hz0⟩, hadj, hgrad⟩,
    fun ⟨hode, ⟨ha0, hz0⟩, hadj, hgrad⟩ ↦ ⟨⟨hode, hz0 ▸ ha0, hz0⟩, hadj, hgrad⟩⟩

end AdjointPredicates

end FrtoSystem

end Papers.arxiv_2412_18950
