module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Doehring, Michael
   Schlottke-Lakemper, Gregor J. Gassner, Manuel Torrilhon, "Multirate Time-Integration based on
   Dynamic ODE Partitioning through Adaptively Refined Meshes for Compressible Fluid Dynamics",
   arXiv:2403.05144, https://arxiv.org/abs/2403.05144v2, DOI:
   https://doi.org/10.1016/j.jcp.2024.113223. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta.KraaijevangerMonotonicity
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta.MultiratePartitionedRK

/-!
# Paired-Explicit Runge–Kutta Tableaus, DG CFL Scaling, and Second-Order Non-SSP Obstructions

Formalizes Sections 2.3, 3, 3.1, and 3.2 (preamble) of Daniel Doehring, Michael
Schlottke-Lakemper, Gregor J. Gassner, and Manuel Torrilhon, *Multirate Time-Integration based on
Dynamic ODE Partitioning through Adaptively Refined Meshes for Compressible Fluid Dynamics*
(`arXiv:2403.05144v2`, DOI `10.1016/j.jcp.2024.113223`) under standard Lean axioms:

1. **Internal consistency** (Section 2.3): equivalence with `HasStageOrder 1` plus shared nodes.
2. **DG local timescale & scaling** (Section 3): `dgLocalTimescale`, `IsCFLAdmissible`,
   `convectiveSpectralScale`, `diffusiveSpectralScale`, and the convection-dominance threshold.
3. **Two-column P-ERK & 2nd-order archetypes** (Sections 3.1–3.2): `perkTwoColTableau`,
   `perkTwoColFamily`, midpoint/Heun/Ralston weights & tableaus, P-series order 2, and
   Kraaijevanger non-SSP obstructions.

## Main declarations

- Internal consistency, Kronecker witness & Shu–Osher monotonicity:
  `isInternallyConsistent_iff_hasStageOrder_one`, `isInternallyConsistent_iff_of_isExplicit`,
  `paperStabFuncPRK_kronecker_discrepancy`, `shuOsherRK3Tableau_matrix_nonneg`,
  `shuOsherRK3Tableau_isAbsolutelyMonotonicAt_one`.
- DG CFL & spectral scaling: `dgLocalTimescale`, `dgLocalTimescale_pos`,
  `dgLocalTimescale_mono`, `dgLocalTimescale_mul_left`, `IsCFLAdmissible`,
  `convectiveSpectralScale`, `diffusiveSpectralScale`,
  `diffusiveSpectralScale_lt_convectiveSpectralScale_iff`.
- Two-column & 2nd-order P-ERK: `perkTwoColTableau`, `perkTwoColFamily`, `perk2MidpointTableau`,
  `perk2HeunTableau`, `perk2RalstonTableau`, `perk2MidpointTableau_isOrderTwo`,
  `perk2MidpointFamily_isPSeriesOrderTwo`, `perk2HeunFamily_isPSeriesOrderTwo`,
  `perk2RalstonFamily_isPSeriesOrderTwo`, `perk2MidpointTableau_not_exists_isAbsolutelyMonotonicAt`,
  `perk2MidpointTableau_nonautonomous_interval_violation`.

## Source correspondence

- `\label{eq:StabFuncPRK}` (Section 2.2): `paperStabFuncPRK_kronecker_discrepancy` (witnessing
  the `Z^{(r)} ⊗ I` vs. `I_S ⊗ Z^{(r)}` Kronecker ordering alongside `kroneckerStabilityMatrix`
  and `kroneckerPencil_eq_mul` in `MultiratePartitionedRK`).
- `\label{eq:InternalConsistency}` (Section 2.3): `isInternallyConsistent_iff_hasStageOrder_one`,
  `isInternallyConsistent_iff_of_isExplicit`.
- `\label{sec:PERK}`,
  `\label{eq:Convection_Diffusion_Scaling}`: `dgLocalTimescale`, `IsCFLAdmissible`,
  `diffusiveSpectralScale_lt_convectiveSpectralScale_iff`.
- `\label{sec:PERK_Intro}`, `\label{subsec:NonlinearStabPERK}`: `perkTwoColFamily`,
  `perk2MidpointTableau`, `perk2HeunTableau`, `perk2RalstonTableau`,
  `perk2MidpointFamily_isPSeriesOrderTwo`,
  `perk2MidpointTableau_not_exists_isAbsolutelyMonotonicAt`.

## Formalization notes

In Section 2.2 of `arXiv:2403.05144v2`, `\label{eq:StabFuncPRK}` (`article.tex:559`) prints
`Z^{(r)} \otimes I` instead of `I_S \otimes Z^{(r)}` inside `P(Z)`. `kroneckerStabilityMatrix` and
`kroneckerPencil_eq_mul` in `MultiratePartitionedRK` use `(1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ Z r`,
and `paperStabFuncPRK_kronecker_discrepancy` exhibits an explicit `R = 1, S = N = 2` witness
where the literal `Z ⊗ₖ I_N` factors disagree (`4 ≠ 5` at entry `(1, 1)`).
-/

public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2403_05144

open ButcherTableau NumericalAnalysis.RungeKutta MultirateButcherTableau
open PaperLib.NumericalAnalysis.RungeKutta

/-! ### 1. Internal Consistency, Kronecker Witness, and Shu–Osher Absolute Monotonicity -/

section InternalConsistency
variable {R s : ℕ}
private lemma isNodeConsistent_iff_hasStageOrder_one (T : ButcherTableau s) :
    T.IsNodeConsistent ↔ T.HasStageOrder 1 := by
  rw [ButcherTableau.isNodeConsistent_iff, ButcherTableau.hasStageOrder_iff]
  refine ⟨fun h i k hk1 hk ↦ ?_, fun h i ↦ by simpa using (h i 1 le_rfl le_rfl).symm⟩
  have hk_eq : k = 1 := by omega
  subst hk_eq; simpa using (h i).symm
/-- Internal consistency of a partitioned Butcher tableau holds iff every component tableau has
stage order `1` (`C(1)`) and all components share abscissae. -/
theorem isInternallyConsistent_iff_hasStageOrder_one (P : MultirateButcherTableau R s) :
    P.IsInternallyConsistent ↔ (∀ r, (P.tableau r).HasStageOrder 1) ∧ P.HasSharedNodes :=
  MultirateButcherTableau.isInternallyConsistent_iff.trans <|
    and_congr_left' (forall_congr' fun r ↦ isNodeConsistent_iff_hasStageOrder_one (P.tableau r))
/-- For an explicit partitioned Butcher tableau, internal consistency holds iff all components
share abscissae and every strict lower-triangular stage row sum equals `nodes i`. -/
theorem isInternallyConsistent_iff_of_isExplicit {P : MultirateButcherTableau R s}
    (hP : P.IsExplicit) : P.IsInternallyConsistent ↔ P.HasSharedNodes ∧ ∀ r (i : Fin s),
      (∑ j ∈ Finset.univ.filter (· < i), (P.tableau r).matrix i j) = (P.tableau r).nodes i := by
  rw [MultirateButcherTableau.isInternallyConsistent_iff, and_comm]
  refine and_congr_right' (forall_congr' fun r ↦ ?_)
  rw [ButcherTableau.isNodeConsistent_iff]; refine forall_congr' fun i ↦ ?_
  have hsum : (∑ j : Fin s, (P.tableau r).matrix i j) =
      ∑ j ∈ Finset.univ.filter (· < i), (P.tableau r).matrix i j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i), Finset.sum_eq_zero fun j hj ↦
      ButcherTableau.isExplicit_iff.mp (hP r) i j (not_lt.mp (Finset.mem_filter.mp hj).2), add_zero]
  rw [hsum, eq_comm]
/-- **Kronecker Factor Ordering Discrepancy Witness (`\label{eq:StabFuncPRK}`, line 559)**:
with $R = 1, S = N = 2$, explicit midpoint `A = ![![0, 0], ![1/2, 0]]`, `b = ![0, 1]`, and
$Z = \mathrm{diag}(1, 2)$, substituting the literal printed factors `Z ⊗ₖ I_2` into
`\label{eq:StabFuncPRK}` yields `(1, 1)` entry `4`, whereas the repaired Hundsdorfer–Steininger
formula `P.kroneckerStabilityMatrix` (`I_2 ⊗ₖ Z`) yields `5`. -/
theorem paperStabFuncPRK_kronecker_discrepancy :
    let T : ButcherTableau 2 :=
      ⟨Matrix.of ![![0, 0], ![1 / 2, 0]], ![0, 1], ![0, 1 / 2]⟩
    let P : MultirateButcherTableau 1 2 := ⟨fun _ ↦ T⟩
    let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let pencilLit : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      1 - (T.matrix ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        (Z ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))
    let stabLit : Matrix (Fin 2) (Fin 2) ℝ :=
      1 + ((kroneckerColId T.weights 2)ᵀ * (Z ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) *
        pencilLit⁻¹ * kroneckerColId 1 2
    IsUnit pencilLit.det ∧ stabLit 1 1 = 4 ∧
      P.kroneckerStabilityMatrix (fun _ ↦ Z) 1 1 = 5 ∧
      stabLit ≠ P.kroneckerStabilityMatrix (fun _ ↦ Z) := by
  classical
  dsimp only
  let T : ButcherTableau 2 := ⟨Matrix.of ![![0, 0], ![1 / 2, 0]], ![0, 1], ![0, 1 / 2]⟩
  let P : MultirateButcherTableau 1 2 := ⟨fun _ ↦ T⟩
  let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let pencilLit : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    1 - (T.matrix ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
      (Z ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))
  let stabLit : Matrix (Fin 2) (Fin 2) ℝ :=
    1 + ((kroneckerColId T.weights 2)ᵀ * (Z ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) *
      pencilLit⁻¹ * kroneckerColId 1 2
  have hpenLit_apply : ∀ p q : Fin 2 × Fin 2, pencilLit p q =
      (if p = q then (1 : ℝ) else 0) -
        (T.matrix * Z) p.1 q.1 * (if p.2 = q.2 then (1 : ℝ) else 0) := by
    intro p q
    have hm : ((T.matrix ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        (Z ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) =
        (T.matrix * Z) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    simp only [pencilLit, Matrix.sub_apply, Matrix.one_apply, hm]
    rfl
  have hTZ : ∀ i j : Fin 2, (T.matrix * Z) i j = if i = 1 ∧ j = 0 then 1 / 2 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;>
      norm_num [T, Z, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
  have hdetLit : pencilLit.det = 1 := by
    let e : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
    let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.reindex e e pencilLit
    have he0 : e.symm 0 = (0, 0) := by decide
    have he1 : e.symm 1 = (0, 1) := by decide
    have he2 : e.symm 2 = (1, 0) := by decide
    have he3 : e.symm 3 = (1, 1) := by decide
    have hlt : M.IsLowerTriangular := fun a b hab ↦ by
      have hab' : a < b := hab
      change pencilLit (e.symm a) (e.symm b) = 0
      rw [hpenLit_apply, hTZ]
      fin_cases a <;> fin_cases b <;>
        simp_all [show ¬ ((3 : Fin 4) < 1) by decide]
    have hdiag : ∀ a : Fin 4, M a a = 1 := fun a ↦ by
      change pencilLit (e.symm a) (e.symm a) = 1
      rw [hpenLit_apply, hTZ]
      fin_cases a <;> simp [he0, he1, he2, he3]
    rw [← Matrix.det_reindex_self e pencilLit]; change M.det = 1
    rw [Matrix.det_of_isLowerTriangular M hlt]
    exact Finset.prod_eq_one fun a _ ↦ hdiag a
  have huLit : IsUnit pencilLit.det := hdetLit.symm ▸ isUnit_one
  have hlit_val : stabLit 1 1 = 4 := by
    let w : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.2 = 1 then (if p.1 = 0 then 1 else 3 / 2) else 0
    have hmul : pencilLit *ᵥ w = (kroneckerColId (1 : Fin 2 → ℝ) 2).col 1 := by
      ext ⟨i, m⟩
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.col_apply,
        kroneckerColId_apply, Pi.one_apply, one_mul, Matrix.one_apply, hpenLit_apply, hTZ]
      fin_cases i <;> fin_cases m <;> norm_num [w, Fin.sum_univ_two]
    have hinv_col : pencilLit⁻¹ *ᵥ (kroneckerColId (1 : Fin 2 → ℝ) 2).col 1 = w := by
      rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ huLit, Matrix.one_mulVec]
    have hrow : ∀ p : Fin 2 × Fin 2,
        ((kroneckerColId T.weights 2)ᵀ * (Z ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) 1 p =
          if p = (1, 1) then 2 else 0 := by
      intro ⟨j, n⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.transpose_apply,
        kroneckerColId_apply, Matrix.kronecker_apply, Matrix.one_apply, T, Z, Matrix.diagonal]
      fin_cases j <;> fin_cases n <;> norm_num [Fin.sum_univ_two]
    have hprod : (((kroneckerColId T.weights 2)ᵀ * (Z ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) *
        (pencilLit⁻¹ * kroneckerColId (1 : Fin 2 → ℝ) 2)) 1 1 = 3 := by
      rw [Matrix.mul_apply]
      have hcol_mul : ∀ p : Fin 2 × Fin 2,
          (pencilLit⁻¹ * kroneckerColId (1 : Fin 2 → ℝ) 2) p 1 = w p := fun p ↦ by
        change (pencilLit⁻¹ *ᵥ (kroneckerColId (1 : Fin 2 → ℝ) 2).col 1) p = w p
        rw [hinv_col]
      simp_rw [hcol_mul, hrow]
      rw [Finset.sum_eq_single (1, 1)]
      · norm_num [w]
      · intro p _ hp; simp [hp]
      · intro h; exact (h (Finset.mem_univ _)).elim
    dsimp only [stabLit]
    rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_assoc, hprod]; norm_num
  have hrep_val : P.kroneckerStabilityMatrix (fun _ ↦ Z) 1 1 = 5 := by
    have hPexp : P.IsExplicit := fun _ i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [P, T]
    have hmask : (fun r : Fin 1 ↦ (1 : ℝ) • (maskMatrix (fun _ : Fin 2 ↦ (0 : Fin 1)) r * Z)) =
        fun _ ↦ Z := by
      ext r i j; fin_cases r; fin_cases i <;> fin_cases j <;>
        simp [maskMatrix_apply, Matrix.mul_apply, Z, Matrix.diagonal]
    have hstep := kroneckerStabilityMatrix_mulVec_eq_explicitStep hPexp
      (fun _ : Fin 2 ↦ (0 : Fin 1)) Z 1 (Pi.single 1 1)
    rw [hmask] at hstep
    have hlhs : (P.kroneckerStabilityMatrix (fun _ ↦ Z) *ᵥ Pi.single 1 1) 1 =
        P.kroneckerStabilityMatrix (fun _ ↦ Z) 1 1 := by
      simp [Matrix.mulVec, dotProduct]
    have hrhs := congrArg (fun f ↦ f 1) hstep
    rw [hlhs] at hrhs
    let e := partitionEquiv (fun _ : Fin 2 ↦ (0 : Fin 1))
    let F := fun (_ : ℝ) v ↦ e (Z *ᵥ e.symm v)
    let st := MultirateButcherTableau.explicitStagesNonauto P F 0 1 (e (Pi.single 1 1))
    have hst00 : st 0 0 ⟨0, rfl⟩ = 0 := by
      change MultirateButcherTableau.explicitStagesNonauto P F 0 1 (e (Pi.single 1 1)) 0 0
          ⟨0, rfl⟩ = 0
      rw [MultirateButcherTableau.explicitStagesNonauto_apply]
      simp [e, partitionEquiv_apply]
    have hst01 : st 0 0 ⟨1, rfl⟩ = 1 := by
      change MultirateButcherTableau.explicitStagesNonauto P F 0 1 (e (Pi.single 1 1)) 0 0
          ⟨1, rfl⟩ = 1
      rw [MultirateButcherTableau.explicitStagesNonauto_apply]
      simp [e, partitionEquiv_apply]
    have hF0 : ∀ t (m : Fin 2), F t (st 0) 0 ⟨m, rfl⟩ = if m = 1 then 2 else 0 := by
      intro t m
      change (Z *ᵥ e.symm (st 0)) m = if m = 1 then 2 else 0
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hs0 : e.symm (st 0) 0 = 0 := hst00
      have hs1 : e.symm (st 0) 1 = 1 := hst01
      rw [hs0, hs1]
      fin_cases m <;> norm_num [Z, Matrix.diagonal]
    have hst10 : st 1 0 ⟨0, rfl⟩ = 0 := by
      change MultirateButcherTableau.explicitStagesNonauto P F 0 1 (e (Pi.single 1 1)) 1 0
          ⟨0, rfl⟩ = 0
      rw [MultirateButcherTableau.explicitStagesNonauto_apply, Fin.sum_univ_two]
      have h0 : (P.tableau 0).matrix 1 0 = 1 / 2 := by norm_num [P, T]
      have hc0 : (P.tableau 0).nodes 0 = 0 := by norm_num [P, T]
      have hst0_ref : P.explicitStagesNonauto F 0 1 (e (Pi.single 1 1)) 0 = st 0 := rfl
      have he0 : e (Pi.single 1 1) 0 ⟨0, rfl⟩ = 0 := by simp [e, partitionEquiv_apply]
      have hf0 : F (0 + 1 * 0) (st 0) 0 ⟨0, rfl⟩ = 0 := by simpa using hF0 0 0
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Nat.lt_add_one, ↓reduceIte,
        lt_self_iff_false, h0, hc0, hst0_ref, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        add_zero, he0, hf0]
      norm_num
    have hst11 : st 1 0 ⟨1, rfl⟩ = 2 := by
      change MultirateButcherTableau.explicitStagesNonauto P F 0 1 (e (Pi.single 1 1)) 1 0
          ⟨1, rfl⟩ = 2
      rw [MultirateButcherTableau.explicitStagesNonauto_apply, Fin.sum_univ_two]
      have hT10 : (P.tableau 0).matrix 1 0 = 1 / 2 := by norm_num [P, T]
      have hc0 : (P.tableau 0).nodes 0 = 0 := by norm_num [P, T]
      have hst0_ref : P.explicitStagesNonauto F 0 1 (e (Pi.single 1 1)) 0 = st 0 := rfl
      have he1 : e (Pi.single 1 1) 0 ⟨1, rfl⟩ = 1 := by simp [e, partitionEquiv_apply]
      have hf1 : F (0 + 1 * 0) (st 0) 0 ⟨1, rfl⟩ = 2 := hF0 (0 + 1 * 0) 1
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Nat.lt_add_one, ↓reduceIte,
        lt_self_iff_false, hT10, hc0, hst0_ref, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        add_zero, he1, hf1]
      norm_num
    have hF1 : F (0 + 1 * T.nodes 1) (st 1) 0 ⟨1, rfl⟩ = 4 := by
      change (Z *ᵥ e.symm (st 1)) 1 = 4
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hs0 : e.symm (st 1) 0 = 0 := hst10
      have hs1 : e.symm (st 1) 1 = 2 := hst11
      rw [hs0, hs1]; norm_num [Z, Matrix.diagonal]
    rw [hrhs]
    change e.symm (P.explicitStepNonauto F 0 1 (e (Pi.single 1 1))) 1 = 5
    rw [partitionEquiv_symm_apply, MultirateButcherTableau.explicitStepNonauto_apply,
      MultirateButcherTableau.stageOutNonauto_apply, Fin.sum_univ_two]
    have hw0 : (P.tableau 0).weights 0 = 0 := rfl
    have hw1 : (P.tableau 0).weights 1 = 1 := rfl
    have hst1_ref : P.explicitStagesNonauto F 0 1 (e (Pi.single 1 1)) 1 = st 1 := rfl
    have htn1 : (P.tableau 0).nodes 1 = T.nodes 1 := rfl
    have he1 : e (Pi.single 1 1) 0 ⟨1, rfl⟩ = 1 := by simp [e, partitionEquiv_apply]
    change (e (Pi.single 1 1) 0 + 1 • ((P.tableau 0).weights 0 •
        F (0 + 1 * (P.tableau 0).nodes 0) (P.explicitStagesNonauto F 0 1 (e (Pi.single 1 1)) 0) 0 +
      (P.tableau 0).weights 1 •
        F (0 + 1 * (P.tableau 0).nodes 1) (P.explicitStagesNonauto F 0 1 (e (Pi.single 1 1)) 1) 0))
      ⟨1, rfl⟩ = 5
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw0, hw1, hst1_ref, htn1, he1, hF1]
    norm_num
  refine ⟨huLit, hlit_val, hrep_val, fun hEq ↦ ?_⟩
  have h11 : stabLit 1 1 = P.kroneckerStabilityMatrix (fun _ ↦ Z) 1 1 :=
    congrFun (congrFun hEq 1) 1
  rw [hlit_val, hrep_val] at h11; norm_num at h11
end InternalConsistency

section ShuOsherMonotonicity
/-- Every matrix entry of `shuOsherRK3Tableau` is non-negative. -/
theorem shuOsherRK3Tableau_matrix_nonneg (i j : Fin 3) : 0 ≤ shuOsherRK3Tableau.matrix i j := by
  fin_cases i <;> fin_cases j <;> norm_num [shuOsherRK3Tableau_def]
/-- `shuOsherRK3Tableau` is Kraaijevanger algebraically absolutely monotonic (including
`0 ≤ r` and internal-stage non-negativity `(I + r A)⁻¹ 1 ≥ 0`) at its optimal SSP radius `r = 1`. -/
theorem shuOsherRK3Tableau_isAbsolutelyMonotonicAt_one :
    IsKraaijevangerAbsolutelyMonotonicAt shuOsherRK3Tableau 1 :=
  shuOsherRK3Tableau_isKraaijevangerAbsolutelyMonotonicAt_one
end ShuOsherMonotonicity

/-! ### 2. DG Local Timescale, CFL Constraint, and Convective vs. Diffusive Scaling -/

section DGLocalTimescaleAndScaling
/-- Minimum directional DG local timescale
$\beta = \min_{i = 1, \dots, d} \frac{h_i}{(k + 1) \rho_i}$ across `d` spatial dimensions
(`[NeZero d]`), polynomial degree `k`, grid widths `h`, and Jacobian spectral radii `ρ`. -/
noncomputable def dgLocalTimescale {d : ℕ} [NeZero d] (k : ℕ) (h ρ : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ h i / ((k + 1 : ℝ) * ρ i)
theorem dgLocalTimescale_def {d : ℕ} [NeZero d] (k : ℕ) (h ρ : Fin d → ℝ) :
    dgLocalTimescale k h ρ =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ h i / ((k + 1 : ℝ) * ρ i) := by rfl
/-- Strict positivity of `dgLocalTimescale` when `0 < h i` and `0 < ρ i` for all `i`. -/
theorem dgLocalTimescale_pos {d : ℕ} [NeZero d] (k : ℕ) {h ρ : Fin d → ℝ}
    (hh : ∀ i, 0 < h i) (hρ : ∀ i, 0 < ρ i) : 0 < dgLocalTimescale k h ρ := by
  rw [dgLocalTimescale_def, Finset.lt_inf'_iff]
  exact fun i _ ↦ div_pos (hh i) (mul_pos (by positivity) (hρ i))
/-- Componentwise upper bound `dgLocalTimescale k h ρ ≤ h i / ((k + 1) * ρ i)`. -/
theorem dgLocalTimescale_le {d : ℕ} [NeZero d] (k : ℕ) (h ρ : Fin d → ℝ) (i : Fin d) :
    dgLocalTimescale k h ρ ≤ h i / ((k + 1 : ℝ) * ρ i) := Finset.inf'_le _ (Finset.mem_univ i)
/-- Monotonicity of `dgLocalTimescale` in the grid sizes `h` when `0 < ρ i` for all `i`. -/
theorem dgLocalTimescale_mono {d : ℕ} [NeZero d] (k : ℕ) {h₁ h₂ ρ : Fin d → ℝ}
    (hh : ∀ i, h₁ i ≤ h₂ i) (hρ : ∀ i, 0 < ρ i) :
    dgLocalTimescale k h₁ ρ ≤ dgLocalTimescale k h₂ ρ := by
  rw [dgLocalTimescale_def, dgLocalTimescale_def, Finset.le_inf'_iff]
  exact fun i _ ↦ (Finset.inf'_le _ (Finset.mem_univ i)).trans
    (div_le_div_of_nonneg_right (hh i) (mul_pos (by positivity) (hρ i)).le)
/-- Positive homogeneous grid-size scaling: scaling every `h i` by `α ≥ 0` scales
`dgLocalTimescale` by `α`. -/
theorem dgLocalTimescale_mul_left {d : ℕ} [NeZero d] (k : ℕ) (h ρ : Fin d → ℝ) {α : ℝ}
    (hα : 0 ≤ α) : dgLocalTimescale k (fun i ↦ α * h i) ρ = α * dgLocalTimescale k h ρ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i : Fin d ↦ h i / ((k + 1 : ℝ) * ρ i))
    rw [show dgLocalTimescale k h ρ = h j / ((k + 1 : ℝ) * ρ j) from hj]
    exact (dgLocalTimescale_le k (fun i ↦ α * h i) ρ j).trans_eq (mul_div_assoc _ _ _)
  · rw [dgLocalTimescale_def, dgLocalTimescale_def, Finset.le_inf'_iff]
    exact fun i _ ↦ (mul_le_mul_of_nonneg_left (dgLocalTimescale_le k h ρ i) hα).trans_eq
      (mul_div_assoc _ _ _).symm
/-- Dyadic refinement scaling: halving all directional grid sizes halves `dgLocalTimescale`. -/
theorem dgLocalTimescale_half_mul {d : ℕ} [NeZero d] (k : ℕ) (h ρ : Fin d → ℝ) :
    dgLocalTimescale k (fun i ↦ (1 / 2 : ℝ) * h i) ρ = (1 / 2 : ℝ) * dgLocalTimescale k h ρ :=
  dgLocalTimescale_mul_left k h ρ (by positivity)
/-- Explicit time-integration CFL admissibility `0 ≤ Δt ∧ Δt ≤ cfl * β`. -/
def IsCFLAdmissible (Δt cfl β : ℝ) : Prop := 0 ≤ Δt ∧ Δt ≤ cfl * β
theorem isCFLAdmissible_def (Δt cfl β : ℝ) :
    IsCFLAdmissible Δt cfl β = (0 ≤ Δt ∧ Δt ≤ cfl * β) := by rfl
@[grind =] theorem isCFLAdmissible_iff {Δt cfl β : ℝ} :
    IsCFLAdmissible Δt cfl β ↔ 0 ≤ Δt ∧ Δt ≤ cfl * β := Iff.rfl
/-- Characteristic convective Jacobian spectral scale `|a| / h`. -/
noncomputable def convectiveSpectralScale (a h : ℝ) : ℝ := |a| / h
theorem convectiveSpectralScale_def (a h : ℝ) : convectiveSpectralScale a h = |a| / h := by rfl
@[simp, grind =] theorem convectiveSpectralScale_apply (a h : ℝ) :
    convectiveSpectralScale a h = |a| / h := by rfl
/-- Characteristic diffusive Jacobian spectral scale `|dcoeff| / h ^ 2`. -/
noncomputable def diffusiveSpectralScale (dcoeff h : ℝ) : ℝ := |dcoeff| / h ^ 2
theorem diffusiveSpectralScale_def (dcoeff h : ℝ) :
    diffusiveSpectralScale dcoeff h = |dcoeff| / h ^ 2 := by rfl
@[simp, grind =] theorem diffusiveSpectralScale_apply (dcoeff h : ℝ) :
    diffusiveSpectralScale dcoeff h = |dcoeff| / h ^ 2 := by rfl
/-- Refining `h` to `h / α` (`α > 0`, `h ≠ 0`) scales `convectiveSpectralScale` by `α`. -/
theorem convectiveSpectralScale_div_right (a : ℝ) {h α : ℝ} (hα : 0 < α) (hh : h ≠ 0) :
    convectiveSpectralScale a (h / α) = α * convectiveSpectralScale a h := by
  simp only [convectiveSpectralScale_apply]; have := hα.ne'; field_simp
/-- Refining `h` to `h / α` (`α > 0`, `h ≠ 0`) scales `diffusiveSpectralScale` by `α ^ 2`. -/
theorem diffusiveSpectralScale_div_right (dcoeff : ℝ) {h α : ℝ} (hα : 0 < α) (hh : h ≠ 0) :
    diffusiveSpectralScale dcoeff (h / α) = α ^ 2 * diffusiveSpectralScale dcoeff h := by
  simp only [diffusiveSpectralScale_apply]; have := hα.ne'; field_simp
/-- Exact cell-width threshold for convective dominance over diffusion (`a ≠ 0`, `0 < h`):
`|dcoeff| / h ^ 2 < |a| / h ↔ |dcoeff| / |a| < h`. -/
theorem diffusiveSpectralScale_lt_convectiveSpectralScale_iff {a dcoeff h : ℝ}
    (ha : a ≠ 0) (hh : 0 < h) :
    diffusiveSpectralScale dcoeff h < convectiveSpectralScale a h ↔ |dcoeff| / |a| < h := by
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  simp only [diffusiveSpectralScale_apply, convectiveSpectralScale_apply]
  rw [div_lt_div_iff₀ (sq_pos_of_pos hh) hh, div_lt_iff₀ ha_pos, sq]
  exact ⟨fun hlt ↦ lt_of_mul_lt_mul_right (hlt.trans_eq (by ring)) hh.le,
    fun hlt ↦ (mul_lt_mul_of_pos_right hlt hh).trans_eq (by ring)⟩
end DGLocalTimescaleAndScaling

/-! ### 3. Sparse Two-Column P-ERK Tableaus, Base Archetypes, and Kraaijevanger Non-SSP -/

section PERKTwoColTableaus
/-- Sparse two-column Paired-Explicit Runge–Kutta Butcher tableau (`s` stages, abscissae `c`,
weights `b`, subdiagonal entries `aSub`): row `0` is `0`; row `1` has `(1, 0) = c 1`; row `i`
(`2 ≤ i.1`) has `(i, 0) = c i - aSub i` and `(i, i - 1) = aSub i` (`0` elsewhere). -/
@[expose] def perkTwoColTableau (s : ℕ) (c b aSub : Fin s → ℝ) : ButcherTableau s where
  matrix := Matrix.of fun i j ↦
    if i.1 = 0 then 0 else if i.1 = 1 then (if j.1 = 0 then c i else 0)
    else if j.1 = 0 then c i - aSub i else if j.1 + 1 = i.1 then aSub i else 0
  weights := b
  nodes := c
theorem perkTwoColTableau_def (s : ℕ) (c b aSub : Fin s → ℝ) :
    perkTwoColTableau s c b aSub = ⟨Matrix.of fun i j ↦
      if i.1 = 0 then 0 else if i.1 = 1 then (if j.1 = 0 then c i else 0)
      else if j.1 = 0 then c i - aSub i else if j.1 + 1 = i.1 then aSub i else 0, b, c⟩ := by rfl
@[simp, grind =] theorem perkTwoColTableau_weights (s : ℕ) (c b aSub : Fin s → ℝ) :
    (perkTwoColTableau s c b aSub).weights = b := by rfl
@[simp, grind =] theorem perkTwoColTableau_nodes (s : ℕ) (c b aSub : Fin s → ℝ) :
    (perkTwoColTableau s c b aSub).nodes = c := by rfl
theorem perkTwoColTableau_matrix_apply (s : ℕ) (c b aSub : Fin s → ℝ) (i j : Fin s) :
    (perkTwoColTableau s c b aSub).matrix i j =
      if i.1 = 0 then 0 else if i.1 = 1 then (if j.1 = 0 then c i else 0)
      else if j.1 = 0 then c i - aSub i else if j.1 + 1 = i.1 then aSub i else 0 := by rfl
/-- Every `perkTwoColTableau` is explicit (strictly lower triangular). -/
theorem perkTwoColTableau_isExplicit (s : ℕ) (c b aSub : Fin s → ℝ) :
    (perkTwoColTableau s c b aSub).IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]; intro i j hij
  rw [perkTwoColTableau_matrix_apply]
  by_cases hi0 : i.1 = 0; · simp [hi0]
  by_cases hi1 : i.1 = 1
  · have hj0 : j.1 ≠ 0 := by omega
    simp [hi1, hj0]
  · have hj0 : j.1 ≠ 0 := by omega
    have hj1 : j.1 + 1 ≠ i.1 := by omega
    simp [hi0, hi1, hj0, hj1]

private lemma sum_pair_fin {K : Type*} [AddCommMonoid K] {s : ℕ} {j₀ j₁ : Fin s} (hne : j₀ ≠ j₁)
    (g : Fin s → K) (hzero : ∀ j, j ≠ j₀ → j ≠ j₁ → g j = 0) :
    (∑ j : Fin s, g j) = g j₀ + g j₁ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₁⟩),
    Finset.sum_eq_zero fun j hj ↦ hzero j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      (Finset.mem_erase.mp hj).1, add_zero]

private lemma perkTwoColTableau_row_sum {s : ℕ} (c b aSub : Fin s → ℝ) (i : Fin s) :
    (∑ j : Fin s, (perkTwoColTableau s c b aSub).matrix i j) = if i.1 = 0 then 0 else c i := by
  rcases s with _ | s'; · exact Fin.elim0 i
  by_cases hi0 : i.1 = 0; · simp [perkTwoColTableau_matrix_apply, hi0]
  by_cases hi1 : i.1 = 1
  · rw [Finset.sum_eq_single (0 : Fin (s' + 1))]
    · simp [perkTwoColTableau_matrix_apply, hi1]
    · intro j _ hj0
      have hv0 : j.1 ≠ 0 := Fin.val_ne_of_ne hj0
      simp [perkTwoColTableau_matrix_apply, hi1, hv0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · let j0 : Fin (s' + 1) := 0; let j1 : Fin (s' + 1) := ⟨i.1 - 1, by omega⟩
    have hj01 : j0 ≠ j1 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [j0, j1] at hv; omega
    rw [sum_pair_fin hj01 _ fun j h0 h1 ↦ by
      have hv0 : j.1 ≠ 0 := Fin.val_ne_of_ne h0
      have hv1 : j.1 + 1 ≠ i.1 := fun h ↦ h1 (Fin.ext (by dsimp [j1]; omega))
      simp [perkTwoColTableau_matrix_apply, hi0, hi1, hv0, hv1]]
    have hv1 : j1.1 ≠ 0 := by dsimp [j1]; omega
    have hv2 : j1.1 + 1 = i.1 := by dsimp [j1]; omega
    simp [perkTwoColTableau_matrix_apply, hi0, hi1, j0, hv1, hv2]

/-- `perkTwoColTableau s c b aSub` is node-consistent iff `s = 0` or `c ⟨0, _⟩ = 0`. -/
theorem perkTwoColTableau_isNodeConsistent_iff (s : ℕ) (c b aSub : Fin s → ℝ) :
    (perkTwoColTableau s c b aSub).IsNodeConsistent ↔
      s = 0 ∨ ∃ hs : 0 < s, c ⟨0, hs⟩ = 0 := by
  rw [ButcherTableau.isNodeConsistent_iff]
  rcases Nat.eq_zero_or_pos s with rfl | hs; · simp
  simp only [hs.ne', false_or]
  refine ⟨fun h ↦ ⟨hs, by simpa [perkTwoColTableau_row_sum] using h ⟨0, hs⟩⟩, fun ⟨_, hc0⟩ i ↦ ?_⟩
  rw [perkTwoColTableau_nodes, perkTwoColTableau_row_sum]
  by_cases hi0 : i.1 = 0
  · rw [show i = ⟨0, hs⟩ from Fin.ext hi0]; simp [hc0]
  · simp [hi0]
/-- When `c 0 = 0` (`[NeZero s]`), `perkTwoColTableau s c b aSub` is node-consistent. -/
theorem perkTwoColTableau_isNodeConsistent {s : ℕ} [NeZero s] {c : Fin s → ℝ}
    (hc0 : c 0 = 0) (b aSub : Fin s → ℝ) :
    (perkTwoColTableau s c b aSub).IsNodeConsistent :=
  (perkTwoColTableau_isNodeConsistent_iff s c b aSub).mpr (Or.inr ⟨NeZero.pos s, hc0⟩)
/-- Bounded two-entry row sparsity: every row of `perkTwoColTableau` has at most `2` non-zero
entries, bounding per-stage storage and evaluation cost. -/
theorem perkTwoColTableau_card_nonzero_le_two (s : ℕ) (c b aSub : Fin s → ℝ) (i : Fin s) :
    (Finset.univ.filter fun j : Fin s ↦ (perkTwoColTableau s c b aSub).matrix i j ≠ 0).card ≤
      2 := by
  rcases s with _ | s'; · exact Fin.elim0 i
  let j0 : Fin (s' + 1) := 0; let j1 : Fin (s' + 1) := ⟨i.1 - 1, by omega⟩
  refine (Finset.card_le_card (t := {j0, j1}) fun j hj ↦ ?_).trans Finset.card_le_two
  have hne := (Finset.mem_filter.mp hj).2; rw [perkTwoColTableau_matrix_apply] at hne
  rw [Finset.mem_insert, Finset.mem_singleton]
  by_cases hj0 : j.1 = 0; · exact Or.inl (Fin.ext hj0)
  by_cases hj1 : j.1 + 1 = i.1; · exact Or.inr (Fin.ext (by dsimp [j1]; omega))
  exfalso; apply hne
  by_cases hi0 : i.1 = 0; · simp [hi0]
  by_cases hi1 : i.1 = 1; · simp [hi1, hj0]
  simp [hi0, hi1, hj0, hj1]
/-- `R`-component Paired-Explicit Runge–Kutta family sharing abscissae `c` and weights `b`, with
partition-dependent subdiagonal entries `aSub r`. -/
@[expose] def perkTwoColFamily {R s : ℕ} (c b : Fin s → ℝ) (aSub : Fin R → Fin s → ℝ) :
    MultirateButcherTableau R s :=
  ⟨fun r ↦ perkTwoColTableau s c b (aSub r)⟩
theorem perkTwoColFamily_def {R s : ℕ} (c b : Fin s → ℝ) (aSub : Fin R → Fin s → ℝ) :
    perkTwoColFamily c b aSub = ⟨fun r ↦ perkTwoColTableau s c b (aSub r)⟩ := by rfl
@[simp, grind =] theorem perkTwoColFamily_tableau {R s : ℕ} (c b : Fin s → ℝ)
    (aSub : Fin R → Fin s → ℝ) (r : Fin R) :
    (perkTwoColFamily c b aSub).tableau r = perkTwoColTableau s c b (aSub r) := by rfl
/-- Every `perkTwoColFamily` is explicit. -/
theorem perkTwoColFamily_isExplicit {R s : ℕ} (c b : Fin s → ℝ) (aSub : Fin R → Fin s → ℝ) :
    (perkTwoColFamily c b aSub).IsExplicit :=
  fun r ↦ perkTwoColTableau_isExplicit s c b (aSub r)
/-- Every `perkTwoColFamily` has shared stage abscissae across all `R` partitions. -/
theorem perkTwoColFamily_hasSharedNodes {R s : ℕ} (c b : Fin s → ℝ) (aSub : Fin R → Fin s → ℝ) :
    (perkTwoColFamily c b aSub).HasSharedNodes := fun _ _ ↦ rfl
/-- Every `perkTwoColFamily` has shared quadrature weights across all `R` partitions. -/
theorem perkTwoColFamily_hasSharedWeights {R s : ℕ} (c b : Fin s → ℝ)
    (aSub : Fin R → Fin s → ℝ) :
    (perkTwoColFamily c b aSub).HasSharedWeights := fun _ _ ↦ rfl
/-- For `[NeZero R]`, `perkTwoColFamily c b aSub` is internally consistent iff `s = 0` or
`c 0 = 0`. -/
theorem perkTwoColFamily_isInternallyConsistent_iff {R s : ℕ} [NeZero R] (c b : Fin s → ℝ)
    (aSub : Fin R → Fin s → ℝ) :
    (perkTwoColFamily c b aSub).IsInternallyConsistent ↔
      s = 0 ∨ ∃ hs : 0 < s, c ⟨0, hs⟩ = 0 := by
  rw [MultirateButcherTableau.isInternallyConsistent_iff]
  simp only [perkTwoColFamily_hasSharedNodes, and_true, perkTwoColFamily_tableau,
    perkTwoColTableau_isNodeConsistent_iff]
  exact ⟨fun h ↦ h ⟨0, NeZero.pos R⟩, fun h _ ↦ h⟩
/-- When `c 0 = 0` (`[NeZero s]`), `perkTwoColFamily c b aSub` is internally consistent. -/
theorem perkTwoColFamily_isInternallyConsistent {R s : ℕ} [NeZero s] {c : Fin s → ℝ}
    (hc0 : c 0 = 0) (b : Fin s → ℝ) (aSub : Fin R → Fin s → ℝ) :
    (perkTwoColFamily c b aSub).IsInternallyConsistent :=
  ⟨fun r ↦ perkTwoColTableau_isNodeConsistent hc0 b (aSub r),
    perkTwoColFamily_hasSharedNodes c b aSub⟩
/-- Exact additive linear invariant conservation for `perkTwoColFamily`. -/
theorem perkTwoColFamily_additiveInvariant_eq {R s : ℕ} {E : Fin R → Type*}
    [∀ r, AddCommGroup (E r)] [∀ r, Module ℝ (E r)] (c b : Fin s → ℝ)
    (aSub : Fin R → Fin s → ℝ) (ℓ : ∀ r, E r →ₗ[ℝ] ℝ) (F : ℝ → (∀ r, E r) → (∀ r, E r))
    (hcons : ∀ t U, (∑ r, ℓ r (F t U r)) = 0) (t₀ h : ℝ) (u₀ : ∀ r, E r) :
    (∀ Y, (∑ r, ℓ r ((perkTwoColFamily c b aSub).stageOutNonauto F t₀ h u₀ Y r)) =
        ∑ r, ℓ r (u₀ r)) ∧
      (∑ r, ℓ r ((perkTwoColFamily c b aSub).explicitStepNonauto F t₀ h u₀ r)) =
        ∑ r, ℓ r (u₀ r) :=
  (perkTwoColFamily c b aSub).additiveInvariant_stageOutNonauto_eq
    (perkTwoColFamily_hasSharedWeights c b aSub) ℓ F
    (Or.inl (perkTwoColFamily_hasSharedNodes c b aSub)) hcons t₀ h u₀
/-- Vermeire explicit-midpoint quadrature weights `b = e_{s-1}` (`b_{s-1} = 1`, `0` elsewhere). -/
def perk2MidpointWeights (s : ℕ) : Fin s → ℝ := fun i ↦ if i.1 + 1 = s then 1 else 0
theorem perk2MidpointWeights_def (s : ℕ) :
    perk2MidpointWeights s = fun i ↦ if i.1 + 1 = s then 1 else 0 := by rfl
@[simp, grind =] theorem perk2MidpointWeights_apply (s : ℕ) (i : Fin s) :
    perk2MidpointWeights s i = if i.1 + 1 = s then 1 else 0 := by rfl
/-- Heun 2nd-order P-ERK quadrature weights (`b_0 = 1 / 2`, `b_{s-1} = 1 / 2`, `0` elsewhere). -/
noncomputable def perk2HeunWeights (s : ℕ) : Fin s → ℝ :=
  fun i ↦ if i.1 = 0 then 1 / 2 else if i.1 + 1 = s then 1 / 2 else 0
theorem perk2HeunWeights_def (s : ℕ) : perk2HeunWeights s =
    fun i ↦ if i.1 = 0 then 1 / 2 else if i.1 + 1 = s then 1 / 2 else 0 := by rfl
@[simp, grind =] theorem perk2HeunWeights_apply (s : ℕ) (i : Fin s) :
    perk2HeunWeights s i = if i.1 = 0 then 1 / 2 else if i.1 + 1 = s then 1 / 2 else 0 := by rfl
/-- Ralston 2nd-order P-ERK quadrature weights (`b_0 = 1 / 4`, `b_{s-1} = 3 / 4`, `0` elsewhere). -/
noncomputable def perk2RalstonWeights (s : ℕ) : Fin s → ℝ :=
  fun i ↦ if i.1 = 0 then 1 / 4 else if i.1 + 1 = s then 3 / 4 else 0
theorem perk2RalstonWeights_def (s : ℕ) : perk2RalstonWeights s =
    fun i ↦ if i.1 = 0 then 1 / 4 else if i.1 + 1 = s then 3 / 4 else 0 := by rfl
@[simp, grind =] theorem perk2RalstonWeights_apply (s : ℕ) (i : Fin s) :
    perk2RalstonWeights s i = if i.1 = 0 then 1 / 4 else if i.1 + 1 = s then 3 / 4 else 0 := by rfl
/-- Vermeire explicit-midpoint 2nd-order P-ERK tableau (`b = perk2MidpointWeights s`). -/
@[expose] def perk2MidpointTableau (s : ℕ) (c aSub : Fin s → ℝ) : ButcherTableau s :=
  perkTwoColTableau s c (perk2MidpointWeights s) aSub
theorem perk2MidpointTableau_def (s : ℕ) (c aSub : Fin s → ℝ) :
    perk2MidpointTableau s c aSub = perkTwoColTableau s c (perk2MidpointWeights s) aSub := by rfl
/-- Heun 2nd-order P-ERK tableau (`b = perk2HeunWeights s`). -/
noncomputable def perk2HeunTableau (s : ℕ) (c aSub : Fin s → ℝ) : ButcherTableau s :=
  perkTwoColTableau s c (perk2HeunWeights s) aSub
theorem perk2HeunTableau_def (s : ℕ) (c aSub : Fin s → ℝ) :
    perk2HeunTableau s c aSub = perkTwoColTableau s c (perk2HeunWeights s) aSub := by rfl
/-- Ralston 2nd-order P-ERK tableau (`b = perk2RalstonWeights s`). -/
noncomputable def perk2RalstonTableau (s : ℕ) (c aSub : Fin s → ℝ) : ButcherTableau s :=
  perkTwoColTableau s c (perk2RalstonWeights s) aSub
theorem perk2RalstonTableau_def (s : ℕ) (c aSub : Fin s → ℝ) :
    perk2RalstonTableau s c aSub = perkTwoColTableau s c (perk2RalstonWeights s) aSub := by rfl

private lemma sum_two_endpoints {s : ℕ} (hs : 2 ≤ s) (w₀ w_last : ℝ) (f : Fin s → ℝ) :
    (∑ i : Fin s, (if i.1 = 0 then w₀ else if i.1 + 1 = s then w_last else 0) * f i) =
      w₀ * f ⟨0, by omega⟩ + w_last * f ⟨s - 1, by omega⟩ := by
  let i0 : Fin s := ⟨0, by omega⟩; let ilast : Fin s := ⟨s - 1, by omega⟩
  have hne : i0 ≠ ilast := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i0, ilast] at hv; omega
  rw [sum_pair_fin hne _ fun i h0 h1 ↦ by
    have hv0 : i.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
    have hv1 : i.1 + 1 ≠ s := fun h ↦ h1 (Fin.ext (by dsimp [ilast]; omega))
    simp [hv0, hv1]]
  simp [i0, ilast, show s - 1 ≠ 0 by omega, show s - 1 + 1 = s by omega]

/-- For `2 ≤ s` and `c ⟨s - 1, _⟩ = 1 / 2`, `perk2MidpointTableau s c aSub` has order 2. -/
theorem perk2MidpointTableau_isOrderTwo {s : ℕ} (hs : 2 ≤ s) {c : Fin s → ℝ}
    (hclast : c ⟨s - 1, by omega⟩ = 1 / 2) (aSub : Fin s → ℝ) :
    (perk2MidpointTableau s c aSub).IsOrderTwo := by
  rw [perk2MidpointTableau_def, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp only [perkTwoColTableau_weights, perkTwoColTableau_nodes]
  have hrew : ∀ f : Fin s → ℝ, (∑ i : Fin s, perk2MidpointWeights s i * f i) =
      ∑ i : Fin s, (if i.1 = 0 then (0 : ℝ) else if i.1 + 1 = s then 1 else 0) * f i :=
    fun f ↦ Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi0 : i.1 = 0
      · rw [perk2MidpointWeights_apply, ite_eq_right (by omega : i.1 + 1 ≠ s), ite_eq_left hi0]
      · simp [perk2MidpointWeights_apply, hi0]
  have h1 := hrew (fun _ ↦ 1); simp only [mul_one] at h1
  refine ⟨by rw [h1, show (∑ i : Fin s, if i.1 = 0 then (0 : ℝ) else if i.1 + 1 = s then 1 else 0) =
      ∑ i : Fin s, (if i.1 = 0 then (0 : ℝ) else if i.1 + 1 = s then 1 else 0) * 1 by simp,
      sum_two_endpoints hs 0 1 (fun _ ↦ 1)]; norm_num,
    by rw [hrew c, sum_two_endpoints hs 0 1 c, hclast]; norm_num⟩
/-- For `2 ≤ s`, `c 0 = 0`, and `c ⟨s - 1, _⟩ = 1`, `perk2HeunTableau s c aSub` has order 2. -/
theorem perk2HeunTableau_isOrderTwo {s : ℕ} (hs : 2 ≤ s) {c : Fin s → ℝ}
    (hc0 : c ⟨0, by omega⟩ = 0) (hclast : c ⟨s - 1, by omega⟩ = 1) (aSub : Fin s → ℝ) :
    (perk2HeunTableau s c aSub).IsOrderTwo := by
  rw [perk2HeunTableau_def, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp only [perkTwoColTableau_weights, perkTwoColTableau_nodes]
  exact ⟨by simpa [perk2HeunWeights_apply] using
      (sum_two_endpoints hs (1 / 2) (1 / 2) (fun _ ↦ (1 : ℝ))).trans (by norm_num),
    by simpa [perk2HeunWeights_apply] using
      (sum_two_endpoints hs (1 / 2) (1 / 2) c).trans (by rw [hc0, hclast]; norm_num)⟩
/-- For `2 ≤ s`, `c 0 = 0`, and `c ⟨s - 1, _⟩ = 2 / 3`, `perk2RalstonTableau s c aSub` has
order 2. -/
theorem perk2RalstonTableau_isOrderTwo {s : ℕ} (hs : 2 ≤ s) {c : Fin s → ℝ}
    (hc0 : c ⟨0, by omega⟩ = 0) (hclast : c ⟨s - 1, by omega⟩ = 2 / 3) (aSub : Fin s → ℝ) :
    (perk2RalstonTableau s c aSub).IsOrderTwo := by
  rw [perk2RalstonTableau_def, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp only [perkTwoColTableau_weights, perkTwoColTableau_nodes]
  exact ⟨by simpa [perk2RalstonWeights_apply] using
      (sum_two_endpoints hs (1 / 4) (3 / 4) (fun _ ↦ (1 : ℝ))).trans (by norm_num),
    by simpa [perk2RalstonWeights_apply] using
      (sum_two_endpoints hs (1 / 4) (3 / 4) c).trans (by rw [hc0, hclast]; norm_num)⟩
/-- At `s = 2` with `c = ![0, 1]`, `perk2HeunTableau 2 c aSub` coincides with `heunTableau`. -/
theorem perk2HeunTableau_two_eq_heunTableau (aSub : Fin 2 → ℝ) :
    perk2HeunTableau 2 ![0, 1] aSub = heunTableau := by
  ext i j
  · fin_cases i <;> fin_cases j <;>
      simp [perk2HeunTableau_def, perkTwoColTableau_def, heunTableau_def]
  · fin_cases i <;> norm_num [perk2HeunTableau_def, perkTwoColTableau_def, perk2HeunWeights_apply,
      heunTableau_def]
  · fin_cases i <;> simp [perk2HeunTableau_def, perkTwoColTableau_def, heunTableau_def]
private lemma perkTwoColFamily_isPSeriesOrderTwo_of {R s : ℕ} {c b : Fin s → ℝ}
    {aSub : Fin R → Fin s → ℝ} (hs : 0 < s) (hc0 : c ⟨0, hs⟩ = 0)
    (hord : ∀ r : Fin R, (perkTwoColTableau s c b (aSub r)).IsOrderTwo) :
    (perkTwoColFamily c b aSub).IsPSeriesOrderTwo := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [MultirateButcherTableau.isPSeriesOrderTwo_iff,
      MultirateButcherTableau.isPSeriesOrderOne_iff]
  · have : NeZero s := ⟨hs.ne'⟩
    exact ((perkTwoColFamily c b aSub).isPSeriesOrderTwo_iff_of_shared
      (perkTwoColFamily_isInternallyConsistent hc0 _ aSub)
      (perkTwoColFamily_hasSharedWeights c _ aSub) ⟨0, hR⟩).mpr (hord ⟨0, hR⟩)
/-- P-series order 2 for the explicit-midpoint P-ERK family (`2 ≤ s`, `c 0 = 0`,
`c ⟨s - 1, _⟩ = 1 / 2`). -/
theorem perk2MidpointFamily_isPSeriesOrderTwo {R s : ℕ} (hs : 2 ≤ s) {c : Fin s → ℝ}
    (hc0 : c ⟨0, by omega⟩ = 0) (hclast : c ⟨s - 1, by omega⟩ = 1 / 2)
    (aSub : Fin R → Fin s → ℝ) :
    (perkTwoColFamily c (perk2MidpointWeights s) aSub).IsPSeriesOrderTwo :=
  perkTwoColFamily_isPSeriesOrderTwo_of (by omega) hc0
    (fun r ↦ perk2MidpointTableau_isOrderTwo hs hclast (aSub r))
/-- P-series order 2 for the Heun P-ERK family (`2 ≤ s`, `c 0 = 0`, `c ⟨s - 1, _⟩ = 1`). -/
theorem perk2HeunFamily_isPSeriesOrderTwo {R s : ℕ} (hs : 2 ≤ s) {c : Fin s → ℝ}
    (hc0 : c ⟨0, by omega⟩ = 0) (hclast : c ⟨s - 1, by omega⟩ = 1)
    (aSub : Fin R → Fin s → ℝ) :
    (perkTwoColFamily c (perk2HeunWeights s) aSub).IsPSeriesOrderTwo :=
  perkTwoColFamily_isPSeriesOrderTwo_of (by omega) hc0
    (fun r ↦ perk2HeunTableau_isOrderTwo hs hc0 hclast (aSub r))
/-- P-series order 2 for the Ralston P-ERK family (`2 ≤ s`, `c 0 = 0`, `c ⟨s - 1, _⟩ = 2 / 3`). -/
theorem perk2RalstonFamily_isPSeriesOrderTwo {R s : ℕ} (hs : 2 ≤ s) {c : Fin s → ℝ}
    (hc0 : c ⟨0, by omega⟩ = 0) (hclast : c ⟨s - 1, by omega⟩ = 2 / 3)
    (aSub : Fin R → Fin s → ℝ) :
    (perkTwoColFamily c (perk2RalstonWeights s) aSub).IsPSeriesOrderTwo :=
  perkTwoColFamily_isPSeriesOrderTwo_of (by omega) hc0
    (fun r ↦ perk2RalstonTableau_isOrderTwo hs hc0 hclast (aSub r))
/-- Penultimate-stage zero-weight formula for `perk2MidpointTableau`: `b_{s-2} = 0`, while
`(bᵀ A)_{s-2}` equals `c 1` for `s = 2` and `aSub (s - 1)` for `3 ≤ s`. -/
theorem perk2MidpointTableau_vecMul_penultimate {s : ℕ} (hs : 2 ≤ s) (c aSub : Fin s → ℝ) :
    (perk2MidpointTableau s c aSub).weights ⟨s - 2, by omega⟩ = 0 ∧
      Matrix.vecMul (perk2MidpointTableau s c aSub).weights
        (perk2MidpointTableau s c aSub).matrix ⟨s - 2, by omega⟩ =
        if s = 2 then c ⟨1, by omega⟩ else aSub ⟨s - 1, by omega⟩ := by
  refine ⟨by simp [perk2MidpointTableau_def, perk2MidpointWeights_apply,
    show s - 2 + 1 ≠ s by omega], ?_⟩
  rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single ⟨s - 1, by omega⟩]
  · simp only [perk2MidpointTableau_def, perkTwoColTableau_weights, perk2MidpointWeights_apply,
      show s - 1 + 1 = s by omega, ↓reduceIte, one_mul, perkTwoColTableau_matrix_apply]
    by_cases hs2 : s = 2
    · subst hs2; norm_num
    · simp [hs2, show s - 1 ≠ 0 by omega, show s - 1 ≠ 1 by omega, show s - 2 ≠ 0 by omega,
        show s - 2 + 1 = s - 1 by omega]
  · intro i _ hi
    have his : i.1 + 1 ≠ s := fun h ↦ hi (Fin.ext (by dsimp at h ⊢; omega))
    simp [perk2MidpointTableau_def, perk2MidpointWeights_apply, his]
  · intro h; exact (h (Finset.mem_univ _)).elim
/-- **Kraaijevanger Non-SSP Theorem for 2nd-Order Explicit-Midpoint P-ERK**: when `2 ≤ s` and
`(if s = 2 then c 1 else aSub (s - 1)) ≠ 0`, `perk2MidpointTableau s c aSub` has an active
zero-weight stage `⟨s - 2, _⟩` and is not Kraaijevanger absolutely monotonic at any `r > 0`. -/
theorem perk2MidpointTableau_not_exists_isAbsolutelyMonotonicAt {s : ℕ} (hs : 2 ≤ s)
    (c aSub : Fin s → ℝ)
    (hact : (if s = 2 then c ⟨1, by omega⟩ else aSub ⟨s - 1, by omega⟩) ≠ 0) :
    (perk2MidpointTableau s c aSub).weights ⟨s - 2, by omega⟩ = 0 ∧
      Matrix.vecMul (perk2MidpointTableau s c aSub).weights
        (perk2MidpointTableau s c aSub).matrix ⟨s - 2, by omega⟩ ≠ 0 ∧
      ¬ ∃ r : ℝ, 0 < r ∧
        IsKraaijevangerAbsolutelyMonotonicAt (perk2MidpointTableau s c aSub) r := by
  obtain ⟨hw, hvm⟩ := perk2MidpointTableau_vecMul_penultimate hs c aSub
  have hvm_ne := hvm.trans_ne hact
  refine ⟨hw, hvm_ne, fun ⟨r, hr_pos, hAM⟩ ↦ ?_⟩
  have hnec := kraaijevanger_positive_weights_necessary_of_explicit
    (perkTwoColTableau_isExplicit s c (perk2MidpointWeights s) aSub) hr_pos hAM
  have hvm_ne' : Matrix.vecMul (perk2MidpointTableau s c aSub).weights
      ((perk2MidpointTableau s c aSub).matrix ^ 1) ⟨s - 2, by omega⟩ ≠ 0 := by
    simpa [pow_one] using hvm_ne
  exact (hnec.2.2 ⟨s - 2, by omega⟩ (Or.inr ⟨1, le_rfl, hvm_ne'⟩)).ne' hw
/-- Specialization of `perk2MidpointTableau_not_exists_isAbsolutelyMonotonicAt` to `3 ≤ s` and
`aSub ⟨s - 1, _⟩ ≠ 0`. -/
theorem perk2MidpointTableau_not_ssp_of_three_le {s : ℕ} (hs : 3 ≤ s) (c aSub : Fin s → ℝ)
    (ha : aSub ⟨s - 1, by omega⟩ ≠ 0) :
    ¬ ∃ r : ℝ, 0 < r ∧
      IsKraaijevangerAbsolutelyMonotonicAt (perk2MidpointTableau s c aSub) r :=
  (perk2MidpointTableau_not_exists_isAbsolutelyMonotonicAt (by omega) c aSub
    (by simp [show s ≠ 2 by omega, ha])).2.2
/-- **Non-Autonomous `[0, 1]`-Preservation Violation for 2nd-Order P-ERK**: when `A ≥ 0`, `c` is
injective, and `(if s = 2 then c 1 else aSub (s - 1)) ≠ 0`, for any `τFE > 0` and `c_step > 0`
there is a forward-Euler `[0, 1]`-invariant linear reaction ODE where `perk2MidpointTableau` steps
strictly below `0`. -/
theorem perk2MidpointTableau_nonautonomous_interval_violation {s : ℕ} (hs : 2 ≤ s)
    {c aSub : Fin s → ℝ} (hA : ∀ i j, 0 ≤ (perk2MidpointTableau s c aSub).matrix i j)
    (hc_inj : Function.Injective c)
    (hact : (if s = 2 then c ⟨1, by omega⟩ else aSub ⟨s - 1, by omega⟩) ≠ 0)
    {τFE c_step : ℝ} (hτFE : 0 < τFE) (hc_step : 0 < c_step) :
    ∃ (α β : ℝ → ℝ), (∀ t : ℝ, 0 ≤ α t ∧ 0 ≤ β t ∧ α t + β t ≤ τFE⁻¹) ∧
      (∀ t : ℝ, ∀ τ ∈ Set.Icc 0 τFE, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        u + τ * (α t * (1 - u) - β t * u) ∈ Set.Icc (0 : ℝ) 1) ∧
      (perk2MidpointTableau s c aSub).explicitStepNonauto
        (fun t u ↦ α t * (1 - u) - β t * u) 0 (c_step * τFE) 0 < 0 := by
  obtain ⟨hw, hvm_ne, -⟩ := perk2MidpointTableau_not_exists_isAbsolutelyMonotonicAt hs c aSub hact
  have hb : ∀ i : Fin s, 0 ≤ (perk2MidpointTableau s c aSub).weights i := fun i ↦ by
    simp only [perk2MidpointTableau_def, perkTwoColTableau_weights, perk2MidpointWeights_apply]
    split_ifs <;> norm_num
  have hvm_ne' : Matrix.vecMul (perk2MidpointTableau s c aSub).weights
      ((perk2MidpointTableau s c aSub).matrix ^ 1) ⟨s - 2, by omega⟩ ≠ 0 := by
    simpa [pow_one] using hvm_ne
  exact ButcherTableau.kraaijevanger_nonautonomous_interval_violation
    (perkTwoColTableau_isExplicit s c (perk2MidpointWeights s) aSub) hA hb hc_inj
    (k₀ := ⟨s - 2, by omega⟩) (m := 1) le_rfl hw hvm_ne' hτFE hc_step
end PERKTwoColTableaus

end Papers.arxiv_2403_05144
