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

public import Papers.arxiv_2403_05144.PairedExplicitRK2Stability

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Linear Advection Godunov Discretization, Monotonicity Criterion, and Alternative Stage Patterns

Formalizes Sections 3.2.1–3.2.5 (`\label{subsubsec:LinearAdvectionGodunov}`–
`\label{subsubsec:NonlinearStabPERK_NonUniform}`, equations `\label{eq:1DAdvection}` through
`\label{eq:PERK_ButcherTableauEarlyShared}`) of Daniel Doehring, Michael Schlottke-Lakemper,
Gregor J. Gassner, and Manuel Torrilhon, *Multirate Time-Integration based on Dynamic ODE
Partitioning through Adaptively Refined Meshes for Compressible Fluid Dynamics*
(`arXiv:2403.05144v2`, DOI `10.1016/j.jcp.2024.113223`) in Lean with standard axioms.

## Main declarations

- `advection1DIC`, `one_half_le_advection1DIC`, `advection1DIC_le_three_halves`,
  `godunovUpwindMatrix`, `godunovUpwindMatrix_mulVec_ones`, `perkDiscreteStepMatrix`,
  `perkDiscreteStepMatrix_mulVec_eq_explicitStep`, `perkDiscreteStepMatrix_mulVec_ones`,
  `IsMonotonicityPreservingMatrix`, `isMonotonicityPreservingMatrix_iff_forall_nonneg`,
  `forwardEuler_godunovUpwind_isMonotonicityPreserving`,
  `perkAlternating46Tableau`, `perkEarlyShared46Tableau`,
  `perkAlternating46_and_earlyShared46_orderTwo`, `perk_stage_pattern_partitioned_separation`,
  `perk2_uniform_godunov_not_isMonotonicityPreserving`,
  `periodicTVNorm`, `periodicTVNorm_nonneg`, `periodicTVNorm_const`,
  `periodicTVNorm_advection1DIC_pos`, `relativeTVIncrease`, `relativeTVIncrease_self`,
  `neg_one_le_relativeTVIncrease`, `relativeTVIncrease_le_zero_iff`,
  `zero_le_relativeTVIncrease_iff`, `one_add_relativeTVIncrease_mul`.

## Source correspondence

- `\label{eq:1DAdvection}`,
  `\label{eq:MonotonicityRequirement}`: `advection1DIC`, `godunovUpwindMatrix`,
  `godunovUpwindMatrix_mulVec_ones`, `perkDiscreteStepMatrix`,
  `perkDiscreteStepMatrix_mulVec_eq_explicitStep`, `perkDiscreteStepMatrix_mulVec_ones`,
  `IsMonotonicityPreservingMatrix`, `isMonotonicityPreservingMatrix_iff_forall_nonneg`,
  `forwardEuler_godunovUpwind_isMonotonicityPreserving`,
  `perk2_uniform_godunov_not_isMonotonicityPreserving`.
- `\label{eq:PERK_ButcherTableauAlternating}`, `\label{eq:PERK_ButcherTableauEarlyShared}`:
  `perkAlternating46Tableau`, `perkEarlyShared46Tableau`,
  `perk_stage_pattern_partitioned_separation`.
- `\label{subsubsec:NonlinearStabPERK_NonUniform}`: `periodicTVNorm`, `relativeTVIncrease`.

## Formalization notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2403_05144

open ButcherTableau NumericalAnalysis.RungeKutta MultirateButcherTableau

section GodunovAndFullyDiscreteMonotonicity
/-- Smooth periodic 1D advection initial condition $u_0(x) = 1 + \frac{1}{2} \sin(\pi x)$. -/
noncomputable def advection1DIC (x : ℝ) : ℝ := 1 + (1 / 2) * Real.sin (Real.pi * x)
theorem advection1DIC_def (x : ℝ) : advection1DIC x = 1 + (1 / 2) * Real.sin (Real.pi * x) := by rfl
@[simp, grind =] theorem advection1DIC_apply (x : ℝ) :
    advection1DIC x = 1 + (1 / 2) * Real.sin (Real.pi * x) := by rfl
/-- Lower bound `1 / 2 ≤ advection1DIC x`. -/
theorem one_half_le_advection1DIC (x : ℝ) : 1 / 2 ≤ advection1DIC x := by
  rw [advection1DIC_apply]; linarith [Real.neg_one_le_sin (Real.pi * x)]
/-- Upper bound `advection1DIC x ≤ 3 / 2`. -/
theorem advection1DIC_le_three_halves (x : ℝ) : advection1DIC x ≤ 3 / 2 := by
  rw [advection1DIC_apply]; linarith [Real.sin_le_one (Real.pi * x)]
/-- First-order periodic upwind/Godunov finite-volume matrix $L$
on `N + 1` cells with cell widths `dx : Fin (N + 1) → ℝ`. -/
noncomputable def godunovUpwindMatrix {N : ℕ} (dx : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j : Fin (N + 1) ↦
    ((if j.1 = (i.1 + N) % (N + 1) then (1 : ℝ) else 0) - if j = i then 1 else 0) / dx i
theorem godunovUpwindMatrix_def {N : ℕ} (dx : Fin (N + 1) → ℝ) :
    godunovUpwindMatrix dx = Matrix.of fun i j : Fin (N + 1) ↦
      ((if j.1 = (i.1 + N) % (N + 1) then (1 : ℝ) else 0) - if j = i then 1 else 0) / dx i := by rfl
@[simp, grind =] theorem godunovUpwindMatrix_apply {N : ℕ} (dx : Fin (N + 1) → ℝ)
    (i j : Fin (N + 1)) : godunovUpwindMatrix dx i j =
      ((if j.1 = (i.1 + N) % (N + 1) then (1 : ℝ) else 0) - if j = i then 1 else 0) / dx i := by rfl
/-- Zero row-sum property $L \mathbf{1} = 0$ of the periodic Godunov matrix
`godunovUpwindMatrix`. -/
theorem godunovUpwindMatrix_mulVec_ones {N : ℕ} (dx : Fin (N + 1) → ℝ) :
    godunovUpwindMatrix dx *ᵥ (1 : Fin (N + 1) → ℝ) = 0 := by
  ext i; simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply,
    godunovUpwindMatrix_apply, sub_div, Finset.sum_sub_distrib]
  have hprev : (∑ j : Fin (N + 1), (if j.1 = (i.1 + N) % (N + 1) then (1 : ℝ) else 0) / dx i) =
      1 / dx i := by
    let j₀ : Fin (N + 1) := ⟨(i.1 + N) % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩
    rw [Finset.sum_eq_single j₀]
    · simp [j₀]
    · intro j _ hj; have hv : j.1 ≠ (i.1 + N) % (N + 1) := fun h ↦ hj (Fin.ext h); simp [hv]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hself : (∑ j : Fin (N + 1), (if j = i then (1 : ℝ) else 0) / dx i) = 1 / dx i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hprev, hself, sub_self]
/-- Fully discrete partitioned linear evolution matrix $D$. -/
noncomputable def perkDiscreteStepMatrix {R s N : ℕ} (P : MultirateButcherTableau R s)
    (π : Fin N → Fin R) (L : Matrix (Fin N) (Fin N) ℝ) (dt : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  P.kroneckerStabilityMatrix (fun r ↦ dt • (maskMatrix π r * L))
theorem perkDiscreteStepMatrix_def {R s N : ℕ} (P : MultirateButcherTableau R s)
    (π : Fin N → Fin R) (L : Matrix (Fin N) (Fin N) ℝ) (dt : ℝ) :
    perkDiscreteStepMatrix P π L dt =
      P.kroneckerStabilityMatrix (fun r ↦ dt • (maskMatrix π r * L)) := by rfl
/-- Action of `perkDiscreteStepMatrix` agrees with the conjugated explicit PRK step. -/
theorem perkDiscreteStepMatrix_mulVec_eq_explicitStep {R s N : ℕ}
    {P : MultirateButcherTableau R s} (hP : P.IsExplicit) (π : Fin N → Fin R)
    (L : Matrix (Fin N) (Fin N) ℝ) (dt : ℝ) (U₀ : Fin N → ℝ) :
    let e := partitionEquiv π; let F := fun (_ : ℝ) v ↦ e (L *ᵥ e.symm v)
    perkDiscreteStepMatrix P π L dt *ᵥ U₀ = e.symm (P.explicitStepNonauto F 0 dt (e U₀)) :=
  P.kroneckerStabilityMatrix_mulVec_eq_explicitStep hP π L dt U₀
/-- Conservative row-sum / constant-state invariance $D \mathbf{1} = \mathbf{1}$ (line 884):
whenever `P` is explicit and `L *ᵥ 1 = 0`, every row sum of `perkDiscreteStepMatrix P π L dt`
equals `1`, so constant states are preserved without oscillation. -/
theorem perkDiscreteStepMatrix_mulVec_ones {R s N : ℕ} {P : MultirateButcherTableau R s}
    (hP : P.IsExplicit) (π : Fin N → Fin R) {L : Matrix (Fin N) (Fin N) ℝ}
    (hL : L *ᵥ (1 : Fin N → ℝ) = 0) (dt : ℝ) :
    perkDiscreteStepMatrix P π L dt *ᵥ (1 : Fin N → ℝ) = 1 := by
  let e := partitionEquiv π; let F := fun (_ : ℝ) v ↦ e (L *ᵥ e.symm v)
  have hF1 : ∀ t, F t (e 1) = 0 := fun _ ↦ by
    dsimp only [F]; rw [LinearEquiv.symm_apply_apply, hL, map_zero]
  have hstages : ∀ i : Fin s, P.explicitStagesNonauto F 0 dt (e 1) i = e 1 := by
    intro i; obtain ⟨k, hk⟩ := i; induction k using Nat.strong_induction_on with
    | ind k ih =>
      ext r m; rw [MultirateButcherTableau.explicitStagesNonauto_apply]
      have hsum : (∑ j : Fin s, if j.1 < k then (P.tableau r).matrix ⟨k, hk⟩ j •
          F (0 + dt * (P.tableau r).nodes j) (P.explicitStagesNonauto F 0 dt (e 1) j) r else 0) =
          0 := Finset.sum_eq_zero fun j _ ↦ by
        split_ifs with hjk
        · simp [ih j.1 hjk j.2, hF1]
        · rfl
      rw [hsum]; simp
  rw [perkDiscreteStepMatrix_mulVec_eq_explicitStep hP π L dt 1]
  ext m
  rw [partitionEquiv_symm_apply, MultirateButcherTableau.explicitStepNonauto_apply,
    MultirateButcherTableau.stageOutNonauto_apply]
  have hsum : (∑ i : Fin s, (P.tableau (π m)).weights i •
      F (0 + dt * (P.tableau (π m)).nodes i)
        (P.explicitStagesNonauto F 0 dt (partitionEquiv π 1) i) (π m)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [hstages i, hF1, e]
  rw [hsum]; simp
/-- Harten monotonicity-preservation criterion $D_{ij} \ge 0$. -/
def IsMonotonicityPreservingMatrix {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, 0 ≤ D i j
theorem isMonotonicityPreservingMatrix_def {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    IsMonotonicityPreservingMatrix D = ∀ i j : Fin n, 0 ≤ D i j := by rfl
@[grind =] theorem isMonotonicityPreservingMatrix_iff {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℝ) :
    IsMonotonicityPreservingMatrix D ↔ ∀ i j : Fin n, 0 ≤ D i j := Iff.rfl
/-- Entrywise non-negativity $D_{ij} \ge 0$ holds iff `D *ᵥ u ≥ 0` for every non-negative vector
`u ≥ 0`. -/
theorem isMonotonicityPreservingMatrix_iff_forall_nonneg {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    IsMonotonicityPreservingMatrix D ↔
      ∀ u : Fin n → ℝ, (∀ j, 0 ≤ u j) → ∀ i, 0 ≤ (D *ᵥ u) i := by
  refine ⟨fun hD u hu i ↦ ?_, fun hpos i j ↦ ?_⟩
  · simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hD i j) (hu j)
  · have h := hpos (Pi.single j 1) (fun k ↦ by by_cases hkj : k = j <;> simp [hkj]) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h
/-- Forward Euler applied to the uniform periodic 1D Godunov upwind matrix `godunovUpwindMatrix`
satisfies Harten's monotonicity-preservation criterion `IsMonotonicityPreservingMatrix` under the
CFL condition `0 ≤ dt ≤ dx` (`0 < dx`). -/
theorem forwardEuler_godunovUpwind_isMonotonicityPreserving (N : ℕ) {dx dt : ℝ}
    (hdx : 0 < dx) (hdt0 : 0 ≤ dt) (hdt : dt ≤ dx) :
    IsMonotonicityPreservingMatrix
      (perkDiscreteStepMatrix (⟨fun _ : Fin 1 ↦ forwardEulerTableau⟩)
        (fun _ : Fin (N + 1) ↦ (0 : Fin 1)) (godunovUpwindMatrix (fun _ ↦ dx)) dt) := by
  rw [isMonotonicityPreservingMatrix_iff_forall_nonneg]
  intro u hu i
  let P : MultirateButcherTableau 1 1 := ⟨fun _ ↦ forwardEulerTableau⟩
  let π : Fin (N + 1) → Fin 1 := fun _ ↦ 0
  let L := godunovUpwindMatrix (fun _ : Fin (N + 1) ↦ dx)
  have hP : P.IsExplicit := fun _ ↦ forwardEulerTableau_isExplicit
  rw [perkDiscreteStepMatrix_mulVec_eq_explicitStep hP, partitionEquiv_symm_apply,
    MultirateButcherTableau.explicitStepNonauto_apply,
    MultirateButcherTableau.stageOutNonauto_apply]
  have h0 : P.explicitStagesNonauto (fun _ v ↦ partitionEquiv π (L *ᵥ (partitionEquiv π).symm v))
      0 dt (partitionEquiv π u) 0 = partitionEquiv π u := by
    ext r m; rw [MultirateButcherTableau.explicitStagesNonauto_apply]; simp
  simp only [Fin.sum_univ_one, Fin.isValue, forwardEulerTableau_weights_apply, P]
  rw [h0, one_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, partitionEquiv_apply,
    LinearEquiv.symm_apply_apply, π]
  let j₀ : Fin (N + 1) := ⟨(i.1 + N) % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩
  have hLi : (L *ᵥ u) i = (u j₀ - u i) / dx := by
    simp only [L, Matrix.mulVec, dotProduct, godunovUpwindMatrix_apply, sub_div, sub_mul,
      Finset.sum_sub_distrib]
    have hprev : (∑ j : Fin (N + 1),
        (if j.1 = (i.1 + N) % (N + 1) then (1 : ℝ) else 0) / dx * u j) = u j₀ / dx := by
      rw [Finset.sum_eq_single j₀]
      · simp [j₀, div_eq_inv_mul]
      · intro j _ hj; have hv : j.1 ≠ (i.1 + N) % (N + 1) := fun h ↦ hj (Fin.ext h); simp [hv]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hself : (∑ j : Fin (N + 1), (if j = i then (1 : ℝ) else 0) / dx * u j) = u i / dx := by
      rw [Finset.sum_eq_single i]
      · simp [div_eq_inv_mul]
      · intro j _ hj; simp [hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hprev, hself, ← sub_div]
  change 0 ≤ u i + dt * (L *ᵥ u) i
  rw [hLi, show u i + dt * ((u j₀ - u i) / dx) =
    (1 - dt / dx) * u i + (dt / dx) * u j₀ by ring]
  have h_le : dt / dx ≤ 1 := (div_le_one hdx).mpr hdt
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr h_le) (hu i))
    (mul_nonneg (div_nonneg hdt0 hdx.le) (hu j₀))
end GodunovAndFullyDiscreteMonotonicity

section AlternativeStagePatterns
/-- Alternating 6-stage, 4-evaluation 2nd-order P-ERK tableau, evaluating stages `1, 3, 4, 6`
(`0, 2, 3, 5`). -/
noncomputable def perkAlternating46Tableau (c : Fin 6 → ℝ) (a43 a64 : ℝ) : ButcherTableau 6 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 0 => c 1 | 2, 0 => c 2 | 3, 0 => c 3 - a43 | 3, 2 => a43
    | 4, 0 => c 4 | 5, 0 => c 5 - a64 | 5, 3 => a64 | _, _ => 0
  weights := perk2MidpointWeights 6
  nodes := c
theorem perkAlternating46Tableau_def (c : Fin 6 → ℝ) (a43 a64 : ℝ) :
    perkAlternating46Tableau c a43 a64 = ⟨Matrix.of fun i j ↦ match i.1, j.1 with
      | 1, 0 => c 1 | 2, 0 => c 2 | 3, 0 => c 3 - a43 | 3, 2 => a43
      | 4, 0 => c 4 | 5, 0 => c 5 - a64 | 5, 3 => a64 | _, _ => 0,
      perk2MidpointWeights 6, c⟩ := by rfl
/-- Early-shared 6-stage, 4-evaluation 2nd-order P-ERK tableau, evaluating stages `1, 2, 3, 6`
(`0, 1, 2, 5`). -/
noncomputable def perkEarlyShared46Tableau (c : Fin 6 → ℝ) (a32 a63 : ℝ) : ButcherTableau 6 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 0 => c 1 | 2, 0 => c 2 - a32 | 2, 1 => a32
    | 3, 0 => c 3 | 4, 0 => c 4 | 5, 0 => c 5 - a63 | 5, 2 => a63 | _, _ => 0
  weights := perk2MidpointWeights 6
  nodes := c
theorem perkEarlyShared46Tableau_def (c : Fin 6 → ℝ) (a32 a63 : ℝ) :
    perkEarlyShared46Tableau c a32 a63 = ⟨Matrix.of fun i j ↦ match i.1, j.1 with
      | 1, 0 => c 1 | 2, 0 => c 2 - a32 | 2, 1 => a32
      | 3, 0 => c 3 | 4, 0 => c 4 | 5, 0 => c 5 - a63 | 5, 2 => a63 | _, _ => 0,
      perk2MidpointWeights 6, c⟩ := by rfl
/-- Both `perkAlternating46Tableau` and `perkEarlyShared46Tableau` are explicit, node-consistent
(when `c 0 = 0`), and order-2 accurate (when `c 5 = 1 / 2`). -/
theorem perkAlternating46_and_earlyShared46_orderTwo {c : Fin 6 → ℝ} (hc0 : c 0 = 0)
    (hc5 : c 5 = 1 / 2) (a43 a64 a32 a63 : ℝ) :
    let Talt := perkAlternating46Tableau c a43 a64
    let Tear := perkEarlyShared46Tableau c a32 a63
    Talt.IsExplicit ∧ Talt.IsNodeConsistent ∧ Talt.IsOrderTwo ∧
      Tear.IsExplicit ∧ Tear.IsNodeConsistent ∧ Tear.IsOrderTwo := by
  intro Talt Tear
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ButcherTableau.isExplicit_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Talt, perkAlternating46Tableau]
  · intro i; fin_cases i <;> simp [Talt, perkAlternating46Tableau, Fin.sum_univ_six, hc0]
  · rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff, Fin.sum_univ_six,
      Fin.sum_univ_six]
    norm_num [Talt, perkAlternating46Tableau, perk2MidpointWeights_apply, hc5]
  · rw [ButcherTableau.isExplicit_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Tear, perkEarlyShared46Tableau]
  · intro i; fin_cases i <;> simp [Tear, perkEarlyShared46Tableau, Fin.sum_univ_six, hc0]
  · rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff, Fin.sum_univ_six,
      Fin.sum_univ_six]
    norm_num [Tear, perkEarlyShared46Tableau, perk2MidpointWeights_apply, hc5]

private noncomputable def perkBase46SubTableau : ButcherTableau 6 :=
  perk2MidpointTableau 6 perkClassic46Nodes ![0, 0, 1, 1, 1, 1]

private noncomputable def perkClassic46SubTableau : ButcherTableau 6 :=
  perk2MidpointTableau 6 perkClassic46Nodes ![0, 0, 0, 0, 1, 1]

private noncomputable def perkAlt46SubTableau : ButcherTableau 6 :=
  perkAlternating46Tableau perkClassic46Nodes (9 / 8) (4 / 3)

private noncomputable def perkEar46SubTableau : ButcherTableau 6 :=
  perkEarlyShared46Tableau perkClassic46Nodes (3 / 2) 2

private noncomputable def godunovTwoCellL : Matrix (Fin 2) (Fin 2) ℝ :=
  godunovUpwindMatrix (fun _ : Fin 2 ↦ (1 : ℝ))

private lemma godunovTwoCellL_mulVec_zero (u : Fin 2 → ℝ) :
    (godunovTwoCellL *ᵥ u) 0 = u 1 - u 0 := by
  simp [godunovTwoCellL, Matrix.mulVec, dotProduct, Fin.sum_univ_two, godunovUpwindMatrix_apply]
  ring

private lemma godunovTwoCellL_mulVec_one (u : Fin 2 → ℝ) :
    (godunovTwoCellL *ᵥ u) 1 = u 0 - u 1 := by
  simp [godunovTwoCellL, Matrix.mulVec, dotProduct, Fin.sum_univ_two, godunovUpwindMatrix_apply]
  ring

private lemma mask_godunovTwoCellL_zero (r : Fin 2) (u : Fin 2 → ℝ) :
    (maskMatrix id r *ᵥ (godunovTwoCellL *ᵥ u)) 0 = if r = 0 then u 1 - u 0 else 0 := by
  fin_cases r <;> simp [godunovTwoCellL_mulVec_zero]

private lemma mask_godunovTwoCellL_one (r : Fin 2) (u : Fin 2 → ℝ) :
    (maskMatrix id r *ᵥ (godunovTwoCellL *ᵥ u)) 1 = if r = 1 then u 0 - u 1 else 0 := by
  fin_cases r <;> simp [godunovTwoCellL_mulVec_one]

private noncomputable def godunovPairY (T : ButcherTableau 6) (i : Fin 6) : Fin 2 → ℝ :=
  (partitionEquiv id).symm
    ((⟨![perkBase46SubTableau, T]⟩ : MultirateButcherTableau 2 6).explicitStagesNonauto
      (fun _ v ↦ partitionEquiv id (godunovTwoCellL *ᵥ (partitionEquiv id).symm v)) 0 1
      (partitionEquiv id (![0, 1] : Fin 2 → ℝ)) i)

private lemma godunovPairY_zero (T : ButcherTableau 6) : godunovPairY T 0 = ![0, 1] := by
  ext m; rw [godunovPairY, partitionEquiv_symm_apply,
    MultirateButcherTableau.explicitStagesNonauto_apply]
  simp [partitionEquiv_apply]

private lemma godunovPairY_apply_zero (T : ButcherTableau 6) (i : Fin 6) :
    godunovPairY T i 0 = ∑ j : Fin 6,
      if j.1 < i.1 then perkBase46SubTableau.matrix i j *
        (godunovPairY T j 1 - godunovPairY T j 0) else 0 := by
  have h := congrFun (explicitStagesNonauto_eq_maskMatrix id
    (⟨![perkBase46SubTableau, T]⟩ : MultirateButcherTableau 2 6)
    (fun _ u ↦ godunovTwoCellL *ᵥ u) 0 1 (![0, 1]) i) 0
  change godunovPairY T i 0 = _ at h
  rw [h]; simp only [Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_one, one_mul, zero_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hji
  · simp only [godunovPairY, Pi.smul_apply, smul_eq_mul, mask_godunovTwoCellL_zero, ↓reduceIte,
      one_ne_zero, mul_zero, add_zero]
  · simp

private lemma godunovPairY_apply_one (T : ButcherTableau 6) (i : Fin 6) :
    godunovPairY T i 1 = 1 + ∑ j : Fin 6,
      if j.1 < i.1 then T.matrix i j * (godunovPairY T j 0 - godunovPairY T j 1) else 0 := by
  have h := congrFun (explicitStagesNonauto_eq_maskMatrix id
    (⟨![perkBase46SubTableau, T]⟩ : MultirateButcherTableau 2 6)
    (fun _ u ↦ godunovTwoCellL *ᵥ u) 0 1 (![0, 1]) i) 1
  change godunovPairY T i 1 = _ at h
  rw [h]; simp only [Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, one_mul]
  congr 1; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hji
  · simp only [godunovPairY, Pi.smul_apply, smul_eq_mul, mask_godunovTwoCellL_one, ↓reduceIte,
      zero_ne_one, mul_zero, zero_add]
  · simp

private lemma godunovPairY_one (T : ButcherTableau 6)
    (hT10 : T.matrix 1 0 = 1 / 10) :
    godunovPairY T 1 0 = 1 / 10 ∧ godunovPairY T 1 1 = 9 / 10 := by
  constructor
  · rw [godunovPairY_apply_zero, Fin.sum_univ_six, godunovPairY_zero]
    norm_num [perkBase46SubTableau, perk2MidpointTableau_def, perkTwoColTableau_def,
      perkClassic46Nodes_def]
  · rw [godunovPairY_apply_one, Fin.sum_univ_six, godunovPairY_zero]
    norm_num [hT10]

private lemma godunovPair_step_zero (T : ButcherTableau 6) (hT : T.IsExplicit) :
    (perkDiscreteStepMatrix ⟨![perkBase46SubTableau, T]⟩ id godunovTwoCellL 1 *ᵥ ![0, 1]) 0 =
      godunovPairY T 5 1 - godunovPairY T 5 0 := by
  have hexp : (⟨![perkBase46SubTableau, T]⟩ : MultirateButcherTableau 2 6).IsExplicit :=
    fun r ↦ by
      fin_cases r
      · exact perkTwoColTableau_isExplicit _ _ _ _
      · exact hT
  rw [perkDiscreteStepMatrix_mulVec_eq_explicitStep hexp,
    explicitStepNonauto_eq_maskMatrix id ⟨![perkBase46SubTableau, T]⟩
      (fun _ u ↦ godunovTwoCellL *ᵥ u) 0 1 (![0, 1])]
  simp only [Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_one, one_mul, Fin.sum_univ_six, zero_add,
    mask_godunovTwoCellL_zero, ↓reduceIte, one_ne_zero, mul_zero, add_zero]
  norm_num [perkBase46SubTableau, perk2MidpointTableau_def, perkTwoColTableau_def,
    perk2MidpointWeights_apply, godunovPairY]

private lemma perkClassic46SubTableau_stabilityFunction (z : ℂ) :
    perkClassic46SubTableau.stabilityFunction z =
      1 + z + (1 / 2 : ℂ) * z ^ 2 + (2 / 5 : ℂ) * z ^ 3 + (3 / 10 : ℂ) * z ^ 4 := by
  have h := perk2MidpointTableau_stabilityFunction (s := 6) (E := 4) (by omega) (by omega)
    (c := perkClassic46Nodes) (aSub := ![0, 0, 0, 0, 1, 1]) (by norm_num [perkClassic46Nodes_def])
    (fun i hi2 hi3 ↦ by fin_cases i <;> simp_all) z
  rw [perkClassic46SubTableau, h, show Finset.Icc 3 4 = {3, 4} by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton,
    show Finset.Icc (6 + 2 - 3) (6 - 1) = {5} by decide,
    show Finset.Icc (6 + 2 - 4) (6 - 1) = {4, 5} by decide, Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num [perkFinAt_def, perkClassic46Nodes_def]; ring

private lemma perkAlt46SubTableau_stabilityFunction (z : ℂ) :
    perkAlt46SubTableau.stabilityFunction z =
      1 + z + (1 / 2 : ℂ) * z ^ 2 + (2 / 5 : ℂ) * z ^ 3 + (3 / 10 : ℂ) * z ^ 4 := by
  have hdet : (perkAlt46SubTableau.stabilityPencil z).det = 1 := by
    have hlt : (perkAlt46SubTableau.stabilityPencil z).IsLowerTriangular := by
      intro i j hij; simp only [OrderDual.toDual_lt_toDual] at hij
      fin_cases i <;> fin_cases j <;> simp at hij
      all_goals norm_num [perkAlt46SubTableau, perkAlternating46Tableau,
        ButcherTableau.stabilityPencil_apply]
    rw [Matrix.det_of_isLowerTriangular _ hlt, Fin.prod_univ_six]
    norm_num [perkAlt46SubTableau, perkAlternating46Tableau, ButcherTableau.stabilityPencil_apply]
  rw [perkAlt46SubTableau.stabilityFunction_of_det_ne_zero (hdet ▸ one_ne_zero)]
  have hinv : (perkAlt46SubTableau.stabilityPencil z)⁻¹ *ᵥ (1 : Fin 6 → ℂ) =
      ![1, 1 + (1 / 10 : ℂ) * z, 1 + (2 / 10 : ℂ) * z,
        1 + (3 / 10 : ℂ) * z + (9 / 40 : ℂ) * z ^ 2, 1 + (4 / 10 : ℂ) * z,
        1 + (5 / 10 : ℂ) * z + (2 / 5 : ℂ) * z ^ 2 + (3 / 10 : ℂ) * z ^ 3] := by
    have hu : IsUnit (perkAlt46SubTableau.stabilityPencil z) := by
      rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact isUnit_one
    apply Matrix.mulVec_injective_of_isUnit hu
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hdet ▸ isUnit_one), Matrix.one_mulVec]
    ext i; fin_cases i <;> simp [perkAlt46SubTableau, perkAlternating46Tableau,
      perkClassic46Nodes_def, ButcherTableau.stabilityPencil_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six] <;> ring
  rw [hinv]; simp [perkAlt46SubTableau, perkAlternating46Tableau,
    ButcherTableau.complexWeights_apply, perk2MidpointWeights_apply, dotProduct,
    Fin.sum_univ_six]; ring

private lemma perkEar46SubTableau_stabilityFunction (z : ℂ) :
    perkEar46SubTableau.stabilityFunction z =
      1 + z + (1 / 2 : ℂ) * z ^ 2 + (2 / 5 : ℂ) * z ^ 3 + (3 / 10 : ℂ) * z ^ 4 := by
  have hdet : (perkEar46SubTableau.stabilityPencil z).det = 1 := by
    have hlt : (perkEar46SubTableau.stabilityPencil z).IsLowerTriangular := by
      intro i j hij; simp only [OrderDual.toDual_lt_toDual] at hij
      fin_cases i <;> fin_cases j <;> simp at hij
      all_goals norm_num [perkEar46SubTableau, perkEarlyShared46Tableau,
        ButcherTableau.stabilityPencil_apply]
    rw [Matrix.det_of_isLowerTriangular _ hlt, Fin.prod_univ_six]
    norm_num [perkEar46SubTableau, perkEarlyShared46Tableau, ButcherTableau.stabilityPencil_apply]
  rw [perkEar46SubTableau.stabilityFunction_of_det_ne_zero (hdet ▸ one_ne_zero)]
  have hinv : (perkEar46SubTableau.stabilityPencil z)⁻¹ *ᵥ (1 : Fin 6 → ℂ) =
      ![1, 1 + (1 / 10 : ℂ) * z, 1 + (2 / 10 : ℂ) * z + (3 / 20 : ℂ) * z ^ 2,
        1 + (3 / 10 : ℂ) * z, 1 + (4 / 10 : ℂ) * z,
        1 + (5 / 10 : ℂ) * z + (2 / 5 : ℂ) * z ^ 2 + (3 / 10 : ℂ) * z ^ 3] := by
    have hu : IsUnit (perkEar46SubTableau.stabilityPencil z) := by
      rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact isUnit_one
    apply Matrix.mulVec_injective_of_isUnit hu
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hdet ▸ isUnit_one), Matrix.one_mulVec]
    ext i; fin_cases i <;> simp [perkEar46SubTableau, perkEarlyShared46Tableau,
      perkClassic46Nodes_def, ButcherTableau.stabilityPencil_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six] <;> ring
  rw [hinv]; simp [perkEar46SubTableau, perkEarlyShared46Tableau,
    ButcherTableau.complexWeights_apply, perk2MidpointWeights_apply, dotProduct,
    Fin.sum_univ_six]; ring

private lemma perkClassic46SubTableau_step_zero :
    (perkDiscreteStepMatrix ⟨![perkBase46SubTableau, perkClassic46SubTableau]⟩
      id godunovTwoCellL 1 *ᵥ ![0, 1]) 0 = 0 := by
  have h1 := godunovPairY_one perkClassic46SubTableau (by
    norm_num [perkClassic46SubTableau, perk2MidpointTableau_def, perkTwoColTableau_def,
      perkClassic46Nodes_def])
  have h20 : godunovPairY perkClassic46SubTableau 2 0 = 0 := by
    rw [godunovPairY_apply_zero, Fin.sum_univ_six, godunovPairY_zero, h1.1, h1.2]
    norm_num [perkBase46SubTableau, perk2MidpointTableau_def, perkTwoColTableau_def,
      perkClassic46Nodes_def]
  have h21 : godunovPairY perkClassic46SubTableau 2 1 = 4 / 5 := by
    rw [godunovPairY_apply_one, Fin.sum_univ_six, godunovPairY_zero]
    norm_num [perkClassic46SubTableau, perk2MidpointTableau_def, perkTwoColTableau_def,
      perkClassic46Nodes_def]
  have h30 : godunovPairY perkClassic46SubTableau 3 0 = 1 / 10 := by
    rw [godunovPairY_apply_zero, Fin.sum_univ_six, godunovPairY_zero, h20, h21]
    norm_num [perkBase46SubTableau, perk2MidpointTableau_def, perkTwoColTableau_def,
      perkClassic46Nodes_def]
  have h31 : godunovPairY perkClassic46SubTableau 3 1 = 7 / 10 := by
    rw [godunovPairY_apply_one, Fin.sum_univ_six, godunovPairY_zero]
    norm_num [perkClassic46SubTableau, perk2MidpointTableau_def, perkTwoColTableau_def,
      perkClassic46Nodes_def]
  have h40 : godunovPairY perkClassic46SubTableau 4 0 = 0 := by
    rw [godunovPairY_apply_zero, Fin.sum_univ_six, godunovPairY_zero, h30, h31]
    norm_num [perkBase46SubTableau, perk2MidpointTableau_def, perkTwoColTableau_def,
      perkClassic46Nodes_def]
  have h41 : godunovPairY perkClassic46SubTableau 4 1 = 1 := by
    rw [godunovPairY_apply_one, Fin.sum_univ_six, godunovPairY_zero, h30, h31]
    norm_num [perkClassic46SubTableau, perk2MidpointTableau_def, perkTwoColTableau_def,
      perkClassic46Nodes_def]
  have h50 : godunovPairY perkClassic46SubTableau 5 0 = 1 / 2 := by
    rw [godunovPairY_apply_zero, Fin.sum_univ_six, godunovPairY_zero, h40, h41]
    norm_num [perkBase46SubTableau, perk2MidpointTableau_def, perkTwoColTableau_def,
      perkClassic46Nodes_def]
  have h51 : godunovPairY perkClassic46SubTableau 5 1 = 1 / 2 := by
    rw [godunovPairY_apply_one, Fin.sum_univ_six, godunovPairY_zero, h40, h41]
    norm_num [perkClassic46SubTableau, perk2MidpointTableau_def, perkTwoColTableau_def,
      perkClassic46Nodes_def]
  rw [godunovPair_step_zero perkClassic46SubTableau (perkTwoColTableau_isExplicit _ _ _ _),
    h50, h51]
  norm_num

private lemma perkAlt46SubTableau_step_zero :
    (perkDiscreteStepMatrix ⟨![perkBase46SubTableau, perkAlt46SubTableau]⟩
      id godunovTwoCellL 1 *ᵥ ![0, 1]) 0 = 103 / 120 := by
  have hexp : perkAlt46SubTableau.IsExplicit := by
    rw [ButcherTableau.isExplicit_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [perkAlt46SubTableau, perkAlternating46Tableau]
  have h1 := godunovPairY_one perkAlt46SubTableau (by
    norm_num [perkAlt46SubTableau, perkAlternating46Tableau, perkClassic46Nodes_def])
  have h20 : godunovPairY perkAlt46SubTableau 2 0 = 0 := by
    rw [godunovPairY_apply_zero, Fin.sum_univ_six, godunovPairY_zero, h1.1, h1.2]
    norm_num [perkBase46SubTableau, perk2MidpointTableau_def, perkTwoColTableau_def,
      perkClassic46Nodes_def]
  have h21 : godunovPairY perkAlt46SubTableau 2 1 = 4 / 5 := by
    rw [godunovPairY_apply_one, Fin.sum_univ_six, godunovPairY_zero]
    dsimp [perkAlt46SubTableau, perkAlternating46Tableau]
    norm_num [perkClassic46Nodes_def]
  have h30 : godunovPairY perkAlt46SubTableau 3 0 = 1 / 10 := by
    rw [godunovPairY_apply_zero, Fin.sum_univ_six, godunovPairY_zero, h20, h21]
    norm_num [perkBase46SubTableau, perk2MidpointTableau_def, perkTwoColTableau_def,
      perkClassic46Nodes_def]
  have h31 : godunovPairY perkAlt46SubTableau 3 1 = 37 / 40 := by
    rw [godunovPairY_apply_one, Fin.sum_univ_six, godunovPairY_zero, h20, h21]
    dsimp [perkAlt46SubTableau, perkAlternating46Tableau]
    norm_num [perkClassic46Nodes_def]
  have h40 : godunovPairY perkAlt46SubTableau 4 0 = 9 / 40 := by
    rw [godunovPairY_apply_zero, Fin.sum_univ_six, godunovPairY_zero, h30, h31]
    norm_num [perkBase46SubTableau, perk2MidpointTableau_def, perkTwoColTableau_def,
      perkClassic46Nodes_def]
  have h41 : godunovPairY perkAlt46SubTableau 4 1 = 3 / 5 := by
    rw [godunovPairY_apply_one, Fin.sum_univ_six, godunovPairY_zero]
    dsimp [perkAlt46SubTableau, perkAlternating46Tableau]
    norm_num [perkClassic46Nodes_def]
  have h50 : godunovPairY perkAlt46SubTableau 5 0 = -(1 / 8) := by
    rw [godunovPairY_apply_zero, Fin.sum_univ_six, godunovPairY_zero, h40, h41]
    norm_num [perkBase46SubTableau, perk2MidpointTableau_def, perkTwoColTableau_def,
      perkClassic46Nodes_def]
  have h51 : godunovPairY perkAlt46SubTableau 5 1 = 11 / 15 := by
    rw [godunovPairY_apply_one, Fin.sum_univ_six, godunovPairY_zero, h30, h31]
    dsimp [perkAlt46SubTableau, perkAlternating46Tableau]
    norm_num [perkClassic46Nodes_def]
  rw [godunovPair_step_zero perkAlt46SubTableau hexp, h50, h51]; norm_num

private lemma perkEar46SubTableau_step_zero :
    (perkDiscreteStepMatrix ⟨![perkBase46SubTableau, perkEar46SubTableau]⟩
      id godunovTwoCellL 1 *ᵥ ![0, 1]) 0 = -(1 / 10) := by
  have hexp : perkEar46SubTableau.IsExplicit := by
    rw [ButcherTableau.isExplicit_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [perkEar46SubTableau, perkEarlyShared46Tableau]
  have h1 := godunovPairY_one perkEar46SubTableau (by
    norm_num [perkEar46SubTableau, perkEarlyShared46Tableau, perkClassic46Nodes_def])
  have h20 : godunovPairY perkEar46SubTableau 2 0 = 0 := by
    rw [godunovPairY_apply_zero, Fin.sum_univ_six, godunovPairY_zero, h1.1, h1.2]
    norm_num [perkBase46SubTableau, perk2MidpointTableau_def, perkTwoColTableau_def,
      perkClassic46Nodes_def]
  have h21 : godunovPairY perkEar46SubTableau 2 1 = 11 / 10 := by
    rw [godunovPairY_apply_one, Fin.sum_univ_six, godunovPairY_zero, h1.1, h1.2]
    dsimp [perkEar46SubTableau, perkEarlyShared46Tableau]
    norm_num [perkClassic46Nodes_def]
  have h30 : godunovPairY perkEar46SubTableau 3 0 = 2 / 5 := by
    rw [godunovPairY_apply_zero, Fin.sum_univ_six, godunovPairY_zero, h20, h21]
    norm_num [perkBase46SubTableau, perk2MidpointTableau_def, perkTwoColTableau_def,
      perkClassic46Nodes_def]
  have h31 : godunovPairY perkEar46SubTableau 3 1 = 7 / 10 := by
    rw [godunovPairY_apply_one, Fin.sum_univ_six, godunovPairY_zero]
    dsimp [perkEar46SubTableau, perkEarlyShared46Tableau]
    norm_num [perkClassic46Nodes_def]
  have h40 : godunovPairY perkEar46SubTableau 4 0 = -(3 / 10) := by
    rw [godunovPairY_apply_zero, Fin.sum_univ_six, godunovPairY_zero, h30, h31]
    norm_num [perkBase46SubTableau, perk2MidpointTableau_def, perkTwoColTableau_def,
      perkClassic46Nodes_def]
  have h41 : godunovPairY perkEar46SubTableau 4 1 = 3 / 5 := by
    rw [godunovPairY_apply_one, Fin.sum_univ_six, godunovPairY_zero]
    dsimp [perkEar46SubTableau, perkEarlyShared46Tableau]
    norm_num [perkClassic46Nodes_def]
  have h50 : godunovPairY perkEar46SubTableau 5 0 = 2 / 5 := by
    rw [godunovPairY_apply_zero, Fin.sum_univ_six, godunovPairY_zero, h40, h41]
    norm_num [perkBase46SubTableau, perk2MidpointTableau_def, perkTwoColTableau_def,
      perkClassic46Nodes_def]
  have h51 : godunovPairY perkEar46SubTableau 5 1 = 3 / 10 := by
    rw [godunovPairY_apply_one, Fin.sum_univ_six, godunovPairY_zero, h20, h21]
    dsimp [perkEar46SubTableau, perkEarlyShared46Tableau]
    norm_num [perkClassic46Nodes_def]
  rw [godunovPair_step_zero perkEar46SubTableau hexp, h50, h51]; norm_num

private noncomputable def perk3Nodes : Fin 4 → ℝ := ![0, 1 / 4, 1 / 3, 1 / 2]

private noncomputable def perk3CoarseTableau : ButcherTableau 4 :=
  perk2MidpointTableau 4 perk3Nodes ![0, 0, 0, 0]

private noncomputable def perk3FineTableau : ButcherTableau 4 :=
  perk2MidpointTableau 4 perk3Nodes ![0, 0, 1 / 4, 3 / 4]

private noncomputable def perk3Family : MultirateButcherTableau 2 4 :=
  ⟨![perk3CoarseTableau, perk3FineTableau]⟩

private def perk3Partition : Fin 3 → Fin 2 := ![0, 1, 1]

private noncomputable def godunovThreeCellL : Matrix (Fin 3) (Fin 3) ℝ :=
  godunovUpwindMatrix (fun _ : Fin 3 ↦ (1 : ℝ))

private noncomputable def perk3DCoarseExact : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 / 2, 1 / 2, 0], ![0, 1 / 2, 1 / 2], ![1 / 2, 0, 1 / 2]]

private noncomputable def perk3DFineExact : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![23 / 64, 1 / 32, 39 / 64], ![39 / 64, 23 / 64, 1 / 32],
    ![1 / 32, 39 / 64, 23 / 64]]

private noncomputable def perk3DExact : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![39 / 64, 9 / 64, 1 / 4], ![13 / 32, 19 / 64, 19 / 64],
    ![-(1 / 64), 9 / 16, 29 / 64]]

private lemma matrix_eq_of_mulVec_eq {n : ℕ} {M M' : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ u : Fin n → ℝ, M *ᵥ u = M' *ᵥ u) : M = M' := by
  ext i j
  have hij := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hij

private lemma godunovThreeCellL_mulVec (u : Fin 3 → ℝ) :
    (godunovThreeCellL *ᵥ u) 0 = u 2 - u 0 ∧
      (godunovThreeCellL *ᵥ u) 1 = u 0 - u 1 ∧
      (godunovThreeCellL *ᵥ u) 2 = u 1 - u 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp [godunovThreeCellL, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      godunovUpwindMatrix_apply]; ring)

private noncomputable def perkStageVec {R s N : ℕ} (P : MultirateButcherTableau R s)
    (π : Fin N → Fin R) (L : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) (i : Fin s) :
    Fin N → ℝ :=
  (partitionEquiv π).symm
    (P.explicitStagesNonauto (fun _ v ↦ partitionEquiv π (L *ᵥ (partitionEquiv π).symm v))
      0 1 (partitionEquiv π u) i)

private lemma perkStageVec_zero {R s N : ℕ} [NeZero s] (P : MultirateButcherTableau R s)
    (π : Fin N → Fin R) (L : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) :
    perkStageVec P π L u 0 = u := by
  ext m
  rw [perkStageVec, partitionEquiv_symm_apply, MultirateButcherTableau.explicitStagesNonauto_apply]
  simp [partitionEquiv_apply]

private lemma perkStageVec_apply {R s N : ℕ} (P : MultirateButcherTableau R s)
    (π : Fin N → Fin R) (L : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) (i : Fin s) (m : Fin N) :
    perkStageVec P π L u i m = u m + ∑ j : Fin s,
      if j.1 < i.1 then (P.tableau (π m)).matrix i j * (L *ᵥ perkStageVec P π L u j) m else 0 := by
  rw [perkStageVec, partitionEquiv_symm_apply, MultirateButcherTableau.explicitStagesNonauto_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, Finset.sum_apply,
    partitionEquiv_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · simp [perkStageVec, partitionEquiv_apply]
  · simp

private lemma perkStageVec_one_apply {R N : ℕ} (P : MultirateButcherTableau R 4)
    (π : Fin N → Fin R) (L : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) (m : Fin N) :
    perkStageVec P π L u 1 m = u m + (P.tableau (π m)).matrix 1 0 * (L *ᵥ u) m := by
  rw [perkStageVec_apply, Fin.sum_univ_four, perkStageVec_zero]
  simp

private lemma perkStageVec_two_apply {R N : ℕ} (P : MultirateButcherTableau R 4)
    (π : Fin N → Fin R) (L : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) (m : Fin N) :
    perkStageVec P π L u 2 m = u m + ((P.tableau (π m)).matrix 2 0 * (L *ᵥ u) m +
      (P.tableau (π m)).matrix 2 1 * (L *ᵥ perkStageVec P π L u 1) m) := by
  rw [perkStageVec_apply, Fin.sum_univ_four, perkStageVec_zero]
  simp

private lemma perkStageVec_three_apply {R N : ℕ} (P : MultirateButcherTableau R 4)
    (π : Fin N → Fin R) (L : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) (m : Fin N) :
    perkStageVec P π L u 3 m = u m + ((P.tableau (π m)).matrix 3 0 * (L *ᵥ u) m +
      (P.tableau (π m)).matrix 3 1 * (L *ᵥ perkStageVec P π L u 1) m +
      (P.tableau (π m)).matrix 3 2 * (L *ᵥ perkStageVec P π L u 2) m) := by
  rw [perkStageVec_apply, Fin.sum_univ_four, perkStageVec_zero]
  simp

private lemma perkDiscreteStepMatrix_midpoint4_mulVec_apply {R N : ℕ}
    {P : MultirateButcherTableau R 4} (hP : P.IsExplicit)
    (hw : ∀ r : Fin R, (P.tableau r).weights = perk2MidpointWeights 4)
    (π : Fin N → Fin R) (L : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) (m : Fin N) :
    (perkDiscreteStepMatrix P π L 1 *ᵥ u) m = u m + (L *ᵥ perkStageVec P π L u 3) m := by
  rw [perkDiscreteStepMatrix_mulVec_eq_explicitStep hP, partitionEquiv_symm_apply,
    MultirateButcherTableau.explicitStepNonauto_apply,
    MultirateButcherTableau.stageOutNonauto_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, partitionEquiv_apply, hw (π m),
    Fin.sum_univ_four, perk2MidpointWeights_apply]
  norm_num
  rfl

private lemma perk3Coarse_mat :
    perk3CoarseTableau.matrix 1 0 = 1 / 4 ∧
      perk3CoarseTableau.matrix 2 0 = 1 / 3 ∧ perk3CoarseTableau.matrix 2 1 = 0 ∧
      perk3CoarseTableau.matrix 3 0 = 1 / 2 ∧ perk3CoarseTableau.matrix 3 1 = 0 ∧
      perk3CoarseTableau.matrix 3 2 = 0 := by
  norm_num [perk3CoarseTableau, perk2MidpointTableau_def, perkTwoColTableau_matrix_apply,
    perk3Nodes]

private lemma perk3Fine_mat :
    perk3FineTableau.matrix 1 0 = 1 / 4 ∧
      perk3FineTableau.matrix 2 0 = 1 / 12 ∧ perk3FineTableau.matrix 2 1 = 1 / 4 ∧
      perk3FineTableau.matrix 3 0 = -(1 / 4) ∧ perk3FineTableau.matrix 3 1 = 0 ∧
      perk3FineTableau.matrix 3 2 = 3 / 4 := by
  norm_num [perk3FineTableau, perk2MidpointTableau_def, perkTwoColTableau_matrix_apply,
    perk3Nodes]

private lemma perk3DCoarse_eq :
    perkDiscreteStepMatrix ⟨![perk3CoarseTableau]⟩ (fun _ ↦ (0 : Fin 1)) godunovThreeCellL 1 =
      perk3DCoarseExact := by
  refine matrix_eq_of_mulVec_eq fun u ↦ ?_
  let P : MultirateButcherTableau 1 4 := ⟨![perk3CoarseTableau]⟩
  let π : Fin 3 → Fin 1 := fun _ ↦ 0
  have hP : P.IsExplicit := fun r ↦ by fin_cases r; exact perkTwoColTableau_isExplicit _ _ _ _
  have hw : ∀ r : Fin 1, (P.tableau r).weights = perk2MidpointWeights 4 := fun r ↦ by
    fin_cases r; rfl
  have hm := perk3Coarse_mat
  have hL := godunovThreeCellL_mulVec u
  have hY3 : ∀ m : Fin 3, perkStageVec P π godunovThreeCellL u 3 m =
      u m + (1 / 2 : ℝ) * (godunovThreeCellL *ᵥ u) m := fun m ↦ by
    rw [perkStageVec_three_apply]
    change u m + (perk3CoarseTableau.matrix 3 0 * (godunovThreeCellL *ᵥ u) m +
      perk3CoarseTableau.matrix 3 1 *
        (godunovThreeCellL *ᵥ perkStageVec P π godunovThreeCellL u 1) m +
      perk3CoarseTableau.matrix 3 2 *
        (godunovThreeCellL *ᵥ perkStageVec P π godunovThreeCellL u 2) m) = _
    rw [hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2]; ring
  have hLY3 := godunovThreeCellL_mulVec (perkStageVec P π godunovThreeCellL u 3)
  ext m
  change (perkDiscreteStepMatrix P π godunovThreeCellL 1 *ᵥ u) m = (perk3DCoarseExact *ᵥ u) m
  rw [perkDiscreteStepMatrix_midpoint4_mulVec_apply hP hw]
  match m with
  | 0 =>
    rw [hLY3.1, hY3 2, hY3 0, hL.1, hL.2.2]
    simp [perk3DCoarseExact, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  | 1 =>
    rw [hLY3.2.1, hY3 0, hY3 1, hL.1, hL.2.1]
    simp [perk3DCoarseExact, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  | 2 =>
    rw [hLY3.2.2, hY3 1, hY3 2, hL.2.1, hL.2.2]
    simp [perk3DCoarseExact, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

private lemma perk3DFine_eq :
    perkDiscreteStepMatrix ⟨![perk3FineTableau]⟩ (fun _ ↦ (0 : Fin 1)) godunovThreeCellL 1 =
      perk3DFineExact := by
  refine matrix_eq_of_mulVec_eq fun u ↦ ?_
  let P : MultirateButcherTableau 1 4 := ⟨![perk3FineTableau]⟩
  let π : Fin 3 → Fin 1 := fun _ ↦ 0
  have hP : P.IsExplicit := fun r ↦ by fin_cases r; exact perkTwoColTableau_isExplicit _ _ _ _
  have hw : ∀ r : Fin 1, (P.tableau r).weights = perk2MidpointWeights 4 := fun r ↦ by
    fin_cases r; rfl
  have hm := perk3Fine_mat
  have hL := godunovThreeCellL_mulVec u
  have hY1 : ∀ m : Fin 3, perkStageVec P π godunovThreeCellL u 1 m =
      u m + (1 / 4 : ℝ) * (godunovThreeCellL *ᵥ u) m := fun m ↦ by
    rw [perkStageVec_one_apply]
    change u m + perk3FineTableau.matrix 1 0 * (godunovThreeCellL *ᵥ u) m = _
    rw [hm.1]
  have hLY1 := godunovThreeCellL_mulVec (perkStageVec P π godunovThreeCellL u 1)
  have hY2 : ∀ m : Fin 3, perkStageVec P π godunovThreeCellL u 2 m =
      u m + ((1 / 12 : ℝ) * (godunovThreeCellL *ᵥ u) m +
        (1 / 4 : ℝ) * (godunovThreeCellL *ᵥ perkStageVec P π godunovThreeCellL u 1) m) :=
    fun m ↦ by
      rw [perkStageVec_two_apply]
      change u m + (perk3FineTableau.matrix 2 0 * (godunovThreeCellL *ᵥ u) m +
        perk3FineTableau.matrix 2 1 *
          (godunovThreeCellL *ᵥ perkStageVec P π godunovThreeCellL u 1) m) = _
      rw [hm.2.1, hm.2.2.1]
  have hLY2 := godunovThreeCellL_mulVec (perkStageVec P π godunovThreeCellL u 2)
  have hY3 : ∀ m : Fin 3, perkStageVec P π godunovThreeCellL u 3 m =
      u m + (-(1 / 4 : ℝ) * (godunovThreeCellL *ᵥ u) m +
        (3 / 4 : ℝ) * (godunovThreeCellL *ᵥ perkStageVec P π godunovThreeCellL u 2) m) :=
    fun m ↦ by
      rw [perkStageVec_three_apply]
      change u m + (perk3FineTableau.matrix 3 0 * (godunovThreeCellL *ᵥ u) m +
        perk3FineTableau.matrix 3 1 *
          (godunovThreeCellL *ᵥ perkStageVec P π godunovThreeCellL u 1) m +
        perk3FineTableau.matrix 3 2 *
          (godunovThreeCellL *ᵥ perkStageVec P π godunovThreeCellL u 2) m) = _
      rw [hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2]; ring
  have hLY3 := godunovThreeCellL_mulVec (perkStageVec P π godunovThreeCellL u 3)
  ext m
  change (perkDiscreteStepMatrix P π godunovThreeCellL 1 *ᵥ u) m = (perk3DFineExact *ᵥ u) m
  rw [perkDiscreteStepMatrix_midpoint4_mulVec_apply hP hw]
  match m with
  | 0 =>
    rw [hLY3.1, hY3 2, hY3 0, hLY2.1, hLY2.2.2, hY2 0, hY2 1, hY2 2, hLY1.1, hLY1.2.1, hLY1.2.2,
      hY1 0, hY1 1, hY1 2, hL.1, hL.2.1, hL.2.2]
    simp [perk3DFineExact, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  | 1 =>
    rw [hLY3.2.1, hY3 0, hY3 1, hLY2.1, hLY2.2.1, hY2 0, hY2 1, hY2 2, hLY1.1, hLY1.2.1, hLY1.2.2,
      hY1 0, hY1 1, hY1 2, hL.1, hL.2.1, hL.2.2]
    simp [perk3DFineExact, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  | 2 =>
    rw [hLY3.2.2, hY3 1, hY3 2, hLY2.2.1, hLY2.2.2, hY2 0, hY2 1, hY2 2, hLY1.1, hLY1.2.1,
      hLY1.2.2, hY1 0, hY1 1, hY1 2, hL.1, hL.2.1, hL.2.2]
    simp [perk3DFineExact, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

private lemma perk3D_eq :
    perkDiscreteStepMatrix perk3Family perk3Partition godunovThreeCellL 1 = perk3DExact := by
  refine matrix_eq_of_mulVec_eq fun u ↦ ?_
  have hP : perk3Family.IsExplicit := fun r ↦ by
    fin_cases r <;> exact perkTwoColTableau_isExplicit _ _ _ _
  have hw : ∀ r : Fin 2, (perk3Family.tableau r).weights = perk2MidpointWeights 4 := fun r ↦ by
    fin_cases r <;> rfl
  have hmc := perk3Coarse_mat
  have hmf := perk3Fine_mat
  have hL := godunovThreeCellL_mulVec u
  have hY1 : ∀ m : Fin 3, perkStageVec perk3Family perk3Partition godunovThreeCellL u 1 m =
      u m + (1 / 4 : ℝ) * (godunovThreeCellL *ᵥ u) m := fun m ↦ by
    rw [perkStageVec_one_apply]
    match m with
    | 0 =>
      change u 0 + perk3CoarseTableau.matrix 1 0 * (godunovThreeCellL *ᵥ u) 0 = _
      rw [hmc.1]
    | 1 =>
      change u 1 + perk3FineTableau.matrix 1 0 * (godunovThreeCellL *ᵥ u) 1 = _
      rw [hmf.1]
    | 2 =>
      change u 2 + perk3FineTableau.matrix 1 0 * (godunovThreeCellL *ᵥ u) 2 = _
      rw [hmf.1]
  have hLY1 := godunovThreeCellL_mulVec
    (perkStageVec perk3Family perk3Partition godunovThreeCellL u 1)
  have hY2_0 : perkStageVec perk3Family perk3Partition godunovThreeCellL u 2 0 =
      u 0 + (1 / 3 : ℝ) * (godunovThreeCellL *ᵥ u) 0 := by
    rw [perkStageVec_two_apply]
    change u 0 + (perk3CoarseTableau.matrix 2 0 * (godunovThreeCellL *ᵥ u) 0 +
      perk3CoarseTableau.matrix 2 1 *
        (godunovThreeCellL *ᵥ perkStageVec perk3Family perk3Partition godunovThreeCellL u 1) 0) = _
    rw [hmc.2.1, hmc.2.2.1]; ring
  have hY2_1 : perkStageVec perk3Family perk3Partition godunovThreeCellL u 2 1 =
      u 1 + ((1 / 12 : ℝ) * (godunovThreeCellL *ᵥ u) 1 + (1 / 4 : ℝ) *
        (godunovThreeCellL *ᵥ
          perkStageVec perk3Family perk3Partition godunovThreeCellL u 1) 1) := by
    rw [perkStageVec_two_apply]
    change u 1 + (perk3FineTableau.matrix 2 0 * (godunovThreeCellL *ᵥ u) 1 +
      perk3FineTableau.matrix 2 1 *
        (godunovThreeCellL *ᵥ perkStageVec perk3Family perk3Partition godunovThreeCellL u 1) 1) = _
    rw [hmf.2.1, hmf.2.2.1]
  have hY2_2 : perkStageVec perk3Family perk3Partition godunovThreeCellL u 2 2 =
      u 2 + ((1 / 12 : ℝ) * (godunovThreeCellL *ᵥ u) 2 + (1 / 4 : ℝ) *
        (godunovThreeCellL *ᵥ
          perkStageVec perk3Family perk3Partition godunovThreeCellL u 1) 2) := by
    rw [perkStageVec_two_apply]
    change u 2 + (perk3FineTableau.matrix 2 0 * (godunovThreeCellL *ᵥ u) 2 +
      perk3FineTableau.matrix 2 1 *
        (godunovThreeCellL *ᵥ perkStageVec perk3Family perk3Partition godunovThreeCellL u 1) 2) = _
    rw [hmf.2.1, hmf.2.2.1]
  have hLY2 := godunovThreeCellL_mulVec
    (perkStageVec perk3Family perk3Partition godunovThreeCellL u 2)
  have hY3_0 : perkStageVec perk3Family perk3Partition godunovThreeCellL u 3 0 =
      u 0 + (1 / 2 : ℝ) * (godunovThreeCellL *ᵥ u) 0 := by
    rw [perkStageVec_three_apply]
    change u 0 + (perk3CoarseTableau.matrix 3 0 * (godunovThreeCellL *ᵥ u) 0 +
      perk3CoarseTableau.matrix 3 1 *
        (godunovThreeCellL *ᵥ perkStageVec perk3Family perk3Partition godunovThreeCellL u 1) 0 +
      perk3CoarseTableau.matrix 3 2 *
        (godunovThreeCellL *ᵥ perkStageVec perk3Family perk3Partition godunovThreeCellL u 2) 0) = _
    rw [hmc.2.2.2.1, hmc.2.2.2.2.1, hmc.2.2.2.2.2]; ring
  have hY3_1 : perkStageVec perk3Family perk3Partition godunovThreeCellL u 3 1 =
      u 1 + (-(1 / 4 : ℝ) * (godunovThreeCellL *ᵥ u) 1 + (3 / 4 : ℝ) *
        (godunovThreeCellL *ᵥ
          perkStageVec perk3Family perk3Partition godunovThreeCellL u 2) 1) := by
    rw [perkStageVec_three_apply]
    change u 1 + (perk3FineTableau.matrix 3 0 * (godunovThreeCellL *ᵥ u) 1 +
      perk3FineTableau.matrix 3 1 *
        (godunovThreeCellL *ᵥ perkStageVec perk3Family perk3Partition godunovThreeCellL u 1) 1 +
      perk3FineTableau.matrix 3 2 *
        (godunovThreeCellL *ᵥ perkStageVec perk3Family perk3Partition godunovThreeCellL u 2) 1) = _
    rw [hmf.2.2.2.1, hmf.2.2.2.2.1, hmf.2.2.2.2.2]; ring
  have hY3_2 : perkStageVec perk3Family perk3Partition godunovThreeCellL u 3 2 =
      u 2 + (-(1 / 4 : ℝ) * (godunovThreeCellL *ᵥ u) 2 + (3 / 4 : ℝ) *
        (godunovThreeCellL *ᵥ
          perkStageVec perk3Family perk3Partition godunovThreeCellL u 2) 2) := by
    rw [perkStageVec_three_apply]
    change u 2 + (perk3FineTableau.matrix 3 0 * (godunovThreeCellL *ᵥ u) 2 +
      perk3FineTableau.matrix 3 1 *
        (godunovThreeCellL *ᵥ perkStageVec perk3Family perk3Partition godunovThreeCellL u 1) 2 +
      perk3FineTableau.matrix 3 2 *
        (godunovThreeCellL *ᵥ perkStageVec perk3Family perk3Partition godunovThreeCellL u 2) 2) = _
    rw [hmf.2.2.2.1, hmf.2.2.2.2.1, hmf.2.2.2.2.2]; ring
  have hLY3 := godunovThreeCellL_mulVec
    (perkStageVec perk3Family perk3Partition godunovThreeCellL u 3)
  ext m
  rw [perkDiscreteStepMatrix_midpoint4_mulVec_apply hP hw]
  match m with
  | 0 =>
    rw [hLY3.1, hY3_2, hY3_0, hLY2.2.2, hY2_1, hY2_2, hLY1.2.1, hLY1.2.2, hY1 0, hY1 1, hY1 2,
      hL.1, hL.2.1, hL.2.2]
    simp [perk3DExact, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  | 1 =>
    rw [hLY3.2.1, hY3_0, hY3_1, hLY2.2.1, hY2_0, hY2_1, hLY1.2.1, hY1 0, hY1 1, hL.1, hL.2.1]
    simp [perk3DExact, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  | 2 =>
    rw [hLY3.2.2, hY3_1, hY3_2, hLY2.2.1, hLY2.2.2, hY2_0, hY2_1, hY2_2, hLY1.2.1, hLY1.2.2,
      hY1 0, hY1 1, hY1 2, hL.1, hL.2.1, hL.2.2]
    simp [perk3DExact, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

private lemma norm_lt_one_of_quad_root {μ : ℂ} {b c r : ℝ} (hr0 : 0 ≤ r) (hrb : r + |b| < 1)
    (hquad : μ ^ 2 - 2 * (b : ℂ) * μ + (c : ℂ) = 0) (hdisc : |b ^ 2 - c| < r ^ 2) :
    ‖μ‖ < 1 := by
  have hsq : (μ - (b : ℂ)) ^ 2 = ((b ^ 2 - c : ℝ) : ℂ) := by
    push_cast; linear_combination hquad
  have hnorm_sq : ‖μ - (b : ℂ)‖ ^ 2 < r ^ 2 := by
    rw [← norm_pow, hsq, Complex.norm_real, Real.norm_eq_abs]
    exact hdisc
  have hnorm_lt : ‖μ - (b : ℂ)‖ < r := by
    nlinarith [norm_nonneg (μ - (b : ℂ))]
  have htri : ‖μ‖ ≤ ‖μ - (b : ℂ)‖ + |b| := by
    calc ‖μ‖ = ‖(μ - (b : ℂ)) + (b : ℂ)‖ := by ring_nf
      _ ≤ ‖μ - (b : ℂ)‖ + ‖(b : ℂ)‖ := norm_add_le _ _
      _ = ‖μ - (b : ℂ)‖ + |b| := by rw [Complex.norm_real, Real.norm_eq_abs]
  linarith

private lemma perk3DCoarseExact_charpoly_root {μ : ℂ}
    (hμ : (perk3DCoarseExact.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) : ‖μ‖ ≤ 1 := by
  have hdet : (Matrix.scalar (Fin 3) μ - perk3DCoarseExact.map (algebraMap ℝ ℂ)).det = 0 := by
    rw [← Matrix.eval_charpoly]; exact hμ
  rw [Matrix.det_fin_three] at hdet
  norm_num [Matrix.scalar_apply, Matrix.diagonal_apply, perk3DCoarseExact,
    map_div₀, map_one, map_zero, map_ofNat] at hdet
  have hfac : (μ - 1) * (μ ^ 2 - 2 * ((1 / 4 : ℝ) : ℂ) * μ + ((1 / 4 : ℝ) : ℂ)) = 0 := by
    push_cast; linear_combination hdet
  rcases mul_eq_zero.mp hfac with h1 | hq
  · rw [sub_eq_zero.mp h1, norm_one]
  · exact (norm_lt_one_of_quad_root (b := 1 / 4) (c := 1 / 4) (r := 1 / 2)
      (by norm_num) (by norm_num) hq (by norm_num)).le

private lemma perk3DFineExact_charpoly_root {μ : ℂ}
    (hμ : (perk3DFineExact.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) : ‖μ‖ ≤ 1 := by
  have hdet : (Matrix.scalar (Fin 3) μ - perk3DFineExact.map (algebraMap ℝ ℂ)).det = 0 := by
    rw [← Matrix.eval_charpoly]; exact hμ
  rw [Matrix.det_fin_three] at hdet
  norm_num [Matrix.scalar_apply, Matrix.diagonal_apply, perk3DFineExact,
    map_div₀, map_one, map_ofNat] at hdet
  have hfac : (μ - 1) * (μ ^ 2 - 2 * ((5 / 128 : ℝ) : ℂ) * μ + ((1033 / 4096 : ℝ) : ℂ)) = 0 := by
    push_cast; linear_combination hdet
  rcases mul_eq_zero.mp hfac with h1 | hq
  · rw [sub_eq_zero.mp h1, norm_one]
  · exact (norm_lt_one_of_quad_root (b := 5 / 128) (c := 1033 / 4096) (r := 65 / 128)
      (by norm_num) (by norm_num) hq (by norm_num)).le

private lemma perk3DExact_charpoly_root {μ : ℂ}
    (hμ : (perk3DExact.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) (hne : μ ≠ 1) : ‖μ‖ < 1 := by
  have hdet : (Matrix.scalar (Fin 3) μ - perk3DExact.map (algebraMap ℝ ℂ)).det = 0 := by
    rw [← Matrix.eval_charpoly]; exact hμ
  rw [Matrix.det_fin_three] at hdet
  norm_num [Matrix.scalar_apply, Matrix.diagonal_apply, perk3DExact,
    map_div₀, map_neg, map_one, map_ofNat] at hdet
  have hfac : (μ - 1) * (μ ^ 2 - 2 * ((23 / 128 : ℝ) : ℂ) * μ + ((49 / 4096 : ℝ) : ℂ)) = 0 := by
    push_cast; linear_combination hdet
  rcases mul_eq_zero.mp hfac with h1 | hq
  · exact (hne (sub_eq_zero.mp h1)).elim
  · exact norm_lt_one_of_quad_root (b := 23 / 128) (c := 49 / 4096) (r := 19 / 128)
      (by norm_num) (by norm_num) hq (by norm_num)

/-- **Uniform-Mesh Linearly Stable Monotonicity Violation (Sections 3.2.2–3.2.3)**: pairing the
explicit, internally consistent, shared-weight
2nd-order P-ERK schemes `Tcoarse = perk2MidpointTableau 4 c ![0, 0, 0, 0]` (`E = 2`) and
`Tfine = perk2MidpointTableau 4 c ![0, 0, 1 / 4, 3 / 4]` (`E = 4`) on
`c = ![0, 1 / 4, 1 / 3, 1 / 2]` over the uniform 3-cell periodic Godunov upwind matrix
`L = godunovUpwindMatrix (fun _ : Fin 3 ↦ 1)` with `dt = 1` and partition `π = ![0, 1, 1]` yields
standalone schemes `Dcoarse` and `Dfine` that are both Harten monotonicity-preserving and linearly
stable (`‖μ‖ ≤ 1`), as well as a linearly stable partitioned step matrix `D` whose non-unit
eigenvalues satisfy `‖μ‖ < 1`, yet `D` loses Harten monotonicity purely due to partitioning
(`D 2 0 = -(1 / 64) < 0`). -/
theorem perk2_uniform_godunov_not_isMonotonicityPreserving :
    let c : Fin 4 → ℝ := ![0, 1 / 4, 1 / 3, 1 / 2]
    let Tcoarse := perk2MidpointTableau 4 c ![0, 0, 0, 0]
    let Tfine := perk2MidpointTableau 4 c ![0, 0, 1 / 4, 3 / 4]
    let P : MultirateButcherTableau 2 4 := ⟨![Tcoarse, Tfine]⟩
    let π : Fin 3 → Fin 2 := ![0, 1, 1]
    let L := godunovUpwindMatrix (fun _ : Fin 3 ↦ (1 : ℝ))
    let D := perkDiscreteStepMatrix P π L 1
    let Dcoarse := perkDiscreteStepMatrix ⟨![Tcoarse]⟩ (fun _ ↦ (0 : Fin 1)) L 1
    let Dfine := perkDiscreteStepMatrix ⟨![Tfine]⟩ (fun _ ↦ (0 : Fin 1)) L 1
    P.IsExplicit ∧ P.IsInternallyConsistent ∧ P.HasSharedWeights ∧ P.IsPSeriesOrderTwo ∧
      IsMonotonicityPreservingMatrix Dcoarse ∧ IsMonotonicityPreservingMatrix Dfine ∧
      (∀ μ : ℂ, (Dcoarse.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → ‖μ‖ ≤ 1) ∧
      (∀ μ : ℂ, (Dfine.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → ‖μ‖ ≤ 1) ∧
      (∀ μ : ℂ, (D.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → ‖μ‖ ≤ 1) ∧
      (∀ μ : ℂ, (D.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ ≠ 1 → ‖μ‖ < 1) ∧
      D 2 0 = -(1 / 64) ∧ ¬ IsMonotonicityPreservingMatrix D := by
  intro c Tcoarse Tfine P π L D Dcoarse Dfine
  change perk3Family.IsExplicit ∧ perk3Family.IsInternallyConsistent ∧
    perk3Family.HasSharedWeights ∧ perk3Family.IsPSeriesOrderTwo ∧
    IsMonotonicityPreservingMatrix
      (perkDiscreteStepMatrix ⟨![perk3CoarseTableau]⟩ (fun _ ↦ (0 : Fin 1))
        godunovThreeCellL 1) ∧
    IsMonotonicityPreservingMatrix
      (perkDiscreteStepMatrix ⟨![perk3FineTableau]⟩ (fun _ ↦ (0 : Fin 1))
        godunovThreeCellL 1) ∧
    (∀ μ : ℂ, ((perkDiscreteStepMatrix ⟨![perk3CoarseTableau]⟩ (fun _ ↦ (0 : Fin 1))
      godunovThreeCellL 1).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → ‖μ‖ ≤ 1) ∧
    (∀ μ : ℂ, ((perkDiscreteStepMatrix ⟨![perk3FineTableau]⟩ (fun _ ↦ (0 : Fin 1))
      godunovThreeCellL 1).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → ‖μ‖ ≤ 1) ∧
    (∀ μ : ℂ, ((perkDiscreteStepMatrix perk3Family perk3Partition
      godunovThreeCellL 1).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → ‖μ‖ ≤ 1) ∧
    (∀ μ : ℂ, ((perkDiscreteStepMatrix perk3Family perk3Partition
      godunovThreeCellL 1).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ ≠ 1 → ‖μ‖ < 1) ∧
    perkDiscreteStepMatrix perk3Family perk3Partition godunovThreeCellL 1 2 0 = -(1 / 64) ∧
    ¬ IsMonotonicityPreservingMatrix
      (perkDiscreteStepMatrix perk3Family perk3Partition godunovThreeCellL 1)
  have hexp : perk3Family.IsExplicit := fun r ↦ by
    fin_cases r <;> exact perkTwoColTableau_isExplicit _ _ _ _
  have hnc0 : perk3CoarseTableau.IsNodeConsistent :=
    perkTwoColTableau_isNodeConsistent (by norm_num [perk3Nodes]) _ _
  have hnc1 : perk3FineTableau.IsNodeConsistent :=
    perkTwoColTableau_isNodeConsistent (by norm_num [perk3Nodes]) _ _
  have hic : perk3Family.IsInternallyConsistent :=
    ⟨fun r ↦ by fin_cases r; exacts [hnc0, hnc1],
      fun r₁ r₂ ↦ by fin_cases r₁ <;> fin_cases r₂ <;> rfl⟩
  have hsw : perk3Family.HasSharedWeights :=
    fun r₁ r₂ ↦ by fin_cases r₁ <;> fin_cases r₂ <;> rfl
  have ho2 : perk3CoarseTableau.IsOrderTwo :=
    perk2MidpointTableau_isOrderTwo (s := 4) (by omega) (by norm_num [perk3Nodes]) _
  have hp2 : perk3Family.IsPSeriesOrderTwo :=
    (isPSeriesOrderTwo_iff_of_shared hic hsw 0).mpr ho2
  rw [perk3DCoarse_eq, perk3DFine_eq, perk3D_eq]
  have hmonC : IsMonotonicityPreservingMatrix perk3DCoarseExact := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [perk3DCoarseExact]
  have hmonF : IsMonotonicityPreservingMatrix perk3DFineExact := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [perk3DFineExact]
  have hD20 : perk3DExact 2 0 = -(1 / 64) := by norm_num [perk3DExact]
  refine ⟨hexp, hic, hsw, hp2, hmonC, hmonF, fun _ h ↦ perk3DCoarseExact_charpoly_root h,
    fun _ h ↦ perk3DFineExact_charpoly_root h, fun μ h ↦ ?_,
    fun _ h hne ↦ perk3DExact_charpoly_root h hne, hD20, fun hmon ↦ ?_⟩
  · by_cases h1 : μ = 1
    · rw [h1, norm_one]
    · exact (perk3DExact_charpoly_root h h1).le
  · linarith [hmon 2 0, hD20]

/-- **Partitioned Stage-Pattern Separation (`\label{fig:uPlot_Comparison}`, lines 950–960)**:
on `c = perkClassic46Nodes`, the classic (`aSub = ![0, 0, 0, 0, 1, 1]`), alternating
(`a43 = 9 / 8, a64 = 4 / 3`), and early-shared (`a32 = 3 / 2, a63 = 2`) 4-evaluation 2nd-order
tableaus all share the identical standalone stability function
`1 + z + (1 / 2) z^2 + (2 / 5) z^3 + (3 / 10) z^4`, yet pairing each with the internally
consistent, shared-weight companion
`Tbase = perk2MidpointTableau 6 perkClassic46Nodes ![0, 0, 1, 1, 1, 1]` on the uniform 2-cell
Godunov upwind matrix `godunovUpwindMatrix (fun _ : Fin 2 ↦ 1)` yields pairwise distinct
partitioned step outputs (`0`, `103 / 120`, and `-1 / 10`). -/
theorem perk_stage_pattern_partitioned_separation :
    let Tcls := perk2MidpointTableau 6 perkClassic46Nodes ![0, 0, 0, 0, 1, 1]
    let Talt := perkAlternating46Tableau perkClassic46Nodes (9 / 8) (4 / 3)
    let Tear := perkEarlyShared46Tableau perkClassic46Nodes (3 / 2) 2
    let Tbase := perk2MidpointTableau 6 perkClassic46Nodes ![0, 0, 1, 1, 1, 1]
    let L := godunovUpwindMatrix (fun _ : Fin 2 ↦ (1 : ℝ))
    (∀ z : ℂ, Tcls.stabilityFunction z =
        1 + z + (1 / 2 : ℂ) * z ^ 2 + (2 / 5 : ℂ) * z ^ 3 + (3 / 10 : ℂ) * z ^ 4) ∧
      (∀ z : ℂ, Talt.stabilityFunction z = Tcls.stabilityFunction z) ∧
      (∀ z : ℂ, Tear.stabilityFunction z = Tcls.stabilityFunction z) ∧
      (perkDiscreteStepMatrix ⟨![Tbase, Tcls]⟩ id L 1 *ᵥ ![0, 1]) 0 = 0 ∧
      (perkDiscreteStepMatrix ⟨![Tbase, Talt]⟩ id L 1 *ᵥ ![0, 1]) 0 = 103 / 120 ∧
      (perkDiscreteStepMatrix ⟨![Tbase, Tear]⟩ id L 1 *ᵥ ![0, 1]) 0 = -(1 / 10) :=
  ⟨perkClassic46SubTableau_stabilityFunction,
    fun z ↦ (perkAlt46SubTableau_stabilityFunction z).trans
      (perkClassic46SubTableau_stabilityFunction z).symm,
    fun z ↦ (perkEar46SubTableau_stabilityFunction z).trans
      (perkClassic46SubTableau_stabilityFunction z).symm,
    perkClassic46SubTableau_step_zero,
    perkAlt46SubTableau_step_zero,
    perkEar46SubTableau_step_zero⟩
end AlternativeStagePatterns

section TotalVariationSeminorm
/-- Periodic discrete total variation seminorm
$\|U\|_{\mathrm{TV}} = \sum_{i=0}^N |U_{(i + 1) \bmod (N + 1)} - U_i|$
(`\label{subsubsec:NonlinearStabPERK_NonUniform}`, line 990). -/
noncomputable def periodicTVNorm {N : ℕ} (u : Fin (N + 1) → ℝ) : ℝ :=
  ∑ i : Fin (N + 1), |u ⟨(i.1 + 1) % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩ - u i|
theorem periodicTVNorm_def {N : ℕ} (u : Fin (N + 1) → ℝ) : periodicTVNorm u =
    ∑ i : Fin (N + 1), |u ⟨(i.1 + 1) % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩ - u i| := by rfl
/-- Non-negativity of `periodicTVNorm`. -/
theorem periodicTVNorm_nonneg {N : ℕ} (u : Fin (N + 1) → ℝ) : 0 ≤ periodicTVNorm u :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
/-- `periodicTVNorm` vanishes on every constant state `fun _ ↦ c`. -/
theorem periodicTVNorm_const (N : ℕ) (c : ℝ) :
    periodicTVNorm (fun _ : Fin (N + 1) ↦ c) = 0 := by simp [periodicTVNorm]
/-- Non-degeneracy witness: `advection1DIC` sampled at `x_i = i / 2` on `Fin 4` has strictly
positive periodic total variation `2 > 0`. -/
theorem periodicTVNorm_advection1DIC_pos :
    0 < periodicTVNorm (fun i : Fin 4 ↦ advection1DIC ((i.1 : ℝ) / 2)) := by
  rw [periodicTVNorm_def, Fin.sum_univ_four]
  norm_num [advection1DIC_apply]
  rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
    show Real.pi * (3 / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_div_two]
  norm_num
/-- Relative total variation increase $e^{\mathrm{TV}} = (\|U_1\|_{\mathrm{TV}} -
\|U_0\|_{\mathrm{TV}}) / \|U_0\|_{\mathrm{TV}}$ (`\label{subsubsec:NonlinearStabPERK_NonUniform}`,
line 984). -/
noncomputable def relativeTVIncrease {N : ℕ} (u₀ u₁ : Fin (N + 1) → ℝ) : ℝ :=
  (periodicTVNorm u₁ - periodicTVNorm u₀) / periodicTVNorm u₀
theorem relativeTVIncrease_def {N : ℕ} (u₀ u₁ : Fin (N + 1) → ℝ) : relativeTVIncrease u₀ u₁ =
    (periodicTVNorm u₁ - periodicTVNorm u₀) / periodicTVNorm u₀ := by rfl
/-- Relative total variation increase vanishes on identical non-constant initial/final data. -/
theorem relativeTVIncrease_self {N : ℕ} {u₀ : Fin (N + 1) → ℝ} (hu₀ : 0 < periodicTVNorm u₀) :
    relativeTVIncrease u₀ u₀ = 0 := by
  rw [relativeTVIncrease_def, sub_div, div_self hu₀.ne', sub_self]
/-- Relative total variation increase is bounded below by `-1` whenever `0 < periodicTVNorm u₀`. -/
theorem neg_one_le_relativeTVIncrease {N : ℕ} {u₀ u₁ : Fin (N + 1) → ℝ}
    (hu₀ : 0 < periodicTVNorm u₀) : -1 ≤ relativeTVIncrease u₀ u₁ := by
  rw [relativeTVIncrease_def, le_div_iff₀ hu₀, neg_one_mul]
  linarith [periodicTVNorm_nonneg u₁]
/-- When `0 < periodicTVNorm u₀`, `relativeTVIncrease u₀ u₁ ≤ 0` iff total variation does not
increase. -/
theorem relativeTVIncrease_le_zero_iff {N : ℕ} {u₀ u₁ : Fin (N + 1) → ℝ}
    (hu₀ : 0 < periodicTVNorm u₀) :
    relativeTVIncrease u₀ u₁ ≤ 0 ↔ periodicTVNorm u₁ ≤ periodicTVNorm u₀ := by
  rw [relativeTVIncrease_def, div_le_iff₀ hu₀, zero_mul, sub_nonpos]
/-- When `0 < periodicTVNorm u₀`, `0 ≤ relativeTVIncrease u₀ u₁` iff total variation does not
decrease. -/
theorem zero_le_relativeTVIncrease_iff {N : ℕ} {u₀ u₁ : Fin (N + 1) → ℝ}
    (hu₀ : 0 < periodicTVNorm u₀) :
    0 ≤ relativeTVIncrease u₀ u₁ ↔ periodicTVNorm u₀ ≤ periodicTVNorm u₁ := by
  rw [relativeTVIncrease_def, le_div_iff₀ hu₀, zero_mul, sub_nonneg]
/-- Exact multiplicative reconstruction `(1 + e^TV) * ‖u₀‖_TV = ‖u₁‖_TV` for `0 < ‖u₀‖_TV`. -/
theorem one_add_relativeTVIncrease_mul {N : ℕ} {u₀ u₁ : Fin (N + 1) → ℝ}
    (hu₀ : 0 < periodicTVNorm u₀) :
    (1 + relativeTVIncrease u₀ u₁) * periodicTVNorm u₀ = periodicTVNorm u₁ := by
  rw [relativeTVIncrease_def, add_mul, one_mul, div_mul_cancel₀ _ hu₀.ne']
  ring
end TotalVariationSeminorm

end Papers.arxiv_2403_05144
