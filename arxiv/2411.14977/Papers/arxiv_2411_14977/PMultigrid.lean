module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anders Melander, Wojciech Laskowski,
   Spencer J. Sherwin, and Allan P. Engsig-Karup, "A p-Multigrid Accelerated Nodal Spectral
   Element Method for Free-Surface Incompressible Navier-Stokes Model of Nonlinear Water
   Waves", arXiv:2411.14977 (2024-11-22), https://arxiv.org/abs/2411.14977v1. Original paper
   copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and derivations translated and formalized in Lean 4 (licensed under Apache-2.0);
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSchwarz
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.Multigrid

/-!
# Iterative Geometric `p`-Multigrid Method for Nodal Spectral Elements

Formalization of Section 5 (`sn-article.tex`, lines 621–683) of Anders Melander, Wojciech
Laskowski, Spencer J. Sherwin, and Allan P.
Engsig-Karup, *A $p$-Multigrid Accelerated Nodal Spectral Element Method for Free-Surface
Incompressible Navier-Stokes Model of Nonlinear Water Waves* (`arXiv:2411.14977`, 2024-11-22):

1. **Polynomial-order coarsening and 2D semi-coarsening (Subsection 5.1, Eq. (70))**:
   - Exact ceiling formula `pCoarsenStep P := (P + 2) / 2` matching `\lceil (P + 1) / 2 \rceil`,
     strict descent for `3 ≤ P`, fixed point at `P = 2`, repaired halving map
     `pCoarsenStepHalf P := (P + 1) / 2` reaching `P = 1`, anisotropic 2D semi-coarsening
     `semiCoarsen2D` terminating at `(1, 1)`, and geometric coarsening / linear `O(n₀)` V-cycle
     work bounds via `Matrix.IsGeometricCoarsening` and `Matrix.vCycleWork`.
2. **Modal-to-nodal prolongation and transpose restriction (Subsection 5.2, Eqs. (71)–(76))**:
   - Prolongation `polyProlongation Φ_cf V_c := Φ_cf * V_c⁻¹` and transpose restriction
     `transposeRestriction P_cf := P_cfᵀ`, exact polynomial reproduction, Lagrange nodal basis
     identification with `Matrix.nodalProlongationMatrix`, Galerkin coarse-operator SPD inheritance
     via `Matrix.amgCoarseMatrix`, and two-grid V-cycle contraction via `Matrix.twoGridErrorMatrix`.
3. **Weighted additive Schwarz smoother (Subsection 5.3, Eqs. (77)–(79))**:
   - Repaired DOF multiplicity matrix `schwarzMultiplicity R := ∑ i, (R i)ᵀ * R i`, weight matrix
     `schwarzWeight R := (schwarzMultiplicity R)⁻¹`, weighted preconditioner
     `weightedSchwarzPrecondInv R A`, affine smoothing step `schwarzSmoothStep`, diagonal/SPD/unit
     theorems under subdomain coverage, bridge to `Matrix.additiveSchwarzPrecondInv` and
     `Matrix.additiveSchwarzMatrix`, and a 2-element 1D `P_1` Poisson witness (`Fin 3`).
4. **Preconditioned defect correction (PDC) and GMRES (Subsection 5.4, Eq. (80))**:
   - Repaired PDC step `pdcStep A M b x := x - M⁻¹ *ᵥ (A *ᵥ x - b)` solving `M *ᵥ e = -r`,
     fixed-point exactness, error propagation, `L²` and `A`-energy convergence bounds, Krylov
     containment and residual optimality via left-preconditioned `Matrix.gmresIterate`, and an
     explicit `Fin 2` divergence witness for literal `M⁻¹ *ᵥ e = -r`.

## Main declarations (in `Papers.arxiv_2411_14977`)

- Subsection 5.1: `pCoarsenStep`, `pCoarsenStep_eq_ceil`, `pCoarsenStep_lt_self`,
  `pCoarsenStepHalf`, `pCoarsenStepHalf_iterate_reaches_one`, `semiCoarsen2DStep`,
  `semiCoarsen2D`, `semiCoarsen2D_iterate_reaches_diag`, `semiCoarsen2D_iterate_reaches_one`,
  `sem2DElementDofCount`, `isGeometricCoarsening_sem2D_half`, `vCycleWork_sem2D_le`,
  `pCoarsenStep_stalls_at_two`.
- Subsection 5.2: `modalVandermonde`, `polyProlongation`, `transposeRestriction`,
  `lagrangeNodalBasis`, `polyProlongation_mulVec_modal`,
  `polyProlongation_eq_nodalProlongationMatrix`, `posDef_amgCoarseMatrix_of_injective`,
  `posDef_amgCoarseMatrix_polyProlongation`, `galerkinCoarseStep`, `twoGridVCycleStep`,
  `twoGridVCycleStep_sub_eq`, `energyQuad_twoGridVCycleStep_le`.
- Subsection 5.3: `coordRestrictionMatrix`, `schwarzMultiplicity`, `schwarzWeight`,
  `schwarzWeight_coordRestriction`, `weightedSchwarzPrecondInv`, `schwarzSmoothStep`,
  `posDef_schwarzMultiplicity_of_coord_covering`,
  `weightedSchwarzPrecondInv_eq_additiveSchwarzPrecondInv_of_weight_one`,
  `erratum_schwarzWeight_twoElem_1D_poisson`, `erratum_schwarzWeight_unequal_subdomains`,
  `exists_polyProlongation_twoGrid_witness_fin_three`.
- Subsection 5.4: `pdcStep`, `pdcStep_spec`, `pdcStep_eq_self_iff`, `pdcStep_sub_eq`,
  `norm_pdcStep_iterate_sub_le`, `energyQuad_pdcStep_iterate_sub_le`, `leftPrecondGmresIterate`,
  `norm_precondResidual_leftPrecondGmresIterate_le_pdc`, `pdcLiteralStep`,
  `erratum_pdc_literal_diverges_fin_two`.

## Source correspondence

Anchored to `sn-article.tex`, Section 5 (lines 621–683):
- Subsection 5.1 (Eq. (70), lines 630–635): `pCoarsenStep`, `pCoarsenStepHalf`,
  `semiCoarsen2D`, `sem2DElementDofCount`, `isGeometricCoarsening_sem2D_half`,
  `vCycleWork_sem2D_le`.
- Subsection 5.2 (Eqs. (71)–(76), lines 637–661): `modalVandermonde`, `polyProlongation`,
  `transposeRestriction`, `lagrangeNodalBasis`, `polyProlongation_mulVec_modal`,
  `posDef_amgCoarseMatrix_of_injective`, `galerkinCoarseStep`, `twoGridVCycleStep`.
- Subsection 5.3 (Eqs. (77)–(79), lines 663–675): `schwarzMultiplicity`, `schwarzWeight`,
  `weightedSchwarzPrecondInv`, `schwarzSmoothStep`,
  `weightedSchwarzPrecondInv_eq_additiveSchwarzPrecondInv_of_weight_one`,
  `erratum_schwarzWeight_twoElem_1D_poisson`.
- Subsection 5.4 (Eq. (80), lines 677–682): `pdcStep`, `leftPrecondGmresIterate`,
  `norm_precondResidual_leftPrecondGmresIterate_le_pdc`, `erratum_pdc_literal_diverges_fin_two`.

## Formalization Notes

Three notational/statement discrepancies in `sn-article.tex`
(`arXiv:2411.14977`, Section 5) are recorded with compiling witnesses and repaired statements:
1. **Eq. (70) (`sn-article.tex:633`)**: the coarsening formula `\lceil (P_n + 1)/2 \rceil` evaluates
   to `2` at `P_n = 2`, so it fails strict descent for `P_n = 2`, stabilizes at `P = 2` rather than
   `P = 1` for all `P_N ≥ 2` (`pCoarsenStep_stalls_at_two`), and stalls at `(2, 1)` under
   semi-coarsening from `(3, 1)`. Replacing it with `\lceil P_n / 2 \rceil = (P_n + 1) / 2`
   (`pCoarsenStepHalf`) ensures strict descent for `P ≥ 2` and termination at `1` (and `(1, 1)`).
2. **Eq. (79) (`sn-article.tex:674`)**: the Schwarz weight matrix is written as
   `(\sum_i \mathcal{R}_i \mathcal{R}_i^T)^{-1}`, which has subdomain dimension `m_i × m_i`
   (incompatible with global dimension `n × n`, and non-summable when subdomain sizes differ)
   rather than the global DOF multiplicity `(\sum_i \mathcal{R}_i^T \mathcal{R}_i)^{-1}`
   (`erratum_schwarzWeight_twoElem_1D_poisson`, `erratum_schwarzWeight_unequal_subdomains`).
3. **Eq. (80) (`sn-article.tex:680`)**: the preconditioning equation is written as
   `\mathcal{M}^{-1} \mathbf{e} = -\mathbf{r}` instead of `\mathcal{M} \mathbf{e} = -\mathbf{r}`,
   which yields `\mathbf{e} = -\mathcal{M} \mathbf{r}` and diverges as `(-3)^k` even when
   `\mathcal{M} = \mathcal{A} = 2 I` (`erratum_pdc_literal_diverges_fin_two`).
-/

public section

namespace Papers.arxiv_2411_14977

open scoped Matrix

/-! ### 1. Polynomial-Order Coarsening and 2D Semi-Coarsening (Subsection 5.1) -/

section PolynomialCoarsening

/-- Literal Eq. (70) polynomial-order coarsening step `P ↦ (P + 2) / 2`, matching
`⌈(P + 1) / 2⌉` on `ℕ`. -/
def pCoarsenStep (P : ℕ) : ℕ := (P + 2) / 2
/-- Definitional expansion of `Papers.arxiv_2411_14977.pCoarsenStep`. -/
theorem pCoarsenStep_def (P : ℕ) : pCoarsenStep P = (P + 2) / 2 := by rfl
@[simp, grind =] theorem pCoarsenStep_one : pCoarsenStep 1 = 1 := by decide
@[simp, grind =] theorem pCoarsenStep_two : pCoarsenStep 2 = 2 := by decide
/-- `pCoarsenStep P` is always at least `1`. -/
theorem one_le_pCoarsenStep (P : ℕ) : 1 ≤ pCoarsenStep P := by rw [pCoarsenStep_def]; omega
/-- Ceiling lower bound `((P : ℝ) + 1) / 2 ≤ pCoarsenStep P`. -/
theorem real_add_one_div_two_le_pCoarsenStep (P : ℕ) :
    ((P : ℝ) + 1) / 2 ≤ (pCoarsenStep P : ℝ) := by
  rw [pCoarsenStep_def]
  have h : P + 1 ≤ 2 * ((P + 2) / 2) := by omega
  have hR : (P : ℝ) + 1 ≤ 2 * (((P + 2) / 2 : ℕ) : ℝ) := by exact_mod_cast h
  linarith
/-- Minimality of `pCoarsenStep P` as the least natural number `≥ ((P : ℝ) + 1) / 2`. -/
theorem pCoarsenStep_le_of_le {P m : ℕ} (hm : ((P : ℝ) + 1) / 2 ≤ (m : ℝ)) :
    pCoarsenStep P ≤ m := by
  rw [pCoarsenStep_def]
  have hmul : (P : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
  have hnat : P + 1 ≤ 2 * m := by exact_mod_cast hmul
  omega
/-- Exact identification `pCoarsenStep P = Nat.ceil (((P : ℝ) + 1) / 2)`. -/
theorem pCoarsenStep_eq_ceil (P : ℕ) : pCoarsenStep P = Nat.ceil (((P : ℝ) + 1) / 2) :=
  le_antisymm (pCoarsenStep_le_of_le (Nat.le_ceil _))
    (Nat.ceil_le.mpr (real_add_one_div_two_le_pCoarsenStep P))
/-- Strict descent of `pCoarsenStep` holds sharply for `3 ≤ P` (failing at `P = 2`). -/
theorem pCoarsenStep_lt_self {P : ℕ} (hP : 3 ≤ P) : pCoarsenStep P < P := by
  rw [pCoarsenStep_def]; omega
/-- For `2 ≤ P`, `pCoarsenStep P` remains at least `2`. -/
theorem two_le_pCoarsenStep {P : ℕ} (hP : 2 ≤ P) : 2 ≤ pCoarsenStep P := by
  rw [pCoarsenStep_def]; omega
/-- Iterating `pCoarsenStep` from any `P ≥ 2` reaches the fixed point `2` (never `1`). -/
theorem pCoarsenStep_iterate_reaches_two {P : ℕ} (hP : 2 ≤ P) :
    ∃ k : ℕ, pCoarsenStep^[k] P = 2 := by
  induction P using Nat.strong_induction_on with
  | ind P ih =>
    rcases eq_or_lt_of_le hP with rfl | hgt
    · exact ⟨0, rfl⟩
    · have h3 : 3 ≤ P := by omega
      obtain ⟨k, hk⟩ := ih (pCoarsenStep P) (pCoarsenStep_lt_self h3) (two_le_pCoarsenStep hP)
      exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩
/-- Iterating `pCoarsenStep` from any `P ≥ 2` never reaches `1`. -/
theorem pCoarsenStep_iterate_ne_one {P : ℕ} (hP : 2 ≤ P) (k : ℕ) : pCoarsenStep^[k] P ≠ 1 := by
  have htwo : ∀ m : ℕ, 2 ≤ pCoarsenStep^[m] P := by
    intro m; induction m with
    | zero => simpa using hP
    | succ m hm => rw [Function.iterate_succ_apply']; exact two_le_pCoarsenStep hm
  have := htwo k; omega
/-- Compiling discrepancy witness for Eq. (70): `pCoarsenStep` fixes `P = 2` (so
`¬ pCoarsenStep 2 < 2`) and stabilizes at `2` rather than `1` from `P = 8` (Section 6). -/
theorem pCoarsenStep_stalls_at_two :
    pCoarsenStep 2 = 2 ∧ ¬ pCoarsenStep 2 < 2 ∧
      pCoarsenStep^[3] 8 = 2 ∧ ∀ k : ℕ, pCoarsenStep^[k] 8 ≠ 1 :=
  ⟨pCoarsenStep_two, by decide, by decide, fun k ↦ pCoarsenStep_iterate_ne_one (by decide) k⟩

/-- Repaired polynomial-order coarsening step `P ↦ (P + 1) / 2`, equal to `⌈P / 2⌉` (and
`⌊(P + 1) / 2⌋` for `P ≥ 1`), which reaches coarsest order `P = 1`. -/
def pCoarsenStepHalf (P : ℕ) : ℕ := (P + 1) / 2
/-- Definitional expansion of `Papers.arxiv_2411_14977.pCoarsenStepHalf`. -/
theorem pCoarsenStepHalf_def (P : ℕ) : pCoarsenStepHalf P = (P + 1) / 2 := by rfl
@[simp, grind =] theorem pCoarsenStepHalf_one : pCoarsenStepHalf 1 = 1 := by decide

/-- Exact ceiling identification `pCoarsenStepHalf P = Nat.ceil ((P : ℝ) / 2)`. -/
theorem pCoarsenStepHalf_eq_ceil_div_two (P : ℕ) :
    pCoarsenStepHalf P = Nat.ceil ((P : ℝ) / 2) := by
  rw [pCoarsenStepHalf_def]
  refine le_antisymm ?_ (Nat.ceil_le.mpr ?_)
  · have hmul : (P : ℝ) ≤ 2 * (Nat.ceil ((P : ℝ) / 2) : ℝ) := by
      linarith [Nat.le_ceil ((P : ℝ) / 2)]
    have hnat : P ≤ 2 * Nat.ceil ((P : ℝ) / 2) := by exact_mod_cast hmul
    omega
  · have hnat : P ≤ 2 * ((P + 1) / 2) := by omega
    have hR : (P : ℝ) ≤ 2 * (((P + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith

/-- Exact floor identification `pCoarsenStepHalf P = Nat.floor (((P : ℝ) + 1) / 2)`. -/
theorem pCoarsenStepHalf_eq_floor_add_one_div_two (P : ℕ) :
    pCoarsenStepHalf P = Nat.floor (((P : ℝ) + 1) / 2) := by
  rw [pCoarsenStepHalf_def, eq_comm, Nat.floor_eq_iff (by positivity)]
  have h1 : 2 * ((P + 1) / 2) ≤ P + 1 := by omega
  have h2 : P + 1 < 2 * ((P + 1) / 2 + 1) := by omega
  have h1R : 2 * (((P + 1) / 2 : ℕ) : ℝ) ≤ (P : ℝ) + 1 := by exact_mod_cast h1
  have h2R : (P : ℝ) + 1 < 2 * ((((P + 1) / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast h2
  constructor <;> linarith

/-- For `1 ≤ P`, `pCoarsenStepHalf P` stays at least `1`. -/
theorem one_le_pCoarsenStepHalf {P : ℕ} (hP : 1 ≤ P) : 1 ≤ pCoarsenStepHalf P := by
  rw [pCoarsenStepHalf_def]; omega
/-- Strict descent `pCoarsenStepHalf P < P` holds for all `2 ≤ P`. -/
theorem pCoarsenStepHalf_lt_self {P : ℕ} (hP : 2 ≤ P) : pCoarsenStepHalf P < P := by
  rw [pCoarsenStepHalf_def]; omega
/-- Iterating `pCoarsenStepHalf` from any `P ≥ 1` reaches `1`. -/
theorem pCoarsenStepHalf_iterate_reaches_one {P : ℕ} (hP : 1 ≤ P) :
    ∃ k : ℕ, pCoarsenStepHalf^[k] P = 1 := by
  induction P using Nat.strong_induction_on with
  | ind P ih =>
    rcases eq_or_lt_of_le hP with rfl | hgt
    · exact ⟨0, rfl⟩
    · have h2 : 2 ≤ P := by omega
      obtain ⟨k, hk⟩ :=
        ih (pCoarsenStepHalf P) (pCoarsenStepHalf_lt_self h2) (one_le_pCoarsenStepHalf hP)
      exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩

/-- Parameterized anisotropic 2D semi-coarsening step using 1D coarsening rule `step`: coarsens the
larger directional order when `Px ≠ Pz`, and both orders simultaneously once `Px = Pz`. -/
def semiCoarsen2DStep (step : ℕ → ℕ) (Px Pz : ℕ) : ℕ × ℕ :=
  if Px < Pz then (Px, step Pz) else if Pz < Px then (step Px, Pz) else (step Px, step Pz)
/-- Definitional expansion of `Papers.arxiv_2411_14977.semiCoarsen2DStep`. -/
theorem semiCoarsen2DStep_def (step : ℕ → ℕ) (Px Pz : ℕ) :
    semiCoarsen2DStep step Px Pz =
      if Px < Pz then (Px, step Pz)
      else if Pz < Px then (step Px, Pz)
      else (step Px, step Pz) := by rfl
/-- Anisotropic 2D semi-coarsening step built on `pCoarsenStepHalf`: reduces the larger polynomial
order until `Px = Pz`, then coarsens both directions simultaneously down to `(1, 1)`. -/
def semiCoarsen2D (Px Pz : ℕ) : ℕ × ℕ := semiCoarsen2DStep pCoarsenStepHalf Px Pz
/-- Definitional expansion of `Papers.arxiv_2411_14977.semiCoarsen2D`. -/
theorem semiCoarsen2D_def (Px Pz : ℕ) :
    semiCoarsen2D Px Pz = semiCoarsen2DStep pCoarsenStepHalf Px Pz := by rfl
@[simp, grind =] theorem semiCoarsen2D_one_one : semiCoarsen2D 1 1 = (1, 1) := by decide
/-- When `Px < Pz`, `semiCoarsen2D` keeps `Px` fixed and coarsens `Pz`. -/
theorem semiCoarsen2D_of_lt {Px Pz : ℕ} (h : Px < Pz) :
    semiCoarsen2D Px Pz = (Px, pCoarsenStepHalf Pz) := by
  simp [semiCoarsen2D_def, semiCoarsen2DStep_def, h]
/-- When `Pz < Px`, `semiCoarsen2D` coarsens `Px` and keeps `Pz` fixed. -/
theorem semiCoarsen2D_of_gt {Px Pz : ℕ} (h : Pz < Px) :
    semiCoarsen2D Px Pz = (pCoarsenStepHalf Px, Pz) := by
  simp [semiCoarsen2D_def, semiCoarsen2DStep_def, h, not_lt_of_gt h]
/-- When `Px = Pz`, `semiCoarsen2D` coarsens both directions simultaneously. -/
theorem semiCoarsen2D_diag (P : ℕ) :
    semiCoarsen2D P P = (pCoarsenStepHalf P, pCoarsenStepHalf P) := by
  simp [semiCoarsen2D_def, semiCoarsen2DStep_def]
/-- `semiCoarsen2D` preserves positivity (`1 ≤ Px`, `1 ≤ Pz`). -/
theorem one_le_semiCoarsen2D {Px Pz : ℕ} (hx : 1 ≤ Px) (hz : 1 ≤ Pz) :
    1 ≤ (semiCoarsen2D Px Pz).1 ∧ 1 ≤ (semiCoarsen2D Px Pz).2 := by
  rcases lt_trichotomy Px Pz with h | rfl | h
  · rw [semiCoarsen2D_of_lt h]; exact ⟨hx, one_le_pCoarsenStepHalf hz⟩
  · rw [semiCoarsen2D_diag]; exact ⟨one_le_pCoarsenStepHalf hx, one_le_pCoarsenStepHalf hx⟩
  · rw [semiCoarsen2D_of_gt h]; exact ⟨one_le_pCoarsenStepHalf hx, hz⟩

/-- Strict total-order termination measure for `semiCoarsen2D` away from `(1, 1)`. -/
theorem semiCoarsen2D_sum_lt {Px Pz : ℕ} (hx : 1 ≤ Px) (hz : 1 ≤ Pz) (hne : (Px, Pz) ≠ (1, 1)) :
    (semiCoarsen2D Px Pz).1 + (semiCoarsen2D Px Pz).2 < Px + Pz := by
  rcases lt_trichotomy Px Pz with h | rfl | h
  · rw [semiCoarsen2D_of_lt h]
    have hlt := pCoarsenStepHalf_lt_self (by omega : 2 ≤ Pz)
    omega
  · rw [semiCoarsen2D_diag]
    have h2 : 2 ≤ Px := by
      by_contra hlt
      exact hne (by ext <;> dsimp <;> omega)
    have hlt := pCoarsenStepHalf_lt_self h2
    omega
  · rw [semiCoarsen2D_of_gt h]
    have hlt := pCoarsenStepHalf_lt_self (by omega : 2 ≤ Px)
    omega

/-- Iterating `semiCoarsen2D` from any `(Px, Pz)` with `1 ≤ Px`, `1 ≤ Pz` terminates at `(1, 1)`. -/
theorem semiCoarsen2D_iterate_reaches_one {Px Pz : ℕ} (hx : 1 ≤ Px) (hz : 1 ≤ Pz) :
    ∃ k : ℕ, (fun p : ℕ × ℕ ↦ semiCoarsen2D p.1 p.2)^[k] (Px, Pz) = (1, 1) := by
  have haux : ∀ s Px Pz : ℕ, Px + Pz ≤ s → 1 ≤ Px → 1 ≤ Pz →
      ∃ k : ℕ, (fun p : ℕ × ℕ ↦ semiCoarsen2D p.1 p.2)^[k] (Px, Pz) = (1, 1) := by
    intro s
    induction s with
    | zero => intro Px Pz hs hx _; omega
    | succ s ih =>
      intro Px Pz hs hx hz
      by_cases heq : (Px, Pz) = (1, 1)
      · exact ⟨0, by simpa using heq⟩
      · obtain ⟨hx', hz'⟩ := one_le_semiCoarsen2D hx hz
        have hlt := semiCoarsen2D_sum_lt hx hz heq
        obtain ⟨k, hk⟩ := ih (semiCoarsen2D Px Pz).1 (semiCoarsen2D Px Pz).2
          (by omega) hx' hz'
        exact ⟨k + 1, by simpa [Function.iterate_succ_apply] using hk⟩
  exact haux (Px + Pz) Px Pz le_rfl hx hz

/-- Once horizontal and vertical orders match (`Px = Pz = P`), `semiCoarsen2D` iterates
coarsen both directions synchronously via `pCoarsenStepHalf`. -/
theorem semiCoarsen2D_iterate_diag_eq (P k : ℕ) :
    (fun p : ℕ × ℕ ↦ semiCoarsen2D p.1 p.2)^[k] (P, P) =
      (pCoarsenStepHalf^[k] P, pCoarsenStepHalf^[k] P) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, semiCoarsen2D_diag, Function.iterate_succ_apply']

/-- Every positive order pair `(Px, Pz)` reaches a matching-order diagonal pair `(q, q)` under
`semiCoarsen2D` iteration. -/
theorem semiCoarsen2D_iterate_reaches_diag {Px Pz : ℕ} (hx : 1 ≤ Px) (hz : 1 ≤ Pz) :
    ∃ k q : ℕ, 1 ≤ q ∧ (fun p : ℕ × ℕ ↦ semiCoarsen2D p.1 p.2)^[k] (Px, Pz) = (q, q) := by
  obtain ⟨k, hk⟩ := semiCoarsen2D_iterate_reaches_one hx hz
  exact ⟨k, 1, le_rfl, hk⟩

/-- Under literal Eq. (70), 2D semi-coarsening from `(3, 1)` stalls at `(2, 1)` without matching
the directional orders. -/
theorem semiCoarsen2DStep_pCoarsenStep_stalls_three_one :
    semiCoarsen2DStep pCoarsenStep 3 1 = (2, 1) ∧
      semiCoarsen2DStep pCoarsenStep 2 1 = (2, 1) := by
  decide

/-- Number of nodal degrees of freedom `(Px + 1) * (Pz + 1)` on a 2D tensor-product spectral
element of polynomial orders `(Px, Pz)`. -/
def sem2DElementDofCount (Px Pz : ℕ) : ℕ :=
  (Px + 1) * (Pz + 1)

/-- Definitional expansion of `Papers.arxiv_2411_14977.sem2DElementDofCount`. -/
theorem sem2DElementDofCount_def (Px Pz : ℕ) :
    sem2DElementDofCount Px Pz = (Px + 1) * (Pz + 1) := by rfl

private lemma three_mul_coarsen_sq_lt_two_mul_sq {p q : ℕ} (hp : 3 ≤ p) (hq : 2 * q ≤ p + 1) :
    (3 / 2 : ℝ) * (((q + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ)) <
      ((p + 1 : ℕ) : ℝ) * ((p + 1 : ℕ) : ℝ) := by
  have hqR : (2 : ℝ) * (q : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast hq
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h4 : (4 : ℝ) * (((q : ℝ) + 1) * ((q : ℝ) + 1)) ≤ ((p : ℝ) + 3) * ((p : ℝ) + 3) := by
    nlinarith
  have hpoly : (3 : ℝ) * (((p : ℝ) + 3) * ((p : ℝ) + 3)) <
      (8 : ℝ) * (((p : ℝ) + 1) * ((p : ℝ) + 1)) := by
    nlinarith
  push_cast
  linarith

/-- Any 2D spectral-element hierarchy generated by `pCoarsenStepHalf` (with `2 ≤ P k` for `k < L`
and `0 < c` elements) satisfies `Matrix.IsGeometricCoarsening (3 / 2) L`, connecting Subsection 5.1
directly to `Multigrid.lean`. -/
theorem isGeometricCoarsening_sem2D_half {P₀ L c : ℕ} (hc : 0 < c)
    (hP : ∀ k < L, 2 ≤ pCoarsenStepHalf^[k] P₀) :
    Matrix.IsGeometricCoarsening (3 / 2 : ℝ) L
      (fun k ↦ c * sem2DElementDofCount (pCoarsenStepHalf^[k] P₀) (pCoarsenStepHalf^[k] P₀)) := by
  rw [Matrix.isGeometricCoarsening_iff]
  refine ⟨by norm_num, fun k hk ↦ ?_⟩
  set p := pCoarsenStepHalf^[k] P₀
  have hp2 : 2 ≤ p := hP k hk
  have hp_next : pCoarsenStepHalf^[k + 1] P₀ = pCoarsenStepHalf p :=
    Function.iterate_succ_apply' pCoarsenStepHalf k P₀
  rw [hp_next, sem2DElementDofCount_def, sem2DElementDofCount_def]
  have hbase : (3 / 2 : ℝ) * (((pCoarsenStepHalf p + 1 : ℕ) * (pCoarsenStepHalf p + 1) : ℕ) : ℝ) <
      (((p + 1) * (p + 1) : ℕ) : ℝ) := by
    rcases eq_or_lt_of_le hp2 with hp_eq | hp3
    · rw [← hp_eq]; norm_num [pCoarsenStepHalf_def]
    · have hq : 2 * pCoarsenStepHalf p ≤ p + 1 := by
        rw [pCoarsenStepHalf_def]
        exact Nat.mul_div_le (p + 1) 2
      simpa only [Nat.cast_mul] using three_mul_coarsen_sq_lt_two_mul_sq hp3 hq
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  push_cast at hbase ⊢
  nlinarith

/-- For dyadic initial order `P₀ = 2 ^ L` (e.g. `8 → 4 → 2 → 1` at `L = 3`), the 2D SEM element DOF
sequence satisfies `Matrix.IsGeometricCoarsening 2 L`. -/
theorem isGeometricCoarsening_sem2D_dyadic {L c : ℕ} (hc : 0 < c) :
    Matrix.IsGeometricCoarsening 2 L
      (fun k ↦ c * sem2DElementDofCount
        (pCoarsenStepHalf^[k] (2 ^ L)) (pCoarsenStepHalf^[k] (2 ^ L))) := by
  have hiter : ∀ k ≤ L, pCoarsenStepHalf^[k] (2 ^ L) = 2 ^ (L - k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk), pCoarsenStepHalf_def]
      obtain ⟨m, hm⟩ : ∃ m, L - k = m + 1 := ⟨L - k - 1, by omega⟩
      rw [hm, show L - (k + 1) = m by omega, pow_succ]
      omega
  rw [Matrix.isGeometricCoarsening_iff]
  refine ⟨by norm_num, fun k hk ↦ ?_⟩
  rw [hiter k (le_of_lt hk), hiter (k + 1) hk, sem2DElementDofCount_def, sem2DElementDofCount_def]
  obtain ⟨m, hm⟩ : ∃ m, L - k = m + 1 := ⟨L - k - 1, by omega⟩
  have hm' : L - (k + 1) = m := by omega
  rw [hm, hm', pow_succ]
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  push_cast
  rw [← mul_assoc, mul_comm (2 : ℝ) (c : ℝ), mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ hcR
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  nlinarith

/-- Linear `O(n₀)` V-cycle work complexity for 2D `p`-multigrid hierarchies via `Matrix.vCycleWork`:
total V-cycle arithmetic work is bounded by `3 * max w_smooth w_coarse * n₀` (and
`2 * max w_smooth w_coarse * n₀` in the dyadic case). -/
theorem vCycleWork_sem2D_le {P₀ L c : ℕ} (hc : 0 < c)
    (hP : ∀ k < L, 2 ≤ pCoarsenStepHalf^[k] P₀) {w_smooth w_coarse : ℝ}
    (hw : 0 ≤ max w_smooth w_coarse) :
    let n : ℕ → ℕ :=
      fun k ↦ c * sem2DElementDofCount (pCoarsenStepHalf^[k] P₀) (pCoarsenStepHalf^[k] P₀)
    Matrix.vCycleWork L n w_smooth w_coarse ≤ 3 * max w_smooth w_coarse * (n 0 : ℝ) := by
  intro n
  have hgeo : Matrix.IsGeometricCoarsening (3 / 2 : ℝ) L n :=
    isGeometricCoarsening_sem2D_half hc hP
  have hle := hgeo.vCycleWork_le hw
  norm_num at hle
  exact hle

end PolynomialCoarsening

/-! ### 2. Prolongation, Transpose Restriction, and Two-Grid V-Cycle Bridge (Subsection 5.2) -/

section TransferOperators

section ModalVandermonde
variable {I M X K : Type*}

/-- Generalized Vandermonde / modal evaluation matrix `V_{i j} = ψ_j (x_i)` (Eqs. (71)–(73)). -/
@[expose] def modalVandermonde (ψ : M → X → K) (x : I → X) : Matrix I M K :=
  Matrix.of fun i j ↦ ψ j (x i)

/-- Definitional expansion of `Papers.arxiv_2411_14977.modalVandermonde`. -/
theorem modalVandermonde_def (ψ : M → X → K) (x : I → X) :
    modalVandermonde ψ x = Matrix.of fun i j ↦ ψ j (x i) := by rfl

@[simp, grind =]
theorem modalVandermonde_apply (ψ : M → X → K) (x : I → X) (i : I) (j : M) :
    modalVandermonde ψ x i j = ψ j (x i) := by rfl

end ModalVandermonde

section PolyProlongation
variable {I_f I_c K : Type*} [Fintype I_c] [DecidableEq I_c] [CommRing K]

/-- Polynomial prolongation operator `P_{cf} = Φ_{cf} * V_c⁻¹` (Eqs. (74)–(75)). -/
@[expose] noncomputable def polyProlongation (Φ_cf : Matrix I_f I_c K) (V_c : Matrix I_c I_c K) :
    Matrix I_f I_c K :=
  Φ_cf * V_c⁻¹

/-- Definitional expansion of `Papers.arxiv_2411_14977.polyProlongation`. -/
theorem polyProlongation_def (Φ_cf : Matrix I_f I_c K) (V_c : Matrix I_c I_c K) :
    polyProlongation Φ_cf V_c = Φ_cf * V_c⁻¹ := by rfl

@[simp, grind =]
theorem polyProlongation_zero_left (V_c : Matrix I_c I_c K) :
    polyProlongation (0 : Matrix I_f I_c K) V_c = 0 := by
  simp [polyProlongation_def]

@[simp, grind =]
theorem polyProlongation_one_right (Φ_cf : Matrix I_f I_c K) : polyProlongation Φ_cf 1 = Φ_cf := by
  simp [polyProlongation_def]

/-- When `V_c` is invertible, prolongating from a grid to itself is the identity matrix. -/
theorem polyProlongation_self_of_isUnit {V_c : Matrix I_c I_c K} (hV : IsUnit V_c) :
    polyProlongation V_c V_c = 1 := by
  rw [polyProlongation_def, Matrix.mul_nonsing_inv V_c (V_c.isUnit_iff_isUnit_det.mp hV)]

/-- **Exact modal-to-nodal polynomial reproduction**: whenever `IsUnit V_c`, applying
`polyProlongation Φ_cf V_c` to the coarse nodal values `V_c *ᵥ u_hat` reproduces the fine nodal
values `Φ_cf *ᵥ u_hat`. -/
theorem polyProlongation_mulVec_modal {Φ_cf : Matrix I_f I_c K} {V_c : Matrix I_c I_c K}
    (hV : IsUnit V_c) (u_hat : I_c → K) :
    polyProlongation Φ_cf V_c *ᵥ (V_c *ᵥ u_hat) = Φ_cf *ᵥ u_hat := by
  have hdet := V_c.isUnit_iff_isUnit_det.mp hV
  rw [polyProlongation_def, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul V_c hdet, Matrix.mul_one]

/-- Exact polynomial evaluation form of `polyProlongation_mulVec_modal` for Vandermonde matrices
built from modal basis functions `ψ` and nodal grids `x_c`, `x_f`. -/
theorem modalVandermonde_polyProlongation_mulVec {X : Type*} (ψ : I_c → X → K) (x_f : I_f → X)
    (x_c : I_c → X) (hV : IsUnit (modalVandermonde ψ x_c)) (u_hat : I_c → K) (i : I_f) :
    (polyProlongation (modalVandermonde ψ x_f) (modalVandermonde ψ x_c) *ᵥ
      (modalVandermonde ψ x_c *ᵥ u_hat)) i = ∑ j : I_c, ψ j (x_f i) * u_hat j := by
  rw [polyProlongation_mulVec_modal hV u_hat]
  simp [Matrix.mulVec, dotProduct]

/-- Nodal Lagrange basis `h_j(x) = ∑_k (V_cᵀ)⁻¹_{j k} ψ_k(x)` induced by the modal basis `ψ` and
Vandermonde matrix `V_c` (Section 4.3, Eq. (58a)). -/
@[expose]
noncomputable def lagrangeNodalBasis {X : Type*} (ψ : I_c → X → K) (V_c : Matrix I_c I_c K)
    (j : I_c) (x : X) : K :=
  ∑ k : I_c, (V_cᵀ)⁻¹ j k * ψ k x

/-- Definitional expansion of `Papers.arxiv_2411_14977.lagrangeNodalBasis`. -/
theorem lagrangeNodalBasis_def {X : Type*} (ψ : I_c → X → K) (V_c : Matrix I_c I_c K)
    (j : I_c) (x : X) : lagrangeNodalBasis ψ V_c j x = ∑ k : I_c, (V_cᵀ)⁻¹ j k * ψ k x := by rfl

/-- Cardinality property `h_j(x_c(i)) = δ_{i j}` when `IsUnit (modalVandermonde ψ x_c)`. -/
theorem lagrangeNodalBasis_cardinal {X : Type*} (ψ : I_c → X → K) (x_c : I_c → X)
    (hV : IsUnit (modalVandermonde ψ x_c)) (i j : I_c) :
    lagrangeNodalBasis ψ (modalVandermonde ψ x_c) j (x_c i) = if i = j then 1 else 0 := by
  have hdet := (modalVandermonde ψ x_c).isUnit_iff_isUnit_det.mp hV
  have hmul : modalVandermonde ψ x_c * (modalVandermonde ψ x_c)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  have hij := congr_fun (congr_fun hmul i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at hij
  rw [lagrangeNodalBasis_def]
  simp only [← Matrix.transpose_nonsing_inv, Matrix.transpose_apply]
  simpa only [modalVandermonde_apply, mul_comm] using hij

/-- `polyProlongation` on Vandermonde evaluations equals `Matrix.nodalProlongationMatrix` with the
induced Lagrange nodal basis (`Multigrid.lean`). -/
theorem polyProlongation_eq_nodalProlongationMatrix {X : Type*} (ψ : I_c → X → K)
    (x_f : I_f → X) (V_c : Matrix I_c I_c K) :
    polyProlongation (modalVandermonde ψ x_f) V_c =
      Matrix.nodalProlongationMatrix x_f (fun _ _ ↦ 1) (lagrangeNodalBasis ψ V_c) := by
  ext i j
  rw [Matrix.nodalProlongationMatrix_apply, mul_one, lagrangeNodalBasis_def,
    polyProlongation_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_apply, modalVandermonde_apply, mul_comm]

/-- Full column rank inheritance: if `IsUnit V_c` and `Φ_cf.mulVec` is injective, then
`(polyProlongation Φ_cf V_c).mulVec` is injective. -/
theorem injective_polyProlongation_mulVec {Φ_cf : Matrix I_f I_c K} {V_c : Matrix I_c I_c K}
    (hV : IsUnit V_c) (hΦ : Function.Injective Φ_cf.mulVec) :
    Function.Injective (polyProlongation Φ_cf V_c).mulVec := by
  have hdet := V_c.isUnit_iff_isUnit_det.mp hV
  intro u v huv
  rw [polyProlongation_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at huv
  have hinv := hΦ huv
  have hmul := congr_arg (V_c *ᵥ ·) hinv
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V_c hdet,
    Matrix.one_mulVec, Matrix.one_mulVec] at hmul

/-- When the fine nodes extend the coarse nodes (`∃ ι, ∀ j, x_f (ι j) = x_c j`) and
`IsUnit (modalVandermonde ψ x_c)`, `(polyProlongation (modalVandermonde ψ x_f) _).mulVec` is
injective. -/
theorem injective_polyProlongation_of_nested_nodes {X : Type*} (ψ : I_c → X → K) (x_f : I_f → X)
    (x_c : I_c → X) (hV : IsUnit (modalVandermonde ψ x_c))
    (hnest : ∃ ι : I_c → I_f, ∀ j, x_f (ι j) = x_c j) :
    Function.Injective
      (polyProlongation (modalVandermonde ψ x_f) (modalVandermonde ψ x_c)).mulVec := by
  rcases hnest with ⟨ι, hι⟩
  refine injective_polyProlongation_mulVec hV fun u v huv ↦ ?_
  have hdet := (modalVandermonde ψ x_c).isUnit_iff_isUnit_det.mp hV
  have hVc : modalVandermonde ψ x_c *ᵥ u = modalVandermonde ψ x_c *ᵥ v := by
    ext j
    have hpt := congr_fun huv (ι j)
    simp only [Matrix.mulVec, dotProduct, modalVandermonde_apply, hι j] at hpt
    exact hpt
  have hmul := congr_arg ((modalVandermonde ψ x_c)⁻¹ *ᵥ ·) hVc
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec, Matrix.one_mulVec] at hmul

end PolyProlongation

/-- Transpose restriction operator `R_{fc} = P_{cf}ᵀ` (Eq. (76)). -/
@[expose]
def transposeRestriction {I_f I_c K : Type*} (P_cf : Matrix I_f I_c K) : Matrix I_c I_f K :=
  P_cfᵀ
/-- Definitional expansion of `Papers.arxiv_2411_14977.transposeRestriction`. -/
theorem transposeRestriction_def {I_f I_c K : Type*} (P_cf : Matrix I_f I_c K) :
    transposeRestriction P_cf = P_cfᵀ := by rfl
@[simp, grind =]
theorem transposeRestriction_apply {I_f I_c K : Type*} (P_cf : Matrix I_f I_c K)
    (i : I_c) (j : I_f) : transposeRestriction P_cf i j = P_cf j i := by rfl
@[simp, grind =]
theorem transposeRestriction_zero {I_f I_c K : Type*} [Zero K] :
    transposeRestriction (0 : Matrix I_f I_c K) = 0 := by ext i j; simp
@[simp, grind =]
theorem transposeRestriction_one {I K : Type*} [DecidableEq I] [Zero K] [One K] :
    transposeRestriction (1 : Matrix I I K) = 1 := by ext i j; simp [Matrix.one_apply, eq_comm]
/-- Over a ring with trivial star (in particular `ℝ`), `transposeRestriction P_cf` coincides with
the conjugate transpose `P_cfᴴ`. -/
theorem transposeRestriction_eq_conjTranspose {I_f I_c K : Type*} [Star K] [TrivialStar K]
    (P_cf : Matrix I_f I_c K) : transposeRestriction P_cf = P_cfᴴ := by
  rw [transposeRestriction_def, Matrix.conjTranspose_eq_transpose_of_trivial]
/-- **Symmetry inheritance of the Galerkin coarse operator**: if `A` is symmetric, then
`Matrix.amgCoarseMatrix (transposeRestriction P_cf) A P_cf` is symmetric. -/
theorem isSymm_amgCoarseMatrix_transposeRestriction {I_f I_c K : Type*} [Fintype I_f]
    [CommSemiring K] {A : Matrix I_f I_f K} (hA : A.IsSymm) (P_cf : Matrix I_f I_c K) :
    (Matrix.amgCoarseMatrix (transposeRestriction P_cf) A P_cf).IsSymm := by
  rw [Matrix.IsSymm, Matrix.amgCoarseMatrix_def, transposeRestriction_def, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]
/-- **Positive definiteness inheritance of the Galerkin coarse operator**: if `A` is positive
definite and `P_cf.mulVec` is injective, then
`Matrix.amgCoarseMatrix (transposeRestriction P_cf) A P_cf` is positive definite. -/
theorem posDef_amgCoarseMatrix_of_injective {I_f I_c R : Type*} [Fintype I_f] [Fintype I_c]
    [CommRing R] [PartialOrder R] [StarRing R] [TrivialStar R] {A : Matrix I_f I_f R}
    (hA : A.PosDef) {P_cf : Matrix I_f I_c R} (hP : Function.Injective P_cf.mulVec) :
    (Matrix.amgCoarseMatrix (transposeRestriction P_cf) A P_cf).PosDef := by
  rw [transposeRestriction_eq_conjTranspose]; exact Matrix.posDef_amgCoarseMatrix hA hP

/-- Positive definiteness of the Galerkin coarse operator for modal-to-nodal polynomial prolongation
`polyProlongation Φ_cf V_c` with invertible `V_c` and full-column-rank `Φ_cf`. -/
theorem posDef_amgCoarseMatrix_polyProlongation {I_f I_c R : Type*} [Fintype I_f] [Fintype I_c]
    [DecidableEq I_c] [CommRing R] [PartialOrder R] [StarRing R] [TrivialStar R]
    {A : Matrix I_f I_f R} (hA : A.PosDef) {Φ_cf : Matrix I_f I_c R} {V_c : Matrix I_c I_c R}
    (hV : IsUnit V_c) (hΦ : Function.Injective Φ_cf.mulVec) :
    (Matrix.amgCoarseMatrix (transposeRestriction (polyProlongation Φ_cf V_c)) A
      (polyProlongation Φ_cf V_c)).PosDef :=
  posDef_amgCoarseMatrix_of_injective hA (injective_polyProlongation_mulVec hV hΦ)

private lemma affineSmooth_sub_eq {I K : Type*} [Fintype I] [DecidableEq I] [Ring K]
    (A S_inv : Matrix I I K) {b x_star : I → K} (hsol : A *ᵥ x_star = b) (x : I → K) :
    (x - S_inv *ᵥ (A *ᵥ x - b)) - x_star = (1 - S_inv * A) *ᵥ (x - x_star) := by
  rw [← hsol, ← Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  ext i
  simp only [Pi.sub_apply]
  abel

private lemma affineSmooth_iterate_sub_eq {I K : Type*} [Fintype I] [DecidableEq I] [Ring K]
    (A S_inv : Matrix I I K) {b x_star : I → K} (hsol : A *ᵥ x_star = b) (x : I → K) (k : ℕ) :
    (fun y ↦ y - S_inv *ᵥ (A *ᵥ y - b))^[k] x - x_star = (1 - S_inv * A) ^ k *ᵥ (x - x_star) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', affineSmooth_sub_eq A S_inv hsol, ih, Matrix.mulVec_mulVec,
      ← pow_succ']

/-- Galerkin coarse-grid correction step
`x + Matrix.amgCoarseCorrection (transposeRestriction P_cf) A P_cf *ᵥ (b - A *ᵥ x)`. -/
noncomputable def galerkinCoarseStep {I_f I_c K : Type*} [Fintype I_f] [Fintype I_c]
    [DecidableEq I_c] [CommRing K] (A : Matrix I_f I_f K) (P_cf : Matrix I_f I_c K)
    (b x : I_f → K) : I_f → K :=
  x + Matrix.amgCoarseCorrection (transposeRestriction P_cf) A P_cf *ᵥ (b - A *ᵥ x)

/-- Definitional expansion of `Papers.arxiv_2411_14977.galerkinCoarseStep`. -/
theorem galerkinCoarseStep_def {I_f I_c K : Type*} [Fintype I_f] [Fintype I_c] [DecidableEq I_c]
    [CommRing K] (A : Matrix I_f I_f K) (P_cf : Matrix I_f I_c K) (b x : I_f → K) :
    galerkinCoarseStep A P_cf b x =
      x + Matrix.amgCoarseCorrection (transposeRestriction P_cf) A P_cf *ᵥ (b - A *ᵥ x) := by rfl

/-- Symmetrized `ν`-step smoothed two-grid V-cycle step with pre-smoother `S_pre_inv`,
Galerkin coarse correction `(P_cfᵀ, A, P_cf)`, and post-smoother `S_post_inv`. -/
noncomputable def twoGridVCycleStep {I_f I_c K : Type*} [Fintype I_f] [Fintype I_c]
    [DecidableEq I_c] [CommRing K] (A : Matrix I_f I_f K) (P_cf : Matrix I_f I_c K)
    (S_pre_inv S_post_inv : Matrix I_f I_f K) (ν : ℕ) (b x : I_f → K) : I_f → K :=
  (fun y ↦ y - S_post_inv *ᵥ (A *ᵥ y - b))^[ν]
    (galerkinCoarseStep A P_cf b ((fun y ↦ y - S_pre_inv *ᵥ (A *ᵥ y - b))^[ν] x))

/-- Definitional expansion of `Papers.arxiv_2411_14977.twoGridVCycleStep`. -/
theorem twoGridVCycleStep_def {I_f I_c K : Type*} [Fintype I_f] [Fintype I_c] [DecidableEq I_c]
    [CommRing K] (A : Matrix I_f I_f K) (P_cf : Matrix I_f I_c K)
    (S_pre_inv S_post_inv : Matrix I_f I_f K) (ν : ℕ) (b x : I_f → K) :
    twoGridVCycleStep A P_cf S_pre_inv S_post_inv ν b x =
      (fun y ↦ y - S_post_inv *ᵥ (A *ᵥ y - b))^[ν]
        (galerkinCoarseStep A P_cf b ((fun y ↦ y - S_pre_inv *ᵥ (A *ᵥ y - b))^[ν] x)) := by rfl

/-- Exact two-grid V-cycle error propagation bridge to `Matrix.twoGridErrorMatrix`:
`twoGridVCycleStep A P_cf S_pre_inv S_post_inv ν b x - x_star =`
`Matrix.twoGridErrorMatrix A P_cf (1 - S_pre_inv * A) (1 - S_post_inv * A) ν *ᵥ (x - x_star)`. -/
theorem twoGridVCycleStep_sub_eq {I_f I_c K : Type*} [Fintype I_f] [DecidableEq I_f]
    [Fintype I_c] [DecidableEq I_c] [CommRing K] (A : Matrix I_f I_f K)
    (P_cf : Matrix I_f I_c K) (S_pre_inv S_post_inv : Matrix I_f I_f K) (ν : ℕ)
    {b x_star : I_f → K} (hsol : A *ᵥ x_star = b) (x : I_f → K) :
    twoGridVCycleStep A P_cf S_pre_inv S_post_inv ν b x - x_star =
      Matrix.twoGridErrorMatrix A P_cf (1 - S_pre_inv * A) (1 - S_post_inv * A) ν *ᵥ
        (x - x_star) := by
  have hcoarse : ∀ y : I_f → K, galerkinCoarseStep A P_cf b y - x_star =
      Matrix.amgErrorPropagation P_cfᵀ A P_cf *ᵥ (y - x_star) := fun y ↦ by
    rw [galerkinCoarseStep_def, Matrix.amgErrorPropagation_def, transposeRestriction_def,
      Matrix.sub_mulVec, Matrix.one_mulVec]
    have hneg : b - A *ᵥ y = -(A *ᵥ (y - x_star)) := by
      rw [← hsol, ← Matrix.mulVec_sub, ← Matrix.mulVec_neg, neg_sub]
    have hsub :
        (y + Matrix.amgCoarseCorrection P_cfᵀ A P_cf *ᵥ (-(A *ᵥ (y - x_star)))) - x_star =
          (y - x_star) - (Matrix.amgCoarseCorrection P_cfᵀ A P_cf * A) *ᵥ (y - x_star) := by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_neg]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      ring
    rw [hneg]
    exact hsub
  rw [twoGridVCycleStep_def, affineSmooth_iterate_sub_eq A S_post_inv hsol, hcoarse,
    affineSmooth_iterate_sub_eq A S_pre_inv hsol, Matrix.twoGridErrorMatrix_def,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Fixed-point exactness of `twoGridVCycleStep` on any exact solution `A *ᵥ x_star = b`. -/
theorem twoGridVCycleStep_fixed_of_mulVec_eq {I_f I_c K : Type*} [Fintype I_f]
    [Fintype I_c] [DecidableEq I_c] [CommRing K] (A : Matrix I_f I_f K)
    (P_cf : Matrix I_f I_c K) (S_pre_inv S_post_inv : Matrix I_f I_f K) (ν : ℕ)
    {b x_star : I_f → K} (hsol : A *ᵥ x_star = b) :
    twoGridVCycleStep A P_cf S_pre_inv S_post_inv ν b x_star = x_star := by
  classical
  have h := twoGridVCycleStep_sub_eq A P_cf S_pre_inv S_post_inv ν hsol x_star
  rw [sub_self, Matrix.mulVec_zero, sub_eq_zero] at h
  exact h

/-- `A`-energy contraction for the `ν`-step smoothed two-grid V-cycle via
`Matrix.energyQuad_twoGridErrorMatrix_le`. -/
theorem energyQuad_twoGridVCycleStep_le {I_f I_c K : Type*} [Fintype I_f] [DecidableEq I_f]
    [Fintype I_c] [DecidableEq I_c] [Field K] [PartialOrder K] [IsOrderedRing K] [StarRing K]
    [TrivialStar K] {A : Matrix I_f I_f K} (hA : A.PosDef) {P_cf : Matrix I_f I_c K}
    (hP : Function.Injective P_cf.mulVec) {S_pre_inv S_post_inv : Matrix I_f I_f K}
    {ρ_pre ρ_post : K} (hρ_pre : 0 ≤ ρ_pre) (hρ_post : 0 ≤ ρ_post)
    (hPre : ∀ e : I_f → K,
      Matrix.energyQuad A ((1 - S_pre_inv * A) *ᵥ e) ≤ ρ_pre * Matrix.energyQuad A e)
    (hPost : ∀ e : I_f → K,
      Matrix.energyQuad A ((1 - S_post_inv * A) *ᵥ e) ≤ ρ_post * Matrix.energyQuad A e)
    (ν : ℕ) {b x_star : I_f → K} (hsol : A *ᵥ x_star = b) (x : I_f → K) :
    Matrix.energyQuad A (twoGridVCycleStep A P_cf S_pre_inv S_post_inv ν b x - x_star) ≤
      (ρ_post * ρ_pre) ^ ν * Matrix.energyQuad A (x - x_star) := by
  rw [twoGridVCycleStep_sub_eq A P_cf S_pre_inv S_post_inv ν hsol x]
  exact Matrix.energyQuad_twoGridErrorMatrix_le hA hP hρ_pre hρ_post hPre hPost ν (x - x_star)

/-- `A`-self-adjointness of the two-grid V-cycle error propagator when `A` is symmetric and
`S_post_inv = S_pre_invᵀ` (in particular for any symmetric smoother `S_pre_inv = S_post_inv`). -/
theorem mul_twoGridErrorMatrix_smooth_eq_transpose_mul {I_f I_c K : Type*} [Fintype I_f]
    [DecidableEq I_f] [Fintype I_c] [DecidableEq I_c] [CommRing K] {A : Matrix I_f I_f K}
    (hA : A.IsSymm) (P_cf : Matrix I_f I_c K) (S_pre_inv : Matrix I_f I_f K) (ν : ℕ) :
    A * Matrix.twoGridErrorMatrix A P_cf (1 - S_pre_inv * A) (1 - S_pre_invᵀ * A) ν =
      (Matrix.twoGridErrorMatrix A P_cf (1 - S_pre_inv * A) (1 - S_pre_invᵀ * A) ν)ᵀ * A := by
  refine Matrix.mul_twoGridErrorMatrix_eq_transpose_mul hA P_cf ?_ ν
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_mul, hA.eq, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]

end TransferOperators

/-! ### 3. Weighted Additive Schwarz Smoother and Erratum Witness (Subsection 5.3) -/

section WeightedAdditiveSchwarz

section CoordRestriction
variable {p Global K : Type*} [DecidableEq Global] [Zero K] [One K]

/-- Coordinate restriction matrix `R : Matrix p Global K` picking global degree of freedom
`dof k : Global` in row `k : p`. -/
def coordRestrictionMatrix (dof : p → Global) : Matrix p Global K :=
  Matrix.of fun k u ↦ if u = dof k then 1 else 0
/-- Definitional expansion of `Papers.arxiv_2411_14977.coordRestrictionMatrix`. -/
theorem coordRestrictionMatrix_def (dof : p → Global) :
    coordRestrictionMatrix dof = Matrix.of (fun k u ↦ if u = dof k then (1 : K) else 0) := by rfl
@[simp, grind =]
theorem coordRestrictionMatrix_apply (dof : p → Global) (k : p) (u : Global) :
    coordRestrictionMatrix dof k u = if u = dof k then (1 : K) else 0 := by rfl
end CoordRestriction

@[simp, grind =]
theorem coordRestrictionMatrix_mulVec_apply {p Global K : Type*} [Fintype Global]
    [DecidableEq Global] [Semiring K] (dof : p → Global) (w : Global → K) (k : p) :
    (coordRestrictionMatrix dof *ᵥ w) k = w (dof k) := by simp [Matrix.mulVec, dotProduct]
/-- When `dof : p → Global` is injective, `(coordRestrictionMatrix dof)ᵀ.mulVec` is injective. -/
theorem injective_coordRestrictionMatrix_transpose_mulVec {p Global K : Type*} [Fintype p]
    [DecidableEq Global] [Semiring K] {dof : p → Global} (hdof : Function.Injective dof) :
    Function.Injective (coordRestrictionMatrix dof : Matrix p Global K)ᵀ.mulVec := by
  intro u v huv; ext k
  have hk := congr_fun huv (dof k)
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, coordRestrictionMatrix_apply] at hk
  rw [Finset.sum_eq_single k (fun x _ hx ↦ by simp [hdof.ne hx.symm])
      (fun h ↦ (h (Finset.mem_univ k)).elim),
    Finset.sum_eq_single k (fun x _ hx ↦ by simp [hdof.ne hx.symm])
      (fun h ↦ (h (Finset.mem_univ k)).elim)] at hk
  simpa using hk

section SchwarzMult
variable {ι Global K : Type*} [Fintype ι] [Semiring K] {m : ι → Type*} [∀ i, Fintype (m i)]

/-- **Repaired global DOF multiplicity matrix** `M_mult = ∑ i, (R i)ᵀ * R i` (`Global × Global`),
counting how many subdomains cover each global degree of freedom. -/
def schwarzMultiplicity (R : ∀ i, Matrix (m i) Global K) : Matrix Global Global K :=
  ∑ i, (R i)ᵀ * R i
/-- Definitional expansion of `Papers.arxiv_2411_14977.schwarzMultiplicity`. -/
theorem schwarzMultiplicity_def (R : ∀ i, Matrix (m i) Global K) :
    schwarzMultiplicity R = ∑ i, (R i)ᵀ * R i := by rfl
@[simp, grind =]
theorem schwarzMultiplicity_apply (R : ∀ i, Matrix (m i) Global K) (u v : Global) :
    schwarzMultiplicity R u v = ∑ i, ∑ k : m i, R i k u * R i k v := by
  simp [schwarzMultiplicity_def, Matrix.sum_apply, Matrix.mul_apply]
end SchwarzMult

/-- Symmetry of `schwarzMultiplicity R`. -/
theorem isSymm_schwarzMultiplicity {ι Global K : Type*} [Fintype ι] [CommSemiring K]
    {m : ι → Type*} [∀ i, Fintype (m i)] (R : ∀ i, Matrix (m i) Global K) :
    (schwarzMultiplicity R).IsSymm := by
  rw [Matrix.IsSymm, schwarzMultiplicity_def, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
/-- Positive semidefiniteness of `schwarzMultiplicity R` over `ℝ`. -/
theorem posSemidef_schwarzMultiplicity {ι Global : Type*} [Fintype ι] [Finite Global]
    {m : ι → Type*} [∀ i, Fintype (m i)] (R : ∀ i, Matrix (m i) Global ℝ) :
    (schwarzMultiplicity R).PosSemidef := by
  have := Fintype.ofFinite Global
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isSymm_schwarzMultiplicity R) fun x ↦ ?_
  rw [star_trivial, schwarzMultiplicity_def, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
/-- Diagonality of `schwarzMultiplicity R` whenever each row of every `R i` is supported on at most
one global index. -/
theorem schwarzMultiplicity_eq_diagonal_of_row_singleton {ι Global K : Type*} [Fintype ι]
    [DecidableEq Global] [CommSemiring K] {m : ι → Type*} [∀ i, Fintype (m i)]
    {R : ∀ i, Matrix (m i) Global K}
    (hrow : ∀ i (k : m i) (u v : Global), u ≠ v → R i k u = 0 ∨ R i k v = 0) :
    schwarzMultiplicity R = Matrix.diagonal (fun u ↦ ∑ i, ∑ k : m i, R i k u ^ 2) := by
  ext u v; by_cases huv : u = v
  · subst huv; simp [sq]
  · rw [Matrix.diagonal_apply_ne _ huv, schwarzMultiplicity_apply]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ by
      rcases hrow i k u v huv with h | h <;> simp [h]
/-- Exact diagonal multiplicity formula for coordinate restrictions:
`schwarzMultiplicity (fun i ↦ coordRestrictionMatrix (dof i))` is the diagonal matrix counting
subdomain occurrences of each global DOF `u`. -/
theorem schwarzMultiplicity_coordRestriction {ι Global K : Type*} [Fintype ι]
    [DecidableEq Global] [CommSemiring K] {m : ι → Type*} [∀ i, Fintype (m i)]
    (dof : ∀ i, m i → Global) :
    schwarzMultiplicity (fun i ↦ (coordRestrictionMatrix (dof i) : Matrix (m i) Global K)) =
      Matrix.diagonal (fun u ↦
        ∑ i, ((Finset.univ.filter (fun k : m i ↦ dof i k = u)).card : K)) := by
  rw [schwarzMultiplicity_eq_diagonal_of_row_singleton (fun i k u v huv ↦ by
    by_cases hu : u = dof i k
    · right; rw [coordRestrictionMatrix_apply, ite_eq_right_iff]
      intro hv; exact (huv (hu.trans hv.symm)).elim
    · left; rw [coordRestrictionMatrix_apply, ite_eq_right_iff]
      intro hu'; exact (hu hu').elim)]
  congr 1; ext u
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : u = dof i k <;> simp [h, eq_comm]
/-- Positive definiteness and invertibility of `schwarzMultiplicity R` under joint subdomain
coverage (`∀ x ≠ 0, ∃ i, R i *ᵥ x ≠ 0`). -/
theorem posDef_schwarzMultiplicity_of_covering {ι Global : Type*} [Fintype ι] [Fintype Global]
    [DecidableEq Global] {m : ι → Type*} [∀ i, Fintype (m i)] {R : ∀ i, Matrix (m i) Global ℝ}
    (hcov : ∀ x : Global → ℝ, x ≠ 0 → ∃ i, R i *ᵥ x ≠ 0) :
    (schwarzMultiplicity R).PosDef ∧ IsUnit (schwarzMultiplicity R) := by
  have hpd : (schwarzMultiplicity R).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_schwarzMultiplicity R)) fun x hx ↦ ?_
    rw [star_trivial, schwarzMultiplicity_def, Matrix.sum_mulVec, dotProduct_sum]
    obtain ⟨i₀, hi₀⟩ := hcov x hx
    have hterm_nn : ∀ i : ι, 0 ≤ x ⬝ᵥ (((R i)ᵀ * R i) *ᵥ x) := fun i ↦ by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
    have hterm_pos : 0 < x ⬝ᵥ (((R i₀)ᵀ * R i₀) *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := R i₀ *ᵥ x)).mpr hi₀
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.mem_univ i₀))
  exact ⟨hpd, hpd.isUnit⟩
/-- Under coordinate subdomain coverage (`∀ u, ∃ i k, dof i k = u`), `schwarzMultiplicity` is
diagonal, positive definite, and a unit over `ℝ`. -/
theorem posDef_schwarzMultiplicity_of_coord_covering {ι Global : Type*} [Fintype ι] [Fintype Global]
    [DecidableEq Global] {m : ι → Type*} [∀ i, Fintype (m i)] (dof : ∀ i, m i → Global)
    (hcov : ∀ u : Global, ∃ (i : ι) (k : m i), dof i k = u) :
    let R : ∀ i, Matrix (m i) Global ℝ := fun i ↦ coordRestrictionMatrix (dof i)
    (schwarzMultiplicity R).PosDef ∧ IsUnit (schwarzMultiplicity R) := by
  intro R
  have hdiag := schwarzMultiplicity_coordRestriction (K := ℝ) dof
  have hpd : (schwarzMultiplicity R).PosDef := by
    rw [hdiag, Matrix.posDef_diagonal_iff]; intro u
    obtain ⟨i₀, k₀, hk₀⟩ := hcov u
    have hc_pos : (0 : ℝ) < ((Finset.univ.filter (fun k : m i₀ ↦ dof i₀ k = u)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀⟩⟩
    exact lt_of_lt_of_le hc_pos
      (Finset.single_le_sum
        (f := fun i ↦ ((Finset.univ.filter (fun k : m i ↦ dof i k = u)).card : ℝ))
        (fun i _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i₀))
  exact ⟨hpd, hpd.isUnit⟩

section SchwarzWeightAndPrecond
variable {ι Global K : Type*} [Fintype ι] [Fintype Global] [DecidableEq Global] [CommRing K]
  {m : ι → Type*} [∀ i, Fintype (m i)]
/-- **Repaired Schwarz weight operator** `W = (∑ i, (R i)ᵀ * R i)⁻¹` (`Global × Global`). -/
noncomputable def schwarzWeight (R : ∀ i, Matrix (m i) Global K) : Matrix Global Global K :=
  (schwarzMultiplicity R)⁻¹
/-- Definitional expansion of `Papers.arxiv_2411_14977.schwarzWeight`. -/
theorem schwarzWeight_def (R : ∀ i, Matrix (m i) Global K) :
    schwarzWeight R = (schwarzMultiplicity R)⁻¹ := by rfl
/-- Symmetry of `schwarzWeight R`. -/
theorem isSymm_schwarzWeight (R : ∀ i, Matrix (m i) Global K) : (schwarzWeight R).IsSymm := by
  rw [Matrix.IsSymm, schwarzWeight_def, Matrix.transpose_nonsing_inv,
    (isSymm_schwarzMultiplicity R).eq]
section WeightedPrecond
variable [∀ i, DecidableEq (m i)]
/-- Weighted additive Schwarz preconditioner inverse
`S⁻¹ = schwarzWeight R * ∑ i, (R i)ᵀ * (R i * A * (R i)ᵀ)⁻¹ * R i` (Eqs. (78)–(79)). -/
noncomputable def weightedSchwarzPrecondInv (R : ∀ i, Matrix (m i) Global K)
    (A : Matrix Global Global K) : Matrix Global Global K :=
  schwarzWeight R * ∑ i, (R i)ᵀ * (R i * A * (R i)ᵀ)⁻¹ * R i
/-- Definitional expansion of `Papers.arxiv_2411_14977.weightedSchwarzPrecondInv`. -/
theorem weightedSchwarzPrecondInv_def (R : ∀ i, Matrix (m i) Global K)
    (A : Matrix Global Global K) :
    weightedSchwarzPrecondInv R A =
      schwarzWeight R * ∑ i, (R i)ᵀ * (R i * A * (R i)ᵀ)⁻¹ * R i := by rfl
/-- Direct factorization bridge to `Matrix.additiveSchwarzPrecondInv` and
`Matrix.amgCoarseMatrix`. -/
theorem weightedSchwarzPrecondInv_eq_mul_additiveSchwarzPrecondInv (R : ∀ i, Matrix (m i) Global K)
    (A : Matrix Global Global K) :
    weightedSchwarzPrecondInv R A =
      schwarzWeight R *
        Matrix.additiveSchwarzPrecondInv R (fun i ↦ Matrix.amgCoarseMatrix (R i) A (R i)ᵀ) := by
  rw [weightedSchwarzPrecondInv_def, Matrix.additiveSchwarzPrecondInv_def]
  simp only [Matrix.amgCoarseMatrix_def]
/-- When every global DOF has unit multiplicity (`schwarzMultiplicity R = 1`),
`weightedSchwarzPrecondInv R A` coincides with `Matrix.additiveSchwarzPrecondInv`. -/
theorem weightedSchwarzPrecondInv_eq_additiveSchwarzPrecondInv_of_weight_one
    {R : ∀ i, Matrix (m i) Global K} (hmult : schwarzMultiplicity R = 1)
    (A : Matrix Global Global K) :
    weightedSchwarzPrecondInv R A =
      Matrix.additiveSchwarzPrecondInv R (fun i ↦ Matrix.amgCoarseMatrix (R i) A (R i)ᵀ) := by
  rw [weightedSchwarzPrecondInv_eq_mul_additiveSchwarzPrecondInv, schwarzWeight_def, hmult,
    inv_one, Matrix.one_mul]
/-- Direct bridge from `weightedSchwarzPrecondInv R A * A` to `Matrix.additiveSchwarzMatrix`. -/
theorem weightedSchwarzPrecondInv_mul_eq_additiveSchwarzMatrix (R : ∀ i, Matrix (m i) Global K)
    (A : Matrix Global Global K) :
    weightedSchwarzPrecondInv R A * A =
      schwarzWeight R *
        Matrix.additiveSchwarzMatrix R (fun i ↦ Matrix.amgCoarseMatrix (R i) A (R i)ᵀ) A := by
  rw [weightedSchwarzPrecondInv_eq_mul_additiveSchwarzPrecondInv, Matrix.additiveSchwarzMatrix_def,
    Matrix.mul_assoc]
end WeightedPrecond
end SchwarzWeightAndPrecond

/-- Positive definiteness of `schwarzWeight R` whenever `(schwarzMultiplicity R).PosDef`. -/
theorem posDef_schwarzWeight_of_posDef {ι Global : Type*} [Fintype ι] [Fintype Global]
    [DecidableEq Global] {m : ι → Type*} [∀ i, Fintype (m i)] {R : ∀ i, Matrix (m i) Global ℝ}
    (hM : (schwarzMultiplicity R).PosDef) : (schwarzWeight R).PosDef := by
  rw [schwarzWeight_def]; exact hM.inv

/-- Explicit diagonal weight formula for covering coordinate restrictions over `ℝ`:
`schwarzWeight` is the diagonal matrix of reciprocal subdomain multiplicities. -/
theorem schwarzWeight_coordRestriction {ι Global : Type*} [Fintype ι] [Fintype Global]
    [DecidableEq Global] {m : ι → Type*} [∀ i, Fintype (m i)] (dof : ∀ i, m i → Global)
    (hcov : ∀ u : Global, ∃ (i : ι) (k : m i), dof i k = u) :
    schwarzWeight (fun i ↦ (coordRestrictionMatrix (dof i) : Matrix (m i) Global ℝ)) =
      Matrix.diagonal (fun u ↦
        (∑ i, ((Finset.univ.filter (fun k : m i ↦ dof i k = u)).card : ℝ))⁻¹) := by
  have hdiag := schwarzMultiplicity_coordRestriction (K := ℝ) dof
  have hpd := (posDef_schwarzMultiplicity_of_coord_covering dof hcov).1
  rw [schwarzWeight_def, hdiag]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext u v
  by_cases huv : u = v
  · subst huv
    have hpos : (0 : ℝ) < ∑ i, ((Finset.univ.filter (fun k : m i ↦ dof i k = u)).card : ℝ) := by
      obtain ⟨i₀, k₀, hk₀⟩ := hcov u
      have hc : (0 : ℝ) < ((Finset.univ.filter (fun k : m i₀ ↦ dof i₀ k = u)).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀⟩⟩
      exact lt_of_lt_of_le hc (Finset.single_le_sum
        (f := fun i ↦ ((Finset.univ.filter (fun k : m i ↦ dof i k = u)).card : ℝ))
        (fun i _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i₀))
    simp [mul_inv_cancel₀ hpos.ne']
  · simp [Matrix.diagonal_apply_ne _ huv, Matrix.one_apply_ne huv]

/-- Additive Schwarz smoothing step `x^{k+1} = x^k - S⁻¹ (A x^k - b)` (Eq. (77)). -/
def schwarzSmoothStep {Global K : Type*} [Fintype Global] [Ring K]
    (A S_inv : Matrix Global Global K) (b x : Global → K) : Global → K :=
  x - S_inv *ᵥ (A *ᵥ x - b)
/-- Definitional expansion of `Papers.arxiv_2411_14977.schwarzSmoothStep`. -/
theorem schwarzSmoothStep_def {Global K : Type*} [Fintype Global] [Ring K]
    (A S_inv : Matrix Global Global K) (b x : Global → K) :
    schwarzSmoothStep A S_inv b x = x - S_inv *ᵥ (A *ᵥ x - b) := by rfl
/-- Fixed-point exactness of `schwarzSmoothStep` at any exact solution `A *ᵥ x_star = b`. -/
theorem schwarzSmoothStep_fixed_of_mulVec_eq {Global K : Type*} [Fintype Global] [Ring K]
    (A S_inv : Matrix Global Global K) {b x_star : Global → K} (hsol : A *ᵥ x_star = b) :
    schwarzSmoothStep A S_inv b x_star = x_star := by simp [schwarzSmoothStep_def, hsol]
/-- Single-step error propagation
`schwarzSmoothStep A S_inv b x - x_star = (1 - S_inv * A) *ᵥ (x - x_star)`. -/
theorem schwarzSmoothStep_sub_eq {Global K : Type*} [Fintype Global] [DecidableEq Global] [Ring K]
    (A S_inv : Matrix Global Global K) {b x_star : Global → K} (hsol : A *ᵥ x_star = b)
    (x : Global → K) :
    schwarzSmoothStep A S_inv b x - x_star = (1 - S_inv * A) *ᵥ (x - x_star) :=
  affineSmooth_sub_eq A S_inv hsol x
/-- Multi-step error propagation
`(schwarzSmoothStep A S_inv b)^[k] x - x_star = (1 - S_inv * A)^k *ᵥ (x - x_star)`. -/
theorem schwarzSmoothStep_iterate_sub_eq {Global K : Type*} [Fintype Global] [DecidableEq Global]
    [Ring K] (A S_inv : Matrix Global Global K) {b x_star : Global → K} (hsol : A *ᵥ x_star = b)
    (x : Global → K) (k : ℕ) :
    (schwarzSmoothStep A S_inv b)^[k] x - x_star = (1 - S_inv * A) ^ k *ᵥ (x - x_star) :=
  affineSmooth_iterate_sub_eq A S_inv hsol x k
/-- Two-grid V-cycle using `schwarzSmoothStep` with weighted additive Schwarz smoothers. -/
theorem twoGridVCycleStep_weightedSchwarz_eq {ι I_f I_c K : Type*} [Fintype ι] [Fintype I_f]
    [DecidableEq I_f] [Fintype I_c] [DecidableEq I_c] [CommRing K] {m : ι → Type*}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (R : ∀ i, Matrix (m i) I_f K)
    (A : Matrix I_f I_f K) (P_cf : Matrix I_f I_c K) (ν : ℕ) (b x : I_f → K) :
    let S_inv := weightedSchwarzPrecondInv R A
    twoGridVCycleStep A P_cf S_inv S_inv ν b x =
      (schwarzSmoothStep A S_inv b)^[ν]
        (galerkinCoarseStep A P_cf b ((schwarzSmoothStep A S_inv b)^[ν] x)) := by rfl

/-- Two-element 1D overlapping subdomain DOF maps on `Fin 3`: subdomain `0` covers `{0, 1}` and
subdomain `1` covers `{1, 2}`. -/
def mesh1DTwoElemDof : Fin 2 → Fin 2 → Fin 3
  | 0, 0 => 0
  | 0, 1 => 1
  | 1, 0 => 1
  | 1, 1 => 2

/-- Two-element 1D restriction operators `Fin 2 → Matrix (Fin 2) (Fin 3) ℝ`. -/
def mesh1DTwoElemR (i : Fin 2) : Matrix (Fin 2) (Fin 3) ℝ :=
  coordRestrictionMatrix (mesh1DTwoElemDof i)

private lemma mesh1DTwoElem_local_inv :
    (Matrix.of (fun p q : Fin 2 ↦ if p = q then (2 : ℝ) else -1))⁻¹ =
      Matrix.of (fun p q : Fin 2 ↦ if p = q then (2 / 3 : ℝ) else (1 / 3 : ℝ)) := by
  refine Matrix.inv_eq_right_inv ?_
  ext p q
  fin_cases p <;> fin_cases q <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- **Erratum witness for Eq. (79) (`sn-article.tex:674`)**: on the 2-element 1D mesh (`Fin 3`
global DOFs, `Fin 2` local DOFs per subdomain), the literal sum `∑ i, R i * (R i)ᵀ` is the
`2 × 2` matrix `2 • I₂` (incompatible with the `3 × 3` global system), whereas
`schwarzMultiplicity R` is `3 × 3` SPD `diag(1, 2, 1)`, `schwarzWeight R = diag(1, 1/2, 1)`, and
on the 1D `P_1` tridiagonal Poisson matrix `Matrix.poissonTridiag 3`,
`weightedSchwarzPrecondInv` computes exactly and yields a strict `2 / 9` `A`-energy smoother
contraction. -/
theorem erratum_schwarzWeight_twoElem_1D_poisson :
    let A := Matrix.poissonTridiag 3
    let S_inv := weightedSchwarzPrecondInv mesh1DTwoElemR A
    (∑ i : Fin 2, mesh1DTwoElemR i * (mesh1DTwoElemR i)ᵀ =
        (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    ((schwarzMultiplicity mesh1DTwoElemR).PosDef ∧
      schwarzMultiplicity mesh1DTwoElemR =
        Matrix.diagonal (fun u : Fin 3 ↦ if u = 1 then (2 : ℝ) else 1)) ∧
    (schwarzWeight mesh1DTwoElemR =
      Matrix.diagonal (fun u : Fin 3 ↦ if u = 1 then (1 / 2 : ℝ) else 1)) ∧
    (A.PosDef ∧
      S_inv = Matrix.of (fun i j : Fin 3 ↦
        if i = 0 ∧ j = 0 then (2 / 3 : ℝ)
        else if i = 0 ∧ j = 1 then (1 / 3 : ℝ)
        else if i = 1 ∧ j = 0 then (1 / 6 : ℝ)
        else if i = 1 ∧ j = 1 then (2 / 3 : ℝ)
        else if i = 1 ∧ j = 2 then (1 / 6 : ℝ)
        else if i = 2 ∧ j = 1 then (1 / 3 : ℝ)
        else if i = 2 ∧ j = 2 then (2 / 3 : ℝ)
        else 0)) ∧
    (∀ e : Fin 3 → ℝ,
      Matrix.energyQuad A ((1 - S_inv * A) *ᵥ e) ≤ (2 / 9 : ℝ) * Matrix.energyQuad A e) := by
  intro A S_inv
  have hlit : ∑ i : Fin 2, mesh1DTwoElemR i * (mesh1DTwoElemR i)ᵀ =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp [mesh1DTwoElemR, mesh1DTwoElemDof, Fin.sum_univ_two, Fin.sum_univ_three,
        Matrix.mul_apply] <;> norm_num
  have hcov : ∀ u : Fin 3, ∃ (i : Fin 2) (k : Fin 2), mesh1DTwoElemDof i k = u := by
    intro u; fin_cases u
    · exact ⟨0, 0, rfl⟩
    · exact ⟨0, 1, rfl⟩
    · exact ⟨1, 1, rfl⟩
  have hpd := (posDef_schwarzMultiplicity_of_coord_covering mesh1DTwoElemDof hcov).1
  have hmult : schwarzMultiplicity mesh1DTwoElemR =
      Matrix.diagonal (fun u : Fin 3 ↦ if u = 1 then (2 : ℝ) else 1) := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      simp [mesh1DTwoElemR, mesh1DTwoElemDof, Fin.sum_univ_two]; norm_num
  have hwt : schwarzWeight mesh1DTwoElemR =
      Matrix.diagonal (fun u : Fin 3 ↦ if u = 1 then (1 / 2 : ℝ) else 1) := by
    rw [schwarzWeight_def, hmult]
    refine Matrix.inv_eq_right_inv ?_
    ext u v
    fin_cases u <;> fin_cases v <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hloc0 : mesh1DTwoElemR 0 * A * (mesh1DTwoElemR 0)ᵀ =
      Matrix.of (fun p q : Fin 2 ↦ if p = q then (2 : ℝ) else -1) := by
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp [mesh1DTwoElemR, mesh1DTwoElemDof, A, Matrix.poissonTridiag_apply, Matrix.mul_apply,
        Fin.sum_univ_three]
  have hloc1 : mesh1DTwoElemR 1 * A * (mesh1DTwoElemR 1)ᵀ =
      Matrix.of (fun p q : Fin 2 ↦ if p = q then (2 : ℝ) else -1) := by
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp [mesh1DTwoElemR, mesh1DTwoElemDof, A, Matrix.poissonTridiag_apply, Matrix.mul_apply,
        Fin.sum_univ_three]
  have hS_eq : S_inv = Matrix.of (fun i j : Fin 3 ↦
      if i = 0 ∧ j = 0 then (2 / 3 : ℝ)
      else if i = 0 ∧ j = 1 then (1 / 3 : ℝ)
      else if i = 1 ∧ j = 0 then (1 / 6 : ℝ)
      else if i = 1 ∧ j = 1 then (2 / 3 : ℝ)
      else if i = 1 ∧ j = 2 then (1 / 6 : ℝ)
      else if i = 2 ∧ j = 1 then (1 / 3 : ℝ)
      else if i = 2 ∧ j = 2 then (2 / 3 : ℝ)
      else 0) := by
    dsimp [S_inv]
    rw [weightedSchwarzPrecondInv_def, hwt, Fin.sum_univ_two, hloc0, hloc1,
      mesh1DTwoElem_local_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mesh1DTwoElemR, mesh1DTwoElemDof, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_three] <;> norm_num
  have hcontract : ∀ e : Fin 3 → ℝ,
      Matrix.energyQuad A ((1 - S_inv * A) *ᵥ e) ≤ (2 / 9 : ℝ) * Matrix.energyQuad A e := by
    intro e
    let v : Fin 3 → ℝ :=
      fun i ↦ if i = 0 then e 2 / 3 else if i = 1 then (e 0 + e 2) / 3 else e 0 / 3
    have hE : (1 - S_inv * A) *ᵥ e = v := by
      ext i
      rw [hS_eq]
      fin_cases i <;>
        simp [v, A, Matrix.poissonTridiag_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Fin.sum_univ_three] <;> ring
    rw [Matrix.energyQuad_apply, Matrix.energyQuad_apply, hE,
      Matrix.dotProduct_mulVec_poissonTridiag_succ 2,
      Matrix.dotProduct_mulVec_poissonTridiag_succ 2]
    simp_rw [Fin.sum_univ_two]
    have hv0 : v 0 = e 2 / 3 := by simp [v]
    have hv1 : v (Fin.succ 0) = (e 0 + e 2) / 3 := by simp [v]
    have hv2 : v (Fin.succ 1) = e 0 / 3 := by simp [v]
    have hv_cs0 : v (Fin.castSucc 0) = e 2 / 3 := hv0
    have hv_cs1 : v (Fin.castSucc 1) = (e 0 + e 2) / 3 := by simp [v]
    have hv_last : v (Fin.last 2) = e 0 / 3 := by simp [v]
    have he_cs0 : e (Fin.castSucc 0) = e 0 := rfl
    have he_cs1 : e (Fin.castSucc 1) = e 1 := rfl
    have he_s0 : e (Fin.succ 0) = e 1 := rfl
    have he_s1 : e (Fin.succ 1) = e 2 := rfl
    have he_last : e (Fin.last 2) = e 2 := rfl
    rw [hv0, hv1, hv2, hv_cs0, hv_cs1, hv_last, he_cs0, he_cs1, he_s0, he_s1, he_last]
    nlinarith [sq_nonneg (e 1 - e 0), sq_nonneg (e 2 - e 1)]
  exact ⟨hlit, ⟨hpd, hmult⟩, hwt, ⟨Matrix.posDef_poissonTridiag 3, hS_eq⟩, hcontract⟩

/-- Additional size-mismatch witness for Eq. (79): for subdomains of sizes `Fin 2` (`{0, 1}`) and
`Fin 1` (`{2}`) on `Fin 3`, `R 0 * (R 0)ᵀ` (`2 × 2`) and `R 1 * (R 1)ᵀ` (`1 × 1`) cannot even be
added, whereas `schwarzMultiplicity R = 1` (`3 × 3` SPD). -/
theorem erratum_schwarzWeight_unequal_subdomains :
    let R0 : Matrix (Fin 2) (Fin 3) ℝ :=
      coordRestrictionMatrix (fun k : Fin 2 ↦ ⟨k.1, by omega⟩)
    let R1 : Matrix (Fin 1) (Fin 3) ℝ :=
      coordRestrictionMatrix (fun _ : Fin 1 ↦ (2 : Fin 3))
    Fintype.card (Fin 2) ≠ Fintype.card (Fin 1) ∧
      (R0ᵀ * R0 + R1ᵀ * R1 = (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  refine ⟨by decide, ?_⟩
  ext u v
  fin_cases u <;> fin_cases v <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **Intended-domain `p`-multigrid two-grid witness (`P = 2` on `Fin 3` ← `P = 1` on `Fin 2`)**:
linear-to-quadratic modal prolongation on `{-1, 1} → {-1, 0, 1}` yields an invertible Vandermonde
matrix `V_c`, injective prolongation `P_cf`, positive-definite Galerkin coarse matrix `R_fc A P_cf`
on `Matrix.poissonTridiag 3`, and strict `(2 / 9) ^ 2` two-grid `A`-energy contraction with the
weighted additive Schwarz smoother `weightedSchwarzPrecondInv mesh1DTwoElemR A`. -/
theorem exists_polyProlongation_twoGrid_witness_fin_three :
    let ψ : Fin 2 → ℝ → ℝ := fun j x ↦ if j = 0 then 1 else x
    let x_c : Fin 2 → ℝ := fun j ↦ if j = 0 then -1 else 1
    let x_f : Fin 3 → ℝ := fun i ↦ if i = 0 then -1 else if i = 1 then 0 else 1
    let V_c := modalVandermonde ψ x_c
    let Φ_cf := modalVandermonde ψ x_f
    let P_cf := polyProlongation Φ_cf V_c
    let A := Matrix.poissonTridiag 3
    let S_inv := weightedSchwarzPrecondInv mesh1DTwoElemR A
    IsUnit V_c ∧
      Function.Injective P_cf.mulVec ∧
      (Matrix.amgCoarseMatrix (transposeRestriction P_cf) A P_cf).PosDef ∧
      ∀ {b x_star : Fin 3 → ℝ}, A *ᵥ x_star = b → ∀ x : Fin 3 → ℝ,
        Matrix.energyQuad A (twoGridVCycleStep A P_cf S_inv S_inv 1 b x - x_star) ≤
          ((2 / 9 : ℝ) * (2 / 9 : ℝ)) * Matrix.energyQuad A (x - x_star) := by
  intro ψ x_c x_f V_c Φ_cf P_cf A S_inv
  have hV_inv : V_c * Matrix.of (fun p q : Fin 2 ↦
      if p = 0 then (1 / 2 : ℝ) else if q = 0 then (-1 / 2 : ℝ) else (1 / 2 : ℝ)) = 1 := by
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp [V_c, ψ, x_c, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hV : IsUnit V_c := isUnit_iff_exists_inv.mpr ⟨_, hV_inv⟩
  have hnest : ∃ ι : Fin 2 → Fin 3, ∀ j, x_f (ι j) = x_c j :=
    ⟨fun j ↦ if j = 0 then 0 else 2, fun j ↦ by fin_cases j <;> simp [x_f, x_c]⟩
  have hP : Function.Injective P_cf.mulVec :=
    injective_polyProlongation_of_nested_nodes ψ x_f x_c hV hnest
  have hAc : (Matrix.amgCoarseMatrix (transposeRestriction P_cf) A P_cf).PosDef :=
    posDef_amgCoarseMatrix_of_injective (Matrix.posDef_poissonTridiag 3) hP
  have hS := erratum_schwarzWeight_twoElem_1D_poisson.2.2.2.2
  refine ⟨hV, hP, hAc, fun hsol x ↦ ?_⟩
  simpa only [pow_one] using energyQuad_twoGridVCycleStep_le (Matrix.posDef_poissonTridiag 3)
    hP (by norm_num) (by norm_num) hS hS 1 hsol x

end WeightedAdditiveSchwarz

/-! ### 4. Preconditioned Defect Correction (PDC), GMRES, and Erratum Witness (Subsection 5.4) -/

section PreconditionedDefectCorrection

section PDCSteps
variable {I K : Type*} [Fintype I] [DecidableEq I] [CommRing K]

/-- **Repaired Preconditioned Defect Correction (PDC) step**
`x^{k+1} = x^k - M⁻¹ *ᵥ (A *ᵥ x^k - b)`, whose correction `e = x^{k+1} - x^k` solves
`M *ᵥ e = -(A *ᵥ x^k - b)`. -/
noncomputable def pdcStep (A M : Matrix I I K) (b x : I → K) : I → K :=
  x - M⁻¹ *ᵥ (A *ᵥ x - b)
/-- Definitional expansion of `Papers.arxiv_2411_14977.pdcStep`. -/
theorem pdcStep_def (A M : Matrix I I K) (b x : I → K) :
    pdcStep A M b x = x - M⁻¹ *ᵥ (A *ᵥ x - b) := by rfl
/-- Residual-update form `pdcStep A M b x = x + M⁻¹ *ᵥ (b - A *ᵥ x)`. -/
theorem pdcStep_eq_add_inv_mulVec_sub (A M : Matrix I I K) (b x : I → K) :
    pdcStep A M b x = x + M⁻¹ *ᵥ (b - A *ᵥ x) := by
  rw [pdcStep_def, show b - A *ᵥ x = -(A *ᵥ x - b) by ext i; simp, Matrix.mulVec_neg]
  ext i; simp [sub_eq_add_neg]
/-- Identification of `pdcStep A M` with `schwarzSmoothStep A M⁻¹`. -/
theorem pdcStep_eq_schwarzSmoothStep (A M : Matrix I I K) (b x : I → K) :
    pdcStep A M b x = schwarzSmoothStep A M⁻¹ b x := by rfl
/-- Preconditioning equation solved by `pdcStep`: when `IsUnit M`, the correction
`e = pdcStep A M b x - x` satisfies `M *ᵥ e = -(A *ᵥ x - b)`. -/
theorem pdcStep_spec (A : Matrix I I K) {M : Matrix I I K} (hM : IsUnit M) (b x : I → K) :
    M *ᵥ (pdcStep A M b x - x) = -(A *ᵥ x - b) := by
  have hdet := M.isUnit_iff_isUnit_det.mp hM
  rw [pdcStep_def, show (x - M⁻¹ *ᵥ (A *ᵥ x - b)) - x = -(M⁻¹ *ᵥ (A *ᵥ x - b)) by
      ext i; simp,
    Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
/-- Fixed-point property: every exact solution `A *ᵥ x = b` is fixed by `pdcStep`. -/
theorem pdcStep_fixed_of_mulVec_eq (A M : Matrix I I K) {b x : I → K} (hsol : A *ᵥ x = b) :
    pdcStep A M b x = x := by simp [pdcStep_def, hsol]
/-- Exact fixed-point equivalence: when `IsUnit M`, `pdcStep A M b x = x ↔ A *ᵥ x = b`. -/
theorem pdcStep_eq_self_iff (A : Matrix I I K) {M : Matrix I I K} (hM : IsUnit M) (b x : I → K) :
    pdcStep A M b x = x ↔ A *ᵥ x = b := by
  refine ⟨fun h ↦ ?_, pdcStep_fixed_of_mulVec_eq A M⟩
  have hspec := pdcStep_spec A hM b x
  rw [h, sub_self, Matrix.mulVec_zero, eq_comm, neg_eq_zero, sub_eq_zero] at hspec
  exact hspec
/-- Single-step PDC error propagation:
`pdcStep A M b x - x_star = (1 - M⁻¹ * A) *ᵥ (x - x_star)`. -/
theorem pdcStep_sub_eq (A M : Matrix I I K) {b x_star : I → K} (hsol : A *ᵥ x_star = b)
    (x : I → K) : pdcStep A M b x - x_star = (1 - M⁻¹ * A) *ᵥ (x - x_star) :=
  affineSmooth_sub_eq A M⁻¹ hsol x
/-- Multi-step PDC error propagation:
`(pdcStep A M b)^[k] x - x_star = (1 - M⁻¹ * A) ^ k *ᵥ (x - x_star)`. -/
theorem pdcStep_iterate_sub_eq (A M : Matrix I I K) {b x_star : I → K} (hsol : A *ᵥ x_star = b)
    (x : I → K) (k : ℕ) :
    (pdcStep A M b)^[k] x - x_star = (1 - M⁻¹ * A) ^ k *ᵥ (x - x_star) :=
  affineSmooth_iterate_sub_eq A M⁻¹ hsol x k
end PDCSteps

section ConvergenceBounds

open scoped Matrix.Norms.L2Operator

/-- Multi-step `L²` Euclidean norm convergence bound for PDC iterations:
`‖WithLp.toLp 2 ((pdcStep A M b.ofLp)^[k] x.ofLp) - x_star‖ ≤ ‖1 - M⁻¹ * A‖ ^ k * ‖x - x_star‖`. -/
theorem norm_pdcStep_iterate_sub_le {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    (A M : Matrix I I 𝕜) {b x_star : EuclideanSpace 𝕜 I} (hsol : A.toEuclideanLin x_star = b)
    (x : EuclideanSpace 𝕜 I) (k : ℕ) :
    ‖WithLp.toLp 2 ((pdcStep A M b.ofLp)^[k] x.ofLp) - x_star‖ ≤
      ‖1 - M⁻¹ * A‖ ^ k * ‖x - x_star‖ := by
  have hsol' : A *ᵥ x_star.ofLp = b.ofLp := congr_arg WithLp.ofLp hsol
  have herr : ∀ m : ℕ, WithLp.toLp 2 ((pdcStep A M b.ofLp)^[m] x.ofLp) - x_star =
      ((1 - M⁻¹ * A) ^ m).toEuclideanLin (x - x_star) := fun m ↦ by
    apply WithLp.ofLp_injective 2
    change (pdcStep A M b.ofLp)^[m] x.ofLp - x_star.ofLp =
      ((1 - M⁻¹ * A) ^ m) *ᵥ (x.ofLp - x_star.ofLp)
    simpa only [WithLp.ofLp_sub] using pdcStep_iterate_sub_eq A M hsol' x.ofLp m
  rw [herr k]
  induction k with
  | zero => simp
  | succ k ih =>
    let E : Matrix I I 𝕜 := 1 - M⁻¹ * A
    have hcomp : (E ^ (k + 1)).toEuclideanLin (x - x_star) =
        E.toEuclideanLin ((E ^ k).toEuclideanLin (x - x_star)) := by
      apply WithLp.ofLp_injective 2
      change (E ^ (k + 1)) *ᵥ (x - x_star).ofLp = E *ᵥ ((E ^ k) *ᵥ (x - x_star).ofLp)
      rw [pow_succ', Matrix.mulVec_mulVec]
    rw [hcomp]
    calc ‖E.toEuclideanLin ((E ^ k).toEuclideanLin (x - x_star))‖
      _ ≤ ‖E‖ * ‖(E ^ k).toEuclideanLin (x - x_star)‖ :=
        E.l2_opNorm_mulVec ((E ^ k).toEuclideanLin (x - x_star))
      _ ≤ ‖E‖ * (‖E‖ ^ k * ‖x - x_star‖) :=
        mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = ‖E‖ ^ (k + 1) * ‖x - x_star‖ := by rw [pow_succ', mul_assoc]

/-- Asymptotic convergence of PDC iterations to `0` error whenever `‖1 - M⁻¹ * A‖ < 1`. -/
theorem tendsto_norm_pdcStep_iterate_sub_zero {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    {A M : Matrix I I 𝕜} (hcontr : ‖1 - M⁻¹ * A‖ < 1) {b x_star : EuclideanSpace 𝕜 I}
    (hsol : A.toEuclideanLin x_star = b) (x : EuclideanSpace 𝕜 I) :
    Filter.Tendsto
      (fun k : ℕ ↦ ‖WithLp.toLp 2 ((pdcStep A M b.ofLp)^[k] x.ofLp) - x_star‖)
      Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun k : ℕ ↦ ‖1 - M⁻¹ * A‖ ^ k * ‖x - x_star‖)
      Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hcontr).mul_const ‖x - x_star‖
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun k ↦ norm_nonneg _) (norm_pdcStep_iterate_sub_le A M hsol x)

end ConvergenceBounds

/-- Multi-step `A`-energy norm convergence bound for PDC iterations via `Matrix.energyQuad`. -/
theorem energyQuad_pdcStep_iterate_sub_le {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    [PartialOrder R] [IsOrderedRing R] {A M : Matrix I I R} {ρ : R} (hρ : 0 ≤ ρ)
    (hcontr : ∀ e : I → R, Matrix.energyQuad A ((1 - M⁻¹ * A) *ᵥ e) ≤ ρ * Matrix.energyQuad A e)
    {b x_star : I → R} (hsol : A *ᵥ x_star = b) (x : I → R) (k : ℕ) :
    Matrix.energyQuad A ((pdcStep A M b)^[k] x - x_star) ≤
      ρ ^ k * Matrix.energyQuad A (x - x_star) := by
  rw [pdcStep_iterate_sub_eq A M hsol x k]
  exact Matrix.energyQuad_pow_mulVec_le hρ hcontr k (x - x_star)

section LeftPrecondGMRES
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
/-- Left-preconditioned GMRES iterate `Matrix.gmresIterate (M⁻¹ * A) (M⁻¹.toEuclideanLin b) x₀ k`
for solving `A x = b` with preconditioner `M` (Subsection 5.4). -/
noncomputable def leftPrecondGmresIterate (A M : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I)
    (k : ℕ) : EuclideanSpace 𝕜 I :=
  (M⁻¹ * A).gmresIterate (M⁻¹.toEuclideanLin b) x₀ k
/-- Definitional expansion of `Papers.arxiv_2411_14977.leftPrecondGmresIterate`. -/
theorem leftPrecondGmresIterate_def (A M : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    leftPrecondGmresIterate A M b x₀ k =
      (M⁻¹ * A).gmresIterate (M⁻¹.toEuclideanLin b) x₀ k := by rfl
@[simp, grind =]
theorem leftPrecondGmresIterate_zero (A M : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) :
    leftPrecondGmresIterate A M b x₀ 0 = x₀ := by simp [leftPrecondGmresIterate_def]
/-- Exact finite termination of left-preconditioned GMRES in at most `|I|` steps: when `A` and `M`
are invertible and `Fintype.card I ≤ k`,
`A.toEuclideanLin (leftPrecondGmresIterate A M b x₀ k) = b`. -/
theorem toEuclideanLin_leftPrecondGmresIterate_eq_of_card_le {A M : Matrix I I 𝕜} (hA : IsUnit A)
    (hM : IsUnit M) (b x₀ : EuclideanSpace 𝕜 I) {k : ℕ} (hk : Fintype.card I ≤ k) :
    A.toEuclideanLin (leftPrecondGmresIterate A M b x₀ k) = b := by
  have hMA : IsUnit (M⁻¹ * A) := (Matrix.isUnit_nonsing_inv_iff.mpr hM).mul hA
  have h0 := Matrix.sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le hMA
    (M⁻¹.toEuclideanLin b) x₀ hk
  rw [← leftPrecondGmresIterate_def, sub_eq_zero] at h0
  exact (Matrix.leftPrecond_toEuclideanLin_eq_iff hM b _).mp h0.symm
/-- Minimal preconditioned residual optimality: `leftPrecondGmresIterate A M b x₀ k` minimizes
`‖M⁻¹.toEuclideanLin (A.linearResidual b x)‖` over `x₀ + K_k(M⁻¹ A, M⁻¹ (b - A x₀))`. -/
theorem isLeast_precondResidual_leftPrecondGmresIterate {A M : Matrix I I 𝕜} (hA : IsUnit A)
    (hM : IsUnit M) (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let r₀ := M⁻¹.toEuclideanLin (A.linearResidual b x₀)
    IsLeast {t : ℝ | ∃ x : EuclideanSpace 𝕜 I,
      x - x₀ ∈ Module.End.krylovSubspace (M⁻¹ * A).toEuclideanLin r₀ k ∧
        t = ‖M⁻¹.toEuclideanLin (A.linearResidual b x)‖}
      ‖M⁻¹.toEuclideanLin (A.linearResidual b (leftPrecondGmresIterate A M b x₀ k))‖ := by
  have hMA : IsUnit (M⁻¹ * A) := (Matrix.isUnit_nonsing_inv_iff.mpr hM).mul hA
  have hgm := Matrix.isLeast_norm_sub_gmresIterate hMA (M⁻¹.toEuclideanLin b) x₀ k
  have hr₀ : M⁻¹.toEuclideanLin b - (M⁻¹ * A).toEuclideanLin x₀ =
      M⁻¹.toEuclideanLin (A.linearResidual b x₀) := by
    rw [← Matrix.linearResidual_leftPrecond, Matrix.linearResidual_def]
  have hres : ∀ x : EuclideanSpace 𝕜 I,
      M⁻¹.toEuclideanLin b - (M⁻¹ * A).toEuclideanLin x =
        M⁻¹.toEuclideanLin (A.linearResidual b x) := fun x ↦ by
    rw [← Matrix.linearResidual_leftPrecond, Matrix.linearResidual_def]
  simpa only [hr₀, hres, ← leftPrecondGmresIterate_def] using hgm
/-- Every `k`-step PDC iterate `WithLp.toLp 2 ((pdcStep A M b.ofLp)^[k] x₀.ofLp)` lies in the
affine Krylov subspace `x₀ + K_k(M⁻¹ A, M⁻¹ (b - A x₀))`. -/
theorem pdcStep_iterate_sub_mem_krylovSubspace (A M : Matrix I I 𝕜)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    WithLp.toLp 2 ((pdcStep A M b.ofLp)^[k] x₀.ofLp) - x₀ ∈
      Module.End.krylovSubspace (M⁻¹ * A).toEuclideanLin
        (M⁻¹.toEuclideanLin (A.linearResidual b x₀)) k := by
  set r₀ := M⁻¹.toEuclideanLin (A.linearResidual b x₀)
  let P := (M⁻¹ * A).toEuclideanLin
  induction k with
  | zero => simp
  | succ k ih =>
    let xk : EuclideanSpace 𝕜 I := WithLp.toLp 2 ((pdcStep A M b.ofLp)^[k] x₀.ofLp)
    have hx_eq : WithLp.toLp 2 ((pdcStep A M b.ofLp)^[k + 1] x₀.ofLp) - x₀ =
        (xk - x₀) + (r₀ - P (xk - x₀)) := by
      apply WithLp.ofLp_injective 2
      have hr₀' : r₀.ofLp = M⁻¹ *ᵥ (b.ofLp - A *ᵥ x₀.ofLp) := by
        dsimp only [r₀]; rw [Matrix.linearResidual_def]; rfl
      have hPxk' : (P (xk - x₀)).ofLp = (M⁻¹ * A) *ᵥ (xk.ofLp - x₀.ofLp) := rfl
      rw [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_sub,
        Function.iterate_succ_apply', pdcStep_eq_add_inv_mulVec_sub, WithLp.ofLp_toLp,
        hr₀', hPxk']
      simp_rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      ext i; simp only [Pi.add_apply, Pi.sub_apply, xk]; ring
    rw [hx_eq]
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hmem_xk : xk - x₀ ∈ Module.End.krylovSubspace P r₀ (k + 1) :=
      Module.End.krylovSubspace_mono P r₀ (Nat.le_succ k) ih
    have hmem_r₀ : r₀ ∈ Module.End.krylovSubspace P r₀ (k + 1) :=
      Module.End.mem_krylovSubspace_self hk1
    have hmem_Px : P (xk - x₀) ∈ Module.End.krylovSubspace P r₀ (k + 1) := by
      rw [Module.End.mem_krylovSubspace_iff_exists_degreeLT] at ih ⊢
      rcases ih with ⟨q, hq, hqx⟩
      refine ⟨Polynomial.X * q, ?_, ?_⟩
      · rw [Polynomial.mem_degreeLT] at hq ⊢
        calc (Polynomial.X * q).degree
          _ ≤ Polynomial.X.degree + q.degree := Polynomial.degree_mul_le _ _
          _ < 1 + (k : WithBot ℕ) := by
            rw [Polynomial.degree_X]; exact WithBot.add_lt_add_left (by simp) hq
          _ = ((k + 1 : ℕ) : WithBot ℕ) := by norm_cast; ring
      · rw [map_mul, Polynomial.aeval_X, mul_apply_eq_comp, hqx]
    exact Submodule.add_mem _ hmem_xk (Submodule.sub_mem _ hmem_r₀ hmem_Px)
/-- Left-preconditioned GMRES strictly dominates `k`-step PDC in preconditioned residual norm. -/
theorem norm_precondResidual_leftPrecondGmresIterate_le_pdc {A M : Matrix I I 𝕜} (hA : IsUnit A)
    (hM : IsUnit M) (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    ‖M⁻¹.toEuclideanLin (A.linearResidual b (leftPrecondGmresIterate A M b x₀ k))‖ ≤
      ‖M⁻¹.toEuclideanLin
        (A.linearResidual b (WithLp.toLp 2 ((pdcStep A M b.ofLp)^[k] x₀.ofLp)))‖ :=
  (isLeast_precondResidual_leftPrecondGmresIterate hA hM b x₀ k).2
    ⟨WithLp.toLp 2 ((pdcStep A M b.ofLp)^[k] x₀.ofLp),
      pdcStep_iterate_sub_mem_krylovSubspace A M b x₀ k, rfl⟩
open scoped InnerProductSpace Matrix.Norms.L2Operator in
/-- Accretive Elman contraction bound for left-preconditioned GMRES via
`Matrix.norm_sub_gmresIterate_le_rpow_of_re_inner_ge`. -/
theorem norm_precondResidual_leftPrecondGmresIterate_le_rpow_of_re_inner_ge [Nonempty I]
    {A M : Matrix I I 𝕜} (hA : IsUnit A) (hM : IsUnit M) {ν : ℝ} (hν : 0 < ν)
    (hacc : ∀ v : EuclideanSpace 𝕜 I,
      ν * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, (M⁻¹ * A).toEuclideanLin v⟫_𝕜)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    ‖M⁻¹.toEuclideanLin (A.linearResidual b (leftPrecondGmresIterate A M b x₀ k))‖ ≤
      (1 - ν ^ 2 / ‖M⁻¹ * A‖ ^ 2) ^ ((k : ℝ) / 2) *
        ‖M⁻¹.toEuclideanLin (A.linearResidual b x₀)‖ := by
  have hMA : IsUnit (M⁻¹ * A) := (Matrix.isUnit_nonsing_inv_iff.mpr hM).mul hA
  have h := Matrix.norm_sub_gmresIterate_le_rpow_of_re_inner_ge hMA hν hacc
    (M⁻¹.toEuclideanLin b) x₀ k
  have hr₀ : M⁻¹.toEuclideanLin b - (M⁻¹ * A).toEuclideanLin x₀ =
      M⁻¹.toEuclideanLin (A.linearResidual b x₀) := by
    rw [← Matrix.linearResidual_leftPrecond, Matrix.linearResidual_def]
  have hrk : M⁻¹.toEuclideanLin b -
      (M⁻¹ * A).toEuclideanLin (leftPrecondGmresIterate A M b x₀ k) =
      M⁻¹.toEuclideanLin (A.linearResidual b (leftPrecondGmresIterate A M b x₀ k)) := by
    rw [← Matrix.linearResidual_leftPrecond, Matrix.linearResidual_def]
  simpa only [hr₀, hrk, ← leftPrecondGmresIterate_def] using h
end LeftPrecondGMRES
/-- Literal Eq. (80) defect-correction step solving `M⁻¹ *ᵥ e = -(A *ᵥ x - b)`, i.e.
`x - M *ᵥ (A *ᵥ x - b)`. -/
def pdcLiteralStep {I K : Type*} [Fintype I] [Ring K] (A M : Matrix I I K) (b x : I → K) :
    I → K :=
  x - M *ᵥ (A *ᵥ x - b)
/-- Definitional expansion of `Papers.arxiv_2411_14977.pdcLiteralStep`. -/
theorem pdcLiteralStep_def {I K : Type*} [Fintype I] [Ring K] (A M : Matrix I I K)
    (b x : I → K) : pdcLiteralStep A M b x = x - M *ᵥ (A *ᵥ x - b) := by rfl
/-- When `IsUnit M`, `e = pdcLiteralStep A M b x - x` solves the literal Eq. (80) equation
`M⁻¹ *ᵥ e = -(A *ᵥ x - b)`. -/
theorem pdcLiteralStep_spec {I K : Type*} [Fintype I] [DecidableEq I] [CommRing K]
    (A : Matrix I I K) {M : Matrix I I K} (hM : IsUnit M) (b x : I → K) :
    M⁻¹ *ᵥ (pdcLiteralStep A M b x - x) = -(A *ᵥ x - b) := by
  have hdet := M.isUnit_iff_isUnit_det.mp hM
  rw [pdcLiteralStep_def, show (x - M *ᵥ (A *ᵥ x - b)) - x = -(M *ᵥ (A *ᵥ x - b)) by
      ext i; simp,
    Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]

/-- **Erratum witness for Eq. (80) (`sn-article.tex:680`)**: for the SPD exact-preconditioner
system `A = M = (2 : ℝ) • 1` on `Fin 2`, `b = fun _ ↦ 2`, `x₀ = 0`, the repaired `pdcStep` solves
`M *ᵥ e = -(A *ᵥ x₀ - b)` and reaches `fun _ ↦ 1` in 1 step, whereas the literal `M⁻¹ *ᵥ e = -r`
step gives `x_k i - 1 = (-3) ^ k * (-1)` diverging to `+∞` in absolute error. -/
theorem erratum_pdc_literal_diverges_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let M : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let b : Fin 2 → ℝ := fun _ ↦ 2
    let x₀ : Fin 2 → ℝ := 0
    A.PosDef ∧ M.PosDef ∧ IsUnit A ∧ IsUnit M ∧
      A *ᵥ (fun _ ↦ (1 : ℝ)) = b ∧
      pdcStep A M b x₀ = (fun _ ↦ 1) ∧
      M *ᵥ (pdcStep A M b x₀ - x₀) = -(A *ᵥ x₀ - b) ∧
      M⁻¹ *ᵥ (pdcLiteralStep A M b x₀ - x₀) = -(A *ᵥ x₀ - b) ∧
      (∀ (k : ℕ) (i : Fin 2), (pdcLiteralStep A M b)^[k] x₀ i - 1 = (-3 : ℝ) ^ k * (-1)) ∧
      Filter.Tendsto (fun k : ℕ ↦ |(pdcLiteralStep A M b)^[k] x₀ 0 - 1|)
        Filter.atTop Filter.atTop := by
  intro A M b x₀
  have hA : A.PosDef := by
    rw [show A = Matrix.diagonal (fun _ : Fin 2 ↦ (2 : ℝ)) by
      ext i j; simp [A, Matrix.diagonal, Matrix.one_apply]]
    rw [Matrix.posDef_diagonal_iff]
    intro _; norm_num
  have hunit : IsUnit A := hA.isUnit
  have hInv : M⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    simp only [M, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hsol : A *ᵥ (fun _ ↦ (1 : ℝ)) = b := by
    ext i; simp [A, b, Matrix.smul_mulVec]
  have hrep : pdcStep A M b x₀ = fun _ ↦ 1 := by
    ext i
    simp only [pdcStep_def, hInv, x₀, Matrix.mulVec_zero, zero_sub, Matrix.mulVec_neg,
      Matrix.smul_mulVec, Matrix.one_mulVec, sub_neg_eq_add, zero_add,
      Pi.smul_apply, smul_eq_mul, b]
    norm_num
  have hlit_formula : ∀ (k : ℕ) (i : Fin 2),
      (pdcLiteralStep A M b)^[k] x₀ i - 1 = (-3 : ℝ) ^ k * (-1) := by
    intro k
    induction k with
    | zero => intro i; simp [x₀]
    | succ k ih =>
      intro i
      rw [Function.iterate_succ_apply', pdcLiteralStep_def]
      have hstep : ((pdcLiteralStep A M b)^[k] x₀ -
          M *ᵥ (A *ᵥ (pdcLiteralStep A M b)^[k] x₀ - b)) i - 1 =
          (-3 : ℝ) * ((pdcLiteralStep A M b)^[k] x₀ i - 1) := by
        simp only [Pi.sub_apply, A, M, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
          smul_eq_mul, b]
        ring
      rw [hstep, ih i, pow_succ']; ring
  have htend : Filter.Tendsto (fun k : ℕ ↦ |(pdcLiteralStep A M b)^[k] x₀ 0 - 1|)
      Filter.atTop Filter.atTop := by
    have hpow : (fun k : ℕ ↦ |(pdcLiteralStep A M b)^[k] x₀ 0 - 1|) = fun k : ℕ ↦ (3 : ℝ) ^ k := by
      ext k
      rw [hlit_formula k 0, abs_mul, abs_pow]
      norm_num
    rw [hpow]
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact ⟨hA, hA, hunit, hunit, hsol, hrep, pdcStep_spec A hunit b x₀,
    pdcLiteralStep_spec A hunit b x₀, hlit_formula, htend⟩

end PreconditionedDefectCorrection

end Papers.arxiv_2411_14977
