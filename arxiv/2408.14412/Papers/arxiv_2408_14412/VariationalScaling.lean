module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas P. Nurre, Saeid Tafazzol, Ehsan
   Taheri, "Expanding the Class of Quadratic Control-Lyapunov Functions for Low-Thrust
   Trajectory Optimization", arXiv:2408.14412 (v2), https://arxiv.org/abs/2408.14412v2. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_2408_14412.SPDParameterization
public import Papers.arxiv_2408_14412.ControlLaw

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CLF Class Enlargement, Canonical Scaling, and Variational Closed-Loop Time-of-Flight Bounds

This module formalizes under standard Lean axioms the function-space strict enlargement of the
quadratic Control-Lyapunov Function (CLF) class on $\mathbb{R}^N$, the indexed benchmark transfer
CLF family $V_{j, i} = \frac{1}{2}\bm{w}_j^\top \bm{K}_i \bm{w}_j$, universal two-body Keplerian
drift cancellation for every differentiable CLF factoring through $(\bm{h}, \bm{e})$, full powered
canonical distance and time scaling to unit gravitational parameter $\tilde{\mu} = 1$, the
$\ell^\infty$ orbit insertion tolerance $\|\bm{w}\|_\infty \le \epsilon$, the canonical Riesz
velocity gradient `quadraticCLFVelocityGrad`, box-constrained eigenvalue families on $(0, M)$,
variational infimal closed-loop time-of-flight bounds over genuine `IsUnitSteering` closed-loop
trajectories, and a physical 3D Picard--Lindelöf existence witness of positive-duration closed-loop
orbit insertion from Nicholas P. Nurre, Saeid Tafazzol, and Ehsan Taheri (`arXiv:2408.14412v2`).

## Main declarations

* `Papers.arxiv_2408_14412.eq_of_isSymm_of_quadraticCLF_eq`, `diagonalCLFFamily`,
  `fullCLFFamily`, `fullCLFFamily_eq_posDef_quadraticCLFs`,
  `diagonalCLFFamily_ssubset_fullCLFFamily`: polarization uniqueness and strict function-space
  enlargement for $2 \le N$ (with equality for $N \le 1$).
* `Papers.arxiv_2408_14412.TransferCase`, `transferErrorDim`, `benchmarkErrorVec`,
  `benchmarkTransferCLF`, `orbitalErrorFromHE`, `osculatingQuadratic_satisfiesEOM`,
  `keplerianDrift_eq_zero_of_factors_through_he`,
  `deriv_optimalSteering_neg_of_factors_through_he`: indexed benchmark error maps and universal
  two-body Keplerian drift cancellation across Cases A--E.
* `Papers.arxiv_2408_14412.earthDUKm`, `earthTUSec`, `vestaDUKm`, `vestaTUSec`,
  `canonicalTimeUnit`, `canonicalScaledParams`, `satisfiesEOM_canonicalScaling`,
  `earthDU_TU_approx`, `vestaDU_TU_approx`: canonical distance and time units and full powered
  rescaling to $\tilde{\mu} = 1$.
* `Papers.arxiv_2408_14412.defaultInsertionTolerance`, `WithinInsertionTolerance`,
  `defaultEigenvalueUpperBound`, `diagonalBoxPosDefFamily`, `fullBoxPosDefFamily`,
  `diagonalBoxPosDefFamily_ssubset_fullBoxPosDefFamily`,
  `caseERun5K2_mem_fullBox_sdiff_diagonalBox`.
* `Papers.arxiv_2408_14412.quadraticCLFVelocityGrad`, `quadraticCLFVelocityGrad_errorVecE`,
  `IsClosedLoopInsertionTrajectory`, `isUnitSteering_of_isClosedLoopInsertionTrajectory`,
  `infClosedLoopTOF`, `infClosedLoopTOF_fullBoxPosDefFamily_le_diagonalBoxPosDefFamily`,
  `pos_tof_of_isClosedLoopInsertionTrajectory`, `exists_pos_tof_isClosedLoopInsertionTrajectory`:
  intrinsic Riesz velocity partial gradient, unit-steering closed-loop insertion trajectories,
  variational infimal time-of-flight monotonicity, and positive-duration 3D existence.

## Source correspondence

* Title, Abstract, Introduction & Eq. (10)--Eq. (12) (`main.tex` lines 51, 64, 83--87, 177--191):
  `diagonalCLFFamily_ssubset_fullCLFFamily`, `benchmarkTransferCLF`,
  `keplerianDrift_eq_zero_of_factors_through_he`, `deriv_optimalSteering_neg_of_factors_through_he`,
  `quadraticCLFVelocityGrad`, `quadraticCLFVelocityGrad_errorVecE`.
* Section "Results" (`main.tex` lines 149, 207--222, `results_table.tex`): `canonicalScaledParams`,
  `satisfiesEOM_canonicalScaling`, `WithinInsertionTolerance`, `fullBoxPosDefFamily`,
  `IsClosedLoopInsertionTrajectory`, `infClosedLoopTOF`,
  `infClosedLoopTOF_fullBoxPosDefFamily_le_diagonalBoxPosDefFamily`,
  `exists_pos_tof_isClosedLoopInsertionTrajectory`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_14412

open scoped Matrix Topology

/-! ### Function-Space Enlargement of the Quadratic CLF Class and Indexed $V_{j, i}$ -/

private lemma polarization_quadraticCLF_isSymm {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.IsSymm) (u v : Fin N → ℝ) :
    quadraticCLF K (u + v) - quadraticCLF K u - quadraticCLF K v = u ⬝ᵥ K *ᵥ v := by
  have hsym_dot : v ⬝ᵥ K *ᵥ u = u ⬝ᵥ K *ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK.eq, dotProduct_comm]
  rw [quadraticCLF_def, quadraticCLF_def, quadraticCLF_def, Matrix.mulVec_add,
    add_dotProduct, dotProduct_add, dotProduct_add, hsym_dot]; ring

/-- A real symmetric $N \times N$ weighting matrix $\bm{K}$ is uniquely determined by
$\bm{w} \mapsto \frac{1}{2}\bm{w}^\top \bm{K} \bm{w}$. -/
theorem eq_of_isSymm_of_quadraticCLF_eq {N : ℕ} {K₁ K₂ : Matrix (Fin N) (Fin N) ℝ}
    (h₁ : K₁.IsSymm) (h₂ : K₂.IsSymm) (hfun : quadraticCLF K₁ = quadraticCLF K₂) : K₁ = K₂ := by
  ext i j
  have hpol (K : Matrix (Fin N) (Fin N) ℝ) (hK : K.IsSymm) : K i j =
      quadraticCLF K (Pi.single i 1 + Pi.single j 1) - quadraticCLF K (Pi.single i 1) -
        quadraticCLF K (Pi.single j 1) := by rw [polarization_quadraticCLF_isSymm hK]; simp
  rw [hpol K₁ h₁, hpol K₂ h₂, hfun]

/-- Standard diagonal family of $N$-dimensional quadratic CLFs with $k_i > 0$. -/
def diagonalCLFFamily (N : ℕ) : Set ((Fin N → ℝ) → ℝ) :=
  {V | ∃ k : Fin N → ℝ, (∀ i, 0 < k i) ∧ V = quadraticCLF (diagonalWeightMatrix k)}
@[simp, grind =] theorem mem_diagonalCLFFamily_iff {N : ℕ} {V : (Fin N → ℝ) → ℝ} :
    V ∈ diagonalCLFFamily N ↔
      ∃ k : Fin N → ℝ, (∀ i, 0 < k i) ∧ V = quadraticCLF (diagonalWeightMatrix k) := by rfl

/-- Expanded spectral family of $N$-dimensional quadratic CLFs with box-constrained angles and
$\lambda_i > 0$. -/
def fullCLFFamily (N : ℕ) : Set ((Fin N → ℝ) → ℝ) :=
  {V | ∃ θ : HypersphericalAngles N, AnglesInBox θ ∧
    ∃ lam : Fin N → ℝ, (∀ i, 0 < lam i) ∧ V = quadraticCLF (spdParameterization θ lam)}
@[simp, grind =] theorem mem_fullCLFFamily_iff {N : ℕ} {V : (Fin N → ℝ) → ℝ} :
    V ∈ fullCLFFamily N ↔ ∃ θ : HypersphericalAngles N, AnglesInBox θ ∧
      ∃ lam : Fin N → ℝ, (∀ i, 0 < lam i) ∧ V = quadraticCLF (spdParameterization θ lam) := by rfl

/-- Image, positive-definite, and frame-invariance characterizations of `diagonalCLFFamily` and
`fullCLFFamily`. -/
theorem diagonalCLFFamily_eq_image (N : ℕ) :
    diagonalCLFFamily N = quadraticCLF '' diagonalPosDefFamily N := by
  ext V; simp only [mem_diagonalCLFFamily_iff, Set.mem_image, mem_diagonalPosDefFamily_iff]
  exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨_, ⟨k, hk, rfl⟩, h.symm⟩, fun ⟨_, ⟨k, hk, rfl⟩, h⟩ ↦ ⟨k, hk, h.symm⟩⟩

theorem fullCLFFamily_eq_image (N : ℕ) : fullCLFFamily N = quadraticCLF '' fullPosDefFamily N := by
  ext V; simp only [mem_fullCLFFamily_iff, Set.mem_image, mem_fullPosDefFamily_iff]
  exact ⟨fun ⟨θ, hθ, lam, hlam, h⟩ ↦ ⟨_, ⟨θ, hθ, lam, hlam, rfl⟩, h.symm⟩,
    fun ⟨_, ⟨θ, hθ, lam, hlam, rfl⟩, h⟩ ↦ ⟨θ, hθ, lam, hlam, h.symm⟩⟩

theorem fullCLFFamily_eq_posDef_quadraticCLFs (N : ℕ) :
    fullCLFFamily N = {V | ∃ K : Matrix (Fin N) (Fin N) ℝ, K.PosDef ∧ V = quadraticCLF K} := by
  rw [fullCLFFamily_eq_image, fullPosDefFamily_eq_setOf_posDef]
  ext V; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨K, hK, h⟩ ↦ ⟨K, hK, h.symm⟩, fun ⟨K, hK, h⟩ ↦ ⟨K, hK, h.symm⟩⟩

theorem algorithm1CLFFamily_eq_fullCLFFamily (N : ℕ) (C : NullSpaceBasisChoice N) :
    {V : (Fin N → ℝ) → ℝ | ∃ θ : HypersphericalAngles N, AnglesInBox θ ∧ ∃ lam : Fin N → ℝ,
      (∀ i, 0 < lam i) ∧ V = quadraticCLF (algorithm1SPDParameterization C θ lam)} =
      fullCLFFamily N := by
  rw [fullCLFFamily_eq_posDef_quadraticCLFs]; ext V; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨θ, _, lam, hlam, hV⟩ ↦ ⟨algorithm1SPDParameterization C θ lam,
    (posDef_algorithm1SPDParameterization_iff C).mpr hlam, hV⟩, fun ⟨K, hK, hV⟩ ↦ ?_⟩
  obtain ⟨θ, hθ, lam, hlam, _, hK_eq⟩ := exists_algorithm1SPDParameterization_eq_of_posDef C hK
  exact ⟨θ, hθ, lam, hlam, hV.trans (congrArg quadraticCLF hK_eq.symm)⟩

/-- Inclusion and strict enlargement `diagonalCLFFamily N ⊂ fullCLFFamily N` for $2 \le N$ (with
equality for $N \le 1$). -/
theorem diagonalCLFFamily_subset_fullCLFFamily (N : ℕ) :
    diagonalCLFFamily N ⊆ fullCLFFamily N := by
  rw [diagonalCLFFamily_eq_image, fullCLFFamily_eq_image]
  exact Set.image_mono (diagonalPosDefFamily_subset_fullPosDefFamily N)

/-- Strict function-space enlargement `diagonalCLFFamily N ⊂ fullCLFFamily N` for $2 \le N$. -/
theorem diagonalCLFFamily_ssubset_fullCLFFamily {N : ℕ} (hN : 2 ≤ N) :
    diagonalCLFFamily N ⊂ fullCLFFamily N := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨diagonalCLFFamily_subset_fullCLFFamily N, fun h_eq ↦ ?_⟩
  obtain ⟨K, hK_full, hK_not_diag⟩ :=
    Set.exists_of_ssubset (diagonalPosDefFamily_ssubset_fullPosDefFamily hN)
  have hK_posDef : K.PosDef := by rwa [fullPosDefFamily_eq_setOf_posDef] at hK_full
  have hV_full : quadraticCLF K ∈ fullCLFFamily N := by
    rw [fullCLFFamily_eq_posDef_quadraticCLFs]; exact ⟨K, hK_posDef, rfl⟩
  rw [← h_eq, mem_diagonalCLFFamily_iff] at hV_full; obtain ⟨k, hk, hV_eq⟩ := hV_full
  exact hK_not_diag (mem_diagonalPosDefFamily_iff.mpr ⟨k, hk,
    eq_of_isSymm_of_quadraticCLF_eq hK_posDef.isHermitian.isSymm
      (isSymm_diagonalWeightMatrix k) hV_eq⟩)

theorem diagonalCLFFamily_eq_fullCLFFamily_of_le_one {N : ℕ} (hN : N ≤ 1) :
    diagonalCLFFamily N = fullCLFFamily N := by
  refine Set.Subset.antisymm (diagonalCLFFamily_subset_fullCLFFamily N) ?_
  rw [fullCLFFamily_eq_posDef_quadraticCLFs]; rintro V ⟨K, hK, rfl⟩
  refine ⟨fun i ↦ K i i, fun i ↦ ?_, ?_⟩
  · simpa using hK.dotProduct_mulVec_pos (x := Pi.single i (1 : ℝ))
      (fun h0 ↦ by simpa using congrFun h0 i)
  · congr 1; ext i j; obtain rfl : i = j := Fin.ext (by omega); rw [diagonalWeightMatrix_apply_same]

/-- Enumeration of the five low-thrust orbit-transfer benchmark problems (Cases A through E). -/
inductive TransferCase | caseA | caseB | caseC | caseD | caseE
  deriving DecidableEq, Repr

/-- Dimension $N_j$ of the orbital-element error vector $\bm{w}_j$ for each benchmark case. -/
@[expose] def transferErrorDim : TransferCase → ℕ
  | .caseA => 2 | .caseB => 3 | .caseC => 2 | .caseD => 4 | .caseE => 6
@[simp, grind =] theorem transferErrorDim_caseA : transferErrorDim .caseA = 2 := by rfl
@[simp, grind =] theorem transferErrorDim_caseB : transferErrorDim .caseB = 3 := by rfl
@[simp, grind =] theorem transferErrorDim_caseC : transferErrorDim .caseC = 2 := by rfl
@[simp, grind =] theorem transferErrorDim_caseD : transferErrorDim .caseD = 4 := by rfl
@[simp, grind =] theorem transferErrorDim_caseE : transferErrorDim .caseE = 6 := by rfl

/-- Every benchmark transfer case has error-vector dimension at least $2$. -/
theorem two_le_transferErrorDim (c : TransferCase) : 2 ≤ transferErrorDim c := by cases c <;> decide
theorem diagonalCLFFamily_ssubset_fullCLFFamily_transferCase (c : TransferCase) :
    diagonalCLFFamily (transferErrorDim c) ⊂ fullCLFFamily (transferErrorDim c) :=
  diagonalCLFFamily_ssubset_fullCLFFamily (two_le_transferErrorDim c)

/-- Target orbital-element specification type associated with each benchmark transfer case $j$. -/
@[expose] def TransferTarget : TransferCase → Type
  | .caseA => ℝ × ℝ | .caseB => ℝ × ℝ × ℝ | .caseC => ℝ × ℝ
  | .caseD => ℝ × ℝ × ℝ × ℝ | .caseE => Vec3 × Vec3

/-- Indexed orbital error vector $\bm{w}_j(\bm{r}, \bm{v}) \in \mathbb{R}^{N_j}$ for Cases A--E. -/
noncomputable def benchmarkErrorVec :
    (c : TransferCase) → TransferTarget c → ℝ → Vec3 → Vec3 → Fin (transferErrorDim c) → ℝ
  | .caseA, (hT, eT), mu, r, v => errorVecA hT eT mu r v
  | .caseB, (hT, eT, iT), mu, r, v => errorVecB hT eT iT mu r v
  | .caseC, (hT, eT), mu, r, v => errorVecC hT eT mu r v
  | .caseD, (hT, eT, iT, ΩT), mu, r, v => errorVecD hT eT iT ΩT mu r v
  | .caseE, (hT, eT), mu, r, v => errorVecE hT eT mu r v
@[simp, grind =] theorem benchmarkErrorVec_caseA (hT eT mu : ℝ) (r v : Vec3) :
    benchmarkErrorVec .caseA (hT, eT) mu r v = errorVecA hT eT mu r v := by rfl
@[simp, grind =] theorem benchmarkErrorVec_caseB (hT eT iT mu : ℝ) (r v : Vec3) :
    benchmarkErrorVec .caseB (hT, eT, iT) mu r v = errorVecB hT eT iT mu r v := by rfl
@[simp, grind =] theorem benchmarkErrorVec_caseC (hT eT mu : ℝ) (r v : Vec3) :
    benchmarkErrorVec .caseC (hT, eT) mu r v = errorVecC hT eT mu r v := by rfl
@[simp, grind =] theorem benchmarkErrorVec_caseD (hT eT iT ΩT mu : ℝ) (r v : Vec3) :
    benchmarkErrorVec .caseD (hT, eT, iT, ΩT) mu r v = errorVecD hT eT iT ΩT mu r v := by rfl
@[simp, grind =] theorem benchmarkErrorVec_caseE (hT eT : Vec3) (mu : ℝ) (r v : Vec3) :
    benchmarkErrorVec .caseE (hT, eT) mu r v = errorVecE hT eT mu r v := by rfl

/-- Indexed benchmark Control-Lyapunov Function unifying Cases A--E. -/
noncomputable def benchmarkTransferCLF (c : TransferCase)
    (K : Matrix (Fin (transferErrorDim c)) (Fin (transferErrorDim c)) ℝ)
    (tgt : TransferTarget c) (mu : ℝ) (r v : Vec3) : ℝ :=
  quadraticCLF K (benchmarkErrorVec c tgt mu r v)
theorem benchmarkTransferCLF_def (c : TransferCase)
    (K : Matrix (Fin (transferErrorDim c)) (Fin (transferErrorDim c)) ℝ)
    (tgt : TransferTarget c) (mu : ℝ) (r v : Vec3) :
    benchmarkTransferCLF c K tgt mu r v = quadraticCLF K (benchmarkErrorVec c tgt mu r v) := by rfl
@[simp, grind =] theorem benchmarkTransferCLF_caseA (K : Matrix (Fin 2) (Fin 2) ℝ)
    (hT eT mu : ℝ) (r v : Vec3) :
    benchmarkTransferCLF .caseA K (hT, eT) mu r v = transferCLFA K hT eT mu r v :=
  (transferCLFA_def K hT eT mu r v).symm
@[simp, grind =] theorem benchmarkTransferCLF_caseB (K : Matrix (Fin 3) (Fin 3) ℝ)
    (hT eT iT mu : ℝ) (r v : Vec3) :
    benchmarkTransferCLF .caseB K (hT, eT, iT) mu r v = transferCLFB K hT eT iT mu r v :=
  (transferCLFB_def K hT eT iT mu r v).symm
@[simp, grind =] theorem benchmarkTransferCLF_caseC (K : Matrix (Fin 2) (Fin 2) ℝ)
    (hT eT mu : ℝ) (r v : Vec3) :
    benchmarkTransferCLF .caseC K (hT, eT) mu r v = transferCLFC K hT eT mu r v :=
  (transferCLFC_def K hT eT mu r v).symm
@[simp, grind =] theorem benchmarkTransferCLF_caseD (K : Matrix (Fin 4) (Fin 4) ℝ)
    (hT eT iT ΩT mu : ℝ) (r v : Vec3) :
    benchmarkTransferCLF .caseD K (hT, eT, iT, ΩT) mu r v = transferCLFD K hT eT iT ΩT mu r v :=
  (transferCLFD_def K hT eT iT ΩT mu r v).symm
@[simp, grind =] theorem benchmarkTransferCLF_caseE (K : Matrix (Fin 6) (Fin 6) ℝ)
    (hT eT : Vec3) (mu : ℝ) (r v : Vec3) :
    benchmarkTransferCLF .caseE K (hT, eT) mu r v = transferCLFE K hT eT mu r v :=
  (transferCLFE_def K hT eT mu r v).symm

/-! ### Universal Keplerian Drift Cancellation for All Orbital-Element CLFs (Cases A--E) -/

/-- Orbital-element error vector expressed purely in terms of $(\bm{h}, \bm{e}) \in \mathbb{R}^3
\times \mathbb{R}^3$ for every benchmark case A--E. -/
noncomputable def orbitalErrorFromHE :
    (c : TransferCase) → TransferTarget c → Vec3 → Vec3 → Fin (transferErrorDim c) → ℝ
  | .caseA, (hT, eT), h, e => ![‖h‖ - hT, ‖e‖ - eT]
  | .caseB, (hT, eT, iT), h, e => ![‖h‖ - hT, ‖e‖ - eT, Real.arccos (h 2 / ‖h‖) - iT]
  | .caseC, (hT, eT), h, e => ![‖h‖ - hT, ‖e‖ - eT]
  | .caseD, (hT, eT, iT, ΩT), h, e =>
      let n := euclidCross unitZ h; let ω0 := Real.arccos (inner ℝ unitX n / (‖unitX‖ * ‖n‖))
      ![‖h‖ - hT, ‖e‖ - eT, Real.arccos (h 2 / ‖h‖) - iT,
        (if n 1 < 0 then 2 * Real.pi - ω0 else ω0) - ΩT]
  | .caseE, (hT, eT), h, e => Fin.append (fun k ↦ (h - hT) k) (fun k ↦ (e - eT) k)

/-- Every benchmark error vector and CLF factors identically through $(\bm{h}, \bm{e})$. -/
theorem benchmarkErrorVec_eq_orbitalErrorFromHE (c : TransferCase) (tgt : TransferTarget c)
    (mu : ℝ) (r v : Vec3) :
    benchmarkErrorVec c tgt mu r v =
      orbitalErrorFromHE c tgt (specificAngularMomentumVec r v) (eccentricityVec mu r v) := by
  cases c with
  | caseA =>
    rcases tgt with ⟨hT, eT⟩
    rw [benchmarkErrorVec_caseA, errorVecA_def, specificAngularMomentumMag_def, eccentricityMag_def]
    rfl
  | caseB =>
    rcases tgt with ⟨hT, eT, iT⟩
    rw [benchmarkErrorVec_caseB, errorVecB_def, inclination_def, specificAngularMomentumMag_def,
      eccentricityMag_def]; rfl
  | caseC =>
    rcases tgt with ⟨hT, eT⟩
    rw [benchmarkErrorVec_caseC, errorVecC_def, specificAngularMomentumMag_def, eccentricityMag_def]
    rfl
  | caseD =>
    rcases tgt with ⟨hT, eT, iT, ΩT⟩
    rw [benchmarkErrorVec_caseD, errorVecD_def, inclination_def, raan_def, lineOfNodesVec_def,
      specificAngularMomentumMag_def, eccentricityMag_def]; rfl
  | caseE => rcases tgt with ⟨hT, eT⟩; rw [benchmarkErrorVec_caseE, errorVecE_def]; rfl

theorem benchmarkTransferCLF_eq_comp_he (c : TransferCase)
    (K : Matrix (Fin (transferErrorDim c)) (Fin (transferErrorDim c)) ℝ)
    (tgt : TransferTarget c) (mu : ℝ) (r v : Vec3) :
    benchmarkTransferCLF c K tgt mu r v = quadraticCLF K (orbitalErrorFromHE c tgt
      (specificAngularMomentumVec r v) (eccentricityVec mu r v)) := by
  rw [benchmarkTransferCLF_def, benchmarkErrorVec_eq_orbitalErrorFromHE]

/-- Second-order osculating polynomial jet matching any prescribed initial state `(r0, v0, m0)` and
satisfying `SatisfiesEOM` instantaneously at `t0`. -/
theorem osculatingQuadratic_satisfiesEOM (p : SpacecraftParams) (r0 v0 α0 : Vec3)
    (m0 t0 : ℝ) {α : ℝ → Vec3} (hα : α t0 = α0) :
    let a0 : Vec3 := velocityAccel p r0 m0 α0
    let r : ℝ → Vec3 := fun s ↦ r0 + (s - t0) • v0 + ((1 / 2 : ℝ) * (s - t0) ^ 2) • a0
    let v : ℝ → Vec3 := fun s ↦ v0 + (s - t0) • a0
    let m : ℝ → ℝ := fun s ↦ m0 + (s - t0) * massRate p
    r t0 = r0 ∧ v t0 = v0 ∧ m t0 = m0 ∧ SatisfiesEOM p r v m α t0 := by
  intro a0 r v m
  have hr0 : r t0 = r0 := by simp [r]
  have hv0 : v t0 = v0 := by simp [v]
  have hm0 : m t0 = m0 := by simp [m]
  have hshift : HasDerivAt (fun s : ℝ ↦ s - t0) 1 t0 :=
    ((hasDerivAt_id t0).sub_const t0).congr_deriv (by ring)
  have hr_d : HasDerivAt r (v t0) t0 :=
    (((hasDerivAt_const t0 r0).add (hshift.smul_const v0)).add
      (((hshift.pow 2).const_mul (1 / 2 : ℝ)).smul_const a0)).congr_deriv (by simp [v])
  have hv_d : HasDerivAt v (velocityAccel p (r t0) (m t0) (α t0)) t0 :=
    ((hasDerivAt_const t0 v0).add (hshift.smul_const a0)).congr_deriv (by simp [a0, hr0, hm0, hα])
  have hm_d : HasDerivAt m (massRate p) t0 :=
    ((hasDerivAt_const t0 m0).add (hshift.mul_const (massRate p))).congr_deriv (by ring)
  exact ⟨hr0, hv0, hm0, (satisfiesEOM_iff p r v m α t0).mpr ⟨hr_d, hv_d, hm_d⟩⟩

/-- Universal Keplerian drift cancellation: if $V(\bm{r}, \bm{v}) = F(\bm{h}(\bm{r}, \bm{v}),
\bm{e}(\mu, \bm{r}, \bm{v}))$ with $F$ differentiable at $(\bm{h}(\bm{r}_0, \bm{v}_0),
\bm{e}(\mu, \bm{r}_0, \bm{v}_0))$ ($\bm{r}_0 \neq \bm{0}$, $\mu \neq 0$), then
$\langle \bm{g}_r, \bm{v}_0 \rangle - \frac{\mu}{\|\bm{r}_0\|^3}\langle \bm{g}_v, \bm{r}_0 \rangle
= 0$. -/
theorem keplerianDrift_eq_zero_of_factors_through_he {p : SpacecraftParams}
    {V F : Vec3 × Vec3 → ℝ} {r0 v0 gr gv : Vec3}
    (hfactor : ∀ r v, V (r, v) = F (specificAngularMomentumVec r v, eccentricityVec p.mu r v))
    (hF : DifferentiableAt ℝ F (specificAngularMomentumVec r0 v0, eccentricityVec p.mu r0 v0))
    (hV : HasFDerivAt V ((innerSL ℝ gr).comp (ContinuousLinearMap.fst ℝ Vec3 Vec3) +
      (innerSL ℝ gv).comp (ContinuousLinearMap.snd ℝ Vec3 Vec3)) (r0, v0))
    (hr0 : r0 ≠ 0) (hmu : p.mu ≠ 0) :
    inner ℝ gr v0 - (p.mu / ‖r0‖ ^ 3) * inner ℝ gv r0 = 0 := by
  let p0 : SpacecraftParams := { p with tMax := 0 }
  obtain ⟨hr_at0, hv_at0, _, heom0⟩ :=
    osculatingQuadratic_satisfiesEOM p0 r0 v0 unitX 1 0 (α := fun _ ↦ unitX) rfl
  set r_kep : ℝ → Vec3 := fun s ↦
    r0 + (s - 0) • v0 + ((1 / 2 : ℝ) * (s - 0) ^ 2) • velocityAccel p0 r0 1 unitX
  set v_kep : ℝ → Vec3 := fun s ↦ v0 + (s - 0) • velocityAccel p0 r0 1 unitX
  have hh_d := hasDerivAt_specificAngularMomentumVec_keplerian heom0 rfl
  have he_d := hasDerivAt_eccentricityVec_keplerian (p := p0) heom0 (by rwa [hr_at0]) hmu rfl
  have hhe_d : HasDerivAt (fun s ↦ (specificAngularMomentumVec (r_kep s) (v_kep s),
      eccentricityVec p.mu (r_kep s) (v_kep s))) 0 0 := (hh_d.prodMk he_d).congr_deriv rfl
  have hF_fd : HasFDerivAt F (fderiv ℝ F (specificAngularMomentumVec (r_kep 0) (v_kep 0),
      eccentricityVec p.mu (r_kep 0) (v_kep 0))) (specificAngularMomentumVec (r_kep 0) (v_kep 0),
      eccentricityVec p.mu (r_kep 0) (v_kep 0)) := by rw [hr_at0, hv_at0]; exact hF.hasFDerivAt
  have hd_zero : HasDerivAt (fun s ↦ V (r_kep s, v_kep s)) 0 0 := by
    have hcomp := (HasFDerivAt.comp_hasDerivAt 0 hF_fd hhe_d).congr_deriv (map_zero _)
    have hfn : (F ∘ fun s ↦ (specificAngularMomentumVec (r_kep s) (v_kep s),
        eccentricityVec p.mu (r_kep s) (v_kep s))) = fun s ↦ V (r_kep s, v_kep s) :=
      funext fun s ↦ (hfactor (r_kep s) (v_kep s)).symm
    rwa [hfn] at hcomp
  have heq := (hasDerivAt_stateCLF_along_eom heom0 (by rwa [hr_at0, hv_at0])).unique hd_zero
  rwa [clfTimeDerivExpr_of_tMax_eq_zero rfl, hr_at0, hv_at0] at heq

/-- Closed-loop time derivative, nonpositivity, and strict Lyapunov decrease under
`optimalSteeringVec` for any CLF factoring through $(\bm{h}, \bm{e})$. -/
theorem hasDerivAt_optimalSteering_of_factors_through_he {p : SpacecraftParams}
    {V F : Vec3 × Vec3 → ℝ} {r v : ℝ → Vec3} {m : ℝ → ℝ} {α : ℝ → Vec3}
    {gr gv : Vec3} {t : ℝ} (heom : SatisfiesEOM p r v m α t)
    (hfactor : ∀ r' v', V (r', v') =
      F (specificAngularMomentumVec r' v', eccentricityVec p.mu r' v'))
    (hF : DifferentiableAt ℝ F
      (specificAngularMomentumVec (r t) (v t), eccentricityVec p.mu (r t) (v t)))
    (hV : HasFDerivAt V ((innerSL ℝ gr).comp (ContinuousLinearMap.fst ℝ Vec3 Vec3) +
      (innerSL ℝ gv).comp (ContinuousLinearMap.snd ℝ Vec3 Vec3)) (r t, v t))
    (hr : r t ≠ 0) (hmu : p.mu ≠ 0) (hα : α t = optimalSteeringVec gv) :
    HasDerivAt (fun s ↦ V (r s, v s)) (-(p.tMax / m t) * ‖gv‖) t := by
  have hdrift := keplerianDrift_eq_zero_of_factors_through_he hfactor hF hV hr hmu
  refine (hasDerivAt_stateCLF_along_eom heom hV).congr_deriv ?_
  rw [hα, clfTimeDerivExpr_optimalSteeringVec, hdrift]; ring

theorem deriv_optimalSteering_nonpos_of_factors_through_he {p : SpacecraftParams}
    {V F : Vec3 × Vec3 → ℝ} {r v : ℝ → Vec3} {m : ℝ → ℝ} {α : ℝ → Vec3}
    {gr gv : Vec3} {t : ℝ} (heom : SatisfiesEOM p r v m α t)
    (hfactor : ∀ r' v', V (r', v') =
      F (specificAngularMomentumVec r' v', eccentricityVec p.mu r' v'))
    (hF : DifferentiableAt ℝ F
      (specificAngularMomentumVec (r t) (v t), eccentricityVec p.mu (r t) (v t)))
    (hV : HasFDerivAt V ((innerSL ℝ gr).comp (ContinuousLinearMap.fst ℝ Vec3 Vec3) +
      (innerSL ℝ gv).comp (ContinuousLinearMap.snd ℝ Vec3 Vec3)) (r t, v t))
    (hr : r t ≠ 0) (hmu : p.mu ≠ 0) (htMax : 0 ≤ p.tMax) (hm : 0 < m t)
    (hα : α t = optimalSteeringVec gv) :
    deriv (fun s ↦ V (r s, v s)) t ≤ 0 := by
  rw [(hasDerivAt_optimalSteering_of_factors_through_he heom hfactor hF hV hr hmu hα).deriv]
  linarith [mul_nonneg (div_nonneg htMax hm.le) (norm_nonneg gv)]

/-- Strict closed-loop Lyapunov decrease $\dot{V}(t) < 0$ for any physical CLF factoring through
$(\bm{h}, \bm{e})$ whenever $\bm{g}_v \neq \bm{0}$. -/
theorem deriv_optimalSteering_neg_of_factors_through_he {p : SpacecraftParams} (hp : p.IsPhysical)
    {V F : Vec3 × Vec3 → ℝ} {r v : ℝ → Vec3} {m : ℝ → ℝ} {α : ℝ → Vec3}
    {gr gv : Vec3} {t : ℝ} (heom : SatisfiesEOM p r v m α t)
    (hfactor : ∀ r' v', V (r', v') =
      F (specificAngularMomentumVec r' v', eccentricityVec p.mu r' v'))
    (hF : DifferentiableAt ℝ F
      (specificAngularMomentumVec (r t) (v t), eccentricityVec p.mu (r t) (v t)))
    (hV : HasFDerivAt V ((innerSL ℝ gr).comp (ContinuousLinearMap.fst ℝ Vec3 Vec3) +
      (innerSL ℝ gv).comp (ContinuousLinearMap.snd ℝ Vec3 Vec3)) (r t, v t))
    (hr : r t ≠ 0) (hm : 0 < m t) (hgv : gv ≠ 0) (hα : α t = optimalSteeringVec gv) :
    deriv (fun s ↦ V (r s, v s)) t < 0 := by
  rw [(hasDerivAt_optimalSteering_of_factors_through_he heom hfactor hF hV hr hp.mu_ne_zero
    hα).deriv]
  linarith [mul_pos (div_pos hp.tMax_pos hm) (norm_pos_iff.mpr hgv)]

/-! ### Full Powered Canonical Distance and Time Scaling to $\tilde{\mu} = 1$ -/

/-- Canonical distance and time units for Earth-centered and Vesta-centered transfers. -/
noncomputable def earthDUKm : ℝ := 6378.1366
theorem earthDUKm_def : earthDUKm = 6378.1366 := by rfl
theorem earthDUKm_pos : 0 < earthDUKm := by rw [earthDUKm_def]; norm_num
/-- Canonical time unit $\mathrm{TU}_{\oplus} = 806.8110\;\mathrm{s}$ for Earth. -/
noncomputable def earthTUSec : ℝ := 806.8110
theorem earthTUSec_def : earthTUSec = 806.8110 := by rfl
theorem earthTUSec_pos : 0 < earthTUSec := by rw [earthTUSec_def]; norm_num
/-- Canonical distance unit $\mathrm{DU}_{\mathrm{Vesta}} = 289\;\mathrm{km}$ for Vesta. -/
noncomputable def vestaDUKm : ℝ := 289
theorem vestaDUKm_def : vestaDUKm = 289 := by rfl
theorem vestaDUKm_pos : 0 < vestaDUKm := by rw [vestaDUKm_def]; norm_num
/-- Canonical time unit $\mathrm{TU}_{\mathrm{Vesta}} = 1164.4927\;\mathrm{s}$ for Vesta. -/
noncomputable def vestaTUSec : ℝ := 1164.4927
theorem vestaTUSec_def : vestaTUSec = 1164.4927 := by rfl
theorem vestaTUSec_pos : 0 < vestaTUSec := by rw [vestaTUSec_def]; norm_num

/-- Rounded Earth and Vesta canonical unit consistency bounds. -/
theorem earthDU_TU_approx : |earthDUKm ^ 3 / earthTUSec ^ 2 - earthMu| < 1 / 10 := by
  rw [earthDUKm_def, earthTUSec_def, earthMu_def]; norm_num
theorem vestaDU_TU_approx : |vestaDUKm ^ 3 / vestaTUSec ^ 2 - vestaMu| < 1 / 10000 := by
  rw [vestaDUKm_def, vestaTUSec_def, vestaMu_def]; norm_num

/-- Exact canonical time unit $\mathrm{TU} = \sqrt{\mathrm{DU}^3 / \mu}$. -/
noncomputable def canonicalTimeUnit (du mu : ℝ) : ℝ := √(du ^ 3 / mu)
theorem canonicalTimeUnit_def (du mu : ℝ) : canonicalTimeUnit du mu = √(du ^ 3 / mu) := by rfl
theorem canonicalTimeUnit_pos_and_scaling {du mu : ℝ} (hdu : 0 < du) (hmu : 0 < mu) :
    0 < canonicalTimeUnit du mu ∧ du ^ 3 / canonicalTimeUnit du mu ^ 2 = mu := by
  have hquot : 0 < du ^ 3 / mu := div_pos (pow_pos hdu 3) hmu
  refine ⟨Real.sqrt_pos.mpr hquot, ?_⟩
  rw [canonicalTimeUnit_def, Real.sq_sqrt hquot.le]; field_simp [hmu.ne', (pow_pos hdu 3).ne']

/-- Canonically scaled spacecraft parameters in $(\mathrm{DU}, \mathrm{kg}, \mathrm{TU})$ units with
unit gravitational parameter $\tilde{\mu} = 1$. -/
noncomputable def canonicalScaledParams (du tu : ℝ) (p : SpacecraftParams) : SpacecraftParams :=
  { mu := 1, tMax := p.tMax * tu ^ 2 / du, isp := p.isp / tu, g0 := p.g0 * tu ^ 2 / du }
theorem canonicalScaledParams_def (du tu : ℝ) (p : SpacecraftParams) :
    canonicalScaledParams du tu p =
      { mu := 1, tMax := p.tMax * tu ^ 2 / du, isp := p.isp / tu, g0 := p.g0 * tu ^ 2 / du } := by
  rfl
@[simp, grind =] theorem canonicalScaledParams_mu (du tu : ℝ) (p : SpacecraftParams) :
    (canonicalScaledParams du tu p).mu = 1 := by rfl

theorem canonicalScaledParams_isPhysical {du tu : ℝ} (hdu : 0 < du) (htu : 0 < tu)
    {p : SpacecraftParams} (hp : p.IsPhysical) :
    (canonicalScaledParams du tu p).IsPhysical := by
  rw [SpacecraftParams.isPhysical_iff, canonicalScaledParams_def]
  exact ⟨one_pos, div_pos (mul_pos hp.tMax_pos (pow_pos htu 2)) hdu, div_pos hp.isp_pos htu,
    div_pos (mul_pos hp.g0_pos (pow_pos htu 2)) hdu⟩

theorem massRate_canonicalScaledParams {du tu : ℝ} (hdu : 0 < du) (htu : 0 < tu)
    (p : SpacecraftParams) :
    massRate (canonicalScaledParams du tu p) = tu * massRate p := by
  rw [massRate_def, massRate_def, canonicalScaledParams_def]; dsimp only
  have hnum : p.tMax * tu ^ 2 / du = (p.tMax * tu) * (tu / du) := by ring
  have hden : p.isp / tu * (p.g0 * tu ^ 2 / du) = (p.isp * p.g0) * (tu / du) := by
    field_simp [htu.ne', hdu.ne']
  rw [hnum, hden, mul_div_mul_right _ _ (div_ne_zero htu.ne' hdu.ne')]; ring

/-- Full powered canonical scaling theorem preserving `SatisfiesEOM` and `IsUnitSteering`. -/
theorem satisfiesEOM_canonicalScaling {p : SpacecraftParams} {du tu τ : ℝ}
    (hdu : 0 < du) (htu : 0 < tu) (hmu : du ^ 3 / tu ^ 2 = p.mu)
    {r v : ℝ → Vec3} {m : ℝ → ℝ} {α : ℝ → Vec3}
    (hr_ne : r (tu * τ) ≠ 0) (heom : SatisfiesEOM p r v m α (tu * τ)) :
    let rScaled : ℝ → Vec3 := fun s ↦ (1 / du) • r (tu * s)
    let vScaled : ℝ → Vec3 := fun s ↦ (tu / du) • v (tu * s)
    let mScaled : ℝ → ℝ := fun s ↦ m (tu * s)
    let αScaled : ℝ → Vec3 := fun s ↦ α (tu * s)
    SatisfiesEOM (canonicalScaledParams du tu p) rScaled vScaled mScaled αScaled τ ∧
      rScaled τ ≠ 0 ∧ (IsUnitSteering (αScaled τ) ↔ IsUnitSteering (α (tu * τ))) := by
  intro rScaled vScaled mScaled αScaled
  rcases (satisfiesEOM_iff p r v m α (tu * τ)).mp heom with ⟨hr_d, hv_d, hm_d⟩
  have htime : HasDerivAt (fun s : ℝ ↦ tu * s) tu τ := by
    simpa using (hasDerivAt_id τ).const_mul tu
  have hr_scaled : HasDerivAt rScaled (vScaled τ) τ := by
    refine ((hr_d.scomp τ htime).const_smul (1 / du)).congr_deriv ?_
    dsimp only [vScaled]; rw [smul_smul]; congr 1; ring
  have hnorm_pos : 0 < ‖r (tu * τ)‖ := norm_pos_iff.mpr hr_ne
  have hnorm_scaled : ‖rScaled τ‖ = ‖r (tu * τ)‖ / du := by
    dsimp only [rScaled]; rw [norm_smul, Real.norm_eq_abs, abs_one_div, abs_of_pos hdu]; ring
  have hv_scaled : HasDerivAt vScaled
      (velocityAccel (canonicalScaledParams du tu p) (rScaled τ) (mScaled τ) (αScaled τ)) τ := by
    refine ((hv_d.scomp τ htime).const_smul (tu / du)).congr_deriv ?_
    rw [velocityAccel_def, velocityAccel_def, canonicalScaledParams_def, hnorm_scaled]
    dsimp only [rScaled, mScaled, αScaled]
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, ← hmu]
    congr 1
    · congr 1; field_simp [hdu.ne', htu.ne', hnorm_pos.ne']
    · congr 1; rw [← mul_div_assoc]; congr 1; ring
  have hm_scaled : HasDerivAt mScaled (massRate (canonicalScaledParams du tu p)) τ :=
    (hm_d.scomp τ htime).congr_deriv (by rw [massRate_canonicalScaledParams hdu htu p]; ring)
  exact ⟨(satisfiesEOM_iff _ _ _ _ _ _).mpr ⟨hr_scaled, hv_scaled, hm_scaled⟩,
    smul_ne_zero (one_div_ne_zero hdu.ne') hr_ne, Iff.rfl⟩

theorem satisfiesEOM_canonicalScaling_canonicalTimeUnit {p : SpacecraftParams} {du τ : ℝ}
    (hdu : 0 < du) (hmu : 0 < p.mu) {r v : ℝ → Vec3} {m : ℝ → ℝ} {α : ℝ → Vec3}
    (hr_ne : r (canonicalTimeUnit du p.mu * τ) ≠ 0)
    (heom : SatisfiesEOM p r v m α (canonicalTimeUnit du p.mu * τ)) :
    let tu := canonicalTimeUnit du p.mu
    let rScaled : ℝ → Vec3 := fun s ↦ (1 / du) • r (tu * s)
    let vScaled : ℝ → Vec3 := fun s ↦ (tu / du) • v (tu * s)
    let mScaled : ℝ → ℝ := fun s ↦ m (tu * s)
    let αScaled : ℝ → Vec3 := fun s ↦ α (tu * s)
    SatisfiesEOM (canonicalScaledParams du tu p) rScaled vScaled mScaled αScaled τ ∧
      rScaled τ ≠ 0 ∧ (IsUnitSteering (αScaled τ) ↔ IsUnitSteering (α (tu * τ))) := by
  obtain ⟨htu, hscale⟩ := canonicalTimeUnit_pos_and_scaling hdu hmu
  exact satisfiesEOM_canonicalScaling hdu htu hscale hr_ne heom

/-- Unperturbed Keplerian specialization of `satisfiesEOM_canonicalScaling` to $\tilde{\mu} = 1$. -/
theorem hasDerivAt_canonicalKeplerianScaling {mu du tu τ : ℝ} (hdu : 0 < du) (htu : 0 < tu)
    (hmu : du ^ 3 / tu ^ 2 = mu) {r v : ℝ → Vec3} (hr_ne : r (tu * τ) ≠ 0)
    (hr_d : HasDerivAt r (v (tu * τ)) (tu * τ))
    (hv_d : HasDerivAt v (-(mu / ‖r (tu * τ)‖ ^ 3) • r (tu * τ)) (tu * τ)) :
    let rScaled : ℝ → Vec3 := fun s ↦ (1 / du) • r (tu * s)
    let vScaled : ℝ → Vec3 := fun s ↦ (tu / du) • v (tu * s)
    HasDerivAt rScaled (vScaled τ) τ ∧
      HasDerivAt vScaled (-(1 / ‖rScaled τ‖ ^ 3) • rScaled τ) τ := by
  let p0 : SpacecraftParams := { mu := mu, tMax := 0, isp := 1, g0 := 1 }
  have heom0 : SatisfiesEOM p0 r v (fun _ ↦ 1) (fun _ ↦ unitX) (tu * τ) :=
    (satisfiesEOM_iff _ _ _ _ _ _).mpr ⟨hr_d,
      by rwa [velocityAccel_of_tMax_eq_zero rfl],
      by rw [massRate_of_tMax_eq_zero rfl]; exact hasDerivAt_const _ 1⟩
  have hsc := (satisfiesEOM_canonicalScaling hdu htu hmu hr_ne heom0).1
  rcases (satisfiesEOM_iff _ _ _ _ _ _).mp hsc with ⟨hr_s, hv_s, _⟩
  rw [velocityAccel_of_tMax_eq_zero (by simp [canonicalScaledParams_def, p0]),
    canonicalScaledParams_mu] at hv_s
  exact ⟨hr_s, hv_s⟩

theorem hasDerivAt_canonicalKeplerianScaling_canonicalTimeUnit {mu du τ : ℝ}
    (hdu : 0 < du) (hmu : 0 < mu) {r v : ℝ → Vec3}
    (hr_ne : r (canonicalTimeUnit du mu * τ) ≠ 0)
    (hr_d : HasDerivAt r (v (canonicalTimeUnit du mu * τ)) (canonicalTimeUnit du mu * τ))
    (hv_d : HasDerivAt v
      (-(mu / ‖r (canonicalTimeUnit du mu * τ)‖ ^ 3) • r (canonicalTimeUnit du mu * τ))
      (canonicalTimeUnit du mu * τ)) :
    let tu := canonicalTimeUnit du mu
    let rScaled : ℝ → Vec3 := fun s ↦ (1 / du) • r (tu * s)
    let vScaled : ℝ → Vec3 := fun s ↦ (tu / du) • v (tu * s)
    HasDerivAt rScaled (vScaled τ) τ ∧
      HasDerivAt vScaled (-(1 / ‖rScaled τ‖ ^ 3) • rScaled τ) τ := by
  obtain ⟨htu, hscale⟩ := canonicalTimeUnit_pos_and_scaling hdu hmu
  exact hasDerivAt_canonicalKeplerianScaling hdu htu hscale hr_ne hr_d hv_d

/-! ### Orbit Insertion Criterion $\|\bm{w}\|_\infty \le \epsilon$ -/

/-- Default $\ell^\infty$ orbit insertion tolerance $\epsilon = 1.0 \times 10^{-4}$. -/
noncomputable def defaultInsertionTolerance : ℝ := 1 / 10000
theorem defaultInsertionTolerance_def : defaultInsertionTolerance = 1 / 10000 := by rfl
theorem defaultInsertionTolerance_pos : 0 < defaultInsertionTolerance := by
  rw [defaultInsertionTolerance_def]; norm_num

/-- Orbit insertion convergence predicate $\|\bm{w}\|_\infty \le \epsilon$. -/
def WithinInsertionTolerance {N : ℕ} (ε : ℝ) (w : Fin N → ℝ) : Prop := ‖w‖ ≤ ε
theorem withinInsertionTolerance_def {N : ℕ} (ε : ℝ) (w : Fin N → ℝ) :
    WithinInsertionTolerance ε w ↔ ‖w‖ ≤ ε := by rfl
@[simp, grind =]
theorem withinInsertionTolerance_iff_forall_abs_le {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {w : Fin N → ℝ} :
    WithinInsertionTolerance ε w ↔ ∀ i : Fin N, |w i| ≤ ε := by
  rw [withinInsertionTolerance_def, pi_norm_le_iff_of_nonneg hε]; simp only [Real.norm_eq_abs]
theorem withinInsertionTolerance_zero_of_nonneg {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    WithinInsertionTolerance (N := N) ε 0 := by simpa [WithinInsertionTolerance] using hε

/-- Spectral and coercive sublevel orbit insertion guarantees. -/
theorem withinInsertionTolerance_of_quadraticCLF_le {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosDef) {c : ℝ} (hc_pos : 0 < c)
    (hc : ∀ j : Fin N, c ≤ hK.isHermitian.eigenvalues j) {ε : ℝ} (hε : 0 ≤ ε) {w : Fin N → ℝ}
    (hV : quadraticCLF K w ≤ (1 / 2 : ℝ) * c * ε ^ 2) :
    WithinInsertionTolerance ε w := norm_le_of_quadraticCLF_le hK hc_pos hc hε hV

theorem withinInsertionTolerance_of_dotProduct_le {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    {c : ℝ} (hc_pos : 0 < c) (hcoerc : ∀ x : Fin N → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ K *ᵥ x)
    {ε : ℝ} (hε : 0 ≤ ε) {w : Fin N → ℝ}
    (hV : quadraticCLF K w ≤ (1 / 2 : ℝ) * c * ε ^ 2) :
    WithinInsertionTolerance ε w := by
  rw [withinInsertionTolerance_iff_forall_abs_le hε]; intro idx
  have hlow : (1 / 2 : ℝ) * c * (w ⬝ᵥ w) ≤ quadraticCLF K w := by
    rw [quadraticCLF_def, mul_assoc]; exact mul_le_mul_of_nonneg_left (hcoerc w) (by positivity)
  have hdot_le : w ⬝ᵥ w ≤ ε ^ 2 :=
    le_of_mul_le_mul_left (hlow.trans hV) (by positivity : 0 < (1 / 2 : ℝ) * c)
  have hcoord_sq : w idx ^ 2 ≤ w ⬝ᵥ w := by
    rw [dotProduct, sq]
    exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (w j)) (Finset.mem_univ idx)
  rw [← Real.sqrt_sq_eq_abs (w idx), ← Real.sqrt_sq hε]
  exact Real.sqrt_le_sqrt (hcoord_sq.trans hdot_le)

/-! ### Box-Constrained $(0, M)$ Weighting Matrix Families -/

/-- Default eigenvalue box upper bound $M = 100$ for weighting-matrix parameter optimization. -/
noncomputable def defaultEigenvalueUpperBound : ℝ := 100
theorem defaultEigenvalueUpperBound_def : defaultEigenvalueUpperBound = 100 := by rfl
theorem defaultEigenvalueUpperBound_pos : 0 < defaultEigenvalueUpperBound := by
  rw [defaultEigenvalueUpperBound_def]; norm_num

/-- Box-constrained diagonal positive-definite family with $k_i \in (0, M)$. -/
def diagonalBoxPosDefFamily (N : ℕ) (M : ℝ) : Set (Matrix (Fin N) (Fin N) ℝ) :=
  {K | ∃ k : Fin N → ℝ, (∀ i, k i ∈ Set.Ioo 0 M) ∧ K = diagonalWeightMatrix k}
@[simp, grind =] theorem mem_diagonalBoxPosDefFamily_iff {N : ℕ} {M : ℝ}
    {K : Matrix (Fin N) (Fin N) ℝ} : K ∈ diagonalBoxPosDefFamily N M ↔
      ∃ k : Fin N → ℝ, (∀ i, k i ∈ Set.Ioo 0 M) ∧ K = diagonalWeightMatrix k := by rfl

/-- Box-constrained full spectral positive-definite family with angles in box and $\lambda_i \in
(0, M)$. -/
def fullBoxPosDefFamily (N : ℕ) (M : ℝ) : Set (Matrix (Fin N) (Fin N) ℝ) :=
  {K | ∃ θ : HypersphericalAngles N, AnglesInBox θ ∧
    ∃ lam : Fin N → ℝ, (∀ i, lam i ∈ Set.Ioo 0 M) ∧ K = spdParameterization θ lam}
@[simp, grind =] theorem mem_fullBoxPosDefFamily_iff {N : ℕ} {M : ℝ}
    {K : Matrix (Fin N) (Fin N) ℝ} : K ∈ fullBoxPosDefFamily N M ↔
      ∃ θ : HypersphericalAngles N, AnglesInBox θ ∧
        ∃ lam : Fin N → ℝ, (∀ i, lam i ∈ Set.Ioo 0 M) ∧ K = spdParameterization θ lam := by rfl

private lemma eigenvectorBasis_dotProduct_pos_and_eigenvalue {N : ℕ}
    {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosDef) (i : Fin N) :
    let v : Fin N → ℝ := ⇑(hK.isHermitian.eigenvectorBasis i)
    (∃ k₀ : Fin N, v k₀ ≠ 0) ∧ 0 < v ⬝ᵥ v ∧
      v ⬝ᵥ K *ᵥ v = hK.isHermitian.eigenvalues i * (v ⬝ᵥ v) := by
  intro v
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hnorm : ‖hK.isHermitian.eigenvectorBasis i‖ = 1 :=
      hK.isHermitian.eigenvectorBasis.orthonormal.1 i
    have h0 : hK.isHermitian.eigenvectorBasis i = 0 := by ext k; exact congrFun hv0 k
    rw [h0, norm_zero] at hnorm; norm_num at hnorm
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin N, v k₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (funext hall)
  have hv_pos : 0 < v ⬝ᵥ v := by
    refine lt_of_lt_of_le (mul_self_pos.mpr hk₀) ?_; rw [dotProduct]
    exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ k₀)
  have heig : K *ᵥ v = hK.isHermitian.eigenvalues i • v := by
    ext k; simpa [v] using congrFun (hK.isHermitian.mulVec_eigenvectorBasis i) k
  exact ⟨⟨k₀, hk₀⟩, hv_pos, by rw [heig, dotProduct_smul, smul_eq_mul]⟩

/-- Spectral characterization, inclusion, and strict enlargement ($2 \le N$, $0 < M$) of
`fullBoxPosDefFamily N M`. -/
theorem fullBoxPosDefFamily_eq_posDef_eigenvalues_mem_Ioo (N : ℕ) (M : ℝ) :
    fullBoxPosDefFamily N M =
      {K | ∃ hK : K.PosDef, ∀ i, hK.isHermitian.eigenvalues i ∈ Set.Ioo 0 M} := by
  ext K; simp only [mem_fullBoxPosDefFamily_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨θ, _, lam, hlam, rfl⟩
    have hK : (spdParameterization θ lam).PosDef :=
      posDef_spdParameterization_iff.mpr fun i ↦ (hlam i).1
    refine ⟨hK, fun i ↦ ⟨hK.eigenvalues_pos i, ?_⟩⟩
    obtain ⟨_, hv_pos, hquad_eig⟩ := eigenvectorBasis_dotProduct_pos_and_eigenvalue hK i
    set v : Fin N → ℝ := ⇑(hK.isHermitian.eigenvectorBasis i)
    let Q := hypersphericalRotation θ
    have hQ_orth : Q * Qᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mp (hypersphericalRotation_mem_orthogonalGroup θ)
    have hQv_dot : (Qᵀ *ᵥ v) ⬝ᵥ (Qᵀ *ᵥ v) = v ⬝ᵥ v := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hQ_orth,
        Matrix.one_mulVec]
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin N, (Qᵀ *ᵥ v) j₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : Qᵀ *ᵥ v = 0 := funext hall; rw [h0, zero_dotProduct] at hQv_dot; linarith
    have hquad_lam :
        v ⬝ᵥ spdParameterization θ lam *ᵥ v = ∑ j : Fin N, lam j * (Qᵀ *ᵥ v) j ^ 2 := by
      rw [spdParameterization_def]; exact dotProduct_mulVec_spectralMatrix Q lam v
    have hsum_lt : (∑ j : Fin N, lam j * (Qᵀ *ᵥ v) j ^ 2) < M * (v ⬝ᵥ v) := by
      have hrhs : M * (v ⬝ᵥ v) = ∑ j : Fin N, M * (Qᵀ *ᵥ v) j ^ 2 := by
        rw [← hQv_dot, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [sq]
      rw [hrhs]
      refine Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_right (hlam j).2.le (sq_nonneg _))
        ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_right (hlam j₀).2 (sq_pos_of_ne_zero hj₀)⟩
    exact lt_of_mul_lt_mul_right (by linarith) hv_pos.le
  · rintro ⟨hK, heig⟩
    obtain ⟨θ, hθ, lam, _, rfl, hK_eq⟩ := exists_spdParameterization_eq_of_posDef hK
    exact ⟨θ, hθ, hK.isHermitian.eigenvalues, heig, hK_eq.symm⟩

theorem diagonalBoxPosDefFamily_subset_fullBoxPosDefFamily (N : ℕ) (M : ℝ) :
    diagonalBoxPosDefFamily N M ⊆ fullBoxPosDefFamily N M := by
  rintro K ⟨k, hk, rfl⟩
  exact ⟨0, anglesInBox_zero, k, hk, (spdParameterization_zero_angles k).symm⟩

theorem diagonalBoxPosDefFamily_ssubset_fullBoxPosDefFamily {N : ℕ} (hN : 2 ≤ N)
    {M : ℝ} (hM : 0 < M) :
    diagonalBoxPosDefFamily N M ⊂ fullBoxPosDefFamily N M := by
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨diagonalBoxPosDefFamily_subset_fullBoxPosDefFamily N M, fun h_eq ↦ ?_⟩
  let i₀ : Fin N := ⟨0, by omega⟩; let i₁ : Fin N := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let u : Fin N → ℝ := Pi.single i₀ 1 + Pi.single i₁ 1
  let W : Matrix (Fin N) (Fin N) ℝ :=
    (M / 4) • (1 : Matrix (Fin N) (Fin N) ℝ) + (M / 4) • Matrix.vecMulVec u u
  have hW_symm : W.IsSymm := (Matrix.isSymm_one.smul (M / 4)).add
    ((Matrix.IsSymm.ext fun i j ↦ mul_comm (u j) (u i)).smul (M / 4))
  have hW_quad : ∀ x : Fin N → ℝ,
      x ⬝ᵥ W *ᵥ x = (M / 4) * (x ⬝ᵥ x) + (M / 4) * (x i₀ + x i₁) ^ 2 := fun x ↦ by
    have hmul : Matrix.vecMulVec u u *ᵥ x = (u ⬝ᵥ x) • u := by
      ext r; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
        smul_eq_mul, mul_assoc]; rw [← Finset.mul_sum, mul_comm]
    have hvu : x ⬝ᵥ Matrix.vecMulVec u u *ᵥ x = (x i₀ + x i₁) ^ 2 := by
      have hux : u ⬝ᵥ x = x i₀ + x i₁ := by simp [u]
      rw [hmul, dotProduct_smul, smul_eq_mul, dotProduct_comm x u, hux, sq]
    simp only [W, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hvu]
  have hW_posDef : W.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hW_symm)
      fun x hx ↦ ?_
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin N, x j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    have hx_pos : 0 < x ⬝ᵥ x := by
      refine lt_of_lt_of_le (mul_self_pos.mpr hj₀) ?_; rw [dotProduct]
      exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ j₀)
    have hx_star : star x = x := rfl
    rw [hx_star, hW_quad x]; nlinarith [sq_nonneg (x i₀ + x i₁)]
  have hW_full : W ∈ fullBoxPosDefFamily N M := by
    rw [fullBoxPosDefFamily_eq_posDef_eigenvalues_mem_Ioo]
    refine ⟨hW_posDef, fun i ↦ ⟨hW_posDef.eigenvalues_pos i, ?_⟩⟩
    obtain ⟨_, hv_pos, hquad_eig⟩ := eigenvectorBasis_dotProduct_pos_and_eigenvalue hW_posDef i
    set v : Fin N → ℝ := ⇑(hW_posDef.isHermitian.eigenvectorBasis i)
    have hpair_le : v i₀ * v i₀ + v i₁ * v i₁ ≤ v ⬝ᵥ v := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i₀, i₁} : Finset _))
        fun j _ _ ↦ mul_self_nonneg (v j)
      rwa [Finset.sum_pair hi₀₁, ← dotProduct] at hsub
    have hsum_sq_le : (v i₀ + v i₁) ^ 2 ≤ 2 * (v ⬝ᵥ v) := by nlinarith [sq_nonneg (v i₀ - v i₁)]
    have hlt : hW_posDef.isHermitian.eigenvalues i * (v ⬝ᵥ v) < M * (v ⬝ᵥ v) := by
      have hq := hW_quad v; nlinarith
    exact lt_of_mul_lt_mul_right hlt hv_pos.le
  rw [← h_eq, mem_diagonalBoxPosDefFamily_iff] at hW_full
  obtain ⟨k, _, hWk⟩ := hW_full
  have hoff_zero : W i₀ i₁ = 0 := by rw [hWk, diagonalWeightMatrix_apply_ne k hi₀₁]
  have hoff_pos : W i₀ i₁ = M / 4 := by simp [W, u, Matrix.vecMulVec_apply, hi₀₁, hi₀₁.symm]
  linarith

/-- `caseERun5K2` lies in `fullBoxPosDefFamily 6 defaultEigenvalueUpperBound \
diagonalBoxPosDefFamily 6 defaultEigenvalueUpperBound`. -/
theorem caseERun5K2_mem_fullBox_sdiff_diagonalBox :
    caseERun5K2 ∈ fullBoxPosDefFamily 6 defaultEigenvalueUpperBound \
      diagonalBoxPosDefFamily 6 defaultEigenvalueUpperBound := by
  refine ⟨?_, ?_⟩
  · rw [defaultEigenvalueUpperBound_def, mem_fullBoxPosDefFamily_iff]
    obtain ⟨θ, hθ, lam, hlam, hK⟩ := exists_spdParameterization_eq_caseERun5K2
    exact ⟨θ, hθ, lam, hlam, hK.symm⟩
  · rw [mem_diagonalBoxPosDefFamily_iff]; rintro ⟨k, hk, hK⟩
    exact caseERun5K2_not_mem_diagonalPosDefFamily
      (mem_diagonalPosDefFamily_iff.mpr ⟨k, fun i ↦ (hk i).1, hK⟩)

/-! ### Canonical Riesz Velocity Gradient & Variational Closed-Loop Time-of-Flight Bounds -/

/-- Canonical Riesz velocity gradient
$(\partial / \partial \bm{v})\bigl(\frac{1}{2}\bm{w}(\bm{r}, \bm{v})^\top \bm{K}
\bm{w}(\bm{r}, \bm{v})\bigr)^\top \in \mathbb{R}^3$ of the quadratic Control-Lyapunov Function
induced by error map `w` and weighting matrix `K`. -/
noncomputable def quadraticCLFVelocityGrad {N : ℕ} (w : Vec3 → Vec3 → Fin N → ℝ)
    (K : Matrix (Fin N) (Fin N) ℝ) (r v : Vec3) : Vec3 :=
  (InnerProductSpace.toDual ℝ Vec3).symm
    (fderiv ℝ (fun v' : Vec3 ↦ quadraticCLF K (w r v')) v)

theorem quadraticCLFVelocityGrad_def {N : ℕ} (w : Vec3 → Vec3 → Fin N → ℝ)
    (K : Matrix (Fin N) (Fin N) ℝ) (r v : Vec3) :
    quadraticCLFVelocityGrad w K r v =
      (InnerProductSpace.toDual ℝ Vec3).symm
        (fderiv ℝ (fun v' : Vec3 ↦ quadraticCLF K (w r v')) v) := by rfl

/-- Whenever $v' \mapsto \frac{1}{2}\bm{w}(\bm{r}, \bm{v}')^\top \bm{K} \bm{w}(\bm{r}, \bm{v}')$
has partial Fréchet derivative `innerSL ℝ g` at `v`, its canonical Riesz velocity gradient
`quadraticCLFVelocityGrad w K r v` equals `g`. -/
theorem quadraticCLFVelocityGrad_eq_of_hasFDerivAt {N : ℕ} {w : Vec3 → Vec3 → Fin N → ℝ}
    {K : Matrix (Fin N) (Fin N) ℝ} {r v g : Vec3}
    (hf : HasFDerivAt (fun v' : Vec3 ↦ quadraticCLF K (w r v')) (innerSL ℝ g) v) :
    quadraticCLFVelocityGrad w K r v = g := by
  rw [quadraticCLFVelocityGrad_def, hf.fderiv]
  exact (InnerProductSpace.toDual ℝ Vec3).symm_apply_apply g

/-- For any symmetric $6 \times 6$ matrix $\bm{K}$, the canonical Riesz velocity gradient
`quadraticCLFVelocityGrad (errorVecE hT eT mu) K` agrees identically with the analytical formula
`transferCLFEVelocityGrad K hT eT mu`. -/
@[simp, grind =]
theorem quadraticCLFVelocityGrad_errorVecE {K : Matrix (Fin 6) (Fin 6) ℝ} (hK : K.IsSymm)
    (hT eT : Vec3) (mu : ℝ) (r v : Vec3) :
    quadraticCLFVelocityGrad (errorVecE hT eT mu) K r v =
      transferCLFEVelocityGrad K hT eT mu r v := by
  have hf := hasFDerivAt_transferCLFE_vel hK hT eT mu r v
  simp_rw [transferCLFE_def] at hf
  exact quadraticCLFVelocityGrad_eq_of_hasFDerivAt hf

/-- Admissible closed-loop low-thrust insertion trajectory on $[t_0, t_f]$ driven by the intrinsic
pointwise optimal unit steering law `optimalSteeringVec (quadraticCLFVelocityGrad w K (r s) (v s))`
with non-vanishing velocity gradient across $[t_0, t_f]$ to insertion tolerance
$\|\bm{w}(\bm{r}(t_f), \bm{v}(t_f))\|_\infty \le \epsilon$. -/
def IsClosedLoopInsertionTrajectory {N : ℕ} (p : SpacecraftParams)
    (r0 v0 : Vec3) (m0 : ℝ) (w : Vec3 → Vec3 → Fin N → ℝ)
    (ε : ℝ) (K : Matrix (Fin N) (Fin N) ℝ) (t0 tf : ℝ)
    (r v : ℝ → Vec3) (m : ℝ → ℝ) : Prop :=
  t0 ≤ tf ∧ r t0 = r0 ∧ v t0 = v0 ∧ m t0 = m0 ∧
    (∀ t ∈ Set.Icc t0 tf, r t ≠ 0 ∧ 0 < m t ∧
      quadraticCLFVelocityGrad w K (r t) (v t) ≠ 0 ∧
      SatisfiesEOM p r v m
        (fun s ↦ optimalSteeringVec (quadraticCLFVelocityGrad w K (r s) (v s))) t) ∧
    WithinInsertionTolerance ε (w (r tf) (v tf))

@[simp, grind =]
theorem isClosedLoopInsertionTrajectory_iff {N : ℕ} (p : SpacecraftParams)
    (r0 v0 : Vec3) (m0 : ℝ) (w : Vec3 → Vec3 → Fin N → ℝ)
    (ε : ℝ) (K : Matrix (Fin N) (Fin N) ℝ) (t0 tf : ℝ)
    (r v : ℝ → Vec3) (m : ℝ → ℝ) :
    IsClosedLoopInsertionTrajectory p r0 v0 m0 w ε K t0 tf r v m ↔
      t0 ≤ tf ∧ r t0 = r0 ∧ v t0 = v0 ∧ m t0 = m0 ∧
        (∀ t ∈ Set.Icc t0 tf, r t ≠ 0 ∧ 0 < m t ∧
          quadraticCLFVelocityGrad w K (r t) (v t) ≠ 0 ∧
          SatisfiesEOM p r v m
            (fun s ↦ optimalSteeringVec (quadraticCLFVelocityGrad w K (r s) (v s))) t) ∧
        WithinInsertionTolerance ε (w (r tf) (v tf)) := by rfl

/-- Along any `IsClosedLoopInsertionTrajectory`, the closed-loop thrust steering direction at every
$t \in [t_0, t_f]$ satisfies the exact unit-sphere constraint `IsUnitSteering`. -/
theorem isUnitSteering_of_isClosedLoopInsertionTrajectory {N : ℕ} {p : SpacecraftParams}
    {r0 v0 : Vec3} {m0 : ℝ} {w : Vec3 → Vec3 → Fin N → ℝ} {ε : ℝ}
    {K : Matrix (Fin N) (Fin N) ℝ} {t0 tf : ℝ} {r v : ℝ → Vec3} {m : ℝ → ℝ}
    (htraj : IsClosedLoopInsertionTrajectory p r0 v0 m0 w ε K t0 tf r v m)
    {t : ℝ} (ht : t ∈ Set.Icc t0 tf) :
    IsUnitSteering (optimalSteeringVec (quadraticCLFVelocityGrad w K (r t) (v t))) :=
  isUnitSteering_optimalSteeringVec (htraj.2.2.2.2.1 t ht).2.2.1

/-- Exact variational infimal closed-loop time of flight (in `ENNReal`) over a weighting-matrix
family $\mathcal{F}$. -/
noncomputable def infClosedLoopTOF {N : ℕ} (p : SpacecraftParams)
    (r0 v0 : Vec3) (m0 : ℝ) (w : Vec3 → Vec3 → Fin N → ℝ)
    (ε t0 : ℝ) (ℱ : Set (Matrix (Fin N) (Fin N) ℝ)) : ENNReal :=
  sInf {τ : ENNReal | ∃ K ∈ ℱ, ∃ tf : ℝ, ∃ (r v : ℝ → Vec3) (m : ℝ → ℝ),
    IsClosedLoopInsertionTrajectory p r0 v0 m0 w ε K t0 tf r v m ∧
    τ = ENNReal.ofReal (tf - t0)}

theorem infClosedLoopTOF_def {N : ℕ} (p : SpacecraftParams)
    (r0 v0 : Vec3) (m0 : ℝ) (w : Vec3 → Vec3 → Fin N → ℝ)
    (ε t0 : ℝ) (ℱ : Set (Matrix (Fin N) (Fin N) ℝ)) :
    infClosedLoopTOF p r0 v0 m0 w ε t0 ℱ =
      sInf {τ : ENNReal | ∃ K ∈ ℱ, ∃ tf : ℝ, ∃ (r v : ℝ → Vec3) (m : ℝ → ℝ),
        IsClosedLoopInsertionTrajectory p r0 v0 m0 w ε K t0 tf r v m ∧
        τ = ENNReal.ofReal (tf - t0)} := by rfl

/-- Variational domain-enlargement principle and time-of-flight bounds comparing full spectral vs.
diagonal weighting families. -/
theorem infClosedLoopTOF_antitone {N : ℕ} (p : SpacecraftParams)
    (r0 v0 : Vec3) (m0 : ℝ) (w : Vec3 → Vec3 → Fin N → ℝ)
    (ε t0 : ℝ) {ℱ₁ ℱ₂ : Set (Matrix (Fin N) (Fin N) ℝ)} (hsub : ℱ₁ ⊆ ℱ₂) :
    infClosedLoopTOF p r0 v0 m0 w ε t0 ℱ₂ ≤ infClosedLoopTOF p r0 v0 m0 w ε t0 ℱ₁ := by
  apply sInf_le_sInf; rintro τ ⟨K, hK, tf, r, v, m, htraj, rfl⟩
  exact ⟨K, hsub hK, tf, r, v, m, htraj, rfl⟩

theorem infClosedLoopTOF_fullPosDefFamily_le_diagonalPosDefFamily {N : ℕ}
    (p : SpacecraftParams) (r0 v0 : Vec3) (m0 : ℝ) (w : Vec3 → Vec3 → Fin N → ℝ) (ε t0 : ℝ) :
    infClosedLoopTOF p r0 v0 m0 w ε t0 (fullPosDefFamily N) ≤
      infClosedLoopTOF p r0 v0 m0 w ε t0 (diagonalPosDefFamily N) :=
  infClosedLoopTOF_antitone p r0 v0 m0 w ε t0 (diagonalPosDefFamily_subset_fullPosDefFamily N)

theorem infClosedLoopTOF_fullBoxPosDefFamily_le_diagonalBoxPosDefFamily {N : ℕ}
    (p : SpacecraftParams) (r0 v0 : Vec3) (m0 : ℝ) (w : Vec3 → Vec3 → Fin N → ℝ) (ε t0 M : ℝ) :
    infClosedLoopTOF p r0 v0 m0 w ε t0 (fullBoxPosDefFamily N M) ≤
      infClosedLoopTOF p r0 v0 m0 w ε t0 (diagonalBoxPosDefFamily N M) :=
  infClosedLoopTOF_antitone p r0 v0 m0 w ε t0
    (diagonalBoxPosDefFamily_subset_fullBoxPosDefFamily N M)

/-- Zero-duration boundary characterization: if `(r0, v0)` already satisfies insertion tolerance
`WithinInsertionTolerance ε (w r0 v0)` with non-vanishing velocity gradient for `K ∈ ℱ`, then a
unit-steering closed-loop trajectory exists on `[t0, t0]` and `infClosedLoopTOF = 0`. -/
theorem exists_isClosedLoopInsertionTrajectory_and_infTOF_eq_zero {N : ℕ}
    (p : SpacecraftParams) {r0 v0 : Vec3} {m0 : ℝ}
    (w : Vec3 → Vec3 → Fin N → ℝ) {ε : ℝ} (t0 : ℝ) (hr0 : r0 ≠ 0) (hm0 : 0 < m0)
    (hw0 : WithinInsertionTolerance ε (w r0 v0))
    {ℱ : Set (Matrix (Fin N) (Fin N) ℝ)} {K : Matrix (Fin N) (Fin N) ℝ} (hK : K ∈ ℱ)
    (hgv0 : quadraticCLFVelocityGrad w K r0 v0 ≠ 0) :
    (∃ (r v : ℝ → Vec3) (m : ℝ → ℝ),
      IsClosedLoopInsertionTrajectory p r0 v0 m0 w ε K t0 t0 r v m) ∧
      infClosedLoopTOF p r0 v0 m0 w ε t0 ℱ = 0 := by
  let α0 : Vec3 := optimalSteeringVec (quadraticCLFVelocityGrad w K r0 v0)
  let a0 : Vec3 := velocityAccel p r0 m0 α0
  let r : ℝ → Vec3 := fun s ↦ r0 + (s - t0) • v0 + ((1 / 2 : ℝ) * (s - t0) ^ 2) • a0
  let v : ℝ → Vec3 := fun s ↦ v0 + (s - t0) • a0
  let m : ℝ → ℝ := fun s ↦ m0 + (s - t0) * massRate p
  have hr_t0 : r t0 = r0 := by simp [r]
  have hv_t0 : v t0 = v0 := by simp [v]
  have hm_t0 : m t0 = m0 := by simp [m]
  obtain ⟨_, _, _, heom_t0⟩ := osculatingQuadratic_satisfiesEOM p r0 v0 α0 m0 t0
    (α := fun s ↦ optimalSteeringVec (quadraticCLFVelocityGrad w K (r s) (v s)))
    (by simp [r, v, α0])
  have htraj : IsClosedLoopInsertionTrajectory p r0 v0 m0 w ε K t0 t0 r v m := by
    refine ⟨le_rfl, hr_t0, hv_t0, hm_t0, ?_, by rwa [hr_t0, hv_t0]⟩
    intro t ht; obtain rfl : t = t0 := le_antisymm ht.2 ht.1
    exact ⟨by rwa [hr_t0], by rwa [hm_t0], by rwa [hr_t0, hv_t0], heom_t0⟩
  exact ⟨⟨r, v, m, htraj⟩, nonpos_iff_eq_zero.mp (sInf_le ⟨K, hK, t0, r, v, m, htraj, by simp⟩)⟩

/-- Strict positivity $0 < t_f - t_0$ and continuity on $[t_0, t_f]$ of every
`IsClosedLoopInsertionTrajectory` starting strictly outside insertion tolerance. -/
theorem pos_tof_of_isClosedLoopInsertionTrajectory {N : ℕ} {p : SpacecraftParams}
    {r0 v0 : Vec3} {m0 : ℝ} {w : Vec3 → Vec3 → Fin N → ℝ}
    {ε : ℝ} {K : Matrix (Fin N) (Fin N) ℝ} {t0 tf : ℝ} {r v : ℝ → Vec3} {m : ℝ → ℝ}
    (hnot : ¬ WithinInsertionTolerance ε (w r0 v0))
    (htraj : IsClosedLoopInsertionTrajectory p r0 v0 m0 w ε K t0 tf r v m) :
    0 < tf - t0 ∧ ContinuousOn r (Set.Icc t0 tf) ∧
      ContinuousOn v (Set.Icc t0 tf) ∧ ContinuousOn m (Set.Icc t0 tf) := by
  rcases htraj with ⟨hle, hr0, hv0, _, heom_all, hterm⟩
  have hne : t0 ≠ tf := fun heq ↦ by subst heq; rw [hr0, hv0] at hterm; exact hnot hterm
  refine ⟨sub_pos.mpr (lt_of_le_of_ne hle hne), ?_, ?_, ?_⟩
  · exact fun t ht ↦
      ((satisfiesEOM_iff _ _ _ _ _ _).mp (heom_all t ht).2.2.2).1.continuousAt.continuousWithinAt
  · exact fun t ht ↦
      ((satisfiesEOM_iff _ _ _ _ _ _).mp (heom_all t ht).2.2.2).2.1.continuousAt.continuousWithinAt
  · exact fun t ht ↦
      ((satisfiesEOM_iff _ _ _ _ _ _).mp (heom_all t ht).2.2.2).2.2.continuousAt.continuousWithinAt

/-! ### Physical 3D Positive-Duration Closed-Loop Orbit-Insertion Existence -/

private lemma contDiffAt_euclidCross {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → Vec3} {x : E} {n : WithTop ℕ∞}
    (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x) :
    ContDiffAt ℝ n (fun y ↦ euclidCross (a y) (b y)) x := by
  rw [contDiffAt_euclidean]; intro k
  have ha' := contDiffAt_euclidean.mp ha
  have hb' := contDiffAt_euclidean.mp hb
  fin_cases k
  · simp only [Fin.zero_eta, euclidCross_apply_zero]
    exact ((ha' 1).mul (hb' 2)).sub ((ha' 2).mul (hb' 1))
  · simp only [Fin.mk_one, euclidCross_apply_one]
    exact ((ha' 2).mul (hb' 0)).sub ((ha' 0).mul (hb' 2))
  · simp only [Fin.reduceFinMk, euclidCross_apply_two]
    exact ((ha' 0).mul (hb' 1)).sub ((ha' 1).mul (hb' 0))

/-- Non-degenerate 3D closed-loop orbit-insertion existence theorem with strictly positive time of
flight: there exist physical spacecraft parameters `p`, non-collision 3D initial state `(r0, v0,
m0)`, target orbital vectors `(hT, eT)`, weighting matrix `K ∈ diagonalBoxPosDefFamily 6
defaultEigenvalueUpperBound`, insertion tolerance `ε > 0`, positive duration `tf > 0`, and smooth
trajectories `(r, v, m)` starting strictly outside insertion tolerance and achieving
`IsClosedLoopInsertionTrajectory` on `[0, tf]`, witnessing finiteness of `infClosedLoopTOF` over
both the diagonal and full box-constrained weighting families. -/
theorem exists_pos_tof_isClosedLoopInsertionTrajectory :
    ∃ (p : SpacecraftParams) (r0 v0 hT eT : Vec3) (m0 ε tf : ℝ)
      (K : Matrix (Fin 6) (Fin 6) ℝ) (r v : ℝ → Vec3) (m : ℝ → ℝ),
      p.IsPhysical ∧ r0 ≠ 0 ∧ 0 < m0 ∧ 0 < ε ∧ 0 < tf ∧
      K ∈ diagonalBoxPosDefFamily 6 defaultEigenvalueUpperBound ∧
      ¬ WithinInsertionTolerance ε (errorVecE hT eT p.mu r0 v0) ∧
      IsClosedLoopInsertionTrajectory p r0 v0 m0 (errorVecE hT eT p.mu) ε K 0 tf r v m ∧
      infClosedLoopTOF p r0 v0 m0 (errorVecE hT eT p.mu) ε 0
        (fullBoxPosDefFamily 6 defaultEigenvalueUpperBound) ≤
      infClosedLoopTOF p r0 v0 m0 (errorVecE hT eT p.mu) ε 0
        (diagonalBoxPosDefFamily 6 defaultEigenvalueUpperBound) ∧
      infClosedLoopTOF p r0 v0 m0 (errorVecE hT eT p.mu) ε 0
        (diagonalBoxPosDefFamily 6 defaultEigenvalueUpperBound) ≤ ENNReal.ofReal tf ∧
      infClosedLoopTOF p r0 v0 m0 (errorVecE hT eT p.mu) ε 0
        (fullBoxPosDefFamily 6 defaultEigenvalueUpperBound) < ⊤ := by
  let p : SpacecraftParams := { mu := 1, tMax := 1, isp := 1, g0 := 1 }
  have hp : p.IsPhysical := by rw [SpacecraftParams.isPhysical_iff]; dsimp [p]; norm_num
  let K : Matrix (Fin 6) (Fin 6) ℝ := 1
  have hK_symm : K.IsSymm := Matrix.isSymm_one
  have hK_diag : K ∈ diagonalBoxPosDefFamily 6 defaultEigenvalueUpperBound := by
    rw [mem_diagonalBoxPosDefFamily_iff, defaultEigenvalueUpperBound_def]
    exact ⟨fun _ ↦ 1, fun _ ↦ ⟨by norm_num, by norm_num⟩,
      (diagonalWeightMatrix_def _).trans Matrix.diagonal_one |>.symm⟩
  let r0 : Vec3 := unitX
  let v0 : Vec3 := unitY
  let hT : Vec3 := (2 : ℝ) • unitZ
  let eT : Vec3 := 0
  let m0 : ℝ := 1
  have hr0 : r0 ≠ 0 := unitX_ne_zero
  have hm0 : 0 < m0 := one_pos
  have hh0 : specificAngularMomentumVec r0 v0 = unitZ := by
    ext k; fin_cases k <;> simp [r0, v0, specificAngularMomentumVec_def]
  have he0 : eccentricityVec p.mu r0 v0 = 0 := by
    dsimp [p, r0, v0]; rw [eccentricityVec_def]; simp
  have hw0_two : (errorVecE hT eT p.mu r0 v0) 2 = -1 := by
    have hc := errorVecE_castAdd hT eT p.mu r0 v0 2
    rw [hh0] at hc
    simp only [hT, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, unitZ_apply_two] at hc
    exact (show errorVecE hT eT p.mu r0 v0 2 = _ from hc).trans (by norm_num)
  have hV0 : transferCLFE K hT eT p.mu r0 v0 = 1 / 2 := by
    rw [transferCLFE_def, quadraticCLF_def]; dsimp [K]
    rw [Matrix.one_mulVec, dotProduct, Fin.sum_univ_six]
    have hc0 := errorVecE_castAdd hT eT p.mu r0 v0 0
    have hc1 := errorVecE_castAdd hT eT p.mu r0 v0 1
    have hc2 := errorVecE_castAdd hT eT p.mu r0 v0 2
    have hn0 := errorVecE_natAdd hT eT p.mu r0 v0 0
    have hn1 := errorVecE_natAdd hT eT p.mu r0 v0 1
    have hn2 := errorVecE_natAdd hT eT p.mu r0 v0 2
    rw [hh0] at hc0 hc1 hc2; rw [he0] at hn0 hn1 hn2
    simp only [hT, eT, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      unitZ_apply_zero, unitZ_apply_one, unitZ_apply_two] at hc0 hc1 hc2 hn0 hn1 hn2
    change errorVecE hT eT p.mu r0 v0 0 = _ at hc0
    change errorVecE hT eT p.mu r0 v0 1 = _ at hc1
    change errorVecE hT eT p.mu r0 v0 2 = _ at hc2
    change errorVecE hT eT p.mu r0 v0 3 = _ at hn0
    change errorVecE hT eT p.mu r0 v0 4 = _ at hn1
    change errorVecE hT eT p.mu r0 v0 5 = _ at hn2
    rw [hc0, hc1, hc2, hn0, hn1, hn2]; norm_num
  let gvFn : Vec3 × Vec3 × ℝ → Vec3 :=
    fun x ↦ transferCLFEVelocityGrad K hT eT p.mu x.1 x.2.1
  have hgvFn_eq : ∀ x : Vec3 × Vec3 × ℝ, gvFn x =
      euclidCross (specificAngularMomentumVec x.1 x.2.1 - hT) x.1 +
        (1 / p.mu) • ((2 * inner ℝ (eccentricityVec p.mu x.1 x.2.1) x.1) • x.2.1 -
          inner ℝ (eccentricityVec p.mu x.1 x.2.1) x.2.1 • x.1 -
          inner ℝ x.1 x.2.1 • eccentricityVec p.mu x.1 x.2.1) := fun x ↦ by
    dsimp only [gvFn]; rw [transferCLFEVelocityGrad_def]; dsimp only [K, eT]
    have hzh : (WithLp.toLp 2 (fun k ↦ (1 *ᵥ errorVecE hT 0 p.mu x.1 x.2.1)
        (Fin.castAdd 3 k)) : Vec3) = specificAngularMomentumVec x.1 x.2.1 - hT := by
      ext k; simp only [Matrix.one_mulVec, errorVecE_castAdd]
    have hze : (WithLp.toLp 2 (fun k ↦ (1 *ᵥ errorVecE hT 0 p.mu x.1 x.2.1)
        (Fin.natAdd 3 k)) : Vec3) = eccentricityVec p.mu x.1 x.2.1 := by
      ext k; simp only [Matrix.one_mulVec, errorVecE_natAdd, sub_zero]
    rw [hzh, hze]
  let x0 : Vec3 × Vec3 × ℝ := (r0, v0, m0)
  have hgv0_eq : gvFn x0 = -unitY := by
    rw [hgvFn_eq x0]; dsimp only [x0]; rw [hh0, he0]
    ext k; fin_cases k <;> simp [hT, r0, v0]; norm_num
  have hgv0_norm : ‖gvFn x0‖ = 1 := by rw [hgv0_eq, norm_neg, norm_unitY]
  have hgv0_ne : gvFn x0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hgv0_norm]; exact one_ne_zero)
  let F : Vec3 × Vec3 × ℝ → Vec3 × Vec3 × ℝ :=
    fun x ↦ (x.2.1, velocityAccel p x.1 x.2.2 (optimalSteeringVec (gvFn x)), massRate p)
  have hr_cd : ContDiffAt ℝ 1 (fun x : Vec3 × Vec3 × ℝ ↦ x.1) x0 := contDiffAt_fst
  have hv_cd : ContDiffAt ℝ 1 (fun x : Vec3 × Vec3 × ℝ ↦ x.2.1) x0 :=
    contDiffAt_fst.comp x0 contDiffAt_snd
  have hm_cd : ContDiffAt ℝ 1 (fun x : Vec3 × Vec3 × ℝ ↦ x.2.2) x0 :=
    contDiffAt_snd.comp x0 contDiffAt_snd
  have hh_cd : ContDiffAt ℝ 1 (fun x : Vec3 × Vec3 × ℝ ↦ specificAngularMomentumVec x.1 x.2.1)
      x0 := by
    simp_rw [specificAngularMomentumVec_def]; exact contDiffAt_euclidCross hr_cd hv_cd
  have he_cd : ContDiffAt ℝ 1 (fun x : Vec3 × Vec3 × ℝ ↦ eccentricityVec p.mu x.1 x.2.1) x0 := by
    simp_rw [eccentricityVec_def]
    exact ((((hv_cd.norm_sq ℝ).sub (contDiffAt_const.fun_div (hr_cd.norm ℝ hr0)
      (norm_ne_zero_iff.mpr hr0))).fun_smul hr_cd).sub
      ((hr_cd.inner ℝ hv_cd).fun_smul hv_cd)).const_smul (1 / p.mu)
  have hgv_cd : ContDiffAt ℝ 1 gvFn x0 := by
    rw [show gvFn = _ from funext hgvFn_eq]
    exact (contDiffAt_euclidCross (hh_cd.sub contDiffAt_const) hr_cd).add
      ((((((he_cd.inner ℝ hr_cd).const_smul (2 : ℝ)).fun_smul hv_cd).sub
        ((he_cd.inner ℝ hv_cd).fun_smul hr_cd)).sub
        ((hr_cd.inner ℝ hv_cd).fun_smul he_cd)).const_smul (1 / p.mu))
  have hα_cd : ContDiffAt ℝ 1 (fun x ↦ optimalSteeringVec (gvFn x)) x0 := by
    simp_rw [optimalSteeringVec_def]
    exact (((hgv_cd.norm ℝ hgv0_ne).fun_inv (norm_ne_zero_iff.mpr hgv0_ne)).fun_smul hgv_cd).neg
  have ha_cd : ContDiffAt ℝ 1
      (fun x ↦ velocityAccel p x.1 x.2.2 (optimalSteeringVec (gvFn x))) x0 := by
    simp_rw [velocityAccel_def]
    exact (((contDiffAt_const.fun_div ((hr_cd.norm ℝ hr0).pow 3)
      (pow_ne_zero 3 (norm_ne_zero_iff.mpr hr0))).neg).fun_smul hr_cd).add
      ((contDiffAt_const.fun_div hm_cd hm0.ne').fun_smul hα_cd)
  have hF_cd : ContDiffAt ℝ 1 F x0 := hv_cd.prodMk (ha_cd.prodMk contDiffAt_const)
  obtain ⟨sol, hsol0, δ, hδ_pos, hsol_deriv⟩ :=
    hF_cd.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  let r : ℝ → Vec3 := fun s ↦ (sol s).1
  let v : ℝ → Vec3 := fun s ↦ (sol s).2.1
  let m : ℝ → ℝ := fun s ↦ (sol s).2.2
  have hr_0 : r 0 = r0 := congrArg Prod.fst hsol0
  have hv_0 : v 0 = v0 := congrArg (fun z ↦ z.2.1) hsol0
  have hm_0 : m 0 = m0 := congrArg (fun z ↦ z.2.2) hsol0
  have heom_on : ∀ t ∈ Set.Ioo (-δ) δ, SatisfiesEOM p r v m
      (fun s ↦ optimalSteeringVec (quadraticCLFVelocityGrad (errorVecE hT eT p.mu) K (r s) (v s)))
      t := fun t ht ↦ by
    have hd := hsol_deriv t (by simpa using ht)
    have hr_d : HasDerivAt r (v t) t :=
      (ContinuousLinearMap.fst ℝ Vec3 (Vec3 × ℝ)).hasFDerivAt.comp_hasDerivAt t hd
    have hv_d : HasDerivAt v (velocityAccel p (r t) (m t)
        (optimalSteeringVec
          (quadraticCLFVelocityGrad (errorVecE hT eT p.mu) K (r t) (v t)))) t := by
      have hv_raw : HasDerivAt v (((ContinuousLinearMap.fst ℝ Vec3 ℝ).comp
          (ContinuousLinearMap.snd ℝ Vec3 (Vec3 × ℝ))) (F (sol t))) t :=
        ((ContinuousLinearMap.fst ℝ Vec3 ℝ).comp
          (ContinuousLinearMap.snd ℝ Vec3 (Vec3 × ℝ))).hasFDerivAt.comp_hasDerivAt t hd
      refine hv_raw.congr_deriv ?_
      dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', F, gvFn, r, v, m]
      rw [quadraticCLFVelocityGrad_errorVecE hK_symm]
    have hm_d : HasDerivAt m (massRate p) t :=
      ((ContinuousLinearMap.snd ℝ Vec3 ℝ).comp
        (ContinuousLinearMap.snd ℝ Vec3 (Vec3 × ℝ))).hasFDerivAt.comp_hasDerivAt t hd
    exact (satisfiesEOM_iff _ _ _ _ _ _).mpr ⟨hr_d, hv_d, hm_d⟩
  have hsol_cont0 : ContinuousAt sol 0 := (hsol_deriv 0 (by simp [hδ_pos])).continuousAt
  have hr_cont0 : ContinuousAt r 0 := continuous_fst.continuousAt.comp hsol_cont0
  have hm_cont0 : ContinuousAt m 0 :=
    (continuous_snd.comp continuous_snd).continuousAt.comp hsol_cont0
  have hgv_at_sol0 : ContDiffAt ℝ 1 gvFn (sol 0) := by rwa [hsol0]
  have hgv_cont0 : ContinuousAt (fun s ↦ gvFn (sol s)) 0 := hgv_at_sol0.continuousAt.comp hsol_cont0
  have hr_norm_ev : ∀ᶠ s in 𝓝 (0 : ℝ), (1 / 2 : ℝ) < ‖r s‖ :=
    (continuous_norm.continuousAt.comp hr_cont0).eventually (Ioi_mem_nhds (by
      change (1 / 2 : ℝ) < ‖r 0‖; rw [hr_0]; dsimp [r0]; rw [norm_unitX]; norm_num))
  have hm_ev : ∀ᶠ s in 𝓝 (0 : ℝ), (1 / 2 : ℝ) < m s :=
    hm_cont0.eventually (Ioi_mem_nhds (by
      change (1 / 2 : ℝ) < m 0; rw [hm_0]; dsimp [m0]; norm_num))
  have hgv_ev : ∀ᶠ s in 𝓝 (0 : ℝ), (1 / 2 : ℝ) < ‖gvFn (sol s)‖ :=
    (continuous_norm.continuousAt.comp hgv_cont0).eventually (Ioi_mem_nhds (by
      change (1 / 2 : ℝ) < ‖gvFn (sol 0)‖; rw [hsol0, hgv0_norm]; norm_num))
  obtain ⟨η₁, hη₁_pos, hη₁⟩ :=
    Metric.eventually_nhds_iff.mp (hr_norm_ev.and (hm_ev.and hgv_ev))
  let Vtraj : ℝ → ℝ := fun s ↦ transferCLFE K hT eT p.mu (r s) (v s)
  have hVd0 : HasDerivAt Vtraj (-1) 0 := by
    have hd := hasDerivAt_transferCLFE_optimalSteering (hT := hT) (eT := eT) hK_symm
      (heom_on 0 (by simp [hδ_pos])) (by rwa [hr_0]) hp.mu_ne_zero
      (by simp [quadraticCLFVelocityGrad_errorVecE hK_symm])
    refine hd.congr_deriv ?_
    have hgv_at0 : transferCLFEVelocityGrad K hT eT p.mu (r 0) (v 0) = gvFn x0 := by
      dsimp [gvFn, x0]; rw [hr_0, hv_0]
    rw [hgv_at0, hgv0_norm, hm_0]; dsimp [p, m0]; norm_num
  obtain ⟨η₂, hη₂_pos, hη₂⟩ :=
    Metric.eventually_nhds_iff.mp (hVd0.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2))
  let tf : ℝ := min (min (δ / 2) (1 / 12)) (min (η₁ / 2) (η₂ / 2))
  have htf_pos : 0 < tf := lt_min (lt_min (by positivity) (by norm_num))
    (lt_min (by positivity) (by positivity))
  have htf_lt_δ : tf < δ :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have htf_lt_sixth : tf < 1 / 6 :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
  have htf_lt_η₁ : tf < η₁ :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have htf_lt_η₂ : tf < η₂ :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  have hVtf_bounds : 1 / 4 < Vtraj tf ∧ Vtraj tf < 1 / 2 := by
    have hbound := hη₂ (y := tf)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos htf_pos]; exact htf_lt_η₂)
    have hV0_eq : Vtraj 0 = 1 / 2 := by dsimp [Vtraj]; rwa [hr_0, hv_0]
    rw [hV0_eq, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos htf_pos] at hbound
    rcases abs_le.mp hbound with ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith⟩
  let ε : ℝ := √(2 * Vtraj tf)
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by linarith [hVtf_bounds.1])
  have hε_sq : ε ^ 2 = 2 * Vtraj tf := Real.sq_sqrt (by linarith [hVtf_bounds.1])
  have hε_lt_one : ε < 1 := by
    dsimp [ε]; rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by linarith [hVtf_bounds.1]) (by linarith [hVtf_bounds.2])
  have hnot_init : ¬ WithinInsertionTolerance ε (errorVecE hT eT p.mu r0 v0) := fun htol ↦ by
    have h2 := (withinInsertionTolerance_iff_forall_abs_le hε_pos.le).mp htol 2
    rw [hw0_two, abs_neg, abs_one] at h2; linarith
  have hterm : WithinInsertionTolerance ε (errorVecE hT eT p.mu (r tf) (v tf)) := by
    refine withinInsertionTolerance_of_dotProduct_le (K := K) (c := 1) one_pos
      (fun x ↦ by simp [K]) hε_pos.le ?_
    rw [← transferCLFE_def]
    change Vtraj tf ≤ (1 / 2 : ℝ) * 1 * ε ^ 2; rw [hε_sq]; linarith
  have htraj :
      IsClosedLoopInsertionTrajectory p r0 v0 m0 (errorVecE hT eT p.mu) ε K 0 tf r v m := by
    refine ⟨htf_pos.le, hr_0, hv_0, hm_0, fun t ht ↦ ?_, hterm⟩
    have hdist_t : dist t 0 < η₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact lt_of_le_of_lt ht.2 htf_lt_η₁
    obtain ⟨hr_t, hm_t, hgv_t⟩ := hη₁ hdist_t
    have ht_Ioo : t ∈ Set.Ioo (-δ) δ := ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 htf_lt_δ⟩
    refine ⟨norm_ne_zero_iff.mp (by linarith), by linarith, ?_, heom_on t ht_Ioo⟩
    rw [quadraticCLFVelocityGrad_errorVecE hK_symm]
    exact norm_ne_zero_iff.mp (by change ‖gvFn (sol t)‖ ≠ 0; linarith)
  have hmono := infClosedLoopTOF_fullBoxPosDefFamily_le_diagonalBoxPosDefFamily
    p r0 v0 m0 (errorVecE hT eT p.mu) ε 0 defaultEigenvalueUpperBound
  have hle_tf : infClosedLoopTOF p r0 v0 m0 (errorVecE hT eT p.mu) ε 0
      (diagonalBoxPosDefFamily 6 defaultEigenvalueUpperBound) ≤ ENNReal.ofReal tf :=
    sInf_le ⟨K, hK_diag, tf, r, v, m, htraj, by simp⟩
  exact ⟨p, r0, v0, hT, eT, m0, ε, tf, K, r, v, m, hp, hr0, hm0, hε_pos, htf_pos, hK_diag,
    hnot_init, htraj, hmono, hle_tf, lt_of_le_of_lt (hmono.trans hle_tf) ENNReal.ofReal_lt_top⟩

end Papers.arxiv_2408_14412
