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

public import Papers.arxiv_2408_01081.D2Q4Stability

/-!
# Macroscopic Control and Inhomogeneous Stability of D2Q4⁵ LBM

standard Lean axioms formalization of macroscopic `L^2` moment control, inhomogeneous
additive stability under body forcing and Dirichlet boundary data, and the multiplicative
source-bound counterexample for Section 5 (`\label{sec:stability}`, `\label{eq:stab_forcing}`)
of Oliver Boolakee, Martin Geier, and Laura De Lorenzis, *Lattice Boltzmann for linear
elastodynamics: periodic problems and Dirichlet boundary conditions* (`arXiv:2408.01081`).

## Main declarations

- Macroscopic control and additive shift operators (`Elastodynamics`): `macroStateGrid`,
  `sum_norm_sq_macroState_le_weightedGridNormSq`, `forcingGrid`, `weightedGridNorm_forcingGrid`,
  `bcShiftGrid`, `periodicElastoForcedStep`, `periodicElastoForcedStep_two_eq`, and
  `dbcElastoForcedStep_two_eq`.
- Inhomogeneous evolution and additive stability (`Elastodynamics`): `periodicForcedRun`,
  `dbcForcedRun`, `periodicForcedRun_weightedGridNorm_le`,
  `periodicForcedRun_weightedGridNorm_le_of_bound`,
  `dx_mul_periodicForcedRun_weightedGridNorm_le_of_bound`,
  `dbcForcedRun_weightedGridNorm_le`, and `dbcForcedRun_weightedGridNorm_le_of_bound`.
- Multiplicative bound counterexample (`Elastodynamics`):
  `errata_forcing_multiplicative_counterexample`.

## Source correspondence

- `main.tex`, Section `\label{sec:stability}`:
  - `\label{eq:stab_forcing}`: `macroStateGrid`, `sum_norm_sq_macroState_le_weightedGridNormSq`,
    `forcingGrid`, `weightedGridNorm_forcingGrid`, `bcShiftGrid`, `periodicElastoForcedStep`,
    `periodicElastoForcedStep_two_eq`, `dbcElastoForcedStep_two_eq`, `periodicForcedRun`,
    `dbcForcedRun`, `periodicForcedRun_weightedGridNorm_le`,
    `periodicForcedRun_weightedGridNorm_le_of_bound`,
    `dx_mul_periodicForcedRun_weightedGridNorm_le_of_bound`,
    `dbcForcedRun_weightedGridNorm_le`, `dbcForcedRun_weightedGridNorm_le_of_bound`, and
    `errata_forcing_multiplicative_counterexample`.

## Formalization notes

- At the second-order consistent relaxation parameter `ω = 2`, the forcing weights `W` cancel
  identically (`elastoCollision_two`), so `periodicForcedRun` and `dbcForcedRun` evolve cleanly
  via additive shifts `forcingGrid` and `bcShiftGrid`.
- Multiplying `periodicForcedRun_weightedGridNorm_le_of_bound` by the spatial mesh spacing `dx`
  yields the continuum-`L^2`-scaled estimate `dx_mul_periodicForcedRun_weightedGridNorm_le_of_bound`
  with forcing constant `T * √(Lx * Ly) * MB` independent of the grid and time-step sizes.

### Source discrepancies

- `\label{eq:stab_forcing}` (`main.tex`, `arXiv:2408.01081`, Section
  `\label{sec:stability}`): the multiplicative stability estimate
  `‖f‖_P(t) ≤ C ‖f‖_P(0)` for nonzero bounded body force `B` fails whenever `f₀ = 0` and
  `B ≠ 0`, since `‖f‖_P(0) = 0` while `‖f‖_P(Δt) > 0`
  (`errata_forcing_multiplicative_counterexample`).
  The repaired inhomogeneous bounds are additive (`periodicForcedRun_weightedGridNorm_le`,
  `dbcForcedRun_weightedGridNorm_le`).
-/

@[expose] public section

namespace Papers.arxiv_2408_01081.Elastodynamics

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Macroscopic Control, Inhomogeneous Additive Stability, and Erratum #2 Refutation -/

noncomputable section MacroAndInhomogeneous

/-- Zeroth-order velocity moment `∑ d, f_d(p)` on the `Nx × Ny` grid. -/
def macroStateGrid {Nx Ny : ℕ} (f : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir))
    (p : Fin Nx × Fin Ny) : EuclideanSpace ℝ (Fin 5) :=
  ∑ d : VelDir, Matrix.blockSlice (f p) d

/-- Unfolded definition of `macroStateGrid`. -/
theorem macroStateGrid_def {Nx Ny : ℕ} (f : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir))
    (p : Fin Nx × Fin Ny) :
    macroStateGrid f p = ∑ d : VelDir, Matrix.blockSlice (f p) d := rfl

@[simp, grind =]
theorem macroStateGrid_apply {Nx Ny : ℕ}
    (f : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir))
    (p : Fin Nx × Fin Ny) (i : Fin 5) :
    macroStateGrid f p i = ∑ d : VelDir, f p (i, d) := by
  simp [macroStateGrid_def]

/-- **Macroscopic control**: under `0 < c` and `2 √(cK² + cMu²) < c`, any weighted norm metric
`Pᵀ * P = d2q4Symmetrizer cK cMu c` uniformly controls the Euclidean `L²` norm of the zeroth-order
moment `macroStateGrid` across all grids and fields. -/
theorem sum_norm_sq_macroState_le_weightedGridNormSq {cK cMu c : ℝ} (hc : 0 < c)
    (hcfl : 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c)
    {P : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ}
    (hPtP : Pᵀ * P = d2q4Symmetrizer cK cMu c) :
    ∃ α > 0, ∀ (Nx Ny : ℕ) (f : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)),
      ∑ p : Fin Nx × Fin Ny, ‖macroStateGrid f p‖ ^ 2 ≤ α * Matrix.weightedGridNorm P f ^ 2 := by
  have hPunit : IsUnit P := (Matrix.isUnit_iff_posDef_of_transpose_mul_self hPtP).mpr
    (posDef_d2q4Symmetrizer cK cMu hc hcfl)
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hPunit
  refine ⟨4 * ‖P⁻¹‖ ^ 2 + 1, by positivity, fun Nx Ny f ↦ ?_⟩
  rw [Matrix.weightedGridNorm_sq, Matrix.weightedGridNormSq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hmacro : ‖macroStateGrid f p‖ ^ 2 ≤ 4 * ‖f p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, macroStateGrid_apply, sum_velDir]
    nlinarith [sq_nonneg (f p (i, .posX) - f p (i, .posY)),
      sq_nonneg (f p (i, .posX) - f p (i, .negX)),
      sq_nonneg (f p (i, .posX) - f p (i, .negY)),
      sq_nonneg (f p (i, .posY) - f p (i, .negX)),
      sq_nonneg (f p (i, .posY) - f p (i, .negY)),
      sq_nonneg (f p (i, .negX) - f p (i, .negY))]
  have hv : f p = P⁻¹.toEuclideanLin (P.toEuclideanLin (f p)) := by
    rw [← Matrix.mul_toEuclideanLin_apply, Matrix.nonsing_inv_mul P hPdet]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hfp : ‖f p‖ ^ 2 ≤ ‖P⁻¹‖ ^ 2 * ‖P.toEuclideanLin (f p)‖ ^ 2 := by
    calc ‖f p‖ ^ 2 = ‖P⁻¹.toEuclideanLin (P.toEuclideanLin (f p))‖ ^ 2 := by rw [← hv]
      _ ≤ (‖P⁻¹‖ * ‖P.toEuclideanLin (f p)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_toEuclideanLin_le P⁻¹ _) 2
      _ = ‖P⁻¹‖ ^ 2 * ‖P.toEuclideanLin (f p)‖ ^ 2 := by ring
  calc ‖macroStateGrid f p‖ ^ 2 ≤ 4 * ‖f p‖ ^ 2 := hmacro
    _ ≤ 4 * (‖P⁻¹‖ ^ 2 * ‖P.toEuclideanLin (f p)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hfp (by norm_num)
    _ ≤ (4 * ‖P⁻¹‖ ^ 2 + 1) * ‖P.toEuclideanLin (f p)‖ ^ 2 := by
        nlinarith [sq_nonneg ‖P.toEuclideanLin (f p)‖]

/-- Additive pre-streaming forcing shift `Δt • blockVec (equilPop cK cMu c (B p))`. -/
def forcingGrid (Nx Ny : ℕ) (cK cMu c dt : ℝ)
    (B : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5))
    (p : Fin Nx × Fin Ny) : EuclideanSpace ℝ (Fin 5 × VelDir) :=
  dt • Matrix.blockVec (equilPop cK cMu c (B p))

/-- Unfolded definition of `forcingGrid`. -/
theorem forcingGrid_def (Nx Ny : ℕ) (cK cMu c dt : ℝ)
    (B : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5)) (p : Fin Nx × Fin Ny) :
    forcingGrid Nx Ny cK cMu c dt B p = dt • Matrix.blockVec (equilPop cK cMu c (B p)) := rfl

@[simp, grind =]
theorem forcingGrid_apply (Nx Ny : ℕ) (cK cMu c dt : ℝ)
    (B : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5)) (p : Fin Nx × Fin Ny)
    (kd : Fin 5 × VelDir) :
    forcingGrid Nx Ny cK cMu c dt B p kd = dt * equilPop cK cMu c (B p) kd.2 kd.1 := rfl

/-- Exact weighted grid norm identity for `forcingGrid` when `Pᵀ * P = d2q4Symmetrizer cK cMu c`:
`weightedGridNorm P (forcingGrid Nx Ny cK cMu c dt B) = |dt| * √(∑ p, ‖B p‖²)`. -/
theorem weightedGridNorm_forcingGrid (Nx Ny : ℕ) {cK cMu c : ℝ} (hc : 0 < c)
    (hcfl : 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c) (dt : ℝ)
    {P : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ}
    (hPtP : Pᵀ * P = d2q4Symmetrizer cK cMu c)
    (B : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5)) :
    Matrix.weightedGridNorm P (forcingGrid Nx Ny cK cMu c dt B) =
      |dt| * Real.sqrt (∑ p : Fin Nx × Fin Ny, ‖B p‖ ^ 2) := by
  have hg_pd := (forall_posDef_d2q4EquilBlock_iff cK cMu hc).mpr hcfl
  have hP_bd : Pᵀ * P = Matrix.blockDiagonal fun d ↦ (d2q4EquilBlock cK cMu c d)⁻¹ := by
    simpa only [d2q4Symmetrizer_def] using hPtP
  have hunit : ∀ p : Fin Nx × Fin Ny,
      ‖P.toEuclideanLin (Matrix.blockVec (equilPop cK cMu c (B p)))‖ ^ 2 = ‖B p‖ ^ 2 := by
    intro p
    rw [← Matrix.weightedNorm_eq_norm_toEuclideanLin hP_bd,
      Matrix.weightedNorm_blockDiagonal_sq (fun d ↦ (hg_pd d).inv.posSemidef)]
    have hterm : ∀ d : VelDir,
        Matrix.weightedNorm (d2q4EquilBlock cK cMu c d)⁻¹
            (Matrix.blockSlice (Matrix.blockVec (equilPop cK cMu c (B p))) d) ^ 2 =
          ⟪B p, (d2q4EquilBlock cK cMu c d).toEuclideanLin (B p)⟫_ℝ := fun d ↦ by
      rw [Matrix.blockSlice_blockVec,
        Matrix.weightedNorm_sq_of_posSemidef (hg_pd d).inv.posSemidef,
        ← d2q4EquilBlock_toEuclideanLin_eq_equilPop, ← Matrix.mul_toEuclideanLin_apply,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hg_pd d).isUnit)]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
      rw [real_inner_comm]
    simp_rw [hterm, ← inner_sum, ← LinearMap.sum_apply, ← map_sum Matrix.toEuclideanLin,
      sum_d2q4EquilBlock_eq_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      real_inner_self_eq_norm_sq]
  have hfg : forcingGrid Nx Ny cK cMu c dt B =
      dt • fun p ↦ Matrix.blockVec (equilPop cK cMu c (B p)) := rfl
  rw [hfg, Matrix.weightedGridNorm_smul, Matrix.weightedGridNorm_def, Matrix.weightedGridNormSq_def]
  simp_rw [hunit]

/-- Additive boundary source shift on incoming boundary links of an `Nx × Ny` box. -/
def bcShiftGrid (Nx Ny : ℕ) (cK cMu c : ℝ)
    (duD : (Fin Nx × Fin Ny) → VelDir → EuclideanSpace ℝ (Fin 2))
    (p : Fin Nx × Fin Ny) : EuclideanSpace ℝ (Fin 5 × VelDir) :=
  Matrix.blockVec fun d ↦
    if isIncomingBoundary Nx Ny p d then bcSourceVec cK cMu c d (duD p d) else 0

/-- Unfolded definition of `bcShiftGrid`. -/
theorem bcShiftGrid_def (Nx Ny : ℕ) (cK cMu c : ℝ)
    (duD : (Fin Nx × Fin Ny) → VelDir → EuclideanSpace ℝ (Fin 2))
    (p : Fin Nx × Fin Ny) :
    bcShiftGrid Nx Ny cK cMu c duD p = Matrix.blockVec fun d ↦
      if isIncomingBoundary Nx Ny p d then bcSourceVec cK cMu c d (duD p d) else 0 := rfl

@[simp, grind =]
theorem bcShiftGrid_apply (Nx Ny : ℕ) (cK cMu c : ℝ)
    (duD : (Fin Nx × Fin Ny) → VelDir → EuclideanSpace ℝ (Fin 2))
    (p : Fin Nx × Fin Ny) (kd : Fin 5 × VelDir) :
    bcShiftGrid Nx Ny cK cMu c duD p kd =
      if isIncomingBoundary Nx Ny p kd.2 then
        bcSourceVec cK cMu c kd.2 (duD p kd.2) kd.1
      else 0 := by
  rw [bcShiftGrid_def, Matrix.blockVec_apply]
  split_ifs <;> simp

/-- Full inhomogeneous collision-streaming step on a periodic `Nx × Ny` grid with body force `B`.
-/
def periodicElastoForcedStep (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (cK cMu c ω dt : ℝ)
    (W : VelDir → ℝ) (B : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5))
    (f : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)) :
    (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir) :=
  periodicStream Nx Ny fun p ↦
    Matrix.blockVec (elastoCollision cK cMu c ω dt W (Matrix.blockSlice (f p)) (B p))

/-- Unfolded definition of `periodicElastoForcedStep`. -/
theorem periodicElastoForcedStep_def (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (cK cMu c ω dt : ℝ)
    (W : VelDir → ℝ) (B : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5))
    (f : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)) :
    periodicElastoForcedStep Nx Ny cK cMu c ω dt W B f =
      periodicStream Nx Ny fun p ↦
        Matrix.blockVec (elastoCollision cK cMu c ω dt W (Matrix.blockSlice (f p)) (B p)) := rfl

@[simp, grind =]
theorem periodicElastoForcedStep_apply (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (cK cMu c ω dt : ℝ)
    (W : VelDir → ℝ) (B : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5))
    (f : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir))
    (p : Fin Nx × Fin Ny) (kd : Fin 5 × VelDir) :
    periodicElastoForcedStep Nx Ny cK cMu c ω dt W B f p kd =
      elastoCollision cK cMu c ω dt W
        (Matrix.blockSlice (f (periodicShift Nx Ny p kd.2.opp)))
        (B (periodicShift Nx Ny p kd.2.opp)) kd.2 kd.1 := by
  rw [periodicElastoForcedStep_def, periodicStream_apply, Matrix.blockVec_apply]

private lemma elastoCollision_two_add_forcing (cK cMu c dt : ℝ) (W : VelDir → ℝ)
    (f : VelDir → EuclideanSpace ℝ (Fin 5)) (B : EuclideanSpace ℝ (Fin 5)) :
    Matrix.blockVec (elastoCollision cK cMu c 2 dt W f B) =
      (1 + d2q4CollisionMatrix cK cMu c 2).toEuclideanLin (Matrix.blockVec f) +
        dt • Matrix.blockVec (equilPop cK cMu c B) := by
  rw [d2q4CollisionStep_eq_elastoCollision cK cMu c 2 dt W f]
  ext ⟨k, d⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.blockVec_apply,
    elastoCollision_two, PiLp.sub_apply, numState_def, smul_zero, add_zero,
    equilPop_add, equilPop_smul]
  ring

/-- Additive decomposition of the `ω = 2` periodic forced step into the homogeneous step plus the
streamed forcing shift. -/
theorem periodicElastoForcedStep_two_eq (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (cK cMu c dt : ℝ) (W : VelDir → ℝ) (B : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5))
    (f : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)) :
    periodicElastoForcedStep Nx Ny cK cMu c 2 dt W B f =
      periodicElastoStep Nx Ny cK cMu c 2 f +
        periodicStream Nx Ny (forcingGrid Nx Ny cK cMu c dt B) := by
  funext p; ext ⟨k, d⟩
  have hcol := congrArg (fun v : EuclideanSpace ℝ (Fin 5 × VelDir) ↦ v (k, d))
    (elastoCollision_two_add_forcing cK cMu c dt W
      (Matrix.blockSlice (f (periodicShift Nx Ny p d.opp))) (B (periodicShift Nx Ny p d.opp)))
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.blockVec_apply,
    Matrix.blockVec_blockSlice] at hcol
  simp only [periodicElastoForcedStep_apply, Pi.add_apply, PiLp.add_apply,
    periodicElastoStep_apply, periodicStream_apply, forcingGrid_apply]
  exact hcol

/-- Additive decomposition of the `ω = 2` Dirichlet forced step into the homogeneous step,
streamed body-force shift, and boundary-source shift. -/
theorem dbcElastoForcedStep_two_eq (Nx Ny : ℕ) (cK cMu c dt : ℝ) (W : VelDir → ℝ)
    (B : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5))
    (duD : (Fin Nx × Fin Ny) → VelDir → EuclideanSpace ℝ (Fin 2))
    (f : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)) :
    dbcElastoForcedStep Nx Ny cK cMu c 2 dt W B
        (fun p d ↦ bcSourceVec cK cMu c d (duD p d)) f =
      dbcElastoHomogStep Nx Ny cK cMu c 2 f +
        dbcBoxStream Nx Ny 0 (forcingGrid Nx Ny cK cMu c dt B) +
        bcShiftGrid Nx Ny cK cMu c duD := by
  funext p; ext ⟨k, d⟩
  have hcol : ∀ q,
      Matrix.blockVec (elastoCollision cK cMu c 2 dt W (Matrix.blockSlice (f q)) (B q)) =
        (1 + d2q4CollisionMatrix cK cMu c 2).toEuclideanLin (f q) +
          forcingGrid Nx Ny cK cMu c dt B q := fun q ↦ by
    rw [elastoCollision_two_add_forcing, Matrix.blockVec_blockSlice, forcingGrid_def]
  simp only [dbcElastoForcedStep_apply, dbcElastoHomogStep_apply, Pi.add_apply, PiLp.add_apply,
    dbcBoxStream_apply, hcol, Pi.zero_apply, PiLp.zero_apply, add_zero, bcShiftGrid_apply]
  cases hbox : inBoxStep Nx Ny p d.opp with
  | some q =>
    have hnot : ¬ isIncomingBoundary Nx Ny p d := by
      rw [isIncomingBoundary_def, hbox]; simp
    simp [hnot]
  | none =>
    have hin : isIncomingBoundary Nx Ny p d := by rw [isIncomingBoundary_def, hbox]
    simp only [hin, ↓reduceIte, Matrix.blockSlice_add, map_add, PiLp.add_apply]

/-- Time-dependent inhomogeneous `ω = 2` LBM evolution sequence on a periodic `Nx × Ny` grid. -/
def periodicForcedRun (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (cK cMu c dt : ℝ)
    (B_seq : ℕ → (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5))
    (f₀ : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)) :
    ℕ → (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)
  | 0 => f₀
  | k + 1 =>
    periodicElastoForcedStep Nx Ny cK cMu c 2 dt (fun _ ↦ 0) (B_seq k)
      (periodicForcedRun Nx Ny cK cMu c dt B_seq f₀ k)

@[simp, grind =]
theorem periodicForcedRun_zero (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (cK cMu c dt : ℝ)
    (B_seq : ℕ → (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5))
    (f₀ : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)) :
    periodicForcedRun Nx Ny cK cMu c dt B_seq f₀ 0 = f₀ := rfl

@[simp, grind =]
theorem periodicForcedRun_succ (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (cK cMu c dt : ℝ)
    (B_seq : ℕ → (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5))
    (f₀ : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)) (k : ℕ) :
    periodicForcedRun Nx Ny cK cMu c dt B_seq f₀ (k + 1) =
      periodicElastoForcedStep Nx Ny cK cMu c 2 dt (fun _ ↦ 0) (B_seq k)
        (periodicForcedRun Nx Ny cK cMu c dt B_seq f₀ k) := rfl

/-- Time-dependent inhomogeneous `ω = 2` LBM evolution sequence on an `Nx × Ny` Dirichlet box. -/
def dbcForcedRun (Nx Ny : ℕ) (cK cMu c dt : ℝ)
    (B_seq : ℕ → (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5))
    (duD_seq : ℕ → (Fin Nx × Fin Ny) → VelDir → EuclideanSpace ℝ (Fin 2))
    (f₀ : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)) :
    ℕ → (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)
  | 0 => f₀
  | k + 1 =>
    dbcElastoForcedStep Nx Ny cK cMu c 2 dt (fun _ ↦ 0) (B_seq k)
      (fun p d ↦ bcSourceVec cK cMu c d (duD_seq k p d))
      (dbcForcedRun Nx Ny cK cMu c dt B_seq duD_seq f₀ k)

@[simp, grind =]
theorem dbcForcedRun_zero (Nx Ny : ℕ) (cK cMu c dt : ℝ)
    (B_seq : ℕ → (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5))
    (duD_seq : ℕ → (Fin Nx × Fin Ny) → VelDir → EuclideanSpace ℝ (Fin 2))
    (f₀ : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)) :
    dbcForcedRun Nx Ny cK cMu c dt B_seq duD_seq f₀ 0 = f₀ := rfl

@[simp, grind =]
theorem dbcForcedRun_succ (Nx Ny : ℕ) (cK cMu c dt : ℝ)
    (B_seq : ℕ → (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5))
    (duD_seq : ℕ → (Fin Nx × Fin Ny) → VelDir → EuclideanSpace ℝ (Fin 2))
    (f₀ : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)) (k : ℕ) :
    dbcForcedRun Nx Ny cK cMu c dt B_seq duD_seq f₀ (k + 1) =
      dbcElastoForcedStep Nx Ny cK cMu c 2 dt (fun _ ↦ 0) (B_seq k)
        (fun p d ↦ bcSourceVec cK cMu c d (duD_seq k p d))
        (dbcForcedRun Nx Ny cK cMu c dt B_seq duD_seq f₀ k) := rfl

/-- **Additive inhomogeneous periodic stability bound**:
`weightedGridNorm P (periodicForcedRun ... m) ≤`
`weightedGridNorm P f₀ + ∑ k < m, ‖forcingGrid ...‖_P`. -/
theorem periodicForcedRun_weightedGridNorm_le (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {cK cMu c : ℝ} (hc : 0 < c) (hcfl : 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c) (dt : ℝ)
    {P : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ}
    (hPtP : Pᵀ * P = d2q4Symmetrizer cK cMu c)
    (B_seq : ℕ → (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5))
    (f₀ : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)) (m : ℕ) :
    Matrix.weightedGridNorm P (periodicForcedRun Nx Ny cK cMu c dt B_seq f₀ m) ≤
      Matrix.weightedGridNorm P f₀ +
        ∑ k ∈ Finset.range m,
          Matrix.weightedGridNorm P (forcingGrid Nx Ny cK cMu c dt (B_seq k)) := by
  have hk_psd : ∀ d : VelDir, (d2q4EquilBlock cK cMu c d)⁻¹.PosSemidef := fun d ↦
    ((forall_posDef_d2q4EquilBlock_iff cK cMu hc).mpr hcfl d).inv.posSemidef
  have hP_bd : Pᵀ * P = Matrix.blockDiagonal fun d ↦ (d2q4EquilBlock cK cMu c d)⁻¹ := by
    simpa only [d2q4Symmetrizer_def] using hPtP
  have hstream_iso : ∀ g, Matrix.weightedGridNorm P (periodicStream Nx Ny g) =
      Matrix.weightedGridNorm P g := fun g ↦
    Matrix.weightedGridNorm_eq_of_streaming_equiv hP_bd hk_psd (periodicStreamEquiv Nx Ny)
      (fun _ ↦ rfl) (fun ⟨p, d⟩ ↦ by simp)
  induction m with
  | zero => simp
  | succ k ih =>
    rw [periodicForcedRun_succ, periodicElastoForcedStep_two_eq, Finset.sum_range_succ]
    have htri := Matrix.weightedGridNorm_add_le P
      (periodicElastoStep Nx Ny cK cMu c 2 (periodicForcedRun Nx Ny cK cMu c dt B_seq f₀ k))
      (periodicStream Nx Ny (forcingGrid Nx Ny cK cMu c dt (B_seq k)))
    have hstep := periodicElastoStep_weightedGridNorm_eq Nx Ny hc hcfl hPtP
      (periodicForcedRun Nx Ny cK cMu c dt B_seq f₀ k) 1
    simp only [Function.iterate_one] at hstep
    rw [hstep, hstream_iso] at htri
    linarith

private lemma forcingGrid_weightedGridNorm_le_of_bound (Nx Ny : ℕ) {cK cMu c : ℝ} (hc : 0 < c)
    (hcfl : 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c) (dt : ℝ)
    {P : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ}
    (hPtP : Pᵀ * P = d2q4Symmetrizer cK cMu c)
    {B : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5)} {MB : ℝ} (hMB : 0 ≤ MB)
    (hB : ∀ p, ‖B p‖ ≤ MB) :
    Matrix.weightedGridNorm P (forcingGrid Nx Ny cK cMu c dt B) ≤
      |dt| * Real.sqrt ((Nx * Ny : ℕ) : ℝ) * MB := by
  rw [weightedGridNorm_forcingGrid Nx Ny hc hcfl dt hPtP B]
  have hsum : ∑ p : Fin Nx × Fin Ny, ‖B p‖ ^ 2 ≤ ((Nx * Ny : ℕ) : ℝ) * MB ^ 2 := by
    calc ∑ p : Fin Nx × Fin Ny, ‖B p‖ ^ 2 ≤ ∑ _p : Fin Nx × Fin Ny, MB ^ 2 :=
          Finset.sum_le_sum fun p _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hB p) 2
      _ = ((Nx * Ny : ℕ) : ℝ) * MB ^ 2 := by
          simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  calc |dt| * Real.sqrt (∑ p : Fin Nx × Fin Ny, ‖B p‖ ^ 2)
      ≤ |dt| * Real.sqrt (((Nx * Ny : ℕ) : ℝ) * MB ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) (abs_nonneg dt)
    _ = |dt| * (Real.sqrt ((Nx * Ny : ℕ) : ℝ) * MB) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hMB]
    _ = |dt| * Real.sqrt ((Nx * Ny : ℕ) : ℝ) * MB := by ring

/-- Uniform additive periodic stability bound under a uniform pointwise bound on `B_seq`. -/
theorem periodicForcedRun_weightedGridNorm_le_of_bound (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {cK cMu c : ℝ} (hc : 0 < c) (hcfl : 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c) (dt : ℝ)
    {P : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ}
    (hPtP : Pᵀ * P = d2q4Symmetrizer cK cMu c)
    (B_seq : ℕ → (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5))
    (f₀ : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)) (m : ℕ)
    {MB : ℝ} (hMB : 0 ≤ MB) (hB : ∀ k < m, ∀ p, ‖B_seq k p‖ ≤ MB) :
    Matrix.weightedGridNorm P (periodicForcedRun Nx Ny cK cMu c dt B_seq f₀ m) ≤
      Matrix.weightedGridNorm P f₀ +
        (m : ℝ) * |dt| * Real.sqrt ((Nx * Ny : ℕ) : ℝ) * MB := by
  refine (periodicForcedRun_weightedGridNorm_le Nx Ny hc hcfl dt hPtP B_seq f₀ m).trans ?_
  have hsum : ∑ k ∈ Finset.range m,
      Matrix.weightedGridNorm P (forcingGrid Nx Ny cK cMu c dt (B_seq k)) ≤
      (m : ℝ) * |dt| * Real.sqrt ((Nx * Ny : ℕ) : ℝ) * MB := by
    calc ∑ k ∈ Finset.range m, Matrix.weightedGridNorm P (forcingGrid Nx Ny cK cMu c dt (B_seq k))
        ≤ ∑ _k ∈ Finset.range m, |dt| * Real.sqrt ((Nx * Ny : ℕ) : ℝ) * MB :=
            Finset.sum_le_sum fun k hk ↦ forcingGrid_weightedGridNorm_le_of_bound Nx Ny hc hcfl dt
              hPtP hMB (hB k (Finset.mem_range.mp hk))
      _ = (m : ℝ) * |dt| * Real.sqrt ((Nx * Ny : ℕ) : ℝ) * MB := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  linarith

/-- Continuum-`L^2`-scaled additive periodic stability bound: multiplying the weighted grid norm by
`dx` under `(Nx : ℝ) * dx = Lx`, `(Ny : ℝ) * dx = Ly`, and `(m : ℝ) * dt = T` (`0 ≤ dx`, `0 ≤ dt`)
yields a forcing constant `T * √(Lx * Ly) * MB` independent of the mesh and time-step sizes. -/
theorem dx_mul_periodicForcedRun_weightedGridNorm_le_of_bound (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {cK cMu c : ℝ} (hc : 0 < c) (hcfl : 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c)
    {dx dt Lx Ly T : ℝ} (hdx : 0 ≤ dx) (hdt : 0 ≤ dt)
    (hLx : (Nx : ℝ) * dx = Lx) (hLy : (Ny : ℝ) * dx = Ly)
    {P : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ}
    (hPtP : Pᵀ * P = d2q4Symmetrizer cK cMu c)
    (B_seq : ℕ → (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5))
    (f₀ : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)) (m : ℕ)
    (hT : (m : ℝ) * dt = T) {MB : ℝ} (hMB : 0 ≤ MB) (hB : ∀ k < m, ∀ p, ‖B_seq k p‖ ≤ MB) :
    dx * Matrix.weightedGridNorm P (periodicForcedRun Nx Ny cK cMu c dt B_seq f₀ m) ≤
      dx * Matrix.weightedGridNorm P f₀ + T * Real.sqrt (Lx * Ly) * MB := by
  have hbase := mul_le_mul_of_nonneg_left
    (periodicForcedRun_weightedGridNorm_le_of_bound Nx Ny hc hcfl dt hPtP B_seq f₀ m hMB hB) hdx
  have hsqrt : dx * Real.sqrt ((Nx * Ny : ℕ) : ℝ) = Real.sqrt (Lx * Ly) := by
    rw [← Real.sqrt_sq hdx, Nat.cast_mul, ← Real.sqrt_mul (sq_nonneg dx),
      show dx ^ 2 * ((Nx : ℝ) * (Ny : ℝ)) = ((Nx : ℝ) * dx) * ((Ny : ℝ) * dx) by ring, hLx, hLy]
  calc dx * Matrix.weightedGridNorm P (periodicForcedRun Nx Ny cK cMu c dt B_seq f₀ m)
      ≤ dx * (Matrix.weightedGridNorm P f₀ +
          (m : ℝ) * |dt| * Real.sqrt ((Nx * Ny : ℕ) : ℝ) * MB) := hbase
    _ = dx * Matrix.weightedGridNorm P f₀ + T * Real.sqrt (Lx * Ly) * MB := by
          rw [abs_of_nonneg hdt, ← hsqrt, ← hT]; ring

/-- **Additive inhomogeneous Dirichlet stability bound**:
`weightedGridNorm P (dbcForcedRun ... m) ≤`
`weightedGridNorm P f₀ + ∑ k < m, (‖forcingGrid ...‖_P + ‖bcShiftGrid ...‖_P)`. -/
theorem dbcForcedRun_weightedGridNorm_le (Nx Ny : ℕ) {cK cMu c : ℝ} (hc : 0 < c)
    (hcfl : 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c) (dt : ℝ)
    {P : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ}
    (hPtP : Pᵀ * P = d2q4Symmetrizer cK cMu c)
    (B_seq : ℕ → (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5))
    (duD_seq : ℕ → (Fin Nx × Fin Ny) → VelDir → EuclideanSpace ℝ (Fin 2))
    (f₀ : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)) (m : ℕ) :
    Matrix.weightedGridNorm P (dbcForcedRun Nx Ny cK cMu c dt B_seq duD_seq f₀ m) ≤
      Matrix.weightedGridNorm P f₀ +
        ∑ k ∈ Finset.range m,
          (Matrix.weightedGridNorm P (forcingGrid Nx Ny cK cMu c dt (B_seq k)) +
            Matrix.weightedGridNorm P (bcShiftGrid Nx Ny cK cMu c (duD_seq k))) := by
  have hk_psd : ∀ d : VelDir, (d2q4EquilBlock cK cMu c d)⁻¹.PosSemidef := fun d ↦
    ((forall_posDef_d2q4EquilBlock_iff cK cMu hc).mpr hcfl d).inv.posSemidef
  have hP_bd : Pᵀ * P = Matrix.blockDiagonal fun d ↦ (d2q4EquilBlock cK cMu c d)⁻¹ := by
    simpa only [d2q4Symmetrizer_def] using hPtP
  have hstream_iso : ∀ g, Matrix.weightedGridNorm P (dbcBoxStream Nx Ny 0 g) =
      Matrix.weightedGridNorm P g := fun g ↦
    Matrix.weightedGridNorm_eq_of_streaming_reflection hP_bd hk_psd
      (fun s ↦ isOutgoingBoundary Nx Ny s.1 s.2) (fun t ↦ isIncomingBoundary Nx Ny t.1 t.2)
      (boxInteriorStreamEquiv Nx Ny) (boxBoundaryReflectEquiv Nx Ny) bcReflectMat
      (blockSlice_dbcBoxStream_zero_interior Nx Ny g) (fun _ ↦ rfl)
      (blockSlice_dbcBoxStream_zero_boundary Nx Ny g) (fun s ↦ by
        rw [boxBoundaryReflectEquiv_apply]
        exact d2q4_parity_congruence cK cMu hc hcfl s.1.2)
  induction m with
  | zero => simp
  | succ k ih =>
    rw [dbcForcedRun_succ, dbcElastoForcedStep_two_eq, Finset.sum_range_succ]
    have htri1 := Matrix.weightedGridNorm_add_le P
      (dbcElastoHomogStep Nx Ny cK cMu c 2 (dbcForcedRun Nx Ny cK cMu c dt B_seq duD_seq f₀ k) +
        dbcBoxStream Nx Ny 0 (forcingGrid Nx Ny cK cMu c dt (B_seq k)))
      (bcShiftGrid Nx Ny cK cMu c (duD_seq k))
    have htri2 := Matrix.weightedGridNorm_add_le P
      (dbcElastoHomogStep Nx Ny cK cMu c 2 (dbcForcedRun Nx Ny cK cMu c dt B_seq duD_seq f₀ k))
      (dbcBoxStream Nx Ny 0 (forcingGrid Nx Ny cK cMu c dt (B_seq k)))
    have hstep := dbcElastoHomogStep_weightedGridNorm_eq Nx Ny hc hcfl hPtP
      (dbcForcedRun Nx Ny cK cMu c dt B_seq duD_seq f₀ k) 1
    simp only [Function.iterate_one] at hstep
    rw [hstep, hstream_iso] at htri2
    linarith

private lemma norm_sq_bcSourceVec_le {cK cMu c : ℝ} (hc : 0 < c)
    (hcfl : 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c) (d : VelDir)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖bcSourceVec cK cMu c d v‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  have hc_ne : c ≠ 0 := hc.ne'
  have hsq : 4 * (cK ^ 2 + cMu ^ 2) < c ^ 2 := by
    have h2 := pow_lt_pow_left₀ hcfl (by positivity) (by norm_num : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
    linarith
  have hfrac : (cK ^ 2 + cMu ^ 2) / c ^ 2 < 1 / 4 := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos hc) (by norm_num)]
    linarith
  have hsum : ‖bcSourceVec cK cMu c d v‖ ^ 2 ≤
      (1 / 4 + (cK ^ 2 + cMu ^ 2) / c ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
    simp only [Real.norm_eq_abs, sq_abs, bcSourceVec_apply]
    cases d <;> simp only [VelDir.ix_posX, VelDir.ix_posY, VelDir.ix_negX, VelDir.ix_negY,
      VelDir.jy_posX, VelDir.jy_posY, VelDir.jy_negX, VelDir.jy_negY, Int.cast_one,
      Int.cast_zero, Int.cast_neg] <;>
    · field_simp; ring_nf; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg cK, sq_nonneg cMu]
  have hv_sq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hv_sq]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

private lemma bcShiftGrid_weightedGridNorm_le_of_bound (Nx Ny : ℕ) {cK cMu c : ℝ} (hc : 0 < c)
    (hcfl : 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c)
    (P : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ)
    {duD : (Fin Nx × Fin Ny) → VelDir → EuclideanSpace ℝ (Fin 2)} {MD : ℝ} (hMD : 0 ≤ MD)
    (hD : ∀ p d, isIncomingBoundary Nx Ny p d → ‖duD p d‖ ≤ MD) :
    Matrix.weightedGridNorm P (bcShiftGrid Nx Ny cK cMu c duD) ≤
      ‖P‖ * Real.sqrt (2 * ((Nx * Ny : ℕ) : ℝ)) * MD := by
  classical
  have hsq : Matrix.weightedGridNormSq P (bcShiftGrid Nx Ny cK cMu c duD) ≤
      ‖P‖ ^ 2 * (2 * ((Nx * Ny : ℕ) : ℝ) * MD ^ 2) := by
    rw [Matrix.weightedGridNormSq_def]
    calc ∑ p : Fin Nx × Fin Ny, ‖P.toEuclideanLin (bcShiftGrid Nx Ny cK cMu c duD p)‖ ^ 2
        ≤ ∑ p : Fin Nx × Fin Ny, ‖P‖ ^ 2 * ‖bcShiftGrid Nx Ny cK cMu c duD p‖ ^ 2 := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            calc ‖P.toEuclideanLin (bcShiftGrid Nx Ny cK cMu c duD p)‖ ^ 2
                ≤ (‖P‖ * ‖bcShiftGrid Nx Ny cK cMu c duD p‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_toEuclideanLin_le P _) 2
              _ = ‖P‖ ^ 2 * ‖bcShiftGrid Nx Ny cK cMu c duD p‖ ^ 2 := by ring
      _ = ‖P‖ ^ 2 * ∑ p : Fin Nx × Fin Ny, ‖bcShiftGrid Nx Ny cK cMu c duD p‖ ^ 2 := by
            rw [Finset.mul_sum]
      _ ≤ ‖P‖ ^ 2 * (2 * ((Nx * Ny : ℕ) : ℝ) * MD ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            have hcell : ∀ p : Fin Nx × Fin Ny,
                ‖bcShiftGrid Nx Ny cK cMu c duD p‖ ^ 2 ≤ 2 * MD ^ 2 := fun p ↦ by
              rw [Matrix.norm_sq_eq_sum_norm_sq_blockSlice]
              have hslice : ∀ d : VelDir,
                  ‖Matrix.blockSlice (bcShiftGrid Nx Ny cK cMu c duD p) d‖ ^ 2 ≤
                    (1 / 2 : ℝ) * MD ^ 2 := fun d ↦ by
                have hblk : Matrix.blockSlice (bcShiftGrid Nx Ny cK cMu c duD p) d =
                    if isIncomingBoundary Nx Ny p d then
                      bcSourceVec cK cMu c d (duD p d)
                    else 0 := by
                  rw [bcShiftGrid_def, Matrix.blockSlice_blockVec]
                rw [hblk]
                split_ifs with hd
                · exact (norm_sq_bcSourceVec_le hc hcfl d (duD p d)).trans
                    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hD p d hd) 2)
                      (by norm_num))
                · rw [norm_zero, zero_pow (by norm_num)]
                  positivity
              calc ∑ d : VelDir, ‖Matrix.blockSlice (bcShiftGrid Nx Ny cK cMu c duD p) d‖ ^ 2
                  ≤ ∑ _d : VelDir, (1 / 2 : ℝ) * MD ^ 2 :=
                    Finset.sum_le_sum fun d _ ↦ hslice d
                _ = 2 * MD ^ 2 := by rw [sum_velDir]; ring
            calc ∑ p : Fin Nx × Fin Ny, ‖bcShiftGrid Nx Ny cK cMu c duD p‖ ^ 2
                ≤ ∑ _p : Fin Nx × Fin Ny, 2 * MD ^ 2 := Finset.sum_le_sum fun p _ ↦ hcell p
              _ = 2 * ((Nx * Ny : ℕ) : ℝ) * MD ^ 2 := by
                  simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [Matrix.weightedGridNorm_def]
  calc Real.sqrt (Matrix.weightedGridNormSq P (bcShiftGrid Nx Ny cK cMu c duD))
      ≤ Real.sqrt (‖P‖ ^ 2 * (2 * ((Nx * Ny : ℕ) : ℝ) * MD ^ 2)) := Real.sqrt_le_sqrt hsq
    _ = ‖P‖ * Real.sqrt (2 * ((Nx * Ny : ℕ) : ℝ)) * MD := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
          Real.sqrt_mul (by positivity), Real.sqrt_sq hMD]
        ring

/-- Uniform additive Dirichlet stability bound under uniform pointwise bounds on `B_seq` and
`duD_seq`. -/
theorem dbcForcedRun_weightedGridNorm_le_of_bound (Nx Ny : ℕ) {cK cMu c : ℝ} (hc : 0 < c)
    (hcfl : 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c) (dt : ℝ)
    {P : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ}
    (hPtP : Pᵀ * P = d2q4Symmetrizer cK cMu c)
    (B_seq : ℕ → (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5))
    (duD_seq : ℕ → (Fin Nx × Fin Ny) → VelDir → EuclideanSpace ℝ (Fin 2))
    (f₀ : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)) (m : ℕ)
    {MB MD : ℝ} (hMB : 0 ≤ MB) (hMD : 0 ≤ MD)
    (hB : ∀ k < m, ∀ p, ‖B_seq k p‖ ≤ MB)
    (hD : ∀ k < m, ∀ p d, isIncomingBoundary Nx Ny p d → ‖duD_seq k p d‖ ≤ MD) :
    Matrix.weightedGridNorm P (dbcForcedRun Nx Ny cK cMu c dt B_seq duD_seq f₀ m) ≤
      Matrix.weightedGridNorm P f₀ +
        (m : ℝ) * (|dt| * Real.sqrt ((Nx * Ny : ℕ) : ℝ) * MB +
          ‖P‖ * Real.sqrt (2 * ((Nx * Ny : ℕ) : ℝ)) * MD) := by
  refine (dbcForcedRun_weightedGridNorm_le Nx Ny hc hcfl dt hPtP B_seq duD_seq f₀ m).trans ?_
  have hsum : ∑ k ∈ Finset.range m,
      (Matrix.weightedGridNorm P (forcingGrid Nx Ny cK cMu c dt (B_seq k)) +
        Matrix.weightedGridNorm P (bcShiftGrid Nx Ny cK cMu c (duD_seq k))) ≤
      (m : ℝ) * (|dt| * Real.sqrt ((Nx * Ny : ℕ) : ℝ) * MB +
        ‖P‖ * Real.sqrt (2 * ((Nx * Ny : ℕ) : ℝ)) * MD) := by
    calc ∑ k ∈ Finset.range m,
            (Matrix.weightedGridNorm P (forcingGrid Nx Ny cK cMu c dt (B_seq k)) +
              Matrix.weightedGridNorm P (bcShiftGrid Nx Ny cK cMu c (duD_seq k)))
        ≤ ∑ _k ∈ Finset.range m, (|dt| * Real.sqrt ((Nx * Ny : ℕ) : ℝ) * MB +
            ‖P‖ * Real.sqrt (2 * ((Nx * Ny : ℕ) : ℝ)) * MD) :=
          Finset.sum_le_sum fun k hk ↦ add_le_add
            (forcingGrid_weightedGridNorm_le_of_bound Nx Ny hc hcfl dt hPtP hMB
              (hB k (Finset.mem_range.mp hk)))
            (bcShiftGrid_weightedGridNorm_le_of_bound Nx Ny hc hcfl P hMD
              (hD k (Finset.mem_range.mp hk)))
      _ = (m : ℝ) * (|dt| * Real.sqrt ((Nx * Ny : ℕ) : ℝ) * MB +
          ‖P‖ * Real.sqrt (2 * ((Nx * Ny : ℕ) : ℝ)) * MD) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  linarith

/-- **Erratum #2 Counterexample**: on a CFL-stable `2 × 2` periodic D2Q4⁵ lattice
(`c = 5/2`, `cK = 11/10`, `cMu = 2/5`, `ω = 2`, `dt = 1/400`) with zero initial populations
`f₀ = 0` (`weightedGridNorm P f₀ = 0`) and bounded nonzero constant body force `b = dirSpaceX`
(`B = forcingVec b`), `weightedGridNorm P (periodicForcedRun ... 1) = 1/200 > 0`, refuting
`\eqref{eq:stab_forcing}`'s multiplicative bound `‖f‖_P(t) ≤ C ‖f‖_P(0)`. -/
theorem errata_forcing_multiplicative_counterexample :
    let cK : ℝ := 11 / 10
    let cMu : ℝ := 2 / 5
    let c : ℝ := 5 / 2
    let dt : ℝ := 1 / 400
    let B_seq : ℕ → (Fin 2 × Fin 2) → EuclideanSpace ℝ (Fin 5) :=
      fun _ _ ↦ forcingVec dirSpaceX
    0 < cK ∧ 0 < cMu ∧ 0 < c ∧ 0 < dt ∧
    2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c ∧
    (∀ k p, ‖B_seq k p‖ = 1) ∧
    (d2q4CollisionMatrix cK cMu c 2).IsPrestable ∧
    (∃ (P : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ) (lam : Fin 5 × VelDir → ℝ),
      IsUnit P ∧ P * d2q4CollisionMatrix cK cMu c 2 = -(Matrix.diagonal lam * P) ∧
        Pᵀ * P = d2q4Symmetrizer cK cMu c ∧ ∀ i, lam i = 0 ∨ lam i = 2) ∧
    ∀ (P : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ),
      Pᵀ * P = d2q4Symmetrizer cK cMu c →
        Matrix.weightedGridNorm P (0 : (Fin 2 × Fin 2) → EuclideanSpace ℝ (Fin 5 × VelDir)) = 0 ∧
        Matrix.weightedGridNorm P (periodicForcedRun 2 2 cK cMu c dt B_seq 0 1) = 1 / 200 ∧
        0 < Matrix.weightedGridNorm P (periodicForcedRun 2 2 cK cMu c dt B_seq 0 1) ∧
        ∀ C : ℝ, C * Matrix.weightedGridNorm P
            (0 : (Fin 2 × Fin 2) → EuclideanSpace ℝ (Fin 5 × VelDir)) <
          Matrix.weightedGridNorm P (periodicForcedRun 2 2 cK cMu c dt B_seq 0 1) := by
  dsimp only
  let cK : ℝ := 11 / 10
  let cMu : ℝ := 2 / 5
  let c : ℝ := 5 / 2
  let dt : ℝ := 1 / 400
  let B_seq : ℕ → (Fin 2 × Fin 2) → EuclideanSpace ℝ (Fin 5) :=
    fun _ _ ↦ forcingVec dirSpaceX
  have hcK : 0 < cK := by norm_num [cK]
  have hcMu : 0 < cMu := by norm_num [cMu]
  have hc : 0 < c := by norm_num [c]
  have hdt : 0 < dt := by norm_num [dt]
  have hcfl : 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c := by
    have hsq : (2 * Real.sqrt (cK ^ 2 + cMu ^ 2)) ^ 2 < c ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      norm_num [cK, cMu, c]
    nlinarith [Real.sqrt_nonneg (cK ^ 2 + cMu ^ 2)]
  have hBnorm : ∀ k p, ‖B_seq k p‖ = 1 := fun _ _ ↦ by
    have hsq : ‖forcingVec dirSpaceX‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
      simp [forcingVec_apply, dirSpaceX_apply]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
  refine ⟨hcK, hcMu, hc, hdt, hcfl, hBnorm,
    d2q4_isPrestable_of_cfl cK cMu 2 hc hcfl,
    d2q4_exists_prestability_weight cK cMu 2 hc hcfl, fun P hPtP ↦ ?_⟩
  have hzero :
      Matrix.weightedGridNorm P (0 : (Fin 2 × Fin 2) → EuclideanSpace ℝ (Fin 5 × VelDir)) = 0 :=
    Matrix.weightedGridNorm_zero P
  have hstep1 : periodicForcedRun 2 2 cK cMu c dt B_seq 0 1 =
      periodicStream 2 2 (forcingGrid 2 2 cK cMu c dt (B_seq 0)) := by
    rw [periodicForcedRun_succ, periodicForcedRun_zero, periodicElastoForcedStep_two_eq]
    have hhom0 : periodicElastoStep 2 2 cK cMu c 2 0 = 0 := by
      funext p; ext ⟨k, d⟩; simp [periodicElastoStep_apply]
    rw [hhom0, zero_add]
  have hk_psd : ∀ d : VelDir, (d2q4EquilBlock cK cMu c d)⁻¹.PosSemidef := fun d ↦
    ((forall_posDef_d2q4EquilBlock_iff cK cMu hc).mpr hcfl d).inv.posSemidef
  have hP_bd : Pᵀ * P = Matrix.blockDiagonal fun d ↦ (d2q4EquilBlock cK cMu c d)⁻¹ := by
    simpa only [d2q4Symmetrizer_def] using hPtP
  have hval : Matrix.weightedGridNorm P (periodicForcedRun 2 2 cK cMu c dt B_seq 0 1) =
      1 / 200 := by
    rw [hstep1, Matrix.weightedGridNorm_eq_of_streaming_equiv hP_bd hk_psd
      (periodicStreamEquiv 2 2) (fun _ ↦ rfl)
      (fStar := forcingGrid 2 2 cK cMu c dt (B_seq 0)) (fun ⟨p, d⟩ ↦ by simp),
      weightedGridNorm_forcingGrid 2 2 hc hcfl dt hPtP (B_seq 0)]
    have hsum4 : ∑ p : Fin 2 × Fin 2, ‖B_seq 0 p‖ ^ 2 = 4 := by simp_rw [hBnorm 0]; norm_num
    rw [hsum4, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), abs_of_pos hdt]
    norm_num [dt]
  refine ⟨hzero, hval, by rw [hval]; norm_num, fun C ↦ ?_⟩
  rw [hzero, hval]; norm_num

end MacroAndInhomogeneous

end Papers.arxiv_2408_01081.Elastodynamics

end
