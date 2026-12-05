module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abednego Orobosa Isere, "A Mathematical
   Model of The Effects of Strike On Nigerian Universities", arXiv:2409.02945 (v1),
   https://arxiv.org/abs/2409.02945v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2409_02945.Defs
public import Papers.arxiv_2409_02945.StabilityAnalysis
public import Papers.arxiv_2409_02945.WellPosednessAndEquilibrium

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Three-Compartment University Strike Model: Movement-Restricted Equilibrium, Errata, and Witnesses

Formalization of Section 2.3 (the movement-restricted single-system equilibrium, exact exponential
solution, and asymptotic convergence as `t → ∞`), together with formal counterexamples to the four
formula discrepancies in `arXiv:2409.02945v1` and concrete non-degenerate intended-domain witnesses
verifying joint satisfiability across all regimes.

## Main declarations

* `Papers.arxiv_2409_02945.movementRestrictedEquilibrium`,
  `Papers.arxiv_2409_02945.movementRestrictedEquilibrium_def`,
  `Papers.arxiv_2409_02945.movementRestrictedEquilibrium_apply`,
  `Papers.arxiv_2409_02945.movementRestricted_equilibrium_iff`,
  `Papers.arxiv_2409_02945.movementRestricted_locallyAsymptoticallyStable`: characterization and
  local asymptotic stability of the movement-restricted equilibrium `(Λ_f / d, 0, 0)`.
* `Papers.arxiv_2409_02945.movementRestrictedSol`,
  `Papers.arxiv_2409_02945.movementRestrictedSol_def`,
  `Papers.arxiv_2409_02945.movementRestrictedSol_zero`,
  `Papers.arxiv_2409_02945.movementRestrictedSol_hasDerivAt`,
  `Papers.arxiv_2409_02945.movementRestrictedSol_unique`,
  `Papers.arxiv_2409_02945.movementRestrictedSol_tendsto`,
  `Papers.arxiv_2409_02945.movementRestrictedTrajectory`,
  `Papers.arxiv_2409_02945.movementRestrictedTrajectory_def`,
  `Papers.arxiv_2409_02945.movementRestrictedTrajectory_apply`,
  `Papers.arxiv_2409_02945.movementRestrictedTrajectory_zero`,
  `Papers.arxiv_2409_02945.movementRestrictedTrajectory_hasDerivAt`,
  `Papers.arxiv_2409_02945.movementRestrictedTrajectory_tendsto`: closed-form exponential solution
  `U(t) = Λ / d + (U_i - Λ / d) * exp (-d * t)`, uniqueness, asymptotic limit `Λ / d`, and
  three-compartment embedding.
* `Papers.arxiv_2409_02945.erratum_displayedJacobian_counterexample`,
  `Papers.arxiv_2409_02945.erratum_eq7_charpoly_counterexample`,
  `Papers.arxiv_2409_02945.erratum_eq8_charpoly_counterexample`,
  `Papers.arxiv_2409_02945.erratum_movementRestrictedEq_counterexample`: counterexamples on
  genuine compartmental carriers satisfying all standing assumptions (`d > 0` and nonnegative
  rates) for the four formula discrepancies in Section 2.2 and Section 2.3.
* `Papers.arxiv_2409_02945.sampleGeneralRates`,
  `Papers.arxiv_2409_02945.sampleStrikeOnlyPrivateRates`,
  `Papers.arxiv_2409_02945.sampleStrikeSomeStateRates`,
  `Papers.arxiv_2409_02945.sampleMovementRestrictedRates`,
  `Papers.arxiv_2409_02945.intendedDomain_nonvacuity_witnesses`: non-degenerate intended-domain
  parameter configurations and joint satisfiability verification for all main theorems.

## Source correspondence

* Section 2.3 (Movement-restricted equilibrium `(Λ_f / d, 0, 0)`, Equations (9)--(11), and
  asymptotic limit `Λ / d`): `movementRestrictedEquilibrium`,
  `movementRestricted_equilibrium_iff`, `movementRestricted_locallyAsymptoticallyStable`,
  `movementRestrictedSol`, `movementRestrictedSol_hasDerivAt`, `movementRestrictedSol_unique`,
  `movementRestrictedSol_tendsto`, `movementRestrictedTrajectory_hasDerivAt`,
  `movementRestrictedTrajectory_tendsto`.

## Formalization Notes

* Counterexamples to the four compiled formula discrepancies in `arXiv:2409.02945v1` (Section 2.2
  displayed Jacobian off-diagonal sign, Section 2.2 Equation (7) characteristic polynomial and `a₂`,
  Section 2.2 Equation (8) coefficient `a₁ = 3 d - \lambda_p - \alpha_{sp}`, and Section 2.3
  prose equilibrium `(U_f / d, 0, 0)` vs `(Λ_f / d, 0, 0)`):
  `erratum_displayedJacobian_counterexample`, `erratum_eq7_charpoly_counterexample`,
  `erratum_eq8_charpoly_counterexample`, `erratum_movementRestrictedEq_counterexample`.
-/

@[expose] public section

open Filter Polynomial Topology
open scoped Matrix

namespace Papers.arxiv_2409_02945

/-! ## Section 2.3: Movement-Restricted Equilibrium and Explicit Exponential Solution -/

section MovementRestricted

/-- Movement-restricted equilibrium state `(Λ_f / d, 0, 0)` in `EuclideanSpace ℝ (Fin 3)` when
State and Private university compartments are absent and inter-compartment transfers vanish. -/
noncomputable def movementRestrictedEquilibrium (Λf d : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Λf / d, 0, 0]

/-- Defining equality for `movementRestrictedEquilibrium`. -/
theorem movementRestrictedEquilibrium_def (Λf d : ℝ) :
    movementRestrictedEquilibrium Λf d = WithLp.toLp 2 ![Λf / d, 0, 0] := rfl

/-- Coordinate evaluation of `movementRestrictedEquilibrium`. -/
@[simp, grind =]
theorem movementRestrictedEquilibrium_apply (Λf d : ℝ) (i : Fin 3) :
    movementRestrictedEquilibrium Λf d i = ![Λf / d, 0, 0] i := rfl

/-- In the movement-restricted regime (`r.IsMovementRestricted`) with positive natural death rate
`0 < d` and nonnegative graduation rates `0 ≤ λ_s, λ_p`, a state `uStar` is an equilibrium of
the three-compartment ODE if and only if `uStar = (Λ_f / d, 0, 0)`. -/
theorem movementRestricted_equilibrium_iff {r : CompartmentRates}
    (hr : r.IsMovementRestricted) (hd : 0 < r.deathRate)
    (hls : 0 ≤ r.graduationState) (hlp : 0 ≤ r.graduationPrivate)
    (uStar : EuclideanSpace ℝ (Fin 3)) :
    r.vectorField uStar = 0 ↔
      uStar = movementRestrictedEquilibrium r.admissionFederal r.deathRate := by
  rcases (r.isMovementRestricted_iff).mp hr with
    ⟨has, hap, hsf, hpf, hfs, hfp, hps, hsp, hlf⟩
  constructor
  · intro hu
    have h0 : r.vectorField uStar 0 = 0 := by rw [hu]; rfl
    have h1 : r.vectorField uStar 1 = 0 := by rw [hu]; rfl
    have h2 : r.vectorField uStar 2 = 0 := by rw [hu]; rfl
    rw [r.vectorField_apply, r.coordVectorField_zero, hsf, hpf, hfs, hfp, hlf] at h0
    rw [r.vectorField_apply, r.coordVectorField_one, has, hps, hfs, hsf, hsp] at h1
    rw [r.vectorField_apply, r.coordVectorField_two, hap, hsp, hfp, hps, hpf] at h2
    have hu0 : uStar 0 = r.admissionFederal / r.deathRate :=
      eq_div_of_mul_eq hd.ne' (by linear_combination -h0)
    have hds : r.deathRate + r.graduationState ≠ 0 := by linarith
    have hdp : r.deathRate + r.graduationPrivate ≠ 0 := by linarith
    have hu1 : uStar 1 = 0 := by
      have hmul : (r.deathRate + r.graduationState) * uStar 1 = 0 := by linear_combination -h1
      exact (mul_eq_zero.mp hmul).resolve_left hds
    have hu2 : uStar 2 = 0 := by
      have hmul : (r.deathRate + r.graduationPrivate) * uStar 2 = 0 := by linear_combination -h2
      exact (mul_eq_zero.mp hmul).resolve_left hdp
    ext i
    fin_cases i <;> simp [hu0, hu1, hu2]
  · rintro rfl
    ext i
    fin_cases i
    · simp [hsf, hpf, hfs, hfp, hlf, mul_div_cancel₀ _ hd.ne']
    · simp [has, hps, hfs, hsf, hsp]
    · simp [hap, hsp, hfp, hps, hpf]

/-- In the movement-restricted regime with `0 < d` and `0 ≤ λ_s, λ_p`, the equilibrium
`(Λ_f / d, 0, 0)` is locally asymptotically stable. -/
theorem movementRestricted_locallyAsymptoticallyStable {r : CompartmentRates}
    (hr : r.IsMovementRestricted) (hd : 0 < r.deathRate)
    (hls : 0 ≤ r.graduationState) (hlp : 0 ≤ r.graduationPrivate) :
    IsLocallyAsymptoticallyStable r.vectorField
      (movementRestrictedEquilibrium r.admissionFederal r.deathRate) := by
  rcases (r.isMovementRestricted_iff).mp hr with
    ⟨_, _, hsf, hpf, hfs, hfp, hps, hsp, hlf⟩
  have heq :
      r.vectorField (movementRestrictedEquilibrium r.admissionFederal r.deathRate) = 0 :=
    (movementRestricted_equilibrium_iff hr hd hls hlp
      (movementRestrictedEquilibrium r.admissionFederal r.deathRate)).mpr rfl
  have hjac : r.jacobianMatrix.IsHurwitzStable := by
    refine isHurwitzStable_fin_three_of_lowerTriangular ?_ ?_ ?_ ?_ ?_ ?_
    · simp [hsf]
    · simp [hpf]
    · simp [hps]
    · simp [hfs, hfp, hlf, hd]
    · simp [hsf, hsp]; linarith
    · simp [hps, hpf]; linarith
  exact isLocallyAsymptoticallyStable_of_jacobian_isHurwitzStable heq hjac

/-- Explicit closed-form solution `U(t) = Λ / d + (U_i - Λ / d) * exp (-d * t)` of the
movement-restricted single-system ODE `dU / dt = Λ - d * U` with `U(0) = U_i`. -/
noncomputable def movementRestrictedSol (Λ d Ui t : ℝ) : ℝ :=
  Λ / d + (Ui - Λ / d) * Real.exp (-d * t)

/-- Defining equality for `movementRestrictedSol`. -/
theorem movementRestrictedSol_def (Λ d Ui t : ℝ) :
    movementRestrictedSol Λ d Ui t = Λ / d + (Ui - Λ / d) * Real.exp (-d * t) := rfl

/-- Initial value `movementRestrictedSol Λ d Ui 0 = U_i`. -/
@[simp, grind =]
theorem movementRestrictedSol_zero (Λ d Ui : ℝ) :
    movementRestrictedSol Λ d Ui 0 = Ui := by
  simp [movementRestrictedSol]

/-- Derivative identity: for `d ≠ 0`, `U(t) = Λ / d + (U_i - Λ / d) * exp (-d * t)` solves
`dU / dt = Λ - d * U(t)` everywhere on `ℝ`. -/
theorem movementRestrictedSol_hasDerivAt {d : ℝ} (hd : d ≠ 0) (Λ Ui t : ℝ) :
    HasDerivAt (movementRestrictedSol Λ d Ui)
      (Λ - d * movementRestrictedSol Λ d Ui t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -d * s) (-d) t := by
    simpa using (hasDerivAt_id t).const_mul (-d)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-d * s)) (Real.exp (-d * t) * (-d)) t :=
    (Real.hasDerivAt_exp (-d * t)).comp t hlin
  have hfull :
      HasDerivAt (fun s : ℝ ↦ Λ / d + (Ui - Λ / d) * Real.exp (-d * s))
        (0 + (Ui - Λ / d) * (Real.exp (-d * t) * (-d))) t :=
    (hasDerivAt_const t (Λ / d)).add (hexp.const_mul (Ui - Λ / d))
  refine hfull.congr_deriv ?_
  dsimp only [movementRestrictedSol]
  have hmul : d * (Λ / d) = Λ := mul_div_cancel₀ Λ hd
  linear_combination hmul

/-- Global uniqueness: for `d ≠ 0`, any differentiable function `U : ℝ → ℝ` solving
`dU / dt = Λ - d * U(t)` with `U(0) = U_i` equals `movementRestrictedSol Λ d Ui`. -/
theorem movementRestrictedSol_unique {d : ℝ} (hd : d ≠ 0) {Λ Ui : ℝ} {U : ℝ → ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt U (Λ - d * U t) t) (h0 : U 0 = Ui) (t : ℝ) :
    U t = movementRestrictedSol Λ d Ui t := by
  have hsub_deriv : ∀ s : ℝ, HasDerivAt (fun τ ↦ U τ - Λ / d) (-d * (U s - Λ / d)) s := by
    intro s
    refine ((hderiv s).sub_const (Λ / d)).congr_deriv ?_
    have hmul : d * (Λ / d) = Λ := mul_div_cancel₀ Λ hd
    linear_combination -hmul
  have hsub := malthusianSol_unique (P := fun τ ↦ U τ - Λ / d) (P₀ := Ui - Λ / d) (r := -d)
    (by simp [h0]) hsub_deriv t
  rw [malthusianSol_def] at hsub
  rw [movementRestrictedSol_def]
  linarith

/-- Asymptotic convergence: for `0 < d`, `movementRestrictedSol Λ d Ui t → Λ / d` as `t → ∞`. -/
theorem movementRestrictedSol_tendsto {d : ℝ} (hd : 0 < d) (Λ Ui : ℝ) :
    Tendsto (movementRestrictedSol Λ d Ui) atTop (𝓝 (Λ / d)) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-d * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hd))
  have hmul : Tendsto (fun t : ℝ ↦ Λ / d + (Ui - Λ / d) * Real.exp (-d * t))
      atTop (𝓝 (Λ / d + (Ui - Λ / d) * 0)) :=
    tendsto_const_nhds.add (hexp.const_mul (Ui - Λ / d))
  change Tendsto (fun t : ℝ ↦ Λ / d + (Ui - Λ / d) * Real.exp (-d * t)) atTop (𝓝 (Λ / d))
  simpa only [mul_zero, add_zero] using hmul

/-- Three-compartment embedding `t ↦ (movementRestrictedSol Λ_f d U_i t, 0, 0)` in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def movementRestrictedTrajectory (Λf d Ui t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![movementRestrictedSol Λf d Ui t, 0, 0]

/-- Defining equality for `movementRestrictedTrajectory`. -/
theorem movementRestrictedTrajectory_def (Λf d Ui t : ℝ) :
    movementRestrictedTrajectory Λf d Ui t =
      WithLp.toLp 2 ![movementRestrictedSol Λf d Ui t, 0, 0] := rfl

/-- Coordinate evaluation of `movementRestrictedTrajectory`. -/
@[simp, grind =]
theorem movementRestrictedTrajectory_apply (Λf d Ui t : ℝ) (i : Fin 3) :
    movementRestrictedTrajectory Λf d Ui t i = ![movementRestrictedSol Λf d Ui t, 0, 0] i := rfl

/-- At `t = 0`, `movementRestrictedTrajectory` equals `CompartmentRates.initialState Ui =
(U_i, 0, 0)`. -/
@[simp, grind =]
theorem movementRestrictedTrajectory_zero (Λf d Ui : ℝ) :
    movementRestrictedTrajectory Λf d Ui 0 = CompartmentRates.initialState Ui := by
  ext i
  fin_cases i <;> simp

/-- In the movement-restricted regime (`r.IsMovementRestricted`) with `d ≠ 0`,
`movementRestrictedTrajectory r.admissionFederal r.deathRate Ui` solves the full three-compartment
ODE system `u' = r.vectorField u` everywhere on `ℝ`. -/
theorem movementRestrictedTrajectory_hasDerivAt {r : CompartmentRates}
    (hr : r.IsMovementRestricted) (hd : r.deathRate ≠ 0) (Ui t : ℝ) :
    HasDerivAt (movementRestrictedTrajectory r.admissionFederal r.deathRate Ui)
      (r.vectorField (movementRestrictedTrajectory r.admissionFederal r.deathRate Ui t)) t := by
  rcases (r.isMovementRestricted_iff).mp hr with
    ⟨has, hap, hsf, hpf, hfs, hfp, hps, hsp, hlf⟩
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have htraj_eq :
      movementRestrictedTrajectory r.admissionFederal r.deathRate Ui =
        fun s : ℝ ↦ movementRestrictedSol r.admissionFederal r.deathRate Ui s • e₀ := by
    ext s i
    fin_cases i <;> simp [e₀]
  have hsmul :
      HasDerivAt (fun s : ℝ ↦ movementRestrictedSol r.admissionFederal r.deathRate Ui s • e₀)
        ((r.admissionFederal -
          r.deathRate * movementRestrictedSol r.admissionFederal r.deathRate Ui t) • e₀) t :=
    (movementRestrictedSol_hasDerivAt hd r.admissionFederal Ui t).smul_const e₀
  rw [htraj_eq]
  refine hsmul.congr_deriv ?_
  ext i
  fin_cases i
  · simp [e₀, hsf, hpf, hfs, hfp, hlf]
  · simp [e₀, has, hps, hfs, hsf, hsp]
  · simp [e₀, hap, hsp, hfp, hps, hpf]

/-- For `0 < d`, `movementRestrictedTrajectory Λ_f d U_i t` converges in `EuclideanSpace ℝ (Fin 3)`
to `movementRestrictedEquilibrium Λ_f d = (Λ_f / d, 0, 0)` as `t → ∞`. -/
theorem movementRestrictedTrajectory_tendsto {d : ℝ} (hd : 0 < d) (Λf Ui : ℝ) :
    Tendsto (movementRestrictedTrajectory Λf d Ui) atTop
      (𝓝 (movementRestrictedEquilibrium Λf d)) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have htraj_eq :
      movementRestrictedTrajectory Λf d Ui =
        fun s : ℝ ↦ movementRestrictedSol Λf d Ui s • e₀ := by
    ext s i
    fin_cases i <;> simp [e₀]
  have heq_eq : movementRestrictedEquilibrium Λf d = (Λf / d) • e₀ := by
    ext i
    fin_cases i <;> simp [e₀]
  rw [htraj_eq, heq_eq]
  exact (movementRestrictedSol_tendsto hd Λf Ui).smul_const e₀

end MovementRestricted

/-! ## Formal Counterexamples to Compiled-Source Formula Discrepancies -/

section ErrataCounterexamples

/-- Counterexample parameters with `0 < d` and positive private-to-public transfer rates
`α_{pf} = 1`, `α_{ps} = 1` used to exhibit the Section 2.2 displayed Jacobian sign discrepancy. -/
def erratumJacobianRates : CompartmentRates where
  admissionFederal := 0
  admissionState := 0
  admissionPrivate := 0
  transferStateToFederal := 0
  transferPrivateToFederal := 1
  transferFederalToState := 0
  transferFederalToPrivate := 0
  transferPrivateToState := 1
  transferStateToPrivate := 0
  deathRate := 1
  graduationFederal := 0
  graduationState := 0
  graduationPrivate := 0

/-- `erratumJacobianRates` satisfies all standing compartmental assumptions (`0 < d` and
nonnegative rates). -/
theorem erratumJacobianRates_posDeathNonnegRates :
    erratumJacobianRates.PosDeathNonnegRates := by
  rw [CompartmentRates.posDeathNonnegRates_iff]
  norm_num [erratumJacobianRates]

/-- **Erratum 1 counterexample (Section 2.2 displayed Jacobian sign)**: for
`erratumJacobianRates` (`d = 1 > 0`, `α_{pf} = 1`, `α_{ps} = 1`), the true Fréchet derivative of
`vectorField` at `0` maps the third basis vector `e₂` to `(1, 1, -3)` (so its Federal and State
entries are `+1`), whereas `displayedJacobianMatrix` has `-1` in entries `(0, 2)` and `(1, 2)`. -/
theorem erratum_displayedJacobian_counterexample :
    erratumJacobianRates.PosDeathNonnegRates ∧
    (fderiv ℝ erratumJacobianRates.vectorField 0 (WithLp.toLp 2 ![0, 0, 1]) 0 ≠
      erratumJacobianRates.displayedJacobianMatrix 0 2) ∧
    (fderiv ℝ erratumJacobianRates.vectorField 0 (WithLp.toLp 2 ![0, 0, 1]) 1 ≠
      erratumJacobianRates.displayedJacobianMatrix 1 2) := by
  have hf : fderiv ℝ erratumJacobianRates.vectorField 0 = erratumJacobianRates.jacobianCLM :=
    (erratumJacobianRates.hasFDerivAt_vectorField 0).fderiv
  refine ⟨erratumJacobianRates_posDeathNonnegRates, ?_, ?_⟩
  · rw [hf]
    simp [erratumJacobianRates, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  · rw [hf]
    simp [erratumJacobianRates, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num

/-- Counterexample parameters with `0 < d` and `α_{fs} = 1`, `λ_p = 1` used to exhibit the
Section 2.2 Equation (7) characteristic polynomial discrepancy. -/
def erratumEq7Rates : CompartmentRates where
  admissionFederal := 0
  admissionState := 0
  admissionPrivate := 0
  transferStateToFederal := 0
  transferPrivateToFederal := 0
  transferFederalToState := 1
  transferFederalToPrivate := 0
  transferPrivateToState := 0
  transferStateToPrivate := 0
  deathRate := 1
  graduationFederal := 0
  graduationState := 0
  graduationPrivate := 1

/-- `erratumEq7Rates` satisfies all standing compartmental assumptions (`0 < d` and
nonnegative rates). -/
theorem erratumEq7Rates_posDeathNonnegRates :
    erratumEq7Rates.PosDeathNonnegRates := by
  rw [CompartmentRates.posDeathNonnegRates_iff]
  norm_num [erratumEq7Rates]

/-- **Erratum 2 counterexample (Section 2.2 Equation (7) characteristic polynomial)**: for
`erratumEq7Rates` (`d = 1`, `α_{fs} = 1`, `λ_p = 1`, other rates `0`), `μ = -2` is a true root
of `(regime2MatrixJ0 erratumEq7Rates).charpoly`, yet both the literal printed Equation (7)
`μ^3 - a₁ * μ^2 - a₁ * μ + a₃` and the variant using the printed `a₂` (with `-α_{fs} λ_p -
α_{fs} λ_p` in place of `-2 d α_{fs} - α_{fs} λ_p`) are nonzero at `μ = -2`. -/
theorem erratum_eq7_charpoly_counterexample :
    erratumEq7Rates.PosDeathNonnegRates ∧
    let r := erratumEq7Rates
    let d := r.deathRate
    let afs := r.transferFederalToState
    let asp := r.transferStateToPrivate
    let ls := r.graduationState
    let lp := r.graduationPrivate
    let a₁ := -3 * d - lp - asp - ls - afs
    let a₂Printed := -3 * d ^ 2 - 2 * d * asp - 2 * d * lp - 2 * d * ls - afs * asp -
      afs * lp - afs * lp - afs * ls - asp * lp - lp * ls
    let a₃ := (d + lp) * (d + asp + ls) * (d + afs)
    let μ : ℝ := -2
    aeval (μ : ℂ) (regime2MatrixJ0 r).charpoly = 0 ∧
    μ ^ 3 - a₁ * μ ^ 2 - a₁ * μ + a₃ ≠ 0 ∧
    μ ^ 3 - a₁ * μ ^ 2 - a₂Printed * μ + a₃ ≠ 0 := by
  refine ⟨erratumEq7Rates_posDeathNonnegRates, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [eigenvalues_regime2MatrixJ0]
    right; right
    norm_num [erratumEq7Rates]
  · norm_num [erratumEq7Rates]
  · norm_num [erratumEq7Rates]

/-- Counterexample parameters with `0 < d` and `λ_p = 1`, `α_{sp} = 1` used to exhibit the
Section 2.2 Equation (8) coefficient `a₁` sign discrepancy. -/
def erratumEq8Rates : CompartmentRates where
  admissionFederal := 0
  admissionState := 0
  admissionPrivate := 0
  transferStateToFederal := 0
  transferPrivateToFederal := 0
  transferFederalToState := 0
  transferFederalToPrivate := 0
  transferPrivateToState := 0
  transferStateToPrivate := 1
  deathRate := 1
  graduationFederal := 0
  graduationState := 0
  graduationPrivate := 1

/-- `erratumEq8Rates` satisfies all standing compartmental assumptions (`0 < d` and
nonnegative rates). -/
theorem erratumEq8Rates_posDeathNonnegRates :
    erratumEq8Rates.PosDeathNonnegRates := by
  rw [CompartmentRates.posDeathNonnegRates_iff]
  norm_num [erratumEq8Rates]

/-- **Erratum 3 counterexample (Section 2.2 Equation (8) coefficient `a₁`)**: for
`erratumEq8Rates` (`d = 1`, `λ_p = 1`, `α_{sp} = 1`, other rates `0`), `μ = -1` is a true root
of `(regime3MatrixJp erratumEq8Rates).charpoly`, yet Equation (8) evaluated with the printed
`a₁ = 3 * d - λ_p - α_{sp}` gives `μ^3 - a₁ * μ^2 - a₂ * μ + a₃ * d ≠ 0`. -/
theorem erratum_eq8_charpoly_counterexample :
    erratumEq8Rates.PosDeathNonnegRates ∧
    let r := erratumEq8Rates
    let d := r.deathRate
    let asp := r.transferStateToPrivate
    let lp := r.graduationPrivate
    let a₁Printed := 3 * d - lp - asp
    let a₂ := -3 * d ^ 2 - 2 * d * asp - 2 * d * lp - asp * lp
    let a₃ := (d + lp) * (d + asp)
    let μ : ℝ := -1
    aeval (μ : ℂ) (regime3MatrixJp r).charpoly = 0 ∧
    μ ^ 3 - a₁Printed * μ ^ 2 - a₂ * μ + a₃ * d ≠ 0 := by
  refine ⟨erratumEq8Rates_posDeathNonnegRates, ?_⟩
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [eigenvalues_regime3MatrixJp]
    left
    norm_num [erratumEq8Rates]
  · norm_num [erratumEq8Rates]

/-- **Erratum 4 counterexample (Section 2.3 movement-restricted equilibrium)**: for `Λ_f = 2 > 0`,
`d = 1 > 0` in the movement-restricted regime and `U_f = 1 > 0`, the point `(U_f / d, 0, 0) =
(1, 0, 0)` printed in Section 2.3 is not an equilibrium (`vectorField ≠ 0`), whereas
`movementRestrictedEquilibrium Λ_f d = (2, 0, 0)` is the unique equilibrium. -/
theorem erratum_movementRestrictedEq_counterexample :
    let r : CompartmentRates :=
      { admissionFederal := 2
        admissionState := 0
        admissionPrivate := 0
        transferStateToFederal := 0
        transferPrivateToFederal := 0
        transferFederalToState := 0
        transferFederalToPrivate := 0
        transferPrivateToState := 0
        transferStateToPrivate := 0
        deathRate := 1
        graduationFederal := 0
        graduationState := 0
        graduationPrivate := 0 }
    let uf : ℝ := 1
    r.PosDeathNonnegRates ∧
    r.IsMovementRestricted ∧
    r.vectorField (WithLp.toLp 2 ![uf / r.deathRate, 0, 0]) ≠ 0 ∧
    r.vectorField (movementRestrictedEquilibrium r.admissionFederal r.deathRate) = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [CompartmentRates.posDeathNonnegRates_iff]; norm_num
  · rw [CompartmentRates.isMovementRestricted_iff]; norm_num
  · intro h
    have h0 :
        ({ admissionFederal := 2
           admissionState := 0
           admissionPrivate := 0
           transferStateToFederal := 0
           transferPrivateToFederal := 0
           transferFederalToState := 0
           transferFederalToPrivate := 0
           transferPrivateToState := 0
           transferStateToPrivate := 0
           deathRate := 1
           graduationFederal := 0
           graduationState := 0
           graduationPrivate := 0 } : CompartmentRates).vectorField
          (WithLp.toLp 2 ![1 / 1, 0, 0]) 0 = 0 := by
      rw [h]; rfl
    norm_num at h0
  · ext i
    fin_cases i <;> simp

end ErrataCounterexamples

/-! ## Concrete Non-Degenerate Intended-Domain Witnesses -/

section IntendedDomainWitnesses

/-- Non-degenerate coupled three-compartment parameter configuration with strictly positive
admissions `(100, 60, 40)`, active bidirectional transfers, natural death rate `1 / 10`, and
positive graduation rates `(1 / 4, 1 / 4, 1 / 4)`. -/
noncomputable def sampleGeneralRates : CompartmentRates where
  admissionFederal := 100
  admissionState := 60
  admissionPrivate := 40
  transferStateToFederal := 1 / 20
  transferPrivateToFederal := 1 / 50
  transferFederalToState := 1 / 10
  transferFederalToPrivate := 1 / 10
  transferPrivateToState := 1 / 50
  transferStateToPrivate := 1 / 20
  deathRate := 1 / 10
  graduationFederal := 1 / 4
  graduationState := 1 / 4
  graduationPrivate := 1 / 4

/-- Non-degenerate strike parameter configuration where both Federal and State universities are on
strike and only Private universities remain in session (`Λ_f = 100, Λ_s = 50, Λ_p = 80`,
`α_{fp} = 3 / 10`, `α_{sp} = 1 / 5`, `d = 1 / 20`, `λ_p = 1 / 4`). -/
noncomputable def sampleStrikeOnlyPrivateRates : CompartmentRates where
  admissionFederal := 100
  admissionState := 50
  admissionPrivate := 80
  transferStateToFederal := 0
  transferPrivateToFederal := 0
  transferFederalToState := 0
  transferFederalToPrivate := 3 / 10
  transferPrivateToState := 0
  transferStateToPrivate := 1 / 5
  deathRate := 1 / 20
  graduationFederal := 0
  graduationState := 0
  graduationPrivate := 1 / 4

/-- Non-degenerate strike parameter configuration where State universities are partially or fully
in session alongside Private universities (`Λ_f = 100, Λ_s = 60, Λ_p = 50`, `α_{fs} = 1 / 10`,
`α_{fp} = 1 / 5`, `α_{sp} = 1 / 10`, `d = 1 / 20`, `λ_s = 1 / 5`, `λ_p = 1 / 4`). -/
noncomputable def sampleStrikeSomeStateRates : CompartmentRates where
  admissionFederal := 100
  admissionState := 60
  admissionPrivate := 50
  transferStateToFederal := 0
  transferPrivateToFederal := 0
  transferFederalToState := 1 / 10
  transferFederalToPrivate := 1 / 5
  transferPrivateToState := 0
  transferStateToPrivate := 1 / 10
  deathRate := 1 / 20
  graduationFederal := 0
  graduationState := 1 / 5
  graduationPrivate := 1 / 4

/-- Non-degenerate movement-restricted parameter configuration (`Λ_f = 100`, `d = 1 / 20`). -/
noncomputable def sampleMovementRestrictedRates : CompartmentRates where
  admissionFederal := 100
  admissionState := 0
  admissionPrivate := 0
  transferStateToFederal := 0
  transferPrivateToFederal := 0
  transferFederalToState := 0
  transferFederalToPrivate := 0
  transferPrivateToState := 0
  transferStateToPrivate := 0
  deathRate := 1 / 20
  graduationFederal := 0
  graduationState := 0
  graduationPrivate := 0

/-- Joint non-vacuity verification across all operational regimes on non-degenerate intended-domain
parameter sets: confirms strictly positive death rate, nonnegative rates, existence and global/local
asymptotic stability of non-trivial equilibria across general coupled dynamics,
partial-state-session strike dynamics, private-only-session strike dynamics (with strictly positive
student populations in all three compartments), and movement-restricted convergence to `(2000, 0,
0)`. -/
theorem intendedDomain_nonvacuity_witnesses :
    (∃ hr : sampleGeneralRates.PosDeathNonnegRates,
      IsGloballyAsymptoticallyStable sampleGeneralRates.vectorField
        (sampleGeneralRates.equilibriumPoint hr) ∧
      sampleGeneralRates.equilibriumPoint hr ∈ ODE.nonnegOrthant (Fin 3)) ∧
    (∃ hr : sampleStrikeSomeStateRates.PosDeathNonnegRates,
      sampleStrikeSomeStateRates.IsAllStateAndPrivateInSession ∧
      sampleStrikeSomeStateRates.IsSomeStatePartiallyInSession ∧
      IsLocallyAsymptoticallyStable sampleStrikeSomeStateRates.vectorField
        (sampleStrikeSomeStateRates.equilibriumPoint hr)) ∧
    (∃ hr : sampleStrikeOnlyPrivateRates.PosDeathNonnegRates,
      sampleStrikeOnlyPrivateRates.IsOnlyPrivateInSession ∧
      IsLocallyAsymptoticallyStable sampleStrikeOnlyPrivateRates.vectorField
        (sampleStrikeOnlyPrivateRates.equilibriumPoint hr) ∧
      0 < sampleStrikeOnlyPrivateRates.equilibriumPoint hr 0 ∧
      0 < sampleStrikeOnlyPrivateRates.equilibriumPoint hr 1 ∧
      0 < sampleStrikeOnlyPrivateRates.equilibriumPoint hr 2) ∧
    (sampleMovementRestrictedRates.PosDeathNonnegRates ∧
      sampleMovementRestrictedRates.IsMovementRestricted ∧
      IsLocallyAsymptoticallyStable sampleMovementRestrictedRates.vectorField
        (movementRestrictedEquilibrium 100 (1 / 20)) ∧
      Tendsto (movementRestrictedTrajectory 100 (1 / 20) 500) atTop
        (𝓝 (movementRestrictedEquilibrium 100 (1 / 20)))) := by
  have hgen : sampleGeneralRates.PosDeathNonnegRates := by
    rw [CompartmentRates.posDeathNonnegRates_iff]; norm_num [sampleGeneralRates]
  have hsome : sampleStrikeSomeStateRates.PosDeathNonnegRates := by
    rw [CompartmentRates.posDeathNonnegRates_iff]; norm_num [sampleStrikeSomeStateRates]
  have hpriv : sampleStrikeOnlyPrivateRates.PosDeathNonnegRates := by
    rw [CompartmentRates.posDeathNonnegRates_iff]; norm_num [sampleStrikeOnlyPrivateRates]
  have hmov : sampleMovementRestrictedRates.PosDeathNonnegRates := by
    rw [CompartmentRates.posDeathNonnegRates_iff]; norm_num [sampleMovementRestrictedRates]
  have hmov_reg : sampleMovementRestrictedRates.IsMovementRestricted := by
    rw [CompartmentRates.isMovementRestricted_iff]; norm_num [sampleMovementRestrictedRates]
  refine ⟨⟨hgen, sampleGeneralRates.isGloballyAsymptoticallyStable_equilibrium hgen,
      sampleGeneralRates.equilibriumPoint_mem_nonnegOrthant hgen⟩,
    ⟨hsome, ?_, ?_, ?_⟩,
    ⟨hpriv, ?_, ?_, ?_⟩,
    ⟨hmov, hmov_reg, ?_, movementRestrictedTrajectory_tendsto (by norm_num) 100 500⟩⟩
  · rw [CompartmentRates.isAllStateAndPrivateInSession_iff]; norm_num [sampleStrikeSomeStateRates]
  · rw [CompartmentRates.isSomeStatePartiallyInSession_iff]; norm_num [sampleStrikeSomeStateRates]
  · exact theorem_2_2_someStatePartiallyInSession_posGrad_stable
      (by rw [CompartmentRates.isSomeStatePartiallyInSession_iff]
          norm_num [sampleStrikeSomeStateRates])
      (by norm_num [sampleStrikeSomeStateRates])
      (by norm_num [sampleStrikeSomeStateRates])
      (by norm_num [sampleStrikeSomeStateRates])
      (by norm_num [sampleStrikeSomeStateRates])
      (by norm_num [sampleStrikeSomeStateRates])
      (by norm_num [sampleStrikeSomeStateRates])
      (sampleStrikeSomeStateRates.vectorField_equilibriumPoint hsome)
  · rw [CompartmentRates.isOnlyPrivateInSession_iff]; norm_num [sampleStrikeOnlyPrivateRates]
  · exact theorem_2_3_onlyPrivateInSession_stable
      (by rw [CompartmentRates.isOnlyPrivateInSession_iff]
          norm_num [sampleStrikeOnlyPrivateRates])
      (by norm_num [sampleStrikeOnlyPrivateRates])
      (by norm_num [sampleStrikeOnlyPrivateRates])
      (by norm_num [sampleStrikeOnlyPrivateRates])
      (by norm_num [sampleStrikeOnlyPrivateRates])
      (sampleStrikeOnlyPrivateRates.vectorField_equilibriumPoint hpriv)
  · obtain ⟨hu0, hu1, hu2⟩ := equilibrium_onlyPrivateInSession_eq
      (by rw [CompartmentRates.isOnlyPrivateInSession_iff]
          norm_num [sampleStrikeOnlyPrivateRates])
      (by norm_num [sampleStrikeOnlyPrivateRates])
      (by norm_num [sampleStrikeOnlyPrivateRates])
      (by norm_num [sampleStrikeOnlyPrivateRates])
      (by norm_num [sampleStrikeOnlyPrivateRates])
      (sampleStrikeOnlyPrivateRates.vectorField_equilibriumPoint hpriv)
    rw [hu0, hu1, hu2]
    norm_num [sampleStrikeOnlyPrivateRates]
  · simpa [sampleMovementRestrictedRates] using
      movementRestricted_locallyAsymptoticallyStable hmov_reg
        (by norm_num [sampleMovementRestrictedRates])
        (by norm_num [sampleMovementRestrictedRates])
        (by norm_num [sampleMovementRestrictedRates])

end IntendedDomainWitnesses

end Papers.arxiv_2409_02945
