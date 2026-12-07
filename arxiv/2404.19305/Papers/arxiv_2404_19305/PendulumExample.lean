module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "Species of structure
   and physical dimensions", arXiv:2404.19305 (v3), https://arxiv.org/abs/2404.19305v3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19305.BuckinghamPi
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Plane Mathematical Pendulum via Buckingham's Π-Theorem

This module formalizes the plane mathematical pendulum example from Section 3.2 (`sec:BPT`, lines
808–856) of Schmidt's *Species of structure and physical dimensions* (`SSPDRevision.tex`,
`arXiv:2404.19305v3`) under standard Lean axioms, covering both small oscillations and
finite-amplitude oscillations via `TauCeti.Real.legendreK` on genuine dimensional quantity spaces
`QPlus`.

## Main declarations

* `Papers.arxiv_2404_19305.pendulumMatrix`, `Papers.arxiv_2404_19305.pendulumKerBasis`, and
  `Papers.arxiv_2404_19305.pendulumPiGroup`: `2 × 3` dimensional matrix for `(ℓ, g, ω)` over
  `(ℒ, 𝒯)`, its one-dimensional kernel basis `(1, -1, 2)`, and the dimensionless group
  `Π₁ = (ℓ / g) ω²`.
* `Papers.arxiv_2404_19305.pendulumSmallFreq`, `Papers.arxiv_2404_19305.pendulumDimLaw`,
  `Papers.arxiv_2404_19305.pendulum_small_osc_iff`, and
  `Papers.arxiv_2404_19305.pendulum_small_osc_dimensional_iff`: unit-independent dimensional
  small-oscillation frequency `ω = √(g / ℓ)`, dilation invariance, and reduction to
  `Π₁ - 1 = 0`.
* `Papers.arxiv_2404_19305.pendulumAmpMatrix`,
  `Papers.arxiv_2404_19305.pendulumAmpKerBasis`, and
  `Papers.arxiv_2404_19305.pendulumAmpPiGroup`: `2 × 4` dimensional matrix for `(ℓ, g, ω, θ₀)`,
  its two-dimensional kernel basis, and the two-element group `(Π₁ = (ℓ/g)ω², Π₂ = θ₀)`.
* `Papers.arxiv_2404_19305.pendulumAmpDomain`, `Papers.arxiv_2404_19305.pendulumAmpFreq`,
  `Papers.arxiv_2404_19305.pendulumAmpDimLaw`,
  `Papers.arxiv_2404_19305.pendulumExactLaw`,
  `Papers.arxiv_2404_19305.pendulum_exact_osc_iff`,
  `Papers.arxiv_2404_19305.pendulum_exact_osc_dimensional_iff`,
  `Papers.arxiv_2404_19305.pendulum_exact_limit_zero`, and
  `Papers.arxiv_2404_19305.tendsto_pendulum_exact_zero`: dilation-invariant amplitude domain
  `0 < θ₀ < π`, unit-independent exact frequency `ω = √(g / ℓ) · (π / 2) / K(sin(θ₀ / 2))`,
  and zero-amplitude limit.
* `Papers.arxiv_2404_19305.pendulum_small_osc_witness` and
  `Papers.arxiv_2404_19305.pendulum_exact_osc_witness`: non-vacuous dimensional witnesses.

## Source correspondence

* `SSPDRevision.tex` (`arXiv:2404.19305v3`), Section 3.2 `sec:BPT` (lines 808–856): equations
  `defA`, `PigroupEx`, `omegasqrt`, and `omegaexact`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_19305

universe u

open Module Matrix FiniteDimensional

private lemma rayRatio_eq_div_of_eq_smul {W : Type*} [AddCommGroup W] [Module ℝ W]
    {Q : Set W} (hQ : IsOneDimPosRay Q) {w₂ w₂' : W} (hw₂ : w₂ ∈ Q) (hw₂' : w₂' ∈ Q)
    {c : ℝ} (hc : 0 < c) (heq : w₂' = c • w₂) (q : W) :
    rayRatio hQ hw₂' q = rayRatio hQ hw₂ q / c := by
  subst heq
  exact rayRatio_smul_base hQ hw₂ hc q

private lemma derivedProdMap_change_units {L : ℕ} {R : Fin 2 → Type u}
    [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)}
    (hP : ∀ i, IsOneDimPosRay (P i)) (A : Matrix (Fin 2) (Fin L) ℤ) (u u' : RPlus P)
    (ℓ : Fin L) :
    (derivedProdMap hP A u' ℓ).1 =
      (rayRatio (hP 0) (u 0).2 (u' 0).1 ^ A 0 ℓ *
        rayRatio (hP 1) (u 1).2 (u' 1).1 ^ A 1 ℓ) •
        (derivedProdMap hP A u ℓ).1 := by
  let c : Fin 2 → ℝ := fun i ↦ rayRatio (hP i) (u i).2 (u' i).1
  have hc0 : ∀ i, c i ≠ 0 := fun i ↦ (rayRatio_pos (hP i) (u' i).2 (u i).2).ne'
  have hu' : (fun i ↦ (u' i).1) = fun i ↦ c i • (u i).1 :=
    funext fun i ↦ (rayRatio_smul_right (hP i) (u i).2 (u' i).1).symm
  have hdm :
      derivedMonomial (fun i ↦ (hP i).finrank_eq_one) (fun i ↦ (u' i).1)
          (fun i ↦ (hP i).ne_zero_of_mem (u' i).2) (fun i ↦ A i ℓ) =
        derivedMonomial (fun i ↦ (hP i).finrank_eq_one) (fun i ↦ c i • (u i).1)
          (fun i ↦ smul_ne_zero (hc0 i) ((hP i).ne_zero_of_mem (u i).2))
          (fun i ↦ A i ℓ) := by
    congr 1
  rw [derivedProdMap_apply, derivedProdMap_apply, hdm,
    derivedMonomial_smul (fun i ↦ (hP i).finrank_eq_one) (fun i ↦ (u i).1)
      (fun i ↦ (hP i).ne_zero_of_mem (u i).2) hc0 (fun i ↦ A i ℓ),
    Fin.prod_univ_two]

/-! ### Small-oscillation plane pendulum (`defA`, `PigroupEx`, `omegasqrt`) -/

/-- Dimensional matrix `A` (`defA`) for `(ℓ, g, ω)` over fundamental quantities `(ℒ, 𝒯)`. -/
def pendulumMatrix : Matrix (Fin 2) (Fin 3) ℤ := Matrix.of fun
  | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => -2 | 1, 2 => -1

/-- Integer kernel generator `(1, -1, 2)` for `pendulumMatrix`. -/
def pendulumKerVec : Fin 1 → Fin 3 → ℤ := fun _ j ↦ match j with
  | 0 => 1 | 1 => -1 | 2 => 2

theorem pendulumMatrix_mul_kerVec (k : Fin 1) (i : Fin 2) :
    ∑ ℓ : Fin 3, pendulumMatrix i ℓ * pendulumKerVec k ℓ = 0 := by
  fin_cases k; fin_cases i <;> decide

theorem finrank_ker_pendulumMatrix :
    Module.finrank ℝ (LinearMap.ker (realMatrix pendulumMatrix).mulVecLin) = 1 := by
  have hcol : LinearMap.range (realMatrix pendulumMatrix).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr fun y ↦ ⟨fun | 0 => y 0 | 1 => 0 | 2 => -(y 1), by
      ext i; fin_cases i <;> simp [pendulumMatrix, mulVec, dotProduct, Fin.sum_univ_three]⟩
  have hrn := rank_nullity_realMatrix pendulumMatrix
  rw [hcol, finrank_top, Module.finrank_fin_fun] at hrn; omega

/-- Basis of `ker (realMatrix pendulumMatrix).mulVecLin` given by `(1, -1, 2)`. -/
noncomputable def pendulumKerBasis :
    Basis (Fin 1) ℝ (LinearMap.ker (realMatrix pendulumMatrix).mulVecLin) :=
  let v : Fin 1 → LinearMap.ker (realMatrix pendulumMatrix).mulVecLin := fun k ↦
    ⟨fun ℓ ↦ (pendulumKerVec k ℓ : ℝ), by
      ext i; simp only [mulVecLin_apply, mulVec, dotProduct, Pi.zero_apply]
      simpa [map_apply, Int.coe_castRingHom] using
        congrArg (Int.cast (R := ℝ)) (pendulumMatrix_mul_kerVec k i)⟩
  basisOfLinearIndependentOfCardEqFinrank' v
    (Fintype.linearIndependent_iff.mpr fun g hg k ↦ by
      fin_cases k; simpa [v, pendulumKerVec] using congrFun (congrArg Subtype.val hg) 0)
    (by rw [Fintype.card_fin, finrank_ker_pendulumMatrix])

/-- Single dimensionless Π-group `Π₁ = (ℓ / g) ω²` (`PigroupEx`) for the plane pendulum. -/
noncomputable def pendulumPiGroup {R : Fin 2 → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} (hP : ∀ i, IsOneDimPosRay (P i))
    (Q : QPlus P pendulumMatrix) : PosReal :=
  piProd hP pendulumMatrix pendulumKerVec pendulumMatrix_mul_kerVec Q 0

theorem pendulumPiGroup_val {R : Fin 2 → Type u} [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)]
    {P : ∀ i, Set (R i)} (hP : ∀ i, IsOneDimPosRay (P i)) (u : RPlus P)
    (Q : QPlus P pendulumMatrix) :
    (pendulumPiGroup hP Q).1 =
      (rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ pendulumMatrix i 0))
          (derivedProdMap hP pendulumMatrix u 0).2 (Q 0).1 /
        rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ pendulumMatrix i 1))
          (derivedProdMap hP pendulumMatrix u 1).2 (Q 1).1) *
        (rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ pendulumMatrix i 2))
          (derivedProdMap hP pendulumMatrix u 2).2 (Q 2).1) ^ 2 := by
  unfold pendulumPiGroup
  rw [piProd_apply_eq_prod_rayRatio hP pendulumMatrix pendulumKerVec
    pendulumMatrix_mul_kerVec Q u 0, Fin.prod_univ_three]
  simp [pendulumKerVec, div_eq_mul_inv]

/-- Small-oscillation angular frequency relation `ω = √(g / ℓ) ↔ (ℓ / g) ω² - 1 = 0`
(`omegasqrt`). -/
theorem pendulum_small_osc_iff {ℓ g ω : ℝ} (hℓ : 0 < ℓ) (hg : 0 < g) (hω : 0 < ω) :
    ω = Real.sqrt (g / ℓ) ↔ (ℓ / g) * ω ^ 2 - 1 = 0 := by
  refine ⟨fun h ↦ by rw [h, Real.sq_sqrt (div_pos hg hℓ).le]; field_simp; ring, fun h ↦ ?_⟩
  have hsq : ω ^ 2 = g / ℓ := by
    calc ω ^ 2 = (g / ℓ) * ((ℓ / g) * ω ^ 2) := by field_simp
      _ = g / ℓ := by rw [sub_eq_zero.mp h, mul_one]
  rw [← Real.sqrt_sq hω.le, hsq]

private lemma pendulum_sqrt_freq_change_units {L : ℕ} {R : Fin 2 → Type u}
    [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)}
    (hP : ∀ i, IsOneDimPosRay (P i)) (A : Matrix (Fin 2) (Fin L) ℤ) (ℓ₀ ℓ₁ ℓ₂ : Fin L)
    (hA0 : A 0 ℓ₀ = 1 ∧ A 1 ℓ₀ = 0) (hA1 : A 0 ℓ₁ = 1 ∧ A 1 ℓ₁ = -2)
    (hA2 : A 0 ℓ₂ = 0 ∧ A 1 ℓ₂ = -1) (Q : QPlus P A) (u₀ u : RPlus P) (factor : ℝ) :
    (Real.sqrt (rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ A i ℓ₁))
        (derivedProdMap hP A u₀ ℓ₁).2 (Q ℓ₁).1 /
      rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ A i ℓ₀))
        (derivedProdMap hP A u₀ ℓ₀).2 (Q ℓ₀).1) * factor) •
        (derivedProdMap hP A u₀ ℓ₂).1 =
    (Real.sqrt (rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ A i ℓ₁))
        (derivedProdMap hP A u ℓ₁).2 (Q ℓ₁).1 /
      rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ A i ℓ₀))
        (derivedProdMap hP A u ℓ₀).2 (Q ℓ₀).1) * factor) •
        (derivedProdMap hP A u ℓ₂).1 := by
  let c₀ := rayRatio (hP 0) (u₀ 0).2 (u 0).1
  let c₁ := rayRatio (hP 1) (u₀ 1).2 (u 1).1
  have hc₀ : 0 < c₀ := rayRatio_pos (hP 0) (u 0).2 (u₀ 0).2
  have hc₁ : 0 < c₁ := rayRatio_pos (hP 1) (u 1).2 (u₀ 1).2
  have h0_eq : (derivedProdMap hP A u ℓ₀).1 = c₀ • (derivedProdMap hP A u₀ ℓ₀).1 := by
    simpa [c₀, hA0.1, hA0.2] using derivedProdMap_change_units hP A u₀ u ℓ₀
  have h1_eq : (derivedProdMap hP A u ℓ₁).1 = (c₀ / c₁ ^ 2) • (derivedProdMap hP A u₀ ℓ₁).1 := by
    have h := derivedProdMap_change_units hP A u₀ u ℓ₁
    rw [hA1.1, hA1.2] at h
    simpa [c₀, c₁, div_eq_mul_inv, _root_.zpow_neg, zpow_two] using h
  have h2_eq : (derivedProdMap hP A u ℓ₂).1 = c₁⁻¹ • (derivedProdMap hP A u₀ ℓ₂).1 := by
    have h := derivedProdMap_change_units hP A u₀ u ℓ₂
    rw [hA2.1, hA2.2] at h
    simpa [c₁] using h
  have hl_eq :
      rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ A i ℓ₀))
          (derivedProdMap hP A u ℓ₀).2 (Q ℓ₀).1 =
        rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ A i ℓ₀))
          (derivedProdMap hP A u₀ ℓ₀).2 (Q ℓ₀).1 / c₀ :=
    rayRatio_eq_div_of_eq_smul _ (derivedProdMap hP A u₀ ℓ₀).2 (derivedProdMap hP A u ℓ₀).2
      hc₀ h0_eq (Q ℓ₀).1
  have hg_eq :
      rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ A i ℓ₁))
          (derivedProdMap hP A u ℓ₁).2 (Q ℓ₁).1 =
        rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ A i ℓ₁))
          (derivedProdMap hP A u₀ ℓ₁).2 (Q ℓ₁).1 / (c₀ / c₁ ^ 2) :=
    rayRatio_eq_div_of_eq_smul _ (derivedProdMap hP A u₀ ℓ₁).2 (derivedProdMap hP A u ℓ₁).2
      (div_pos hc₀ (sq_pos_of_pos hc₁)) h1_eq (Q ℓ₁).1
  have hdiv_nonneg :
      0 ≤ rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ A i ℓ₁))
          (derivedProdMap hP A u₀ ℓ₁).2 (Q ℓ₁).1 /
        rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ A i ℓ₀))
          (derivedProdMap hP A u₀ ℓ₀).2 (Q ℓ₀).1 :=
    div_nonneg (rayRatio_pos _ (Q ℓ₁).2 (derivedProdMap hP A u₀ ℓ₁).2).le
      (rayRatio_pos _ (Q ℓ₀).2 (derivedProdMap hP A u₀ ℓ₀).2).le
  rw [hl_eq, hg_eq, h2_eq]
  have hquot :
      (rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ A i ℓ₁))
          (derivedProdMap hP A u₀ ℓ₁).2 (Q ℓ₁).1 / (c₀ / c₁ ^ 2)) /
        (rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ A i ℓ₀))
          (derivedProdMap hP A u₀ ℓ₀).2 (Q ℓ₀).1 / c₀) =
      c₁ ^ 2 * (rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ A i ℓ₁))
          (derivedProdMap hP A u₀ ℓ₁).2 (Q ℓ₁).1 /
        rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ A i ℓ₀))
          (derivedProdMap hP A u₀ ℓ₀).2 (Q ℓ₀).1) := by
    field_simp [hc₀.ne', hc₁.ne']
  rw [hquot, Real.sqrt_mul (sq_nonneg c₁), Real.sqrt_sq hc₁.le, smul_smul]
  congr 1
  field_simp [hc₁.ne']

/-- Intrinsic unit-independent small-oscillation angular frequency `√(g / ℓ)` in the derived
frequency space `derivedRange R (fun i ↦ pendulumMatrix i 2)`. -/
noncomputable def pendulumSmallFreq {R : Fin 2 → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} (hP : ∀ i, IsOneDimPosRay (P i))
    (Q : QPlus P pendulumMatrix) : derivedRange R (fun i ↦ pendulumMatrix i 2) :=
  have : IsPosRayFamily P := ⟨hP⟩
  let u : RPlus P := Classical.arbitrary (RPlus P)
  let l_u := rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ pendulumMatrix i 0))
    (derivedProdMap hP pendulumMatrix u 0).2 (Q 0).1
  let g_u := rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ pendulumMatrix i 1))
    (derivedProdMap hP pendulumMatrix u 1).2 (Q 1).1
  Real.sqrt (g_u / l_u) • (derivedProdMap hP pendulumMatrix u 2).1

/-- Unit-coordinate formula for `pendulumSmallFreq` relative to any positive units `u`. -/
theorem pendulumSmallFreq_eq_units {R : Fin 2 → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} (hP : ∀ i, IsOneDimPosRay (P i))
    (u : RPlus P) (Q : QPlus P pendulumMatrix) :
    pendulumSmallFreq hP Q =
      Real.sqrt
        (rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ pendulumMatrix i 1))
            (derivedProdMap hP pendulumMatrix u 1).2 (Q 1).1 /
          rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ pendulumMatrix i 0))
            (derivedProdMap hP pendulumMatrix u 0).2 (Q 0).1) •
        (derivedProdMap hP pendulumMatrix u 2).1 := by
  have : IsPosRayFamily P := ⟨hP⟩
  unfold pendulumSmallFreq
  simpa using pendulum_sqrt_freq_change_units hP pendulumMatrix 0 1 2 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    ⟨rfl, rfl⟩ Q (Classical.arbitrary (RPlus P)) u 1

/-- Dimensionless small-oscillation law `F(Π₁) = Π₁ - 1` (`omegasqrt`). -/
def pendulumSmallLaw (pi : PiPlus 1) : ℝ := (pi 0).1 - 1

/-- Intrinsic unit-independent dimensional small-oscillation law `(ℓ / g) ω² - 1 = 0` on
`QPlus P pendulumMatrix`. -/
noncomputable def pendulumDimLaw {R : Fin 2 → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} (hP : ∀ i, IsOneDimPosRay (P i))
    (Q : QPlus P pendulumMatrix) : ℝ :=
  (pendulumPiGroup hP Q).1 - 1

theorem isDilationInvariantLaw_pendulumDimLaw {R : Fin 2 → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} (hP : ∀ i, IsOneDimPosRay (P i)) :
    IsDilationInvariantLaw hP pendulumMatrix Set.univ (pendulumDimLaw hP) := by
  rw [isDilationInvariantLaw_def]
  intro Q _ lam
  have hpi : pendulumPiGroup hP (dilateQ hP pendulumMatrix lam Q) = pendulumPiGroup hP Q := by
    unfold pendulumPiGroup
    rw [piProd_dilateQ]
  simp only [pendulumDimLaw, hpi]

/-- Intrinsic equivalence between `ω = √(g / ℓ)` in `QPlus P pendulumMatrix` and the
dimensionless law `pendulumDimLaw hP Q = 0`. -/
theorem pendulumDimLaw_eq_zero_iff {R : Fin 2 → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} (hP : ∀ i, IsOneDimPosRay (P i))
    (Q : QPlus P pendulumMatrix) :
    (Q 2).1 = pendulumSmallFreq hP Q ↔ pendulumDimLaw hP Q = 0 := by
  have : IsPosRayFamily P := ⟨hP⟩
  let u : RPlus P := Classical.arbitrary (RPlus P)
  have h0 := isOneDimPosRay_derivedPos hP (fun i ↦ pendulumMatrix i 0)
  have h1 := isOneDimPosRay_derivedPos hP (fun i ↦ pendulumMatrix i 1)
  have h2 := isOneDimPosRay_derivedPos hP (fun i ↦ pendulumMatrix i 2)
  let ℓ_u := rayRatio h0 (derivedProdMap hP pendulumMatrix u 0).2 (Q 0).1
  let g_u := rayRatio h1 (derivedProdMap hP pendulumMatrix u 1).2 (Q 1).1
  let ω_u := rayRatio h2 (derivedProdMap hP pendulumMatrix u 2).2 (Q 2).1
  have hℓ : 0 < ℓ_u := rayRatio_pos h0 (Q 0).2 (derivedProdMap hP pendulumMatrix u 0).2
  have hg : 0 < g_u := rayRatio_pos h1 (Q 1).2 (derivedProdMap hP pendulumMatrix u 1).2
  have hω : 0 < ω_u := rayRatio_pos h2 (Q 2).2 (derivedProdMap hP pendulumMatrix u 2).2
  have hQ2 : (Q 2).1 = ω_u • (derivedProdMap hP pendulumMatrix u 2).1 :=
    (rayRatio_smul_right h2 (derivedProdMap hP pendulumMatrix u 2).2 (Q 2).1).symm
  have hne : (derivedProdMap hP pendulumMatrix u 2).1 ≠ 0 :=
    h2.ne_zero_of_mem (derivedProdMap hP pendulumMatrix u 2).2
  rw [pendulumSmallFreq_eq_units hP u Q, hQ2, (smul_left_injective ℝ hne).eq_iff,
    pendulum_small_osc_iff hℓ hg hω]
  simp only [pendulumDimLaw, pendulumPiGroup_val hP u Q, ℓ_u, g_u, ω_u]

/-- Unit-coordinate equivalence and reduction to `pendulumSmallLaw (Π₁) = 0` for the dimensional
small-oscillation pendulum (`omegasqrt`). -/
theorem pendulum_small_osc_dimensional_iff {R : Fin 2 → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} (hP : ∀ i, IsOneDimPosRay (P i))
    (u : RPlus P) (Q : QPlus P pendulumMatrix) :
    let h0 := isOneDimPosRay_derivedPos hP (fun i ↦ pendulumMatrix i 0)
    let h1 := isOneDimPosRay_derivedPos hP (fun i ↦ pendulumMatrix i 1)
    let h2 := isOneDimPosRay_derivedPos hP (fun i ↦ pendulumMatrix i 2)
    let ℓ_u := rayRatio h0 (derivedProdMap hP pendulumMatrix u 0).2 (Q 0).1
    let g_u := rayRatio h1 (derivedProdMap hP pendulumMatrix u 1).2 (Q 1).1
    let ω_u := rayRatio h2 (derivedProdMap hP pendulumMatrix u 2).2 (Q 2).1
    ((Q 2).1 = pendulumSmallFreq hP Q ↔ ω_u = Real.sqrt (g_u / ℓ_u)) ∧
    (ω_u = Real.sqrt (g_u / ℓ_u) ↔
      pendulumSmallLaw (PiPlus.mk fun _ ↦ pendulumPiGroup hP Q) = 0) := by
  intro h0 h1 h2 ℓ_u g_u ω_u
  have hℓ : 0 < ℓ_u := rayRatio_pos h0 (Q 0).2 (derivedProdMap hP pendulumMatrix u 0).2
  have hg : 0 < g_u := rayRatio_pos h1 (Q 1).2 (derivedProdMap hP pendulumMatrix u 1).2
  have hω : 0 < ω_u := rayRatio_pos h2 (Q 2).2 (derivedProdMap hP pendulumMatrix u 2).2
  have hQ2 : (Q 2).1 = ω_u • (derivedProdMap hP pendulumMatrix u 2).1 :=
    (rayRatio_smul_right h2 (derivedProdMap hP pendulumMatrix u 2).2 (Q 2).1).symm
  have hne : (derivedProdMap hP pendulumMatrix u 2).1 ≠ 0 :=
    h2.ne_zero_of_mem (derivedProdMap hP pendulumMatrix u 2).2
  have hcoord : (Q 2).1 = pendulumSmallFreq hP Q ↔ ω_u = Real.sqrt (g_u / ℓ_u) := by
    rw [pendulumSmallFreq_eq_units hP u Q, hQ2, (smul_left_injective ℝ hne).eq_iff]
  refine ⟨hcoord, ?_⟩
  rw [pendulum_small_osc_iff hℓ hg hω]
  simp only [pendulumSmallLaw, PiPlus.apply_mk, pendulumPiGroup_val hP u Q, ℓ_u, g_u, ω_u]

/-- Application of `buckingham_pi_theorem` to the dimensional small-oscillation pendulum law. -/
theorem pendulum_small_osc_buckingham {R : Fin 2 → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} (hP : ∀ i, IsOneDimPosRay (P i)) :
    ∃ (p : Fin (Module.finrank ℝ (LinearMap.ker (realMatrix pendulumMatrix).mulVecLin)) →
        Fin 3 → ℤ)
      (hp : ∀ k i, ∑ ℓ : Fin 3, pendulumMatrix i ℓ * p k ℓ = 0)
      (b : Basis (Fin (Module.finrank ℝ (LinearMap.ker (realMatrix pendulumMatrix).mulVecLin))) ℝ
        (LinearMap.ker (realMatrix pendulumMatrix).mulVecLin))
      (_ : ∀ k ℓ, (b k : Fin 3 → ℝ) ℓ = (p k ℓ : ℝ))
      (F : PiPlus (Module.finrank ℝ (LinearMap.ker (realMatrix pendulumMatrix).mulVecLin)) → ℝ),
      (∀ (Q : QPlus P pendulumMatrix) (lam : DilationGroup 2),
        piProd hP pendulumMatrix p hp (dilateQ hP pendulumMatrix lam Q) =
          piProd hP pendulumMatrix p hp Q) ∧
      (∀ Q : QPlus P pendulumMatrix,
        pendulumDimLaw hP Q = 0 ↔ F (piProd hP pendulumMatrix p hp Q) = 0) := by
  obtain ⟨p, hp, b, hb, F, hinv, hiff⟩ := buckingham_pi_theorem hP pendulumMatrix Set.univ
    ((isDilationInvariantSubset_def hP pendulumMatrix Set.univ).mpr fun _ _ ↦ Iff.rfl)
    (pendulumDimLaw hP) (isDilationInvariantLaw_pendulumDimLaw hP)
  exact ⟨p, hp, b, hb, F, fun Q lam ↦ hinv Q (Set.mem_univ Q) lam,
    fun Q ↦ hiff Q (Set.mem_univ Q)⟩

/-! ### Finite-amplitude plane pendulum (`omegaexact`) -/

/-- Dimensional matrix for the four-parameter finite-amplitude pendulum `(ℓ, g, ω, θ₀)`. -/
def pendulumAmpMatrix : Matrix (Fin 2) (Fin 4) ℤ := Matrix.of fun
  | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0 | 0, 3 => 0
  | 1, 0 => 0 | 1, 1 => -2 | 1, 2 => -1 | 1, 3 => 0

theorem pendulumAmpMatrix_col3_eq_zero : (fun i ↦ pendulumAmpMatrix i 3) = 0 := by
  ext i; fin_cases i <;> rfl

/-- Integer kernel basis vectors `(1, -1, 2, 0)` and `(0, 0, 0, 1)` for `pendulumAmpMatrix`. -/
def pendulumAmpKerVec : Fin 2 → Fin 4 → ℤ := fun
  | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => 2 | 0, 3 => 0
  | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 0 | 1, 3 => 1

theorem pendulumAmpMatrix_mul_kerVec (k : Fin 2) (i : Fin 2) :
    ∑ ℓ : Fin 4, pendulumAmpMatrix i ℓ * pendulumAmpKerVec k ℓ = 0 := by
  fin_cases k <;> fin_cases i <;> decide

theorem finrank_ker_pendulumAmpMatrix :
    Module.finrank ℝ (LinearMap.ker (realMatrix pendulumAmpMatrix).mulVecLin) = 2 := by
  have hcol : LinearMap.range (realMatrix pendulumAmpMatrix).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr fun y ↦ ⟨fun | 0 => y 0 | 1 => 0 | 2 => -(y 1) | 3 => 0, by
      ext i; fin_cases i <;> simp [pendulumAmpMatrix, mulVec, dotProduct, Fin.sum_univ_four]⟩
  have hrn := rank_nullity_realMatrix pendulumAmpMatrix
  rw [hcol, finrank_top, Module.finrank_fin_fun] at hrn; omega

/-- Basis of `ker (realMatrix pendulumAmpMatrix).mulVecLin` given by `(1, -1, 2, 0)` and
`(0, 0, 0, 1)`. -/
noncomputable def pendulumAmpKerBasis :
    Basis (Fin 2) ℝ (LinearMap.ker (realMatrix pendulumAmpMatrix).mulVecLin) :=
  let v : Fin 2 → LinearMap.ker (realMatrix pendulumAmpMatrix).mulVecLin := fun k ↦
    ⟨fun ℓ ↦ (pendulumAmpKerVec k ℓ : ℝ), by
      ext i; simp only [mulVecLin_apply, mulVec, dotProduct, Pi.zero_apply]
      simpa [map_apply, Int.coe_castRingHom] using
        congrArg (Int.cast (R := ℝ)) (pendulumAmpMatrix_mul_kerVec k i)⟩
  basisOfLinearIndependentOfCardEqFinrank' v
    (Fintype.linearIndependent_iff.mpr fun g hg k ↦ by
      have h0 := congrFun (congrArg Subtype.val hg) 0
      have h3 := congrFun (congrArg Subtype.val hg) 3
      fin_cases k <;> [simpa [v, pendulumAmpKerVec] using h0;
        simpa [v, pendulumAmpKerVec] using h3])
    (by rw [Fintype.card_fin, finrank_ker_pendulumAmpMatrix])

/-- Two-element dimensionless Π-group `(Π₁ = (ℓ/g)ω², Π₂ = θ₀)` for the finite-amplitude pendulum.
-/
noncomputable def pendulumAmpPiGroup {R : Fin 2 → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} (hP : ∀ i, IsOneDimPosRay (P i))
    (Q : QPlus P pendulumAmpMatrix) : PiPlus 2 :=
  piProd hP pendulumAmpMatrix pendulumAmpKerVec pendulumAmpMatrix_mul_kerVec Q

theorem pendulumAmpPiGroup_val {R : Fin 2 → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} (hP : ∀ i, IsOneDimPosRay (P i)) (u : RPlus P)
    (Q : QPlus P pendulumAmpMatrix) :
    (pendulumAmpPiGroup hP Q 0).1 =
      (rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ pendulumAmpMatrix i 0))
          (derivedProdMap hP pendulumAmpMatrix u 0).2 (Q 0).1 /
        rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ pendulumAmpMatrix i 1))
          (derivedProdMap hP pendulumAmpMatrix u 1).2 (Q 1).1) *
        (rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ pendulumAmpMatrix i 2))
          (derivedProdMap hP pendulumAmpMatrix u 2).2 (Q 2).1) ^ 2 ∧
      (pendulumAmpPiGroup hP Q 1).1 =
        rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ pendulumAmpMatrix i 3))
          (derivedProdMap hP pendulumAmpMatrix u 3).2 (Q 3).1 := by
  unfold pendulumAmpPiGroup; refine ⟨?_, ?_⟩
  · rw [piProd_apply_eq_prod_rayRatio hP pendulumAmpMatrix pendulumAmpKerVec
      pendulumAmpMatrix_mul_kerVec Q u 0, Fin.prod_univ_four]
    simp [pendulumAmpKerVec, div_eq_mul_inv]
  · rw [piProd_apply_eq_prod_rayRatio hP pendulumAmpMatrix pendulumAmpKerVec
      pendulumAmpMatrix_mul_kerVec Q u 1, Fin.prod_univ_four]
    simp [pendulumAmpKerVec]

private lemma derivedZeroEquiv_cast_smul_derivedMonomial {R : Fin 2 → Type u}
    [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)]
    (hdim : ∀ i, Module.finrank ℝ (R i) = 1) (u : ∀ i, R i) (hu : ∀ i, u i ≠ 0)
    {n : Fin 2 → ℤ} (hn : n = 0) (c : ℝ) :
    derivedZeroEquiv R
        (cast (congrArg (derivedRange R) hn) (c • derivedMonomial hdim u hu n)) = c := by
  subst hn
  simp

/-- Dimensionless oscillation amplitude `θ₀ ∈ ℝ_{>0}` extracted from the fourth derived
parameter `Q 3 ∈ derivedRange R (fun i ↦ pendulumAmpMatrix i 3)`. -/
noncomputable def pendulumAmpAngle {R : Fin 2 → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} (Q : QPlus P pendulumAmpMatrix) : ℝ :=
  derivedZeroEquiv R (cast (congrArg (derivedRange R) pendulumAmpMatrix_col3_eq_zero) (Q 3).1)

@[simp]
theorem pendulumAmpAngle_eq_piGroup {R : Fin 2 → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} (hP : ∀ i, IsOneDimPosRay (P i))
    (Q : QPlus P pendulumAmpMatrix) :
    pendulumAmpAngle Q = (pendulumAmpPiGroup hP Q 1).1 := by
  have : IsPosRayFamily P := ⟨hP⟩
  let u : RPlus P := Classical.arbitrary (RPlus P)
  have hpi := (pendulumAmpPiGroup_val hP u Q).2
  have hQ3 : (Q 3).1 = (pendulumAmpPiGroup hP Q 1).1 •
      (derivedProdMap hP pendulumAmpMatrix u 3).1 := by
    rw [hpi, rayRatio_smul_right]
  unfold pendulumAmpAngle
  rw [hQ3, derivedProdMap_apply]
  exact derivedZeroEquiv_cast_smul_derivedMonomial (fun i ↦ (hP i).finrank_eq_one)
    (fun i ↦ (u i).1) (fun i ↦ (hP i).ne_zero_of_mem (u i).2)
    pendulumAmpMatrix_col3_eq_zero (pendulumAmpPiGroup hP Q 1).1

theorem pendulumAmpAngle_pos {R : Fin 2 → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} (hP : ∀ i, IsOneDimPosRay (P i))
    (Q : QPlus P pendulumAmpMatrix) : 0 < pendulumAmpAngle Q := by
  rw [pendulumAmpAngle_eq_piGroup hP Q]
  exact (pendulumAmpPiGroup hP Q 1).2

theorem pendulumAmpAngle_dilateQ {R : Fin 2 → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} (hP : ∀ i, IsOneDimPosRay (P i))
    (lam : DilationGroup 2) (Q : QPlus P pendulumAmpMatrix) :
    pendulumAmpAngle (dilateQ hP pendulumAmpMatrix lam Q) = pendulumAmpAngle Q := by
  rw [pendulumAmpAngle_eq_piGroup hP, pendulumAmpAngle_eq_piGroup hP]
  unfold pendulumAmpPiGroup
  rw [piProd_dilateQ]

/-- Dilation-invariant domain `{Q ∈ QPlus P pendulumAmpMatrix | 0 < θ₀ < π}` for the
finite-amplitude plane pendulum. -/
def pendulumAmpDomain {R : Fin 2 → Type u} [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)]
    (P : ∀ i, Set (R i)) : Set (QPlus P pendulumAmpMatrix) :=
  {Q : QPlus P pendulumAmpMatrix | pendulumAmpAngle Q < Real.pi}

@[simp]
theorem mem_pendulumAmpDomain_iff {R : Fin 2 → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} (Q : QPlus P pendulumAmpMatrix) :
    Q ∈ pendulumAmpDomain P ↔ pendulumAmpAngle Q < Real.pi :=
  Iff.rfl

theorem isDilationInvariantSubset_pendulumAmpDomain {R : Fin 2 → Type u}
    [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)}
    (hP : ∀ i, IsOneDimPosRay (P i)) :
    IsDilationInvariantSubset hP pendulumAmpMatrix (pendulumAmpDomain P) := by
  rw [isDilationInvariantSubset_def]
  intro Q lam
  simp [pendulumAmpAngle_dilateQ hP]

/-- Exact dimensionless law `F(Π₁, Π₂) = Π₁ - ((π/2) / K(sin(Π₂/2)))²` (`omegaexact`) using
`TauCeti.Real.legendreK`. -/
noncomputable def pendulumExactLaw (pi : PiPlus 2) : ℝ :=
  (pi 0).1 - (Real.pi / 2 / TauCeti.Real.legendreK (Real.sin ((pi 1).1 / 2))) ^ 2

/-- Finite-amplitude pendulum angular frequency (`omegaexact`): for `0 < θ₀ < π`,
`ω = √(g / ℓ) * (π / 2) / K(sin(θ₀ / 2))` reduces to `pendulumExactLaw ((ℓ/g)ω², θ₀) = 0`. -/
theorem pendulum_exact_osc_iff {ℓ g ω θ₀ : ℝ} (hℓ : 0 < ℓ) (hg : 0 < g) (hω : 0 < ω)
    (hθ0 : 0 < θ₀) (hθpi : θ₀ < Real.pi) :
    ω = Real.sqrt (g / ℓ) * (Real.pi / 2 / TauCeti.Real.legendreK (Real.sin (θ₀ / 2))) ↔
      pendulumExactLaw (PiPlus.mk fun k ↦ match k with
        | 0 => ⟨(ℓ / g) * ω ^ 2, by positivity⟩ | 1 => ⟨θ₀, hθ0⟩) = 0 := by
  have hsin_pos : 0 < Real.sin (θ₀ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hθ0) (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin (θ₀ / 2) < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos, hθ0], by linarith⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith)
  have hK_pos := TauCeti.Real.legendreK_pos (by nlinarith : Real.sin (θ₀ / 2) ^ 2 < 1)
  have hrhs_pos : 0 < Real.sqrt (g / ℓ) *
      (Real.pi / 2 / TauCeti.Real.legendreK (Real.sin (θ₀ / 2))) :=
    mul_pos (Real.sqrt_pos.mpr (div_pos hg hℓ)) (div_pos (half_pos Real.pi_pos) hK_pos)
  simp only [pendulumExactLaw, PiPlus.apply_mk]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, mul_pow, Real.sq_sqrt (div_pos hg hℓ).le]
    have hmul : (ℓ / g) * ((g / ℓ) *
        (Real.pi / 2 / TauCeti.Real.legendreK (Real.sin (θ₀ / 2))) ^ 2) =
        (Real.pi / 2 / TauCeti.Real.legendreK (Real.sin (θ₀ / 2))) ^ 2 := by field_simp
    rw [hmul, sub_self]
  · have hsq : ω ^ 2 = (Real.sqrt (g / ℓ) *
        (Real.pi / 2 / TauCeti.Real.legendreK (Real.sin (θ₀ / 2)))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_pos hg hℓ).le, ← sub_eq_zero.mp h]; field_simp
    exact (sq_eq_sq₀ hω.le hrhs_pos.le).mp hsq

/-- Zero-amplitude limit `θ₀ = 0` recovers the small-oscillation frequency `√(g / ℓ)` via
`TauCeti.Real.legendreK_zero`. -/
theorem pendulum_exact_limit_zero (ℓ g : ℝ) :
    Real.sqrt (g / ℓ) * (Real.pi / 2 / TauCeti.Real.legendreK (Real.sin (0 / 2))) =
      Real.sqrt (g / ℓ) := by simp [TauCeti.Real.legendreK_zero]

/-- As `θ₀ → 0`, the finite-amplitude pendulum frequency converges to `√(g / ℓ)`. -/
theorem tendsto_pendulum_exact_zero (ℓ g : ℝ) :
    Filter.Tendsto (fun θ₀ : ℝ ↦
        Real.sqrt (g / ℓ) * (Real.pi / 2 / TauCeti.Real.legendreK (Real.sin (θ₀ / 2))))
      (nhds 0) (nhds (Real.sqrt (g / ℓ))) := by
  have hsin_cont : Continuous (fun θ₀ : ℝ ↦ Real.sin (θ₀ / 2)) :=
    Real.continuous_sin.comp (continuous_id.div_const 2)
  have hsin_tend : Filter.Tendsto (fun θ₀ : ℝ ↦ Real.sin (θ₀ / 2)) (nhds 0) (nhds 0) := by
    simpa using hsin_cont.tendsto 0
  have hsq_tend : Filter.Tendsto (fun θ₀ : ℝ ↦ Real.sin (θ₀ / 2) ^ 2) (nhds 0) (nhds 0) := by
    simpa using hsin_tend.pow 2
  have hlt1 : ∀ᶠ θ₀ : ℝ in nhds 0, Real.sin (θ₀ / 2) ^ 2 < 1 :=
    hsq_tend.eventually_lt tendsto_const_nhds zero_lt_one
  have hle_K : ∀ᶠ θ₀ : ℝ in nhds 0, Real.pi / 2 ≤ TauCeti.Real.legendreK (Real.sin (θ₀ / 2)) :=
    hlt1.mono fun θ₀ hθ ↦ by
      rw [TauCeti.Real.legendreK_def]
      exact TauCeti.Real.self_le_legendreF hθ (half_pos Real.pi_pos).le
  have hK_le : ∀ᶠ θ₀ : ℝ in nhds 0,
      TauCeti.Real.legendreK (Real.sin (θ₀ / 2)) ≤
        Real.pi / 2 / Real.sqrt (1 - Real.sin (θ₀ / 2) ^ 2) :=
    hlt1.mono fun θ₀ hθ ↦ TauCeti.Real.legendreK_le_pi_div_two_div_sqrt hθ
  have hsqrt_tend :
      Filter.Tendsto (fun θ₀ : ℝ ↦ Real.sqrt (1 - Real.sin (θ₀ / 2) ^ 2)) (nhds 0) (nhds 1) := by
    have h1 : Filter.Tendsto (fun θ₀ : ℝ ↦ 1 - Real.sin (θ₀ / 2) ^ 2) (nhds 0) (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsq_tend
    have h2 : Filter.Tendsto (Real.sqrt ∘ fun θ₀ : ℝ ↦ 1 - Real.sin (θ₀ / 2) ^ 2)
        (nhds 0) (nhds (Real.sqrt 1)) :=
      (Real.continuous_sqrt.tendsto 1).comp h1
    simpa [Function.comp_def] using h2
  have hupper_tend :
      Filter.Tendsto (fun θ₀ : ℝ ↦ Real.pi / 2 / Real.sqrt (1 - Real.sin (θ₀ / 2) ^ 2))
        (nhds 0) (nhds (Real.pi / 2)) := by
    simpa [div_eq_mul_inv] using (hsqrt_tend.inv₀ one_ne_zero).const_mul (Real.pi / 2)
  have hK_tend :
      Filter.Tendsto (fun θ₀ : ℝ ↦ TauCeti.Real.legendreK (Real.sin (θ₀ / 2)))
        (nhds 0) (nhds (Real.pi / 2)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend hle_K hK_le
  have hratio_tend :
      Filter.Tendsto (fun θ₀ : ℝ ↦ Real.pi / 2 / TauCeti.Real.legendreK (Real.sin (θ₀ / 2)))
        (nhds 0) (nhds 1) := by
    have hpi2 : (Real.pi / 2 : ℝ) ≠ 0 := div_ne_zero Real.pi_ne_zero two_ne_zero
    convert (hK_tend.inv₀ hpi2).const_mul (Real.pi / 2) using 1
    · ext θ₀; rw [div_eq_mul_inv]
    · rw [mul_inv_cancel₀ hpi2]
  simpa using hratio_tend.const_mul (Real.sqrt (g / ℓ))

/-- Intrinsic unit-independent finite-amplitude angular frequency
`√(g / ℓ) * (π / 2 / K(sin(θ₀ / 2)))` in `derivedRange R (fun i ↦ pendulumAmpMatrix i 2)`. -/
noncomputable def pendulumAmpFreq {R : Fin 2 → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} (hP : ∀ i, IsOneDimPosRay (P i))
    (Q : QPlus P pendulumAmpMatrix) : derivedRange R (fun i ↦ pendulumAmpMatrix i 2) :=
  have : IsPosRayFamily P := ⟨hP⟩
  let u : RPlus P := Classical.arbitrary (RPlus P)
  let l_u := rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ pendulumAmpMatrix i 0))
    (derivedProdMap hP pendulumAmpMatrix u 0).2 (Q 0).1
  let g_u := rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ pendulumAmpMatrix i 1))
    (derivedProdMap hP pendulumAmpMatrix u 1).2 (Q 1).1
  (Real.sqrt (g_u / l_u) *
    (Real.pi / 2 / TauCeti.Real.legendreK (Real.sin (pendulumAmpAngle Q / 2)))) •
    (derivedProdMap hP pendulumAmpMatrix u 2).1

/-- Unit-coordinate formula for `pendulumAmpFreq` relative to any positive units `u`. -/
theorem pendulumAmpFreq_eq_units {R : Fin 2 → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} (hP : ∀ i, IsOneDimPosRay (P i))
    (u : RPlus P) (Q : QPlus P pendulumAmpMatrix) :
    pendulumAmpFreq hP Q =
      (Real.sqrt
          (rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ pendulumAmpMatrix i 1))
              (derivedProdMap hP pendulumAmpMatrix u 1).2 (Q 1).1 /
            rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ pendulumAmpMatrix i 0))
              (derivedProdMap hP pendulumAmpMatrix u 0).2 (Q 0).1) *
        (Real.pi / 2 / TauCeti.Real.legendreK (Real.sin (pendulumAmpAngle Q / 2)))) •
        (derivedProdMap hP pendulumAmpMatrix u 2).1 := by
  have : IsPosRayFamily P := ⟨hP⟩
  unfold pendulumAmpFreq
  exact pendulum_sqrt_freq_change_units hP pendulumAmpMatrix 0 1 2 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    Q (Classical.arbitrary (RPlus P)) u
    (Real.pi / 2 / TauCeti.Real.legendreK (Real.sin (pendulumAmpAngle Q / 2)))

/-- Dimensional finite-amplitude pendulum law on `QPlus P pendulumAmpMatrix`, reducing to
`pendulumExactLaw (pendulumAmpPiGroup hP Q)`. -/
noncomputable def pendulumAmpDimLaw {R : Fin 2 → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} (hP : ∀ i, IsOneDimPosRay (P i))
    (Q : QPlus P pendulumAmpMatrix) : ℝ :=
  pendulumExactLaw (pendulumAmpPiGroup hP Q)

theorem isDilationInvariantLaw_pendulumAmpDimLaw {R : Fin 2 → Type u}
    [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)}
    (hP : ∀ i, IsOneDimPosRay (P i)) :
    IsDilationInvariantLaw hP pendulumAmpMatrix (pendulumAmpDomain P)
      (pendulumAmpDimLaw hP) := by
  rw [isDilationInvariantLaw_def]
  intro Q _ lam
  have hpi : pendulumAmpPiGroup hP (dilateQ hP pendulumAmpMatrix lam Q) =
      pendulumAmpPiGroup hP Q := by
    unfold pendulumAmpPiGroup
    rw [piProd_dilateQ]
  simp only [pendulumAmpDimLaw, hpi]

/-- Intrinsic equivalence between the finite-amplitude pendulum frequency law
`ω = √(g / ℓ) · (π / 2) / K(sin(θ₀ / 2))` on `pendulumAmpDomain P` and
`pendulumExactLaw (pendulumAmpPiGroup hP Q) = 0` (`omegaexact`). -/
theorem pendulumAmpDimLaw_eq_zero_iff {R : Fin 2 → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} (hP : ∀ i, IsOneDimPosRay (P i))
    {Q : QPlus P pendulumAmpMatrix} (hQ : Q ∈ pendulumAmpDomain P) :
    (Q 2).1 = pendulumAmpFreq hP Q ↔
      pendulumExactLaw (pendulumAmpPiGroup hP Q) = 0 := by
  have : IsPosRayFamily P := ⟨hP⟩
  let u : RPlus P := Classical.arbitrary (RPlus P)
  have h0 := isOneDimPosRay_derivedPos hP (fun i ↦ pendulumAmpMatrix i 0)
  have h1 := isOneDimPosRay_derivedPos hP (fun i ↦ pendulumAmpMatrix i 1)
  have h2 := isOneDimPosRay_derivedPos hP (fun i ↦ pendulumAmpMatrix i 2)
  let ℓ_u := rayRatio h0 (derivedProdMap hP pendulumAmpMatrix u 0).2 (Q 0).1
  let g_u := rayRatio h1 (derivedProdMap hP pendulumAmpMatrix u 1).2 (Q 1).1
  let ω_u := rayRatio h2 (derivedProdMap hP pendulumAmpMatrix u 2).2 (Q 2).1
  have hℓ : 0 < ℓ_u := rayRatio_pos h0 (Q 0).2 (derivedProdMap hP pendulumAmpMatrix u 0).2
  have hg : 0 < g_u := rayRatio_pos h1 (Q 1).2 (derivedProdMap hP pendulumAmpMatrix u 1).2
  have hω : 0 < ω_u := rayRatio_pos h2 (Q 2).2 (derivedProdMap hP pendulumAmpMatrix u 2).2
  have hθ0 : 0 < pendulumAmpAngle Q := pendulumAmpAngle_pos hP Q
  have hθpi : pendulumAmpAngle Q < Real.pi := (mem_pendulumAmpDomain_iff Q).mp hQ
  have hQ2 : (Q 2).1 = ω_u • (derivedProdMap hP pendulumAmpMatrix u 2).1 :=
    (rayRatio_smul_right h2 (derivedProdMap hP pendulumAmpMatrix u 2).2 (Q 2).1).symm
  have hne : (derivedProdMap hP pendulumAmpMatrix u 2).1 ≠ 0 :=
    h2.ne_zero_of_mem (derivedProdMap hP pendulumAmpMatrix u 2).2
  rw [pendulumAmpFreq_eq_units hP u Q, hQ2, (smul_left_injective ℝ hne).eq_iff,
    pendulum_exact_osc_iff hℓ hg hω hθ0 hθpi]
  have hpi_eq :
      (PiPlus.mk fun k : Fin 2 ↦ match k with
        | 0 => ⟨(ℓ_u / g_u) * ω_u ^ 2, by positivity⟩
        | 1 => ⟨pendulumAmpAngle Q, hθ0⟩) =
      pendulumAmpPiGroup hP Q := by
    ext k
    fin_cases k
    · exact (pendulumAmpPiGroup_val hP u Q).1.symm
    · exact pendulumAmpAngle_eq_piGroup hP Q
  rw [hpi_eq]

/-- Unit-coordinate equivalence and reduction to `pendulumExactLaw (Π₁, Π₂) = 0` for the
dimensional finite-amplitude pendulum (`omegaexact`). -/
theorem pendulum_exact_osc_dimensional_iff {R : Fin 2 → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} (hP : ∀ i, IsOneDimPosRay (P i))
    (u : RPlus P) {Q : QPlus P pendulumAmpMatrix} (hQ : Q ∈ pendulumAmpDomain P) :
    let h0 := isOneDimPosRay_derivedPos hP (fun i ↦ pendulumAmpMatrix i 0)
    let h1 := isOneDimPosRay_derivedPos hP (fun i ↦ pendulumAmpMatrix i 1)
    let h2 := isOneDimPosRay_derivedPos hP (fun i ↦ pendulumAmpMatrix i 2)
    let ℓ_u := rayRatio h0 (derivedProdMap hP pendulumAmpMatrix u 0).2 (Q 0).1
    let g_u := rayRatio h1 (derivedProdMap hP pendulumAmpMatrix u 1).2 (Q 1).1
    let ω_u := rayRatio h2 (derivedProdMap hP pendulumAmpMatrix u 2).2 (Q 2).1
    ((Q 2).1 = pendulumAmpFreq hP Q ↔
      ω_u = Real.sqrt (g_u / ℓ_u) *
        (Real.pi / 2 / TauCeti.Real.legendreK (Real.sin (pendulumAmpAngle Q / 2)))) ∧
    (ω_u = Real.sqrt (g_u / ℓ_u) *
        (Real.pi / 2 / TauCeti.Real.legendreK (Real.sin (pendulumAmpAngle Q / 2))) ↔
      pendulumExactLaw (pendulumAmpPiGroup hP Q) = 0) := by
  intro h0 h1 h2 ℓ_u g_u ω_u
  have hQ2 : (Q 2).1 = ω_u • (derivedProdMap hP pendulumAmpMatrix u 2).1 :=
    (rayRatio_smul_right h2 (derivedProdMap hP pendulumAmpMatrix u 2).2 (Q 2).1).symm
  have hne : (derivedProdMap hP pendulumAmpMatrix u 2).1 ≠ 0 :=
    h2.ne_zero_of_mem (derivedProdMap hP pendulumAmpMatrix u 2).2
  have hfirst : (Q 2).1 = pendulumAmpFreq hP Q ↔
      ω_u = Real.sqrt (g_u / ℓ_u) *
        (Real.pi / 2 / TauCeti.Real.legendreK (Real.sin (pendulumAmpAngle Q / 2))) := by
    rw [pendulumAmpFreq_eq_units hP u Q, hQ2, (smul_left_injective ℝ hne).eq_iff]
  exact ⟨hfirst, hfirst.symm.trans (pendulumAmpDimLaw_eq_zero_iff hP hQ)⟩

/-- Application of `buckingham_pi_theorem` to the dimensional finite-amplitude pendulum law on
`pendulumAmpDomain P`. -/
theorem pendulum_exact_osc_buckingham {R : Fin 2 → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} (hP : ∀ i, IsOneDimPosRay (P i)) :
    ∃ (p : Fin (Module.finrank ℝ (LinearMap.ker (realMatrix pendulumAmpMatrix).mulVecLin)) →
        Fin 4 → ℤ)
      (hp : ∀ k i, ∑ ℓ : Fin 4, pendulumAmpMatrix i ℓ * p k ℓ = 0)
      (b : Basis (Fin (Module.finrank ℝ (LinearMap.ker (realMatrix pendulumAmpMatrix).mulVecLin)))
        ℝ (LinearMap.ker (realMatrix pendulumAmpMatrix).mulVecLin))
      (_ : ∀ k ℓ, (b k : Fin 4 → ℝ) ℓ = (p k ℓ : ℝ))
      (F : PiPlus (Module.finrank ℝ (LinearMap.ker (realMatrix pendulumAmpMatrix).mulVecLin)) →
        ℝ),
      (∀ Q ∈ pendulumAmpDomain P, ∀ lam : DilationGroup 2,
        piProd hP pendulumAmpMatrix p hp (dilateQ hP pendulumAmpMatrix lam Q) =
          piProd hP pendulumAmpMatrix p hp Q) ∧
      (∀ Q ∈ pendulumAmpDomain P,
        pendulumAmpDimLaw hP Q = 0 ↔ F (piProd hP pendulumAmpMatrix p hp Q) = 0) :=
  buckingham_pi_theorem hP pendulumAmpMatrix (pendulumAmpDomain P)
    (isDilationInvariantSubset_pendulumAmpDomain hP) (pendulumAmpDimLaw hP)
    (isDilationInvariantLaw_pendulumAmpDimLaw hP)

/-! ### Non-vacuous dimensional pendulum witnesses -/

/-- Non-vacuous dimensional witness for the small-oscillation plane pendulum
(`ℓ = 4, g = 9, ω = 3/2`), verifying `(Q 2).1 = pendulumSmallFreq hP Q`,
`(pendulumPiGroup hP Q).1 = 1`, `pendulumDimLaw hP Q = 0`, and a non-solution `Q'` with
`pendulumDimLaw hP Q' ≠ 0`. -/
theorem pendulum_small_osc_witness :
    let R : Fin 2 → Type := fun _ ↦ ℝ
    let P : ∀ i, Set (R i) := fun _ ↦ posRay ℝ
    let hP : ∀ i, IsOneDimPosRay (P i) := fun _ ↦ isOneDimPosRay_posRay ℝ
    ∃ Q Q' : QPlus P pendulumMatrix,
      (Q 2).1 = pendulumSmallFreq hP Q ∧
      (pendulumPiGroup hP Q).1 = 1 ∧
      pendulumDimLaw hP Q = 0 ∧
      pendulumDimLaw hP Q' ≠ 0 := by
  intro R P hP
  let u : RPlus P := ⟨fun _ ↦ ⟨1, mem_posRay_iff.mpr one_pos⟩⟩
  let uQ := derivedProdMap hP pendulumMatrix u
  have h0 := isOneDimPosRay_derivedPos hP (fun i ↦ pendulumMatrix i 0)
  have h1 := isOneDimPosRay_derivedPos hP (fun i ↦ pendulumMatrix i 1)
  have h2 := isOneDimPosRay_derivedPos hP (fun i ↦ pendulumMatrix i 2)
  let Q : QPlus P pendulumMatrix := ⟨fun ℓ ↦ match ℓ with
    | 0 => ⟨(4 : ℝ) • (uQ 0).1, h0.smul_mem (by norm_num) (uQ 0).2⟩
    | 1 => ⟨(9 : ℝ) • (uQ 1).1, h1.smul_mem (by norm_num) (uQ 1).2⟩
    | 2 => ⟨(3 / 2 : ℝ) • (uQ 2).1, h2.smul_mem (by norm_num) (uQ 2).2⟩⟩
  let Q' : QPlus P pendulumMatrix := ⟨fun ℓ ↦ match ℓ with
    | 0 => ⟨(4 : ℝ) • (uQ 0).1, h0.smul_mem (by norm_num) (uQ 0).2⟩
    | 1 => ⟨(9 : ℝ) • (uQ 1).1, h1.smul_mem (by norm_num) (uQ 1).2⟩
    | 2 => ⟨(2 : ℝ) • (uQ 2).1, h2.smul_mem (by norm_num) (uQ 2).2⟩⟩
  have hpi : (pendulumPiGroup hP Q).1 = 1 := by
    rw [pendulumPiGroup_val hP u Q]
    simp [Q, uQ]; norm_num
  have hdim0 : pendulumDimLaw hP Q = 0 := by
    rw [pendulumDimLaw, hpi, sub_self]
  have hdim1 : pendulumDimLaw hP Q' ≠ 0 := by
    rw [pendulumDimLaw, pendulumPiGroup_val hP u Q']
    simp [Q', uQ]; norm_num
  exact ⟨Q, Q', (pendulumDimLaw_eq_zero_iff hP Q).mpr hdim0, hpi, hdim0, hdim1⟩

/-- Non-vacuous dimensional witness for the finite-amplitude plane pendulum at `θ₀ = π / 3`
(`0 < θ₀ < π`), verifying `Q ∈ pendulumAmpDomain P`, `(Q 2).1 = pendulumAmpFreq hP Q`,
`pendulumExactLaw (pendulumAmpPiGroup hP Q) = 0`, and a non-solution `Q' ∈ pendulumAmpDomain P`
with `pendulumExactLaw (pendulumAmpPiGroup hP Q') ≠ 0`. -/
theorem pendulum_exact_osc_witness :
    let R : Fin 2 → Type := fun _ ↦ ℝ
    let P : ∀ i, Set (R i) := fun _ ↦ posRay ℝ
    let hP : ∀ i, IsOneDimPosRay (P i) := fun _ ↦ isOneDimPosRay_posRay ℝ
    ∃ Q Q' : QPlus P pendulumAmpMatrix,
      Q ∈ pendulumAmpDomain P ∧
      pendulumAmpAngle Q = Real.pi / 3 ∧
      (Q 2).1 = pendulumAmpFreq hP Q ∧
      pendulumExactLaw (pendulumAmpPiGroup hP Q) = 0 ∧
      Q' ∈ pendulumAmpDomain P ∧
      pendulumExactLaw (pendulumAmpPiGroup hP Q') ≠ 0 := by
  intro R P hP
  let u : RPlus P := ⟨fun _ ↦ ⟨1, mem_posRay_iff.mpr one_pos⟩⟩
  let uQ := derivedProdMap hP pendulumAmpMatrix u
  have h2 := isOneDimPosRay_derivedPos hP (fun i ↦ pendulumAmpMatrix i 2)
  have h3 := isOneDimPosRay_derivedPos hP (fun i ↦ pendulumAmpMatrix i 3)
  let θ₀ : ℝ := Real.pi / 3
  have hθ₀ : 0 < θ₀ := by positivity
  have hθpi : θ₀ < Real.pi := by dsimp [θ₀]; linarith [Real.pi_pos]
  have hsin : Real.sin (θ₀ / 2) = 1 / 2 := by
    rw [show θ₀ / 2 = Real.pi / 6 by dsimp [θ₀]; ring, Real.sin_pi_div_six]
  have hK : 0 < TauCeti.Real.legendreK (Real.sin (θ₀ / 2)) :=
    TauCeti.Real.legendreK_pos (by rw [hsin]; norm_num)
  let ω₀ : ℝ := Real.pi / 2 / TauCeti.Real.legendreK (Real.sin (θ₀ / 2))
  have hω₀ : 0 < ω₀ := by positivity
  let Q : QPlus P pendulumAmpMatrix := ⟨fun ℓ ↦ match ℓ with
    | 0 => uQ 0
    | 1 => uQ 1
    | 2 => ⟨ω₀ • (uQ 2).1, h2.smul_mem hω₀ (uQ 2).2⟩
    | 3 => ⟨θ₀ • (uQ 3).1, h3.smul_mem hθ₀ (uQ 3).2⟩⟩
  let Q' : QPlus P pendulumAmpMatrix := ⟨fun ℓ ↦ match ℓ with
    | 0 => uQ 0
    | 1 => uQ 1
    | 2 => ⟨(2 * ω₀) • (uQ 2).1, h2.smul_mem (by positivity) (uQ 2).2⟩
    | 3 => ⟨θ₀ • (uQ 3).1, h3.smul_mem hθ₀ (uQ 3).2⟩⟩
  have hangQ : pendulumAmpAngle Q = θ₀ := by
    rw [pendulumAmpAngle_eq_piGroup hP Q, (pendulumAmpPiGroup_val hP u Q).2]
    simp [Q, uQ]
  have hangQ' : pendulumAmpAngle Q' = θ₀ := by
    rw [pendulumAmpAngle_eq_piGroup hP Q', (pendulumAmpPiGroup_val hP u Q').2]
    simp [Q', uQ]
  have hdomQ : Q ∈ pendulumAmpDomain P := by rw [mem_pendulumAmpDomain_iff, hangQ]; exact hθpi
  have hdomQ' : Q' ∈ pendulumAmpDomain P := by rw [mem_pendulumAmpDomain_iff, hangQ']; exact hθpi
  have hlawQ : pendulumExactLaw (pendulumAmpPiGroup hP Q) = 0 := by
    rw [pendulumExactLaw, (pendulumAmpPiGroup_val hP u Q).1, (pendulumAmpPiGroup_val hP u Q).2]
    simp [Q, uQ, ω₀]
  have hlawQ' : pendulumExactLaw (pendulumAmpPiGroup hP Q') ≠ 0 := by
    rw [pendulumExactLaw, (pendulumAmpPiGroup_val hP u Q').1,
      (pendulumAmpPiGroup_val hP u Q').2]
    have h0' : rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ pendulumAmpMatrix i 0))
        (uQ 0).2 (Q' 0).1 = 1 := by simp [Q', uQ]
    have h1' : rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ pendulumAmpMatrix i 1))
        (uQ 1).2 (Q' 1).1 = 1 := by simp [Q', uQ]
    have h2' : rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ pendulumAmpMatrix i 2))
        (uQ 2).2 (Q' 2).1 = 2 * ω₀ := by simp [Q', uQ]
    have h3' : rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ pendulumAmpMatrix i 3))
        (uQ 3).2 (Q' 3).1 = θ₀ := by simp [Q', uQ]
    rw [h0', h1', h2', h3', div_one, one_mul]
    have hne : ω₀ ^ 2 ≠ 0 := pow_ne_zero 2 hω₀.ne'
    change (2 * ω₀) ^ 2 - ω₀ ^ 2 ≠ 0
    have h3 : (2 * ω₀) ^ 2 - ω₀ ^ 2 = 3 * ω₀ ^ 2 := by ring
    rw [h3]
    exact mul_ne_zero (by norm_num) hne
  exact ⟨Q, Q', hdomQ, hangQ, (pendulumAmpDimLaw_eq_zero_iff hP hdomQ).mpr hlawQ,
    hlawQ, hdomQ', hlawQ'⟩

end Papers.arxiv_2404_19305
