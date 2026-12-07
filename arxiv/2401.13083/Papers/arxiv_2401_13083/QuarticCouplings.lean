module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leia Barrowes, Fred C. Adams, Anthony M.
   Bloch, John T. Giblin,, Scott Watson, "Generalized Models for Inflationary Preheating:
   Oscillations and Symmetries", arXiv:2401.13083 (v3), https://arxiv.org/abs/2401.13083, DOI:
   https://doi.org/10.1103/PhysRevD.110.123511. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperLib.Analysis.ODE.HarmonicOscillator
public import Papers.arxiv_2401_13083.InflatonOscillator
public import Papers.arxiv_2401_13083.HillParametricResonance
public import Papers.arxiv_2401_13083.MixedCosmology

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Quartic Couplings, Potential Coercivity, and Verified Source Discrepancies

Formalizes Section 6 (potential bounding), Appendix C.1–C.4 (exclusion of quartic couplings), and
verified source discrepancies in Barrowes–Adams–Bloch–Giblin–Watson (`arXiv:2401.13083v3`) under
standard Lean axioms:
1. Full conformal two-field potential `fullQuarticPotential`, trilinear reheating specialization
   `trilinearReheatPotential`, unboundedness below at `λ_χ = 0`
   (`trilinearReheatPotential_unboundedBelow`), and quartic coercivity for
   `λ > 0, λ_χ > 0, m_χ ≥ 0` (`trilinearReheatPotential_bddBelow_coercive`).
2. First quartic coupling `g₁ φ³ χ` forced harmonic oscillator (`quarticCubeFirstOrder`,
   `quarticTrialProfile_cube_decomp`, `firstQuarticForcing`), exact non-resonant particular
   solution via `ODE.multiCosineHarmonicSol` and global boundedness
   (`firstQuarticNonresParticular`, `isForcedHarmonicSol_firstQuarticNonres`,
   `firstQuarticNonresParticular_sol_and_bdd`), and resonant linear-growth particular solution
   and unboundedness (`firstQuarticResParticular`, `firstQuarticResParticular_sol`,
   `firstQuarticResParticular_unbounded`).
3. Second quartic coupling `g₂ φ² χ²` Hill reduction (`quarticSqFirstOrder`,
   `quarticTrialProfile_sq_decomp`, `secondQuarticHillA`, `secondQuarticHillQ`,
   `mixedLeadingOrderEps`, `isSecondQuarticFirstOrderODE_iff_isHillSol`), conformal invariance
   (`secondQuarticConformalInvariant`), and third quartic coupling `g₃ φ χ³` effective nonlinear
   mode frequency (`thirdQuarticEffectiveFreqSq`, `IsThirdQuarticModeSol`,
   `thirdQuarticPotential_deriv_chi`).
4. Genuine-carrier counterexamples and exact repair identities for compiled source discrepancies
   (`erratum_period_factor_four`, `erratum_pure_quartic_eos_half`,
   `erratum_physical_time_canonical_field`, `erratum_fluctuation_eom_second_variation`,
   `erratum_first_quartic_particular_sign`, `erratum_initial_quarter_period_sign`,
   `erratum_growth_hubble_exponent`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_13083

open Real Filter Set PaperLib

/-! ### 1. Quartic Reheat Potential Bounding and Coercivity -/

/-- General two-field quartic and trilinear potential `V(φ, χ)`. -/
def fullQuarticPotential (m lam mChi lamChi sigma g1 g2 g3 φ χ : ℝ) : ℝ :=
  m ^ 2 / 2 * φ ^ 2 + lam / 4 * φ ^ 4 + mChi ^ 2 / 2 * χ ^ 2 + lamChi / 4 * χ ^ 4 +
    sigma * φ * χ ^ 2 + g1 * φ ^ 3 * χ + g2 * φ ^ 2 * χ ^ 2 + g3 * φ * χ ^ 3

/-- Definitional equality for `fullQuarticPotential`. -/
theorem fullQuarticPotential_def (m lam mChi lamChi sigma g1 g2 g3 φ χ : ℝ) :
    fullQuarticPotential m lam mChi lamChi sigma g1 g2 g3 φ χ =
      m ^ 2 / 2 * φ ^ 2 + lam / 4 * φ ^ 4 + mChi ^ 2 / 2 * χ ^ 2 + lamChi / 4 * χ ^ 4 +
        sigma * φ * χ ^ 2 + g1 * φ ^ 3 * χ + g2 * φ ^ 2 * χ ^ 2 + g3 * φ * χ ^ 3 := (rfl)

/-- Evaluation lemma for `fullQuarticPotential`. -/
@[simp]
theorem fullQuarticPotential_apply (m lam mChi lamChi sigma g1 g2 g3 φ χ : ℝ) :
    fullQuarticPotential m lam mChi lamChi sigma g1 g2 g3 φ χ =
      m ^ 2 / 2 * φ ^ 2 + lam / 4 * φ ^ 4 + mChi ^ 2 / 2 * χ ^ 2 + lamChi / 4 * χ ^ 4 +
        sigma * φ * χ ^ 2 + g1 * φ ^ 3 * χ + g2 * φ ^ 2 * χ ^ 2 + g3 * φ * χ ^ 3 := (rfl)

/-- Trilinear reheating potential with quartic reheat self-coupling `λ_χ χ⁴ / 4`. -/
def trilinearReheatPotential (lam mChi lamChi sigma φ χ : ℝ) : ℝ :=
  fullQuarticPotential 0 lam mChi lamChi sigma 0 0 0 φ χ

/-- Definitional equality for `trilinearReheatPotential`. -/
theorem trilinearReheatPotential_def (lam mChi lamChi sigma φ χ : ℝ) :
    trilinearReheatPotential lam mChi lamChi sigma φ χ =
      fullQuarticPotential 0 lam mChi lamChi sigma 0 0 0 φ χ := (rfl)

/-- Evaluation lemma for `trilinearReheatPotential`. -/
@[simp]
theorem trilinearReheatPotential_apply (lam mChi lamChi sigma φ χ : ℝ) :
    trilinearReheatPotential lam mChi lamChi sigma φ χ =
      lam / 4 * φ ^ 4 + mChi ^ 2 / 2 * χ ^ 2 + lamChi / 4 * χ ^ 4 + sigma * φ * χ ^ 2 := by
  rw [trilinearReheatPotential_def, fullQuarticPotential_apply]; ring

/-- Effective mode frequency `A_eff = A + λ_χ χ_k²` in the quartic-reheat Hill equation. -/
def quarticReheatEffectiveA (A lamChi χ : ℝ) : ℝ := A + lamChi * χ ^ 2

/-- Definitional equality for `quarticReheatEffectiveA`. -/
theorem quarticReheatEffectiveA_def (A lamChi χ : ℝ) :
    quarticReheatEffectiveA A lamChi χ = A + lamChi * χ ^ 2 := (rfl)

/-- Evaluation lemma for `quarticReheatEffectiveA`. -/
@[simp]
theorem quarticReheatEffectiveA_apply (A lamChi χ : ℝ) :
    quarticReheatEffectiveA A lamChi χ = A + lamChi * χ ^ 2 := (rfl)

/-- Algebraic equivalence between the cubic self-force `λ_χ χ³` and the effective Hill shift
`A ↦ A + λ_χ χ²`. -/
theorem quarticReheatEffectiveA_mul_eq (k mChi sigma amp0 omega lamChi φR χ : ℝ)
    (hω : omega ≠ 0) :
    lamChi * χ ^ 3 + (4 * (k ^ 2 + mChi ^ 2) / omega ^ 2 +
        8 * sigma * amp0 / omega ^ 2 * φR) * χ =
      (quarticReheatEffectiveA (hillFreqParam k mChi omega) lamChi χ +
        2 * hillForcingParam sigma amp0 omega * φR) * χ := by
  rw [quarticReheatEffectiveA_apply, hillFreqParam_apply, hillForcingParam_apply]
  field_simp [hω]; ring

/-- Without quartic reheat self-coupling (`λ_χ = 0`), any nonzero trilinear coupling `σ ≠ 0`
makes `trilinearReheatPotential` unbounded from below. -/
theorem trilinearReheatPotential_unboundedBelow (lam mChi : ℝ) {sigma : ℝ} (hσ : sigma ≠ 0) :
    ∀ M : ℝ, ∃ φ χ : ℝ, trilinearReheatPotential lam mChi 0 sigma φ χ < M := by
  intro M
  let φ : ℝ := -((mChi ^ 2 + 2) / (2 * sigma))
  let R : ℝ := max 0 (lam / 4 * φ ^ 4 - M) + 1
  use φ, √R
  have hR_pos : 0 < R := lt_of_le_of_lt (le_max_left 0 _) (lt_add_one _)
  have hR_gt : lam / 4 * φ ^ 4 - M < R := lt_of_le_of_lt (le_max_right 0 _) (lt_add_one _)
  rw [trilinearReheatPotential_apply, Real.sq_sqrt hR_pos.le]
  have hcancel : mChi ^ 2 / 2 * R + sigma * φ * R = -R := by dsimp [φ]; field_simp [hσ]; ring
  linarith

/-- Positive quartic couplings `λ > 0` and `λ_χ > 0` (with `m_χ ≥ 0`) make
`trilinearReheatPotential` coercive in `φ⁴ + χ⁴` and globally bounded from below on `ℝ × ℝ`. -/
theorem trilinearReheatPotential_bddBelow_coercive {lam mChi lamChi : ℝ} (sigma : ℝ)
    (hlam : 0 < lam) (hlamChi : 0 < lamChi) (_hmChi : 0 ≤ mChi) :
    ∃ c > 0, ∃ C : ℝ, ∀ φ χ : ℝ,
      c * (φ ^ 4 + χ ^ 4) - C ≤ trilinearReheatPotential lam mChi lamChi sigma φ χ := by
  let c : ℝ := min (lam / 8) (lamChi / 8)
  let K : ℝ := 2 * sigma ^ 2 / lamChi
  let C : ℝ := 2 * K ^ 2 / lam
  refine ⟨c, lt_min (by positivity) (by positivity), C, fun φ χ ↦ ?_⟩
  rw [trilinearReheatPotential_apply]
  have hchi : -K * φ ^ 2 ≤ lamChi / 8 * χ ^ 4 + sigma * φ * χ ^ 2 := by
    have hid : lamChi / 8 * χ ^ 4 + sigma * φ * χ ^ 2 + K * φ ^ 2 =
        2 / lamChi * (lamChi / 4 * χ ^ 2 + sigma * φ) ^ 2 := by
      dsimp [K]; field_simp [hlamChi.ne']; ring
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 / lamChi)
      (sq_nonneg (lamChi / 4 * χ ^ 2 + sigma * φ))]
  have hphi : -C ≤ lam / 8 * φ ^ 4 - K * φ ^ 2 := by
    have hid : lam / 8 * φ ^ 4 - K * φ ^ 2 + C =
        2 / lam * (lam / 4 * φ ^ 2 - K) ^ 2 := by dsimp [C]; field_simp [hlam.ne']; ring
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 / lam) (sq_nonneg (lam / 4 * φ ^ 2 - K))]
  have hc_le : c * (φ ^ 4 + χ ^ 4) ≤ lam / 8 * φ ^ 4 + lamChi / 8 * χ ^ 4 := by
    nlinarith [min_le_left (lam / 8) (lamChi / 8), min_le_right (lam / 8) (lamChi / 8),
      sq_nonneg (φ ^ 2), sq_nonneg (χ ^ 2),
      show φ ^ 4 = (φ ^ 2) ^ 2 by ring, show χ ^ 4 = (χ ^ 2) ^ 2 by ring]
  linarith [show 0 ≤ mChi ^ 2 / 2 * χ ^ 2 by positivity]

/-! ### 2. First Quartic Coupling `g₁ φ³ χ`: Forced Oscillator Solutions -/

/-- `O(ε)` three-harmonic truncation of `quarticTrialProfile ε θ ^ 3`. -/
def quarticCubeFirstOrder (ε θ : ℝ) : ℝ :=
  (12 - 6 * ε) / 16 * Real.cos θ + (4 + 3 * ε) / 16 * Real.cos (3 * θ) +
    3 * ε / 16 * Real.cos (5 * θ)

/-- Definitional equality for `quarticCubeFirstOrder`. -/
theorem quarticCubeFirstOrder_def (ε θ : ℝ) :
    quarticCubeFirstOrder ε θ =
      (12 - 6 * ε) / 16 * Real.cos θ + (4 + 3 * ε) / 16 * Real.cos (3 * θ) +
        3 * ε / 16 * Real.cos (5 * θ) := (rfl)

/-- Evaluation lemma for `quarticCubeFirstOrder`. -/
@[simp]
theorem quarticCubeFirstOrder_apply (ε θ : ℝ) :
    quarticCubeFirstOrder ε θ =
      (12 - 6 * ε) / 16 * Real.cos θ + (4 + 3 * ε) / 16 * Real.cos (3 * θ) +
        3 * ε / 16 * Real.cos (5 * θ) := (rfl)

private lemma cos_five_mul (θ : ℝ) :
    Real.cos (5 * θ) = 16 * Real.cos θ ^ 5 - 20 * Real.cos θ ^ 3 + 5 * Real.cos θ := by
  rw [show 5 * θ = 3 * θ + 2 * θ by ring, Real.cos_add, Real.cos_three_mul, Real.cos_two_mul,
    Real.sin_three_mul, Real.sin_two_mul]
  have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := eq_sub_of_add_eq (Real.sin_sq_add_cos_sq θ)
  have hs4 : Real.sin θ ^ 3 * Real.sin θ = (Real.sin θ ^ 2) ^ 2 := by ring
  calc
    (4 * Real.cos θ ^ 3 - 3 * Real.cos θ) * (2 * Real.cos θ ^ 2 - 1) -
        (3 * Real.sin θ - 4 * Real.sin θ ^ 3) * (2 * Real.sin θ * Real.cos θ)
      = (4 * Real.cos θ ^ 3 - 3 * Real.cos θ) * (2 * Real.cos θ ^ 2 - 1) -
          6 * Real.cos θ * Real.sin θ ^ 2 +
          8 * Real.cos θ * (Real.sin θ ^ 3 * Real.sin θ) := by ring
    _ = 16 * Real.cos θ ^ 5 - 20 * Real.cos θ ^ 3 + 5 * Real.cos θ := by rw [hs4, hs]; ring

/-- Exact `O(ε²)` remainder identity and uniform bound for `quarticTrialProfile ε θ ^ 3`. -/
theorem quarticTrialProfile_cube_decomp (ε θ : ℝ) :
    quarticTrialProfile ε θ ^ 3 - quarticCubeFirstOrder ε θ =
      ε ^ 2 * Real.cos θ ^ 3 * Real.sin θ ^ 4 * (3 - ε * Real.sin θ ^ 2) ∧
    |quarticTrialProfile ε θ ^ 3 - quarticCubeFirstOrder ε θ| ≤ ε ^ 2 * (3 + |ε|) := by
  have hid : quarticTrialProfile ε θ ^ 3 - quarticCubeFirstOrder ε θ =
      ε ^ 2 * Real.cos θ ^ 3 * Real.sin θ ^ 4 * (3 - ε * Real.sin θ ^ 2) := by
    rw [quarticTrialProfile_apply, quarticCubeFirstOrder_apply, Real.cos_three_mul, cos_five_mul,
      show Real.sin θ ^ 4 = (Real.sin θ ^ 2) ^ 2 by ring,
      eq_sub_of_add_eq (Real.sin_sq_add_cos_sq θ)]
    ring
  refine ⟨hid, ?_⟩
  rw [hid, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
  have hc : |Real.cos θ| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
  have hs : |Real.sin θ| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ)
  have h3 : |3 - ε * Real.sin θ ^ 2| ≤ 3 + |ε| := by
    have htri := abs_sub (3 : ℝ) (ε * Real.sin θ ^ 2)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_mul,
      abs_of_nonneg (sq_nonneg (Real.sin θ))] at htri
    nlinarith [abs_nonneg ε, Real.sin_sq_le_one θ]
  have hprod1 : |ε| ^ 2 * |Real.cos θ| ^ 3 * |Real.sin θ| ^ 4 ≤ ε ^ 2 := by
    rw [sq_abs]
    exact (mul_le_of_le_one_right (by positivity) hs).trans
      (mul_le_of_le_one_right (sq_nonneg ε) hc)
  exact (mul_le_mul hprod1 h3 (abs_nonneg _) (sq_nonneg ε)).trans_eq (by ring)

/-- Leading-order `O(ε)` first-quartic forcing `g₁ Φ³ quarticCubeFirstOrder(ε, ω t)`
for `χ_k'' + (k² + m_χ²) χ_k = -firstQuarticForcing`. -/
def firstQuarticForcing (g1 amp omega ε t : ℝ) : ℝ :=
  g1 * amp ^ 3 * quarticCubeFirstOrder ε (omega * t)

/-- Definitional equality for `firstQuarticForcing`. -/
theorem firstQuarticForcing_def (g1 amp omega ε t : ℝ) :
    firstQuarticForcing g1 amp omega ε t =
      g1 * amp ^ 3 * quarticCubeFirstOrder ε (omega * t) := (rfl)

/-- Evaluation lemma for `firstQuarticForcing`. -/
@[simp]
theorem firstQuarticForcing_apply (g1 amp omega ε t : ℝ) :
    firstQuarticForcing g1 amp omega ε t =
      g1 * amp ^ 3 * quarticCubeFirstOrder ε (omega * t) := (rfl)

/-- Sign-corrected non-resonant particular solution of
`χ_k'' + (k² + m_χ²) χ_k = -firstQuarticForcing g1 amp omega ε t`. -/
def firstQuarticNonresParticular (k mChi g1 amp omega ε t : ℝ) : ℝ :=
  -g1 * amp ^ 3 *
    ((12 - 6 * ε) / 16 * Real.cos (omega * t) / (k ^ 2 + mChi ^ 2 - omega ^ 2) +
      (4 + 3 * ε) / 16 * Real.cos (3 * omega * t) / (k ^ 2 + mChi ^ 2 - 9 * omega ^ 2) +
      3 * ε / 16 * Real.cos (5 * omega * t) / (k ^ 2 + mChi ^ 2 - 25 * omega ^ 2))

/-- Definitional equality for `firstQuarticNonresParticular`. -/
theorem firstQuarticNonresParticular_def (k mChi g1 amp omega ε t : ℝ) :
    firstQuarticNonresParticular k mChi g1 amp omega ε t =
      -g1 * amp ^ 3 *
        ((12 - 6 * ε) / 16 * Real.cos (omega * t) / (k ^ 2 + mChi ^ 2 - omega ^ 2) +
          (4 + 3 * ε) / 16 * Real.cos (3 * omega * t) / (k ^ 2 + mChi ^ 2 - 9 * omega ^ 2) +
          3 * ε / 16 * Real.cos (5 * omega * t) / (k ^ 2 + mChi ^ 2 - 25 * omega ^ 2)) := (rfl)

/-- Evaluation lemma for `firstQuarticNonresParticular`. -/
@[simp]
theorem firstQuarticNonresParticular_apply (k mChi g1 amp omega ε t : ℝ) :
    firstQuarticNonresParticular k mChi g1 amp omega ε t =
      -g1 * amp ^ 3 *
        ((12 - 6 * ε) / 16 * Real.cos (omega * t) / (k ^ 2 + mChi ^ 2 - omega ^ 2) +
          (4 + 3 * ε) / 16 * Real.cos (3 * omega * t) / (k ^ 2 + mChi ^ 2 - 9 * omega ^ 2) +
          3 * ε / 16 * Real.cos (5 * omega * t) / (k ^ 2 + mChi ^ 2 - 25 * omega ^ 2)) := (rfl)

private def fqFreqVec (omega : ℝ) : Fin 3 → ℝ := ![omega, 3 * omega, 5 * omega]

private def fqAmpVec (g1 amp ε : ℝ) : Fin 3 → ℝ :=
  ![g1 * amp ^ 3 * ((12 - 6 * ε) / 16),
    g1 * amp ^ 3 * ((4 + 3 * ε) / 16),
    g1 * amp ^ 3 * (3 * ε / 16)]

private def fqModalVec (k mChi g1 amp omega ε : ℝ) : Fin 3 → ℝ :=
  fun j ↦ ODE.harmonicModalCoeff √(k ^ 2 + mChi ^ 2) (fqFreqVec omega j) (fqAmpVec g1 amp ε j)

/-- Identification of `firstQuarticNonresParticular` with `ODE.multiCosineHarmonicSol` on `Fin 3`
when `v = u = harmonicModalCoeff √(k² + m_χ²)`. -/
theorem firstQuarticNonresParticular_eq_multiCosine (k mChi g1 amp omega ε t : ℝ) :
    let lam := √(k ^ 2 + mChi ^ 2)
    let ωVec : Fin 3 → ℝ := ![omega, 3 * omega, 5 * omega]
    let fVec : Fin 3 → ℝ :=
      ![g1 * amp ^ 3 * ((12 - 6 * ε) / 16),
        g1 * amp ^ 3 * ((4 + 3 * ε) / 16),
        g1 * amp ^ 3 * (3 * ε / 16)]
    let uVec : Fin 3 → ℝ := fun j ↦ ODE.harmonicModalCoeff lam (ωVec j) (fVec j)
    firstQuarticNonresParticular k mChi g1 amp omega ε t =
      ODE.multiCosineHarmonicSol Finset.univ lam ωVec uVec uVec t := by
  intro lam ωVec fVec uVec
  have hlam2 : lam ^ 2 = k ^ 2 + mChi ^ 2 := Real.sq_sqrt (by positivity)
  unfold ODE.multiCosineHarmonicSol
  rw [Fin.sum_univ_three]
  dsimp [uVec, ωVec, fVec]
  simp only [ODE.harmonicModalCoeff, hlam2, sub_self, zero_mul, zero_add]
  rw [firstQuarticNonresParticular_apply]
  have hdiv (a b c : ℝ) : a / (b - c) = -(a / (c - b)) := by rw [← neg_sub c b, div_neg]
  rw [hdiv _ (omega ^ 2), hdiv _ ((3 * omega) ^ 2), hdiv _ ((5 * omega) ^ 2),
    show (3 * omega) ^ 2 = 9 * omega ^ 2 by ring,
    show (5 * omega) ^ 2 = 25 * omega ^ 2 by ring]; ring

/-- Non-resonant forced harmonic oscillator IVP solution via
`ODE.isForcedHarmonicSol_multiCosineHarmonicSol_of_ne`: for any initial modal weights `vVec`,
`ODE.multiCosineHarmonicSol` solves `y'' + (k² + m_χ²) y = -firstQuarticForcing`
whenever `k² + m_χ² ∉ {ω², 9 ω², 25 ω²}`. -/
theorem isForcedHarmonicSol_firstQuarticNonres (k mChi g1 amp omega ε : ℝ) (vVec : Fin 3 → ℝ)
    (hnonres : k ^ 2 + mChi ^ 2 ∉ ({omega ^ 2, 9 * omega ^ 2, 25 * omega ^ 2} : Set ℝ)) :
    let lam := √(k ^ 2 + mChi ^ 2)
    let ωVec : Fin 3 → ℝ := ![omega, 3 * omega, 5 * omega]
    let fVec : Fin 3 → ℝ :=
      ![g1 * amp ^ 3 * ((12 - 6 * ε) / 16),
        g1 * amp ^ 3 * ((4 + 3 * ε) / 16),
        g1 * amp ^ 3 * (3 * ε / 16)]
    let uVec : Fin 3 → ℝ := fun j ↦ ODE.harmonicModalCoeff lam (ωVec j) (fVec j)
    ODE.IsForcedHarmonicSol lam (firstQuarticForcing g1 amp omega ε) (∑ j : Fin 3, vVec j) 0
      (ODE.multiCosineHarmonicSol Finset.univ lam ωVec uVec vVec) := by
  change ODE.IsForcedHarmonicSol √(k ^ 2 + mChi ^ 2) (firstQuarticForcing g1 amp omega ε)
    (∑ j : Fin 3, vVec j) 0
    (ODE.multiCosineHarmonicSol Finset.univ √(k ^ 2 + mChi ^ 2) (fqFreqVec omega)
      (fqModalVec k mChi g1 amp omega ε) vVec)
  have hlam2 : √(k ^ 2 + mChi ^ 2) ^ 2 = k ^ 2 + mChi ^ 2 := Real.sq_sqrt (by positivity)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnonres
  have hF : (fun t ↦ ∑ j ∈ (Finset.univ : Finset (Fin 3)),
        fqAmpVec g1 amp ε j * Real.cos (fqFreqVec omega j * t)) =
      firstQuarticForcing g1 amp omega ε := by
    ext t; rw [Fin.sum_univ_three, firstQuarticForcing_apply, quarticCubeFirstOrder_apply]
    dsimp [fqAmpVec, fqFreqVec]
    rw [show 3 * omega * t = 3 * (omega * t) by ring,
      show 5 * omega * t = 5 * (omega * t) by ring]; ring
  rw [← hF]
  refine ODE.isForcedHarmonicSol_multiCosineHarmonicSol_of_ne Finset.univ √(k ^ 2 + mChi ^ 2)
    (fqFreqVec omega) (fqAmpVec g1 amp ε) vVec fun j _ ↦ ?_
  fin_cases j
  · change omega ^ 2 ≠ _; rw [hlam2]; exact Ne.symm hnonres.1
  · change (3 * omega) ^ 2 ≠ _
    rw [hlam2, show (3 * omega) ^ 2 = 9 * omega ^ 2 by ring]; exact Ne.symm hnonres.2.1
  · change (5 * omega) ^ 2 ≠ _
    rw [hlam2, show (5 * omega) ^ 2 = 25 * omega ^ 2 by ring]; exact Ne.symm hnonres.2.2

/-- Under non-resonance `k² + m_χ² ∉ {ω², 9 ω², 25 ω²}`, `firstQuarticNonresParticular` solves
`y'' + (k² + m_χ²) y = -firstQuarticForcing` and is globally bounded on `ℝ`. -/
theorem firstQuarticNonresParticular_sol_and_bdd (k mChi g1 amp omega ε : ℝ)
    (hnonres : k ^ 2 + mChi ^ 2 ∉ ({omega ^ 2, 9 * omega ^ 2, 25 * omega ^ 2} : Set ℝ)) :
    let lam := √(k ^ 2 + mChi ^ 2)
    let y := firstQuarticNonresParticular k mChi g1 amp omega ε
    ODE.IsForcedHarmonicSol lam (firstQuarticForcing g1 amp omega ε) (y 0) 0 y ∧
    ∃ y' : ℝ → ℝ, (∀ t, HasDerivAt y (y' t) t) ∧
      (∀ t, HasDerivAt y' (-((k ^ 2 + mChi ^ 2) * y t) - firstQuarticForcing g1 amp omega ε t) t) ∧
      ∃ B : ℝ, ∀ t : ℝ, |y t| ≤ B := by
  intro lam y
  let uVec := fqModalVec k mChi g1 amp omega ε
  have hy_eq : y = ODE.multiCosineHarmonicSol Finset.univ lam (fqFreqVec omega) uVec uVec :=
    funext (firstQuarticNonresParticular_eq_multiCosine k mChi g1 amp omega ε)
  have hsol : ODE.IsForcedHarmonicSol lam (firstQuarticForcing g1 amp omega ε) (y 0) 0 y := by
    rw [show y 0 = ∑ j : Fin 3, uVec j by rw [hy_eq, ODE.multiCosineHarmonicSol_zero], hy_eq]
    exact isForcedHarmonicSol_firstQuarticNonres k mChi g1 amp omega ε uVec hnonres
  have hlam2 : lam ^ 2 = k ^ 2 + mChi ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨y', hy1, hy2, -, -⟩ := (ODE.isForcedHarmonicSol_iff _ _ _ _ _).mp hsol
  refine ⟨hsol, y', hy1, fun t ↦ (hy2 t).congr_deriv (by rw [hlam2]; ring),
    |g1 * amp ^ 3| * (|(12 - 6 * ε) / 16 / (k ^ 2 + mChi ^ 2 - omega ^ 2)| +
      |(4 + 3 * ε) / 16 / (k ^ 2 + mChi ^ 2 - 9 * omega ^ 2)| +
      |3 * ε / 16 / (k ^ 2 + mChi ^ 2 - 25 * omega ^ 2)|), fun t ↦ ?_⟩
  dsimp [y]
  rw [firstQuarticNonresParticular_apply,
    show -g1 * amp ^ 3 = -(g1 * amp ^ 3) by ring, neg_mul, abs_neg, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hterm (c d θ : ℝ) : |c * Real.cos θ / d| ≤ |c / d| := by
    rw [mul_div_right_comm, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)
  linarith [abs_add_le
      ((12 - 6 * ε) / 16 * Real.cos (omega * t) / (k ^ 2 + mChi ^ 2 - omega ^ 2) +
        (4 + 3 * ε) / 16 * Real.cos (3 * omega * t) / (k ^ 2 + mChi ^ 2 - 9 * omega ^ 2))
      (3 * ε / 16 * Real.cos (5 * omega * t) / (k ^ 2 + mChi ^ 2 - 25 * omega ^ 2)),
    abs_add_le ((12 - 6 * ε) / 16 * Real.cos (omega * t) / (k ^ 2 + mChi ^ 2 - omega ^ 2))
      ((4 + 3 * ε) / 16 * Real.cos (3 * omega * t) / (k ^ 2 + mChi ^ 2 - 9 * omega ^ 2)),
    hterm ((12 - 6 * ε) / 16) (k ^ 2 + mChi ^ 2 - omega ^ 2) (omega * t),
    hterm ((4 + 3 * ε) / 16) (k ^ 2 + mChi ^ 2 - 9 * omega ^ 2) (3 * omega * t),
    hterm (3 * ε / 16) (k ^ 2 + mChi ^ 2 - 25 * omega ^ 2) (5 * omega * t)]

/-- Sign-corrected resonant particular solution at fundamental resonance `k² + m_χ² = ω²`. -/
def firstQuarticResParticular (k mChi g1 amp omega ε t : ℝ) : ℝ :=
  -g1 * amp ^ 3 *
    ((12 - 6 * ε) / 16 * (t * Real.sin (omega * t) / (2 * omega)) +
      (4 + 3 * ε) / 16 * Real.cos (3 * omega * t) / (k ^ 2 + mChi ^ 2 - 9 * omega ^ 2) +
      3 * ε / 16 * Real.cos (5 * omega * t) / (k ^ 2 + mChi ^ 2 - 25 * omega ^ 2))

/-- Definitional equality for `firstQuarticResParticular`. -/
theorem firstQuarticResParticular_def (k mChi g1 amp omega ε t : ℝ) :
    firstQuarticResParticular k mChi g1 amp omega ε t =
      -g1 * amp ^ 3 *
        ((12 - 6 * ε) / 16 * (t * Real.sin (omega * t) / (2 * omega)) +
          (4 + 3 * ε) / 16 * Real.cos (3 * omega * t) / (k ^ 2 + mChi ^ 2 - 9 * omega ^ 2) +
          3 * ε / 16 * Real.cos (5 * omega * t) / (k ^ 2 + mChi ^ 2 - 25 * omega ^ 2)) := (rfl)

/-- Evaluation lemma for `firstQuarticResParticular`. -/
@[simp]
theorem firstQuarticResParticular_apply (k mChi g1 amp omega ε t : ℝ) :
    firstQuarticResParticular k mChi g1 amp omega ε t =
      -g1 * amp ^ 3 *
        ((12 - 6 * ε) / 16 * (t * Real.sin (omega * t) / (2 * omega)) +
          (4 + 3 * ε) / 16 * Real.cos (3 * omega * t) / (k ^ 2 + mChi ^ 2 - 9 * omega ^ 2) +
          3 * ε / 16 * Real.cos (5 * omega * t) / (k ^ 2 + mChi ^ 2 - 25 * omega ^ 2)) := (rfl)

private lemma hasDerivAt_tsin_div (omega t : ℝ) :
    HasDerivAt (fun s ↦ s * Real.sin (omega * s) / (2 * omega))
      ((Real.sin (omega * t) + omega * t * Real.cos (omega * t)) / (2 * omega)) t := by
  have hs : HasDerivAt (fun s ↦ Real.sin (omega * s)) (omega * Real.cos (omega * t)) t :=
    ((Real.hasDerivAt_sin (omega * t)).comp t
      ((hasDerivAt_id t).const_mul omega)).congr_deriv (by ring)
  exact (((hasDerivAt_id t).mul hs).div_const (2 * omega)).congr_deriv
    (by simp only [id_eq]; ring)

private lemma hasDerivAt_tsin_div_deriv (omega t : ℝ) :
    HasDerivAt (fun s ↦ (Real.sin (omega * s) + omega * s * Real.cos (omega * s)) / (2 * omega))
      ((2 * omega * Real.cos (omega * t) - omega ^ 2 * t * Real.sin (omega * t)) /
        (2 * omega)) t := by
  have hs : HasDerivAt (fun s ↦ Real.sin (omega * s)) (omega * Real.cos (omega * t)) t :=
    ((Real.hasDerivAt_sin (omega * t)).comp t
      ((hasDerivAt_id t).const_mul omega)).congr_deriv (by ring)
  have hc : HasDerivAt (fun s ↦ Real.cos (omega * s)) (-omega * Real.sin (omega * t)) t :=
    ((Real.hasDerivAt_cos (omega * t)).comp t
      ((hasDerivAt_id t).const_mul omega)).congr_deriv (by ring)
  exact ((hs.add (((hasDerivAt_id t).const_mul omega).mul hc)).div_const (2 * omega)).congr_deriv
    (by simp only [id_eq]; ring)

/-- At fundamental resonance `k² + m_χ² = ω²` (`ω ≠ 0`), `firstQuarticResParticular` solves
`y'' + (k² + m_χ²) y = -firstQuarticForcing`. -/
theorem firstQuarticResParticular_sol {k mChi g1 amp omega ε : ℝ}
    (hres : k ^ 2 + mChi ^ 2 = omega ^ 2) (hω : omega ≠ 0) :
    let y := firstQuarticResParticular k mChi g1 amp omega ε
    ∃ y' : ℝ → ℝ, (∀ t, HasDerivAt y (y' t) t) ∧
      (∀ t, HasDerivAt y'
        (-((k ^ 2 + mChi ^ 2) * y t) - firstQuarticForcing g1 amp omega ε t) t) := by
  intro y
  have h2ω : 2 * omega ≠ 0 := mul_ne_zero two_ne_zero hω
  have hd9 : k ^ 2 + mChi ^ 2 - 9 * omega ^ 2 = -8 * omega ^ 2 := by linarith
  have hd25 : k ^ 2 + mChi ^ 2 - 25 * omega ^ 2 = -24 * omega ^ 2 := by linarith
  have h8ω : -8 * omega ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hω)
  have h24ω : -24 * omega ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hω)
  let c1 := (12 - 6 * ε) / 16
  let c3 := (4 + 3 * ε) / 16 / (k ^ 2 + mChi ^ 2 - 9 * omega ^ 2)
  let c5 := 3 * ε / 16 / (k ^ 2 + mChi ^ 2 - 25 * omega ^ 2)
  let y' : ℝ → ℝ := fun t ↦ -g1 * amp ^ 3 *
    (c1 * ((Real.sin (omega * t) + omega * t * Real.cos (omega * t)) / (2 * omega)) -
      c3 * (3 * omega) * Real.sin (3 * omega * t) -
      c5 * (5 * omega) * Real.sin (5 * omega * t))
  refine ⟨y', fun t ↦ ?_, fun t ↦ ?_⟩
  · have hc3 := (((Real.hasDerivAt_cos (3 * omega * t)).comp t
        ((hasDerivAt_id t).const_mul (3 * omega))).const_mul c3).congr_deriv
        (show c3 * (-Real.sin (3 * omega * t) * (3 * omega * 1)) =
          -(c3 * (3 * omega) * Real.sin (3 * omega * t)) by ring)
    have hc5 := (((Real.hasDerivAt_cos (5 * omega * t)).comp t
        ((hasDerivAt_id t).const_mul (5 * omega))).const_mul c5).congr_deriv
        (show c5 * (-Real.sin (5 * omega * t) * (5 * omega * 1)) =
          -(c5 * (5 * omega) * Real.sin (5 * omega * t)) by ring)
    have hsum := (((hasDerivAt_tsin_div omega t).const_mul c1).add hc3).add hc5
    have hy_fun : y = fun s ↦ -g1 * amp ^ 3 *
        (c1 * (s * Real.sin (omega * s) / (2 * omega)) + c3 * Real.cos (3 * omega * s) +
          c5 * Real.cos (5 * omega * s)) := by
      ext s; dsimp [y, c1, c3, c5]; rw [firstQuarticResParticular_apply]; ring
    rw [hy_fun]; exact (hsum.const_mul (-g1 * amp ^ 3)).congr_deriv (by dsimp [y']; ring)
  · have hs3 := (((Real.hasDerivAt_sin (3 * omega * t)).comp t
        ((hasDerivAt_id t).const_mul (3 * omega))).const_mul (c3 * (3 * omega))).congr_deriv
        (show c3 * (3 * omega) * (Real.cos (3 * omega * t) * (3 * omega * 1)) =
          c3 * (9 * omega ^ 2) * Real.cos (3 * omega * t) by ring)
    have hs5 := (((Real.hasDerivAt_sin (5 * omega * t)).comp t
        ((hasDerivAt_id t).const_mul (5 * omega))).const_mul (c5 * (5 * omega))).congr_deriv
        (show c5 * (5 * omega) * (Real.cos (5 * omega * t) * (5 * omega * 1)) =
          c5 * (25 * omega ^ 2) * Real.cos (5 * omega * t) by ring)
    have hsum := (((hasDerivAt_tsin_div_deriv omega t).const_mul c1).sub hs3).sub hs5
    refine (hsum.const_mul (-g1 * amp ^ 3)).congr_deriv ?_
    dsimp [y, c1, c3, c5]
    rw [firstQuarticResParticular_apply, firstQuarticForcing_apply, quarticCubeFirstOrder_apply,
      hd9, hd25, hres, show 3 * (omega * t) = 3 * omega * t by ring,
      show 5 * (omega * t) = 5 * omega * t by ring]
    field_simp [hω, h2ω, h8ω, h24ω]; ring

/-- Unbounded linear growth of `firstQuarticResParticular` at fundamental resonance when
`ω ≠ 0`, `g₁ ≠ 0`, `amp ≠ 0`, and `ε ≠ 2`. -/
theorem firstQuarticResParticular_unbounded {k mChi g1 amp omega ε : ℝ}
    (hω : omega ≠ 0) (hg1 : g1 ≠ 0) (hamp : amp ≠ 0) (hε : ε ≠ 2) :
    ∀ M : ℝ, ∃ t : ℝ, M < |firstQuarticResParticular k mChi g1 amp omega ε t| := by
  intro M
  have hω_abs : 0 < |omega| := abs_pos.mpr hω
  have hc1_ne : (12 - 6 * ε) / 16 ≠ 0 := fun h0 ↦ hε (by linarith)
  let α : ℝ := |g1 * amp ^ 3| * (|(12 - 6 * ε) / 16| / (2 * |omega|))
  have hα : 0 < α := by
    dsimp [α]
    have h1 : 0 < |g1 * amp ^ 3| := abs_pos.mpr (mul_ne_zero hg1 (pow_ne_zero 3 hamp))
    have h2 : 0 < |(12 - 6 * ε) / 16| := abs_pos.mpr hc1_ne
    positivity
  let R : ℝ := |g1 * amp ^ 3| *
    (|(4 + 3 * ε) / 16 / (k ^ 2 + mChi ^ 2 - 9 * omega ^ 2)| +
      |3 * ε / 16 / (k ^ 2 + mChi ^ 2 - 25 * omega ^ 2)|)
  have hstep : 0 < α * (2 * Real.pi / |omega|) := mul_pos hα (div_pos (by positivity) hω_abs)
  obtain ⟨n, hn⟩ := exists_nat_gt ((max 0 M + R + 1) / (α * (2 * Real.pi / |omega|)))
  let t : ℝ := ((n : ℝ) + 1 / 4) * (2 * Real.pi / |omega|)
  use t
  have ht_pos : 0 < t := mul_pos (by positivity) (div_pos (by positivity) hω_abs)
  have hsin_abs : |Real.sin (omega * t)| = 1 := by
    rcases lt_or_gt_of_ne hω with hneg | hpos
    · have harg : omega * t = -(Real.pi / 2 + n * (2 * Real.pi)) := by
        dsimp [t]; rw [abs_of_neg hneg]; field_simp [hω]; ring
      rw [harg, Real.sin_neg, abs_neg, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, abs_one]
    · have harg : omega * t = Real.pi / 2 + n * (2 * Real.pi) := by
        dsimp [t]; rw [abs_of_pos hpos]; field_simp [hω]; ring
      rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, abs_one]
  let main := (12 - 6 * ε) / 16 * (t * Real.sin (omega * t) / (2 * omega))
  let rem := (4 + 3 * ε) / 16 * Real.cos (3 * omega * t) / (k ^ 2 + mChi ^ 2 - 9 * omega ^ 2) +
    3 * ε / 16 * Real.cos (5 * omega * t) / (k ^ 2 + mChi ^ 2 - 25 * omega ^ 2)
  have hexpr : |firstQuarticResParticular k mChi g1 amp omega ε t| =
      |g1 * amp ^ 3| * |main + rem| := by
    rw [firstQuarticResParticular_apply,
      show -g1 * amp ^ 3 * (main + (4 + 3 * ε) / 16 * Real.cos (3 * omega * t) /
          (k ^ 2 + mChi ^ 2 - 9 * omega ^ 2) +
        3 * ε / 16 * Real.cos (5 * omega * t) / (k ^ 2 + mChi ^ 2 - 25 * omega ^ 2)) =
        -(g1 * amp ^ 3) * (main + rem) by dsimp [main, rem]; ring,
      neg_mul, abs_neg, abs_mul]
  rw [hexpr]
  have hmain_abs : |main| = |(12 - 6 * ε) / 16| / (2 * |omega|) * t := by
    dsimp [main]
    have htsin : |t * Real.sin (omega * t) / (2 * omega)| = t / (2 * |omega|) := by
      rw [abs_div, abs_mul, abs_of_pos ht_pos, hsin_abs, mul_one, abs_mul, abs_of_pos two_pos]
    rw [abs_mul, htsin]; ring
  have hmain : |g1 * amp ^ 3| * |main| = α * t := by rw [hmain_abs]; dsimp [α]; ring
  have hrem : |g1 * amp ^ 3| * |rem| ≤ R := by
    dsimp [rem, R]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hterm (c d θ : ℝ) : |c * Real.cos θ / d| ≤ |c / d| := by
      rw [mul_div_right_comm, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)
    linarith [abs_add_le
        ((4 + 3 * ε) / 16 * Real.cos (3 * omega * t) / (k ^ 2 + mChi ^ 2 - 9 * omega ^ 2))
        (3 * ε / 16 * Real.cos (5 * omega * t) / (k ^ 2 + mChi ^ 2 - 25 * omega ^ 2)),
      hterm ((4 + 3 * ε) / 16) (k ^ 2 + mChi ^ 2 - 9 * omega ^ 2) (3 * omega * t),
      hterm (3 * ε / 16) (k ^ 2 + mChi ^ 2 - 25 * omega ^ 2) (5 * omega * t)]
  have htri_low : |g1 * amp ^ 3| * |main| - |g1 * amp ^ 3| * |rem| ≤
      |g1 * amp ^ 3| * |main + rem| := by
    have hsub := abs_sub_abs_le_abs_sub main (-rem)
    rw [abs_neg, sub_neg_eq_add] at hsub; nlinarith [abs_nonneg (g1 * amp ^ 3)]
  have hαt_gt : max 0 M + R + 1 < α * t :=
    ((div_lt_iff₀ hstep).mp hn).trans (by dsimp [t]; nlinarith [hstep])
  linarith [le_max_right 0 M]

/-! ### 3. Second and Third Quartic Couplings: Hill Reduction & Conformal Invariance -/

/-- `O(ε)` harmonic truncation of `quarticTrialProfile ε θ ^ 2`. -/
def quarticSqFirstOrder (ε θ : ℝ) : ℝ :=
  (1 - ε) / 2 + Real.cos (2 * θ) * (1 + ε * Real.cos (2 * θ)) / 2

/-- Definitional equality for `quarticSqFirstOrder`. -/
theorem quarticSqFirstOrder_def (ε θ : ℝ) :
    quarticSqFirstOrder ε θ =
      (1 - ε) / 2 + Real.cos (2 * θ) * (1 + ε * Real.cos (2 * θ)) / 2 := (rfl)

/-- Evaluation lemma for `quarticSqFirstOrder`. -/
@[simp]
theorem quarticSqFirstOrder_apply (ε θ : ℝ) :
    quarticSqFirstOrder ε θ =
      (1 - ε) / 2 + Real.cos (2 * θ) * (1 + ε * Real.cos (2 * θ)) / 2 := (rfl)

/-- Exact `O(ε²)` remainder identity `quarticTrialProfile ε θ ^ 2 - quarticSqFirstOrder ε θ =
ε² cos² θ sin⁴ θ`. -/
theorem quarticTrialProfile_sq_decomp (ε θ : ℝ) :
    quarticTrialProfile ε θ ^ 2 - quarticSqFirstOrder ε θ =
      ε ^ 2 * Real.cos θ ^ 2 * Real.sin θ ^ 4 := by
  rw [quarticTrialProfile_apply, quarticSqFirstOrder_apply, Real.cos_two_mul,
    show Real.sin θ ^ 4 = (Real.sin θ ^ 2) ^ 2 by ring,
    eq_sub_of_add_eq (Real.sin_sq_add_cos_sq θ)]
  ring

/-- Hill natural-frequency parameter `A = (k² + m_χ² + g₂ (1 - ε) Φ²) / ω²` for `g₂ φ² χ²`. -/
def secondQuarticHillA (k mChi g2 amp omega ε : ℝ) : ℝ :=
  (k ^ 2 + mChi ^ 2 + g2 * (1 - ε) * amp ^ 2) / omega ^ 2

/-- Definitional equality for `secondQuarticHillA`. -/
theorem secondQuarticHillA_def (k mChi g2 amp omega ε : ℝ) :
    secondQuarticHillA k mChi g2 amp omega ε =
      (k ^ 2 + mChi ^ 2 + g2 * (1 - ε) * amp ^ 2) / omega ^ 2 := (rfl)

/-- Evaluation lemma for `secondQuarticHillA`. -/
@[simp]
theorem secondQuarticHillA_apply (k mChi g2 amp omega ε : ℝ) :
    secondQuarticHillA k mChi g2 amp omega ε =
      (k ^ 2 + mChi ^ 2 + g2 * (1 - ε) * amp ^ 2) / omega ^ 2 := (rfl)

/-- Hill forcing parameter `q = g₂ Φ² / (2 ω²)` for `g₂ φ² χ²`. -/
def secondQuarticHillQ (g2 amp omega : ℝ) : ℝ := g2 * amp ^ 2 / (2 * omega ^ 2)

/-- Definitional equality for `secondQuarticHillQ`. -/
theorem secondQuarticHillQ_def (g2 amp omega : ℝ) :
    secondQuarticHillQ g2 amp omega = g2 * amp ^ 2 / (2 * omega ^ 2) := (rfl)

/-- Evaluation lemma for `secondQuarticHillQ`. -/
@[simp]
theorem secondQuarticHillQ_apply (g2 amp omega : ℝ) :
    secondQuarticHillQ g2 amp omega = g2 * amp ^ 2 / (2 * omega ^ 2) := (rfl)

/-- Leading-order mixed correction parameter `ε = λ Φ² / (8 m² + 9 λ Φ²)`. -/
def mixedLeadingOrderEps (m lam amp : ℝ) : ℝ :=
  lam * amp ^ 2 / (8 * m ^ 2 + 9 * lam * amp ^ 2)

/-- Definitional equality for `mixedLeadingOrderEps`. -/
theorem mixedLeadingOrderEps_def (m lam amp : ℝ) :
    mixedLeadingOrderEps m lam amp = lam * amp ^ 2 / (8 * m ^ 2 + 9 * lam * amp ^ 2) := (rfl)

/-- Evaluation lemma for `mixedLeadingOrderEps`. -/
@[simp]
theorem mixedLeadingOrderEps_apply (m lam amp : ℝ) :
    mixedLeadingOrderEps m lam amp = lam * amp ^ 2 / (8 * m ^ 2 + 9 * lam * amp ^ 2) := (rfl)

/-- Equivalence `(9 + 8 μ²)⁻¹ = λ Φ² / (8 m² + 9 λ Φ²)` for `μ = m / (√λ Φ)`. -/
theorem mixedLeadingOrderEps_eq_inv_mu {m lam amp : ℝ} (hlam : 0 < lam) (hamp : 0 < amp) :
    let μ := m / (√lam * amp)
    (9 + 8 * μ ^ 2)⁻¹ = mixedLeadingOrderEps m lam amp := by
  intro μ
  have hc2 : (√lam * amp) ^ 2 = lam * amp ^ 2 := by rw [mul_pow, Real.sq_sqrt hlam.le]
  have hden : 8 * m ^ 2 + 9 * lam * amp ^ 2 ≠ 0 := by positivity
  dsimp [μ]; rw [mixedLeadingOrderEps_apply, div_pow, hc2]
  field_simp [hlam.ne', hamp.ne', hden]; ring

/-- Equivalence between the physical `O(ε)` second-quartic mode ODE and Hill's equation under
`τ = ω t` (`ω ≠ 0`). -/
theorem isSecondQuarticFirstOrderODE_iff_isHillSol {k mChi g2 amp omega ε : ℝ} (hω : omega ≠ 0)
    (ψ : ℝ → ℝ) :
    IsHillSol (fun t ↦
        k ^ 2 + mChi ^ 2 + 2 * g2 * amp ^ 2 * quarticSqFirstOrder ε (omega * t))
      (fun t ↦ ψ (omega * t)) ↔
      IsHillSol (fun τ ↦ secondQuarticHillA k mChi g2 amp omega ε +
        2 * secondQuarticHillQ g2 amp omega *
          Real.cos (2 * τ) * (1 + ε * Real.cos (2 * τ))) ψ := by
  rw [isHillSol_iff, isHillSol_iff]
  refine ⟨fun ⟨χ', h1, h2⟩ ↦ ⟨fun τ ↦ χ' (τ / omega) / omega, fun τ ↦ ?_, fun τ ↦ ?_⟩,
    fun ⟨ψ', h1, h2⟩ ↦ ⟨fun t ↦ omega * ψ' (omega * t), fun t ↦ ?_, fun t ↦ ?_⟩⟩
  · have hcomp := (h1 (τ / omega)).comp τ ((hasDerivAt_id τ).div_const omega)
    have hfun : ((fun t ↦ ψ (omega * t)) ∘ fun x ↦ id x / omega) = ψ := by
      ext x; dsimp; field_simp [hω]
    rw [hfun] at hcomp; exact hcomp.congr_deriv (by simp only [one_div]; ring)
  · refine (((h2 (τ / omega)).comp τ ((hasDerivAt_id τ).div_const omega)).div_const
      omega).congr_deriv ?_
    rw [secondQuarticHillA_apply, secondQuarticHillQ_apply, quarticSqFirstOrder_apply,
      mul_div_cancel₀ τ hω]; field_simp [hω]; ring
  · exact ((h1 (omega * t)).comp t ((hasDerivAt_id t).const_mul omega)).congr_deriv
      (by simp only [mul_one]; ring)
  · refine (((h2 (omega * t)).comp t ((hasDerivAt_id t).const_mul omega)).const_mul
      omega).congr_deriv ?_
    rw [secondQuarticHillA_apply, secondQuarticHillQ_apply, quarticSqFirstOrder_apply]
    field_simp [hω]; ring

/-- Conformal invariance of `(A, q)` for the massless second quartic model (`m_χ = 0`) under
`k_phys = k / a`, `amp(a) = amp₀ / a`, `ω(a) = ω₀ / a`. -/
theorem secondQuarticConformalInvariant (k g2 amp0 omega0 ε a : ℝ)
    (ha : a ≠ 0) (hω0 : omega0 ≠ 0) :
    secondQuarticHillA (k / a) 0 g2 (amp0 / a) (omega0 / a) ε =
      secondQuarticHillA k 0 g2 amp0 omega0 ε ∧
    secondQuarticHillQ g2 (amp0 / a) (omega0 / a) = secondQuarticHillQ g2 amp0 omega0 := by
  refine ⟨?_, ?_⟩
  · rw [secondQuarticHillA_apply, secondQuarticHillA_apply]; field_simp [ha, hω0]; ring
  · rw [secondQuarticHillQ_apply, secondQuarticHillQ_apply]; field_simp [ha, hω0]

/-- Effective instantaneous squared frequency `k² + m_χ² + 3 g₃ Φ φ_R(t) χ_k` for `g₃ φ χ³`. -/
def thirdQuarticEffectiveFreqSq (k mChi g3 amp φRVal χ : ℝ) : ℝ :=
  k ^ 2 + mChi ^ 2 + 3 * g3 * amp * φRVal * χ

/-- Definitional equality for `thirdQuarticEffectiveFreqSq`. -/
theorem thirdQuarticEffectiveFreqSq_def (k mChi g3 amp φRVal χ : ℝ) :
    thirdQuarticEffectiveFreqSq k mChi g3 amp φRVal χ =
      k ^ 2 + mChi ^ 2 + 3 * g3 * amp * φRVal * χ := (rfl)

/-- Evaluation lemma for `thirdQuarticEffectiveFreqSq`. -/
@[simp]
theorem thirdQuarticEffectiveFreqSq_apply (k mChi g3 amp φRVal χ : ℝ) :
    thirdQuarticEffectiveFreqSq k mChi g3 amp φRVal χ =
      k ^ 2 + mChi ^ 2 + 3 * g3 * amp * φRVal * χ := (rfl)

/-- Nonlinear mode equation `χ_k'' + (k² + m_χ² + 3 g₃ Φ φ_R(ω t) χ_k) χ_k = 0` for `g₃ φ χ³`. -/
def IsThirdQuarticModeSol (k mChi g3 amp omega : ℝ) (φR χ : ℝ → ℝ) : Prop :=
  ∃ χ' : ℝ → ℝ, (∀ t, HasDerivAt χ (χ' t) t) ∧
    (∀ t, HasDerivAt χ' (-(thirdQuarticEffectiveFreqSq k mChi g3 amp (φR (omega * t)) (χ t) *
      χ t)) t)

/-- Definitional equality for `IsThirdQuarticModeSol`. -/
theorem isThirdQuarticModeSol_def (k mChi g3 amp omega : ℝ) (φR χ : ℝ → ℝ) :
    IsThirdQuarticModeSol k mChi g3 amp omega φR χ =
      (∃ χ' : ℝ → ℝ, (∀ t, HasDerivAt χ (χ' t) t) ∧
        (∀ t, HasDerivAt χ'
          (-(thirdQuarticEffectiveFreqSq k mChi g3 amp (φR (omega * t)) (χ t) * χ t)) t)) := (rfl)

/-- Characterization of `IsThirdQuarticModeSol`. -/
@[simp]
theorem isThirdQuarticModeSol_iff (k mChi g3 amp omega : ℝ) (φR χ : ℝ → ℝ) :
    IsThirdQuarticModeSol k mChi g3 amp omega φR χ ↔
      ∃ χ' : ℝ → ℝ, (∀ t, HasDerivAt χ (χ' t) t) ∧
        (∀ t, HasDerivAt χ'
          (-(thirdQuarticEffectiveFreqSq k mChi g3 amp (φR (omega * t)) (χ t) * χ t)) t) := Iff.rfl

/-- Variational derivation of the `g₃ φ χ³` mode force: for `V(φ, χ) = fullQuarticPotential`
with `λ_χ = σ = g₁ = g₂ = 0`, `∂_χ V(Φ φ_R, χ) = (m_χ² + 3 g₃ Φ φ_R χ) χ`. -/
theorem thirdQuarticPotential_deriv_chi (m lam mChi g3 amp φRVal χ : ℝ) :
    HasDerivAt (fun w ↦ fullQuarticPotential m lam mChi 0 0 0 0 g3 (amp * φRVal) w)
      ((mChi ^ 2 + 3 * g3 * amp * φRVal * χ) * χ) χ := by
  have hid := hasDerivAt_id χ
  have h1 := ((hid.pow 2).const_mul (mChi ^ 2 / 2)).add
    ((hid.pow 3).const_mul (g3 * (amp * φRVal)))
  have hfun : (fun w ↦ fullQuarticPotential m lam mChi 0 0 0 0 g3 (amp * φRVal) w) =
      fun w ↦ (m ^ 2 / 2 * (amp * φRVal) ^ 2 + lam / 4 * (amp * φRVal) ^ 4) +
        (mChi ^ 2 / 2 * (id ^ 2) w + g3 * (amp * φRVal) * (id ^ 3) w) := by
    ext w; rw [fullQuarticPotential_apply]; simp only [Pi.pow_apply, id_eq]; ring
  rw [hfun]
  exact (h1.const_add _).congr_deriv (by simp only [id_eq, Nat.add_one_sub_one]; ring)

/-! ### 4. Verified Source Discrepancies and Genuine-Carrier Counterexamples -/

/-- Factor-of-4 discrepancy between `(1 + μ²)^(-1/2) K(k)` and `mixedDuffingPeriod μ`, and
between `2π / (√2 k K(k))` and `mixedDimlessFreq μ`. -/
theorem erratum_period_factor_four (μ : ℝ) :
    (1 + μ ^ 2) ^ (-(1 / 2 : ℝ)) * TauCeti.Real.legendreK (mixedEllipticModulus μ) ≠
      mixedDuffingPeriod μ ∧
    2 * Real.pi / (√2 * mixedEllipticModulus μ *
        TauCeti.Real.legendreK (mixedEllipticModulus μ)) ≠
      mixedDimlessFreq μ := by
  have h1μ : 0 < 1 + μ ^ 2 := by positivity
  have hsqrt_pos : 0 < √(1 + μ ^ 2) := Real.sqrt_pos.mpr h1μ
  have hK_pos : 0 < TauCeti.Real.legendreK (mixedEllipticModulus μ) :=
    TauCeti.Real.legendreK_pos (mixedEllipticModulus_sq_lt_one μ)
  have hrpow : (1 + μ ^ 2) ^ (-(1 / 2 : ℝ)) = (√(1 + μ ^ 2))⁻¹ := by
    rw [Real.rpow_neg h1μ.le, ← Real.sqrt_eq_rpow]
  refine ⟨?_, ?_⟩
  · rw [hrpow, mixedDuffingPeriod_eq_four_div_sqrt]
    intro heq; field_simp [hsqrt_pos.ne'] at heq; linarith
  · rw [mixedDimlessFreq_def, mixedDuffingPeriod_def]
    let D : ℝ := √2 * mixedEllipticModulus μ * TauCeti.Real.legendreK (mixedEllipticModulus μ)
    have hD_pos : 0 < D :=
      mul_pos (mul_pos (Real.sqrt_pos.mpr two_pos) (mixedEllipticModulus_pos μ)) hK_pos
    rw [show 4 * √2 * mixedEllipticModulus μ * TauCeti.Real.legendreK (mixedEllipticModulus μ) =
      4 * D by dsimp [D]; ring]
    change 2 * Real.pi / D ≠ 2 * Real.pi / (4 * D)
    intro heq; have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_eq_div_iff hD_pos.ne' (mul_pos (by norm_num) hD_pos).ne'] at heq; nlinarith

/-- Pure-quartic equation-of-state discrepancy: for `m = 0`, `λ > 0`, `⟨φ⁴⟩ > 0`,
`mixedOscillatorW 0 lam avgPhi2 avgPhi4 = 1 / 3 ≠ 1 / 2`. -/
theorem erratum_pure_quartic_eos_half {lam avgPhi2 avgPhi4 : ℝ}
    (hlam : 0 < lam) (hA4 : 0 < avgPhi4) :
    mixedOscillatorW 0 lam avgPhi2 avgPhi4 = 1 / 3 ∧
    mixedOscillatorW 0 lam avgPhi2 avgPhi4 ≠ 1 / 2 := by
  have heq := mixedOscillatorW_pure_quartic (A2 := avgPhi2) hlam hA4
  exact ⟨heq, by rw [heq]; norm_num⟩

/-- Physical-time rescaled field identity and radiation-dominated counterexample: for `χ̃ = a χ`
along `χ'' + 3 H χ' + Ω² χ = 0`, `a' = H a`, and `a'' = (H' + H²) a`, the sum
`(χ̃)'' + (Ω² - H² - H') χ̃` equals `-H a χ' = H² χ̃ - H (χ̃)'` rather than `0`, taking the nonzero
value `-1 / 2` at `t = 1` for `a(s) = √s`, `H(s) = 1 / (2 s)`, `χ(s) = s`, `Ω² = -3 / 2`. -/
theorem erratum_physical_time_canonical_field :
    (∀ (a a' H H' χ χ' : ℝ → ℝ) (Ω2 t : ℝ), a t ≠ 0 →
      (∀ s, HasDerivAt a (a' s) s) → (∀ s, HasDerivAt χ (χ' s) s) →
      HasDerivAt a (H t * a t) t → HasDerivAt H (H' t) t →
      HasDerivAt a' ((H' t + H t ^ 2) * a t) t →
      HasDerivAt χ' (-3 * H t * χ' t - Ω2 * χ t) t →
      HasDerivAt (fun s ↦ a s * χ s) (H t * a t * χ t + a t * χ' t) t ∧
      HasDerivAt (fun s ↦ a' s * χ s + a s * χ' s)
        (-((Ω2 - H t ^ 2 - H' t) * (a t * χ t)) - H t * a t * χ' t) t) ∧
    (∃ (a a' H H' χ χ' : ℝ → ℝ) (Ω2 : ℝ),
      a 1 ≠ 0 ∧ HasDerivAt a (H 1 * a 1) 1 ∧ HasDerivAt H (H' 1) 1 ∧
      HasDerivAt a' ((H' 1 + H 1 ^ 2) * a 1) 1 ∧ HasDerivAt χ (χ' 1) 1 ∧
      HasDerivAt χ' (-3 * H 1 * χ' 1 - Ω2 * χ 1) 1 ∧
      HasDerivAt (fun s ↦ a' s * χ s + a s * χ' s)
        (-((-3 / 2 - H 1 ^ 2 - H' 1) * (a 1 * χ 1)) - 1 / 2) 1 ∧
      -H 1 * a 1 * χ' 1 = -1 / 2 ∧ -H 1 * a 1 * χ' 1 ≠ 0) := by
  refine ⟨fun a a' H H' χ χ' Ω2 t _ ha_all hχ_all ha _ ha' hχ' ↦ ?_, ?_⟩
  · have ha'_t : a' t = H t * a t := (ha_all t).unique ha
    have hd := (ha'.mul (hχ_all t)).add ((ha_all t).mul hχ')
    rw [show a' * χ + a * χ' = fun s ↦ a' s * χ s + a s * χ' s from rfl] at hd
    exact ⟨ha.mul (hχ_all t), hd.congr_deriv (by rw [ha'_t]; ring)⟩
  · let a : ℝ → ℝ := fun s ↦ √s
    let a' : ℝ → ℝ := fun s ↦ if s = 0 then 0 else 1 / (2 * √s)
    let H : ℝ → ℝ := fun s ↦ 1 / (2 * s)
    let H' : ℝ → ℝ := fun s ↦ -1 / (2 * s ^ 2)
    let χ : ℝ → ℝ := fun s ↦ s
    let χ' : ℝ → ℝ := fun _ ↦ 1
    have ha1 : HasDerivAt a (H 1 * a 1) 1 :=
      ((hasDerivAt_id (1 : ℝ)).sqrt one_ne_zero).congr_deriv (by simp [H, a])
    have hH1 : HasDerivAt H (H' 1) 1 := by
      have hd := ((hasDerivAt_id (1 : ℝ)).inv one_ne_zero).const_mul (1 / 2 : ℝ)
      rw [show (fun y ↦ (1 / 2 : ℝ) * (id⁻¹ : ℝ → ℝ) y) = H by ext s; simp [H]; ring] at hd
      exact hd.congr_deriv (by simp [H']; norm_num)
    have ha'1 : HasDerivAt a' ((H' 1 + H 1 ^ 2) * a 1) 1 := by
      have ha'_eq : a' =ᶠ[nhds 1] fun s ↦ 1 / (2 * √s) := by
        filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with s hs; simp [a', hs]
      have hd := (((hasDerivAt_id (1 : ℝ)).sqrt one_ne_zero).inv (by simp)).const_mul (1 / 2 : ℝ)
      rw [show (fun y ↦ (1 / 2 : ℝ) * ((fun z : ℝ ↦ √(id z))⁻¹) y) = fun s ↦ 1 / (2 * √s) by
        ext s; simp; ring] at hd
      exact (hd.congr_of_eventuallyEq ha'_eq).congr_deriv (by simp [H', H, a]; norm_num)
    have hχ1 : HasDerivAt χ (χ' 1) 1 := hasDerivAt_id' (1 : ℝ)
    have hχ'1 : HasDerivAt χ' (-3 * H 1 * χ' 1 - (-3 / 2 : ℝ) * χ 1) 1 :=
      (hasDerivAt_const (1 : ℝ) (1 : ℝ)).congr_deriv (by simp [H, χ, χ']; norm_num)
    have hd_sum : HasDerivAt (fun s ↦ a' s * χ s + a s * χ' s)
        (-((-3 / 2 - H 1 ^ 2 - H' 1) * (a 1 * χ 1)) - 1 / 2) 1 := by
      have hd := (ha'1.mul hχ1).add (ha1.mul hχ'1)
      rw [show a' * χ + a * χ' = fun s ↦ a' s * χ s + a s * χ' s from rfl] at hd
      exact hd.congr_deriv (by simp [a, a', H, H', χ, χ']; norm_num)
    exact ⟨a, a', H, H', χ, χ', -3 / 2, by simp [a], ha1, hH1, ha'1, hχ1, hχ'1, hd_sum,
      by simp [H, a, χ']; norm_num, by simp [H, a, χ']⟩

/-- Diagonal second partial derivative `∂²V / ∂φ² = 3 λ φ²` of `trilinearReheatPotential` at
`λ_χ = 0`, differing from `3 λ φ² + 2 σ χ φ` whenever `σ ≠ 0`, `χ ≠ 0`, and `φ ≠ 0`. -/
theorem erratum_fluctuation_eom_second_variation (lam mChi sigma φ χ : ℝ) :
    deriv (fun u ↦ deriv (fun w ↦ trilinearReheatPotential lam mChi 0 sigma w χ) u) φ =
      3 * lam * φ ^ 2 ∧
    (sigma ≠ 0 → χ ≠ 0 → φ ≠ 0 →
      deriv (fun u ↦ deriv (fun w ↦ trilinearReheatPotential lam mChi 0 sigma w χ) u) φ ≠
        3 * lam * φ ^ 2 + 2 * sigma * χ * φ) := by
  have hd1 : ∀ u : ℝ, deriv (fun w ↦ trilinearReheatPotential lam mChi 0 sigma w χ) u =
      lam * u ^ 3 + sigma * χ ^ 2 := fun u ↦ by
    rw [show (fun w ↦ trilinearReheatPotential lam mChi 0 sigma w χ) =
      fun w ↦ mChi ^ 2 / 2 * χ ^ 2 + (lam / 4 * (id ^ 4) w + sigma * χ ^ 2 * id w) by
        ext w; rw [trilinearReheatPotential_apply]; simp only [Pi.pow_apply, id_eq]; ring]
    exact (((((hasDerivAt_id u).pow 4).const_mul (lam / 4)).add
      ((hasDerivAt_id u).const_mul (sigma * χ ^ 2))).const_add
      (mChi ^ 2 / 2 * χ ^ 2)).congr_deriv (by simp only [id_eq, Nat.add_one_sub_one]; ring) |>.deriv
  have hd2 : deriv (fun u ↦ deriv (fun w ↦ trilinearReheatPotential lam mChi 0 sigma w χ) u) φ =
      3 * lam * φ ^ 2 := by
    rw [funext hd1]
    exact ((((hasDerivAt_id φ).pow 3).const_mul lam).add_const (sigma * χ ^ 2)).congr_deriv
      (by simp only [id_eq, Nat.add_one_sub_one]; ring) |>.deriv
  refine ⟨hd2, fun hσ hχ hφ heq ↦ ?_⟩
  rw [hd2] at heq
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hσ) hχ) hφ (by linarith)

/-- Sign discrepancy in the non-resonant first-quartic particular formula: with `+g₁ Φ³` instead
of `-g₁ Φ³`, `-firstQuarticNonresParticular 2 0 1 1 1 0` fails to solve
`y'' + 4 y = -firstQuarticForcing 1 1 1 0`. -/
theorem erratum_first_quartic_particular_sign :
    let yPlus : ℝ → ℝ := fun t ↦ -firstQuarticNonresParticular 2 0 1 1 1 0 t
    ¬ (∃ y' : ℝ → ℝ, (∀ t, HasDerivAt yPlus (y' t) t) ∧
      (∀ t, HasDerivAt y'
        (-((2 ^ 2 + 0 ^ 2 : ℝ) * yPlus t) - firstQuarticForcing 1 1 1 0 t) t)) := by
  intro yPlus ⟨y', hy1, hy2⟩
  have hyPlus_eq :
      yPlus = fun t ↦ (1 / 4 : ℝ) * Real.cos t - (1 / 20 : ℝ) * Real.cos (3 * t) := by
    ext t; dsimp [yPlus]; rw [firstQuarticNonresParticular_apply]; norm_num; ring
  have hd1 : ∀ t,
      HasDerivAt yPlus (-(1 / 4 : ℝ) * Real.sin t + (3 / 20 : ℝ) * Real.sin (3 * t)) t := fun t ↦ by
    rw [hyPlus_eq]
    exact (((Real.hasDerivAt_cos t).const_mul (1 / 4 : ℝ)).sub
      (((Real.hasDerivAt_cos (3 * t)).comp t ((hasDerivAt_id t).const_mul 3)).const_mul
        (1 / 20 : ℝ))).congr_deriv (by ring)
  have hy'_eq : y' = fun t ↦ -(1 / 4 : ℝ) * Real.sin t + (3 / 20 : ℝ) * Real.sin (3 * t) :=
    funext fun t ↦ (hy1 t).unique (hd1 t)
  have hd2_zero : HasDerivAt y' (-(1 / 4 : ℝ) + 9 / 20) 0 := by
    rw [hy'_eq]
    exact (((Real.hasDerivAt_sin 0).const_mul (-(1 / 4 : ℝ))).add
      (((Real.hasDerivAt_sin (3 * (0 : ℝ))).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_mul 3)).const_mul (3 / 20 : ℝ))).congr_deriv (by simp; ring)
  have heq := hd2_zero.unique (hy2 0)
  rw [hyPlus_eq, firstQuarticForcing_apply, quarticCubeFirstOrder_apply] at heq
  simp only [mul_zero, Real.cos_zero] at heq; norm_num at heq

/-- Initial quarter-period velocity sign: at `t = mixedDuffingPeriod 0 / 8`,
`deriv (mixedDuffingExactSol 0) t < 0`, so
`√2 * deriv (mixedDuffingExactSol 0) t ≠ √(1 - mixedDuffingExactSol 0 t ^ 4)`. -/
theorem erratum_initial_quarter_period_sign :
    let t := mixedDuffingPeriod 0 / 8
    deriv (mixedDuffingExactSol 0) t < 0 ∧
    √2 * deriv (mixedDuffingExactSol 0) t ≠ √(1 - mixedDuffingExactSol 0 t ^ 4) := by
  intro t; set k : ℝ := mixedEllipticModulus 0
  have hk : k ^ 2 < 1 := mixedEllipticModulus_sq_lt_one 0
  have hK_pos : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos hk
  have ht_eq : t = TauCeti.Real.legendreK k / 2 := by
    dsimp [t]; rw [mixedDuffingPeriod_eq_four_div_sqrt]; simp [k]; ring
  have hd : HasDerivAt (mixedDuffingExactSol 0)
      (-TauCeti.Real.jacobiSn k t * TauCeti.Real.jacobiDn k t) t := by
    rw [show mixedDuffingExactSol 0 = TauCeti.Real.jacobiCn k by
      ext s; rw [mixedDuffingExactSol_apply]; simp [k]]
    exact TauCeti.Real.hasDerivAt_jacobiCn hk t
  have ham_pos : 0 < TauCeti.Real.jacobiAm k t := by
    rw [← TauCeti.Real.jacobiAm_zero k]
    exact TauCeti.Real.strictMono_jacobiAm k (by rw [ht_eq]; positivity)
  have ham_lt : TauCeti.Real.jacobiAm k t < Real.pi / 2 := by
    rw [← TauCeti.Real.jacobiAm_legendreK hk]
    exact TauCeti.Real.strictMono_jacobiAm k (by rw [ht_eq]; linarith)
  have hsn_pos : 0 < TauCeti.Real.jacobiSn k t :=
    TauCeti.Real.jacobiSn_def k t ▸ Real.sin_pos_of_pos_of_lt_pi ham_pos (by linarith [Real.pi_pos])
  have hderiv_neg : deriv (mixedDuffingExactSol 0) t < 0 := by
    rw [hd.deriv]; nlinarith [TauCeti.Real.jacobiDn_pos hk t]
  refine ⟨hderiv_neg, fun heq ↦ ?_⟩
  linarith [mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr two_pos) hderiv_neg,
    Real.sqrt_nonneg (1 - mixedDuffingExactSol 0 t ^ 4)]

/-- Growth-to-Hubble exponent separation: for `a > 1`, `a^(3/2) < a^(5/2)` (hence
`a^(3/2) ≠ a^(5/2)`), distinguishing physical `γ_phys / H ∝ a^(3/2)` from unrescaled
`γ_Hill / H ∝ a^(5/2)` in `quarticPhysicalGrowthDivHubble`. -/
theorem erratum_growth_hubble_exponent {a : ℝ} (ha : 1 < a) :
    a ^ (3 / 2 : ℝ) < a ^ (5 / 2 : ℝ) ∧ a ^ (3 / 2 : ℝ) ≠ a ^ (5 / 2 : ℝ) := by
  have hlt : a ^ (3 / 2 : ℝ) < a ^ (5 / 2 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt ha (by norm_num)
  exact ⟨hlt, hlt.ne⟩

end Papers.arxiv_2401_13083

end
