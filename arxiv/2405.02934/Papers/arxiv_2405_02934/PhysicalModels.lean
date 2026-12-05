module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukuan Hu, Junlei Yin, Xingyu Gao, Xin Liu,
   Haifeng Song, "Projected gradient descent algorithm for $\textit{ab initio}$ crystal
   structure relaxation under a fixed unit cell volume", arXiv:2405.02934 (v1),
   https://arxiv.org/abs/2405.02934v1, DOI: https://doi.org/10.1103/PhysRevB.109.224108. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.ContinuousOn

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases

/-!
# Physical EOS Models, Vibrational Free Energy, and Magnetic Spin-Up Integer Program

Formalization of the physical equations-of-state, thermodynamic models, and magnetic disorder
assignment formulation used in fixed-volume crystal structure relaxation:
1. Third-order Birch–Murnaghan (`BM3`) static energy `birchMurnaghanEnergy` and pressure
   `birchMurnaghanPressure`, equilibrium identities (`birchMurnaghanEnergy_eq_V0`,
   `birchMurnaghanPressure_eq_V0`), and the thermodynamic pressure-volume derivative relation
   `hasDerivAt_birchMurnaghanEnergy` ($P(V) = -\mathrm{d}E/\mathrm{d}V$).
2. Mean-field Curie temperature estimate `curieTemperature`, strict positivity
   (`curieTemperature_pos`), and the $\mathrm{AlCoCrFeNi}$ high-entropy alloy interval bound
   `curieTemperature_alCoCrFeNi_mem_Icc` ($T_C \in [200, 400]\text{ K}$).
3. Modified mean field potential (`MMFP`) anharmonic vibrational potential `mmfpPotential`, free
   volume `mmfpFreeVolume`, and vibrational Helmholtz free energy `mmfpVibrationalEnergy`,
   harmonic reduction (`mmfpPotential_harmonic`), strict positivity (`mmfpFreeVolume_pos`),
   and cutoff monotonicity (`mmfpFreeVolume_monotone_in_rMax`,
   `mmfpVibrationalEnergy_antitone_in_rMax`).
4. Binary integer program for paramagnetic spin-up site distribution (`IsSpinUpFeasible`,
   `spinUpObjective`, `IsSpinUpOptimal`), global existence of optimal configurations whenever
   feasible (`exists_isSpinUpOptimal_of_nonempty`), and an explicit optimal witness for the
   $4 \times 4 \times 5$ BCC supercell (`exists_isSpinUpOptimal_supercell445`).

## Main declarations

* `birchMurnaghanEnergy`, `birchMurnaghanPressure`, `birchMurnaghanEnergy_eq_V0`,
  `birchMurnaghanPressure_eq_V0`, `hasDerivAt_birchMurnaghanEnergy`.
* `curieTemperature`, `curieTemperature_pos`, `curieTemperature_alCoCrFeNi_mem_Icc`.
* `mmfpPotential`, `mmfpFreeVolume`, `mmfpVibrationalEnergy`, `mmfpPotential_harmonic`,
  `mmfpFreeVolume_pos`, `mmfpFreeVolume_monotone_in_rMax`,
  `mmfpVibrationalEnergy_antitone_in_rMax`.
* `IsSpinUpFeasible`, `spinUpObjective`, `IsSpinUpOptimal`, `exists_isSpinUpOptimal_of_nonempty`,
  `supercell445SpeciesSites`, `supercell445LayerSites`, `supercell445SpinUp`,
  `exists_isSpinUpOptimal_supercell445`.

## Source correspondence

Corresponds to `PANBB_maintext_v1.tex` (`arXiv:2405.02934v1`):
* Section III.C: third-order Birch–Murnaghan static EOS (`birchMurnaghanEnergy`,
  `birchMurnaghanPressure`, `hasDerivAt_birchMurnaghanEnergy`), mean-field Curie temperature
  formula (`curieTemperature`, `curieTemperature_alCoCrFeNi_mem_Icc`), and MMFP vibrational
  free energy (`mmfpPotential`, `mmfpFreeVolume`, `mmfpVibrationalEnergy`).
* Appendix B, Eq. (B1) (`eqn:ip spinup`): spin-up binary integer program
  (`IsSpinUpFeasible`, `spinUpObjective`, `IsSpinUpOptimal`,
  `exists_isSpinUpOptimal_of_nonempty`, `exists_isSpinUpOptimal_supercell445`).

## Formalization Notes

None in the physical models and spin-up integer program formalized in this module. (In the
prose notation list of Appendix B, the total number of magnetic atoms in the
$4 \times 4 \times 5$ $\mathrm{AlCoCrFeNi}$ supercell is printed as $64$—the per-spin
count—whereas Fig. 6 and the $4 \times 32$ species counts give $N_{\mathrm{mag}} = 128$.)
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2405_02934

/-! ### 1. Third-Order Birch–Murnaghan (BM3) Static Equation of State -/

section BirchMurnaghanEOS

/-- Third-order Birch–Murnaghan (`BM3`) static equation-of-state energy `E(V)` as a function
of equilibrium volume `V₀`, equilibrium energy `E₀`, equilibrium bulk modulus `B₀`,
pressure derivative `B₀'`, and volume `V`. -/
noncomputable def birchMurnaghanEnergy (V₀ E₀ B₀ B₀' V : ℝ) : ℝ :=
  E₀ + (9 / 16 : ℝ) * V₀ * B₀ *
    (((V₀ / V) ^ (2 / 3 : ℝ) - 1) ^ 3 * B₀' +
      ((V₀ / V) ^ (2 / 3 : ℝ) - 1) ^ 2 * (6 - 4 * (V₀ / V) ^ (2 / 3 : ℝ)))

/-- Definitional expansion of `birchMurnaghanEnergy`. -/
theorem birchMurnaghanEnergy_def (V₀ E₀ B₀ B₀' V : ℝ) :
    birchMurnaghanEnergy V₀ E₀ B₀ B₀' V =
      E₀ + (9 / 16 : ℝ) * V₀ * B₀ *
        (((V₀ / V) ^ (2 / 3 : ℝ) - 1) ^ 3 * B₀' +
          ((V₀ / V) ^ (2 / 3 : ℝ) - 1) ^ 2 * (6 - 4 * (V₀ / V) ^ (2 / 3 : ℝ))) :=
  rfl

/-- Third-order Birch–Murnaghan (`BM3`) static pressure `P(V) = -dE/dV` as a function of
equilibrium volume `V₀`, equilibrium bulk modulus `B₀`, pressure derivative `B₀'`, and volume
`V`. -/
noncomputable def birchMurnaghanPressure (V₀ B₀ B₀' V : ℝ) : ℝ :=
  (3 / 2 : ℝ) * B₀ * ((V₀ / V) ^ (7 / 3 : ℝ) - (V₀ / V) ^ (5 / 3 : ℝ)) *
    (1 + (3 / 4 : ℝ) * (B₀' - 4) * ((V₀ / V) ^ (2 / 3 : ℝ) - 1))

/-- Definitional expansion of `birchMurnaghanPressure`. -/
theorem birchMurnaghanPressure_def (V₀ B₀ B₀' V : ℝ) :
    birchMurnaghanPressure V₀ B₀ B₀' V =
      (3 / 2 : ℝ) * B₀ * ((V₀ / V) ^ (7 / 3 : ℝ) - (V₀ / V) ^ (5 / 3 : ℝ)) *
        (1 + (3 / 4 : ℝ) * (B₀' - 4) * ((V₀ / V) ^ (2 / 3 : ℝ) - 1)) :=
  rfl

/-- At equilibrium volume `V = V₀ > 0`, the BM3 static energy equals `E₀`. -/
@[simp]
theorem birchMurnaghanEnergy_eq_V0 {V₀ : ℝ} (hV₀ : 0 < V₀) (E₀ B₀ B₀' : ℝ) :
    birchMurnaghanEnergy V₀ E₀ B₀ B₀' V₀ = E₀ := by
  rw [birchMurnaghanEnergy_def, div_self hV₀.ne', Real.one_rpow]
  ring

/-- At equilibrium volume `V = V₀ > 0`, the BM3 static pressure vanishes. -/
@[simp]
theorem birchMurnaghanPressure_eq_V0 {V₀ : ℝ} (hV₀ : 0 < V₀) (B₀ B₀' : ℝ) :
    birchMurnaghanPressure V₀ B₀ B₀' V₀ = 0 := by
  rw [birchMurnaghanPressure_def, div_self hV₀.ne', Real.one_rpow, Real.one_rpow, Real.one_rpow]
  ring

/-- Thermodynamic pressure-volume relation `dE/dV = -P(V)` for the third-order Birch–Murnaghan
equation of state whenever `0 < V₀` and `0 < V`. -/
theorem hasDerivAt_birchMurnaghanEnergy {V₀ : ℝ} (hV₀ : 0 < V₀) (E₀ B₀ B₀' : ℝ)
    {V : ℝ} (hV : 0 < V) :
    HasDerivAt (birchMurnaghanEnergy V₀ E₀ B₀ B₀')
      (-birchMurnaghanPressure V₀ B₀ B₀' V) V := by
  have hq : 0 < V₀ / V := div_pos hV₀ hV
  have hdiv : HasDerivAt (fun x : ℝ ↦ V₀ / x) (V₀ * (-(V ^ 2)⁻¹)) V := by
    simpa only [div_eq_mul_inv] using (hasDerivAt_inv hV.ne').const_mul V₀
  have hrpow : HasDerivAt (fun x : ℝ ↦ (V₀ / x) ^ (2 / 3 : ℝ))
      ((2 / 3 : ℝ) * (V₀ / V) ^ ((2 / 3 : ℝ) - 1) * (V₀ * (-(V ^ 2)⁻¹))) V :=
    (Real.hasDerivAt_rpow_const (Or.inl hq.ne')).comp V hdiv
  set u : ℝ := (V₀ / V) ^ (2 / 3 : ℝ)
  have hu_deriv : ((2 / 3 : ℝ) * (V₀ / V) ^ ((2 / 3 : ℝ) - 1) * (V₀ * (-(V ^ 2)⁻¹))) =
      -(2 / 3 : ℝ) * u / V := by
    have hpow_eq : (V₀ / V) ^ ((2 / 3 : ℝ) - 1) * (V₀ / V) = u := by
      conv_lhs => rhs; rw [← Real.rpow_one (V₀ / V)]
      rw [← Real.rpow_add hq, sub_add_cancel]
    calc
      (2 / 3 : ℝ) * (V₀ / V) ^ ((2 / 3 : ℝ) - 1) * (V₀ * (-(V ^ 2)⁻¹))
          = -(2 / 3 : ℝ) * ((V₀ / V) ^ ((2 / 3 : ℝ) - 1) * (V₀ / V)) / V := by
            field_simp [hV.ne']
      _ = -(2 / 3 : ℝ) * u / V := by rw [hpow_eq]
  rw [hu_deriv] at hrpow
  have hsub : HasDerivAt (fun x : ℝ ↦ (V₀ / x) ^ (2 / 3 : ℝ) - 1)
      (-(2 / 3 : ℝ) * u / V) V := hrpow.sub_const 1
  have hterm1 : HasDerivAt (fun x : ℝ ↦ ((V₀ / x) ^ (2 / 3 : ℝ) - 1) ^ 3 * B₀')
      (((2 * (u - 1) * (-(2 / 3 : ℝ) * u / V)) * (u - 1) +
        (u - 1) ^ 2 * (-(2 / 3 : ℝ) * u / V)) * B₀') V := by
    convert ((hsub.mul hsub).mul hsub).mul_const B₀' using 1
    · ext x; simp only [Pi.mul_apply]; ring
    · simp only [Pi.mul_apply]; ring
  have hterm2_a : HasDerivAt (fun x : ℝ ↦ ((V₀ / x) ^ (2 / 3 : ℝ) - 1) ^ 2)
      ((u - 1) * (-(2 / 3 : ℝ) * u / V) + (-(2 / 3 : ℝ) * u / V) * (u - 1)) V := by
    convert hsub.mul hsub using 1
    · ext x; simp only [Pi.mul_apply]; ring
    · ring
  have hterm2_b : HasDerivAt (fun x : ℝ ↦ 6 - 4 * (V₀ / x) ^ (2 / 3 : ℝ))
      (-(4 * (-(2 / 3 : ℝ) * u / V))) V :=
    (hrpow.const_mul 4).const_sub 6
  have hterm2 : HasDerivAt
      (fun x : ℝ ↦ ((V₀ / x) ^ (2 / 3 : ℝ) - 1) ^ 2 * (6 - 4 * (V₀ / x) ^ (2 / 3 : ℝ)))
      (((u - 1) * (-(2 / 3 : ℝ) * u / V) + (-(2 / 3 : ℝ) * u / V) * (u - 1)) * (6 - 4 * u) +
        (u - 1) ^ 2 * (-(4 * (-(2 / 3 : ℝ) * u / V)))) V :=
    hterm2_a.mul hterm2_b
  have hfull : HasDerivAt (birchMurnaghanEnergy V₀ E₀ B₀ B₀')
      ((9 / 16 : ℝ) * V₀ * B₀ *
        ((((2 * (u - 1) * (-(2 / 3 : ℝ) * u / V)) * (u - 1) +
            (u - 1) ^ 2 * (-(2 / 3 : ℝ) * u / V)) * B₀') +
          (((u - 1) * (-(2 / 3 : ℝ) * u / V) + (-(2 / 3 : ℝ) * u / V) * (u - 1)) * (6 - 4 * u) +
            (u - 1) ^ 2 * (-(4 * (-(2 / 3 : ℝ) * u / V)))))) V := by
    have hraw := ((hterm1.add hterm2).const_mul ((9 / 16 : ℝ) * V₀ * B₀)).const_add E₀
    convert hraw using 1
    ext x
    simp only [birchMurnaghanEnergy_def, Pi.add_apply]
  have hp7 : (V₀ / V) ^ (7 / 3 : ℝ) = u ^ 2 * (V₀ / V) := by
    have h7 : (7 / 3 : ℝ) = (2 / 3 : ℝ) + (2 / 3 : ℝ) + 1 := by norm_num
    rw [h7, Real.rpow_add hq, Real.rpow_add hq, Real.rpow_one]
    ring
  have hp5 : (V₀ / V) ^ (5 / 3 : ℝ) = u * (V₀ / V) := by
    have h5 : (5 / 3 : ℝ) = (2 / 3 : ℝ) + 1 := by norm_num
    rw [h5, Real.rpow_add hq, Real.rpow_one]
  convert hfull using 1
  rw [birchMurnaghanPressure_def, hp7, hp5]
  change -((3 / 2 : ℝ) * B₀ * (u ^ 2 * (V₀ / V) - u * (V₀ / V)) *
      (1 + (3 / 4 : ℝ) * (B₀' - 4) * (u - 1))) =
    (9 / 16 : ℝ) * V₀ * B₀ *
      ((((2 * (u - 1) * (-(2 / 3 : ℝ) * u / V)) * (u - 1) +
          (u - 1) ^ 2 * (-(2 / 3 : ℝ) * u / V)) * B₀') +
        (((u - 1) * (-(2 / 3 : ℝ) * u / V) + (-(2 / 3 : ℝ) * u / V) * (u - 1)) * (6 - 4 * u) +
          (u - 1) ^ 2 * (-(4 * (-(2 / 3 : ℝ) * u / V)))))
  field_simp [hV.ne']
  ring

end BirchMurnaghanEOS

/-! ### 2. Mean-Field Curie Temperature Formula -/

section CurieTemperature

/-- Mean-field estimate of the Curie temperature `T_C` from nonmagnetic atomic concentration `c`,
Boltzmann constant `kB`, and equilibrium static energies `E0FM` and `E0PM` of the ferromagnetic
and paramagnetic states. -/
noncomputable def curieTemperature (c kB E0FM E0PM : ℝ) : ℝ :=
  (2 / (3 * (1 - c) * kB)) * (E0PM - E0FM)

/-- Definitional expansion of `curieTemperature`. -/
theorem curieTemperature_def (c kB E0FM E0PM : ℝ) :
    curieTemperature c kB E0FM E0PM = (2 / (3 * (1 - c) * kB)) * (E0PM - E0FM) :=
  rfl

/-- Strict positivity of `curieTemperature` when `c < 1`, `0 < kB`, and `E0FM < E0PM`. -/
theorem curieTemperature_pos {c : ℝ} (hc : c < 1) {kB : ℝ} (hkB : 0 < kB)
    {E0FM E0PM : ℝ} (hE : E0FM < E0PM) :
    0 < curieTemperature c kB E0FM E0PM := by
  rw [curieTemperature_def]
  have h1c : 0 < 1 - c := sub_pos.mpr hc
  have hdE : 0 < E0PM - E0FM := sub_pos.mpr hE
  positivity

/-- For equiatomic `AlCoCrFeNi` (`c = 1 / 5`), `kB = 8.617333262 × 10⁻⁵ eV/K`, and
`E0PM - E0FM ∈ [0.021, 0.022] eV/atom`, the mean-field Curie temperature lies in `[200, 400] K`. -/
theorem curieTemperature_alCoCrFeNi_mem_Icc {E0FM E0PM : ℝ}
    (hE : E0PM - E0FM ∈ Set.Icc (21 / 1000 : ℝ) (22 / 1000)) :
    curieTemperature (1 / 5) (8617333262 / 100000000000000) E0FM E0PM ∈
      Set.Icc (200 : ℝ) 400 := by
  rw [curieTemperature_def]
  rcases hE with ⟨hlo, hhi⟩
  constructor <;> linarith

end CurieTemperature

/-! ### 3. Modified Mean Field Potential (MMFP) Vibrational Free Energy -/

section MMFPVibrationalEnergy

/-- Modified mean field potential (`MMFP`) effective single-ion potential `p(r, V)` constructed
from static energy curve `Es`, nearest-neighbor distance `D`, Grüneisen parameter `lam`, and
radial displacement `r`. -/
noncomputable def mmfpPotential (Es : ℝ → ℝ) (D lam r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Es (D + r) + Es (D - r) - 2 * Es D) +
    (lam * r / (2 * D)) * (Es (D + r) - Es (D - r))

/-- Definitional expansion of `mmfpPotential`. -/
theorem mmfpPotential_def (Es : ℝ → ℝ) (D lam r : ℝ) :
    mmfpPotential Es D lam r =
      (1 / 2 : ℝ) * (Es (D + r) + Es (D - r) - 2 * Es D) +
        (lam * r / (2 * D)) * (Es (D + r) - Es (D - r)) :=
  rfl

/-- Modified mean field potential (`MMFP`) vibrational free volume `v_f(V, T)` integrated over
radial displacements `r ∈ (0, rMax]`. -/
noncomputable def mmfpFreeVolume (Es : ℝ → ℝ) (D lam kB T rMax : ℝ) : ℝ :=
  4 * Real.pi *
    ∫ r in Set.Ioc 0 rMax, Real.exp (mmfpPotential Es D lam r / (kB * T)) * r ^ 2

/-- Definitional expansion of `mmfpFreeVolume`. -/
theorem mmfpFreeVolume_def (Es : ℝ → ℝ) (D lam kB T rMax : ℝ) :
    mmfpFreeVolume Es D lam kB T rMax =
      4 * Real.pi *
        ∫ r in Set.Ioc 0 rMax, Real.exp (mmfpPotential Es D lam r / (kB * T)) * r ^ 2 :=
  rfl

/-- Modified mean field potential (`MMFP`) vibrational Helmholtz free energy `F_vib^MMFP`. -/
noncomputable def mmfpVibrationalEnergy (Es : ℝ → ℝ) (M kB T hbar D lam rMax : ℝ) : ℝ :=
  -kB * T *
    ((3 / 2 : ℝ) * Real.log (M * kB * T / (2 * Real.pi * hbar)) +
      Real.log (mmfpFreeVolume Es D lam kB T rMax))

/-- Definitional expansion of `mmfpVibrationalEnergy`. -/
theorem mmfpVibrationalEnergy_def (Es : ℝ → ℝ) (M kB T hbar D lam rMax : ℝ) :
    mmfpVibrationalEnergy Es M kB T hbar D lam rMax =
      -kB * T *
        ((3 / 2 : ℝ) * Real.log (M * kB * T / (2 * Real.pi * hbar)) +
          Real.log (mmfpFreeVolume Es D lam kB T rMax)) :=
  rfl

/-- For a purely harmonic static energy curve `Es x = E₀ + (1 / 2) * k * (x - D) ^ 2` with
`D ≠ 0`, the MMFP potential reduces to `(1 / 2) * k * r ^ 2` independently of `lam`. -/
theorem mmfpPotential_harmonic {Es : ℝ → ℝ} {E₀ k D : ℝ}
    (hEs : Es = fun x ↦ E₀ + (1 / 2 : ℝ) * k * (x - D) ^ 2)
    (hD : D ≠ 0) (lam r : ℝ) :
    mmfpPotential Es D lam r = (1 / 2 : ℝ) * k * r ^ 2 := by
  rw [mmfpPotential_def, hEs]
  have h2D : (2 : ℝ) * D ≠ 0 := mul_ne_zero two_ne_zero hD
  field_simp [h2D]
  ring

private lemma continuous_mmfpIntegrand {Es : ℝ → ℝ} (hEs : Continuous Es)
    (D lam kB T : ℝ) :
    Continuous (fun r ↦ Real.exp (mmfpPotential Es D lam r / (kB * T)) * r ^ 2) := by
  have hplus : Continuous (fun r ↦ Es (D + r)) := hEs.comp (continuous_const.add continuous_id)
  have hminus : Continuous (fun r ↦ Es (D - r)) := hEs.comp (continuous_const.sub continuous_id)
  have hpot : Continuous (fun r ↦ mmfpPotential Es D lam r) := by
    simp only [mmfpPotential_def]
    exact (continuous_const.mul ((hplus.add hminus).sub continuous_const)).add
      (((continuous_const.mul continuous_id).div_const (2 * D)).mul (hplus.sub hminus))
  exact (Real.continuous_exp.comp (hpot.div_const (kB * T))).mul (continuous_pow 2)

/-- Strict positivity of `mmfpFreeVolume` for continuous `Es`, nonzero `D` and `kB * T`,
and positive cutoff radius `0 < rMax`. -/
theorem mmfpFreeVolume_pos {Es : ℝ → ℝ} (hEs : Continuous Es)
    {D : ℝ} (hD : D ≠ 0) {kB T : ℝ} (hkBT : kB * T ≠ 0) (lam : ℝ)
    {rMax : ℝ} (hrMax : 0 < rMax) :
    0 < mmfpFreeVolume Es D lam kB T rMax := by
  rw [mmfpFreeVolume_def]
  have h2D : (2 : ℝ) * D ≠ 0 := mul_ne_zero two_ne_zero hD
  let f : ℝ → ℝ := fun r ↦ Real.exp (mmfpPotential Es D lam r / (kB * T)) * r ^ 2
  have hf_cont : Continuous f := by
    have hplus : Continuous (fun r ↦ Es (D + r)) := hEs.comp (continuous_const.add continuous_id)
    have hminus : Continuous (fun r ↦ Es (D - r)) := hEs.comp (continuous_const.sub continuous_id)
    have hpot : Continuous (fun r ↦ mmfpPotential Es D lam r) := by
      simp only [mmfpPotential_def]
      exact (continuous_const.mul ((hplus.add hminus).sub continuous_const)).add
        (((continuous_const.mul continuous_id).div continuous_const (fun _ ↦ h2D)).mul
          (hplus.sub hminus))
    exact (Real.continuous_exp.comp (hpot.div continuous_const (fun _ ↦ hkBT))).mul
      (continuous_pow 2)
  have hf_int : MeasureTheory.IntegrableOn f (Set.Ioc 0 rMax) :=
    hf_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_pos : 0 < ∫ r in Set.Ioc 0 rMax, f r := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (MeasureTheory.ae_of_all _ fun r ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg r)) hf_int]
    have hsub : Set.Ioc 0 rMax ⊆ Function.support f ∩ Set.Ioc 0 rMax := by
      intro r hr
      refine ⟨?_, hr⟩
      have hr_pos : 0 < r := hr.1
      exact ne_of_gt (mul_pos (Real.exp_pos _) (sq_pos_of_pos hr_pos))
    have hvol : MeasureTheory.volume (Set.Ioc 0 rMax) ≠ 0 := by
      rw [Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_ne_zero_iff.mpr hrMax
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hvol) (MeasureTheory.measure_mono hsub)
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) hint_pos

/-- Monotonicity of `mmfpFreeVolume` with respect to the upper radial integration cutoff `rMax`. -/
theorem mmfpFreeVolume_monotone_in_rMax {Es : ℝ → ℝ} (hEs : Continuous Es)
    (D lam kB T : ℝ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    mmfpFreeVolume Es D lam kB T r₁ ≤ mmfpFreeVolume Es D lam kB T r₂ := by
  rw [mmfpFreeVolume_def, mmfpFreeVolume_def]
  have hf_cont := continuous_mmfpIntegrand hEs D lam kB T
  have hf_int2 : MeasureTheory.IntegrableOn
      (fun r ↦ Real.exp (mmfpPotential Es D lam r / (kB * T)) * r ^ 2) (Set.Ioc 0 r₂) :=
    hf_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_le :
      (∫ r in Set.Ioc 0 r₁, Real.exp (mmfpPotential Es D lam r / (kB * T)) * r ^ 2) ≤
      (∫ r in Set.Ioc 0 r₂, Real.exp (mmfpPotential Es D lam r / (kB * T)) * r ^ 2) :=
    MeasureTheory.setIntegral_mono_set hf_int2
      (MeasureTheory.ae_of_all _ fun r ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg r))
      (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc_right hr))
  exact mul_le_mul_of_nonneg_left hint_le (mul_nonneg (by norm_num) Real.pi_pos.le)

/-- Antitonicity of `mmfpVibrationalEnergy` with respect to the upper radial integration cutoff
`rMax` when `Es` is continuous, `D ≠ 0`, `0 < kB`, `0 < T`, and `0 < r₁ ≤ r₂`. -/
theorem mmfpVibrationalEnergy_antitone_in_rMax {Es : ℝ → ℝ} (hEs : Continuous Es)
    (M : ℝ) {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T) (hbar : ℝ) {D : ℝ} (hD : D ≠ 0)
    (lam : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) :
    mmfpVibrationalEnergy Es M kB T hbar D lam r₂ ≤
      mmfpVibrationalEnergy Es M kB T hbar D lam r₁ := by
  have hpos₁ : 0 < mmfpFreeVolume Es D lam kB T r₁ :=
    mmfpFreeVolume_pos hEs hD (mul_ne_zero hkB.ne' hT.ne') lam hr₁
  have hle : mmfpFreeVolume Es D lam kB T r₁ ≤ mmfpFreeVolume Es D lam kB T r₂ :=
    mmfpFreeVolume_monotone_in_rMax hEs D lam kB T hr
  have hlog :
      Real.log (mmfpFreeVolume Es D lam kB T r₁) ≤
        Real.log (mmfpFreeVolume Es D lam kB T r₂) :=
    Real.log_le_log hpos₁ hle
  rw [mmfpVibrationalEnergy_def, mmfpVibrationalEnergy_def]
  have hkBT_nn : 0 ≤ kB * T := (mul_pos hkB hT).le
  have hsum :
      (3 / 2 : ℝ) * Real.log (M * kB * T / (2 * Real.pi * hbar)) +
          Real.log (mmfpFreeVolume Es D lam kB T r₁) ≤
        (3 / 2 : ℝ) * Real.log (M * kB * T / (2 * Real.pi * hbar)) +
          Real.log (mmfpFreeVolume Es D lam kB T r₂) :=
    add_le_add_right hlog _
  nlinarith

end MMFPVibrationalEnergy

/-! ### 4. Appendix B Spin-Up Binary Integer Program -/

section SpinUpIntegerProgram

/-- Feasibility predicate for the spin-up site distribution binary integer program:
1. `y n ∈ {0, 1}` for each magnetic atom `n : Fin Nmag`;
2. for each coordinate axis `ax : Fin 3`, atomic layer `l : Fin (numLayers ax)`, and magnetic
   species `s : Fin Smag`, the spin-up count in `layerSites ax l s` lies between
   `⌊N_s / (2 ℓ_ax)⌋` and `⌈N_s / (2 ℓ_ax)⌉`;
3. for each magnetic species `s : Fin Smag`, the total number of spin-up atoms in
   `speciesSites s` equals `N_s / 2`. -/
def IsSpinUpFeasible (Smag Nmag : ℕ) (numLayers : Fin 3 → ℕ)
    (speciesCount : Fin Smag → ℕ) (speciesSites : Fin Smag → Finset (Fin Nmag))
    (layerSites : (ax : Fin 3) → Fin (numLayers ax) → Fin Smag → Finset (Fin Nmag))
    (y : Fin Nmag → ℕ) : Prop :=
  (∀ n, y n = 0 ∨ y n = 1) ∧
  (∀ (ax : Fin 3) (l : Fin (numLayers ax)) (s : Fin Smag),
    Int.floor ((speciesCount s : ℝ) / (2 * (numLayers ax : ℝ))) ≤
      (∑ n ∈ layerSites ax l s, y n : ℤ) ∧
    (∑ n ∈ layerSites ax l s, y n : ℤ) ≤
      Int.ceil ((speciesCount s : ℝ) / (2 * (numLayers ax : ℝ)))) ∧
  (∀ s : Fin Smag, (∑ n ∈ speciesSites s, (y n : ℝ)) = (speciesCount s : ℝ) / 2)

/-- Definitional expansion of `IsSpinUpFeasible`. -/
theorem isSpinUpFeasible_def (Smag Nmag : ℕ) (numLayers : Fin 3 → ℕ)
    (speciesCount : Fin Smag → ℕ) (speciesSites : Fin Smag → Finset (Fin Nmag))
    (layerSites : (ax : Fin 3) → Fin (numLayers ax) → Fin Smag → Finset (Fin Nmag))
    (y : Fin Nmag → ℕ) :
    IsSpinUpFeasible Smag Nmag numLayers speciesCount speciesSites layerSites y =
      ((∀ n, y n = 0 ∨ y n = 1) ∧
      (∀ (ax : Fin 3) (l : Fin (numLayers ax)) (s : Fin Smag),
        Int.floor ((speciesCount s : ℝ) / (2 * (numLayers ax : ℝ))) ≤
          (∑ n ∈ layerSites ax l s, y n : ℤ) ∧
        (∑ n ∈ layerSites ax l s, y n : ℤ) ≤
          Int.ceil ((speciesCount s : ℝ) / (2 * (numLayers ax : ℝ)))) ∧
      (∀ s : Fin Smag, (∑ n ∈ speciesSites s, (y n : ℝ)) = (speciesCount s : ℝ) / 2)) :=
  rfl

/-- Logical equivalence expanding `IsSpinUpFeasible`. -/
theorem isSpinUpFeasible_iff (Smag Nmag : ℕ) (numLayers : Fin 3 → ℕ)
    (speciesCount : Fin Smag → ℕ) (speciesSites : Fin Smag → Finset (Fin Nmag))
    (layerSites : (ax : Fin 3) → Fin (numLayers ax) → Fin Smag → Finset (Fin Nmag))
    (y : Fin Nmag → ℕ) :
    IsSpinUpFeasible Smag Nmag numLayers speciesCount speciesSites layerSites y ↔
      ((∀ n, y n = 0 ∨ y n = 1) ∧
      (∀ (ax : Fin 3) (l : Fin (numLayers ax)) (s : Fin Smag),
        Int.floor ((speciesCount s : ℝ) / (2 * (numLayers ax : ℝ))) ≤
          (∑ n ∈ layerSites ax l s, y n : ℤ) ∧
        (∑ n ∈ layerSites ax l s, y n : ℤ) ≤
          Int.ceil ((speciesCount s : ℝ) / (2 * (numLayers ax : ℝ)))) ∧
      (∀ s : Fin Smag, (∑ n ∈ speciesSites s, (y n : ℝ)) = (speciesCount s : ℝ) / 2)) :=
  Iff.rfl

/-- Linear similarity objective `⟪y0, y⟫ = ∑ n, y0 n * y n` maximized in the spin-up binary
integer program. -/
def spinUpObjective {Nmag : ℕ} (y0 y : Fin Nmag → ℕ) : ℕ :=
  ∑ n : Fin Nmag, y0 n * y n

/-- Definitional expansion of `spinUpObjective`. -/
theorem spinUpObjective_def {Nmag : ℕ} (y0 y : Fin Nmag → ℕ) :
    spinUpObjective y0 y = ∑ n : Fin Nmag, y0 n * y n :=
  rfl

/-- Global optimality predicate for the spin-up binary integer program with trial indicator `y0`.
-/
def IsSpinUpOptimal (Smag Nmag : ℕ) (numLayers : Fin 3 → ℕ)
    (speciesCount : Fin Smag → ℕ) (speciesSites : Fin Smag → Finset (Fin Nmag))
    (layerSites : (ax : Fin 3) → Fin (numLayers ax) → Fin Smag → Finset (Fin Nmag))
    (y0 y : Fin Nmag → ℕ) : Prop :=
  IsSpinUpFeasible Smag Nmag numLayers speciesCount speciesSites layerSites y ∧
  ∀ z, IsSpinUpFeasible Smag Nmag numLayers speciesCount speciesSites layerSites z →
    spinUpObjective y0 z ≤ spinUpObjective y0 y

/-- Definitional expansion of `IsSpinUpOptimal`. -/
theorem isSpinUpOptimal_def (Smag Nmag : ℕ) (numLayers : Fin 3 → ℕ)
    (speciesCount : Fin Smag → ℕ) (speciesSites : Fin Smag → Finset (Fin Nmag))
    (layerSites : (ax : Fin 3) → Fin (numLayers ax) → Fin Smag → Finset (Fin Nmag))
    (y0 y : Fin Nmag → ℕ) :
    IsSpinUpOptimal Smag Nmag numLayers speciesCount speciesSites layerSites y0 y =
      (IsSpinUpFeasible Smag Nmag numLayers speciesCount speciesSites layerSites y ∧
      ∀ z, IsSpinUpFeasible Smag Nmag numLayers speciesCount speciesSites layerSites z →
        spinUpObjective y0 z ≤ spinUpObjective y0 y) :=
  rfl

/-- Logical equivalence expanding `IsSpinUpOptimal`. -/
theorem isSpinUpOptimal_iff (Smag Nmag : ℕ) (numLayers : Fin 3 → ℕ)
    (speciesCount : Fin Smag → ℕ) (speciesSites : Fin Smag → Finset (Fin Nmag))
    (layerSites : (ax : Fin 3) → Fin (numLayers ax) → Fin Smag → Finset (Fin Nmag))
    (y0 y : Fin Nmag → ℕ) :
    IsSpinUpOptimal Smag Nmag numLayers speciesCount speciesSites layerSites y0 y ↔
      (IsSpinUpFeasible Smag Nmag numLayers speciesCount speciesSites layerSites y ∧
      ∀ z, IsSpinUpFeasible Smag Nmag numLayers speciesCount speciesSites layerSites z →
        spinUpObjective y0 z ≤ spinUpObjective y0 y) :=
  Iff.rfl

/-- Existence of a globally optimal spin-up configuration whenever the feasible set of the
binary integer program is nonempty, proved via finiteness of binary vectors `Fin Nmag → Fin 2`.
-/
theorem exists_isSpinUpOptimal_of_nonempty (Smag Nmag : ℕ) (numLayers : Fin 3 → ℕ)
    (speciesCount : Fin Smag → ℕ) (speciesSites : Fin Smag → Finset (Fin Nmag))
    (layerSites : (ax : Fin 3) → Fin (numLayers ax) → Fin Smag → Finset (Fin Nmag))
    (y0 : Fin Nmag → ℕ)
    (hfeas : ∃ y, IsSpinUpFeasible Smag Nmag numLayers speciesCount speciesSites layerSites y) :
    ∃ yStar, IsSpinUpOptimal Smag Nmag numLayers speciesCount speciesSites layerSites y0 yStar := by
  classical
  let decode : (Fin Nmag → Fin 2) → (Fin Nmag → ℕ) := fun b n ↦ (b n).val
  let encode : (y : Fin Nmag → ℕ) → (∀ n, y n = 0 ∨ y n = 1) → (Fin Nmag → Fin 2) :=
    fun y hy n ↦ ⟨y n, by obtain h | h := hy n <;> omega⟩
  have hdecode_encode : ∀ (y : Fin Nmag → ℕ) (hy : ∀ n, y n = 0 ∨ y n = 1),
      decode (encode y hy) = y := fun y hy ↦ rfl
  let S : Finset (Fin Nmag → Fin 2) :=
    Finset.univ.filter fun b ↦
      IsSpinUpFeasible Smag Nmag numLayers speciesCount speciesSites layerSites (decode b)
  obtain ⟨y₀, hy₀⟩ := hfeas
  have hS : S.Nonempty := ⟨encode y₀ hy₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀⟩⟩
  obtain ⟨bStar, hbStar_mem, hbStar_max⟩ :=
    Finset.exists_max_image S (fun b ↦ spinUpObjective y0 (decode b)) hS
  refine ⟨decode bStar, (Finset.mem_filter.mp hbStar_mem).2, fun z hz ↦ ?_⟩
  rw [← hdecode_encode z hz.1]
  exact hbStar_max (encode z hz.1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)

/-- Magnetic species index `s ∈ Fin 4` of magnetic atom `n ∈ Fin 128` in the `4 × 4 × 5`
BCC supercell (32 atoms per magnetic species). -/
def supercell445SpeciesOf (n : Fin 128) : Fin 4 :=
  ⟨n.val / 32, by omega⟩

/-- Definitional expansion of `supercell445SpeciesOf`. -/
theorem supercell445SpeciesOf_def (n : Fin 128) :
    supercell445SpeciesOf n = ⟨n.val / 32, by omega⟩ :=
  rfl

/-- Coordinate-layer index along axis `ax ∈ Fin 3` (`4`, `4`, and `5` unit-cell layers along
axes `a`, `b`, and `c`) of magnetic atom `n ∈ Fin 128` in the `4 × 4 × 5` BCC supercell. -/
def supercell445LayerOf (ax : Fin 3) (n : Fin 128) : Fin (![4, 4, 5] ax) :=
  let m := (n.val % 32) / 2
  let i := m / 4
  let j := m % 4
  let s := n.val / 32
  match ax with
  | 0 => ⟨i, by change i < 4; omega⟩
  | 1 => ⟨j, by change j < 4; omega⟩
  | 2 => ⟨(5 + s - (i + j) % 5) % 5, by change (5 + s - (i + j) % 5) % 5 < 5; omega⟩

/-- Definitional expansion of `supercell445LayerOf`. -/
theorem supercell445LayerOf_def (ax : Fin 3) (n : Fin 128) :
    supercell445LayerOf ax n =
      let m := (n.val % 32) / 2
      let i := m / 4
      let j := m % 4
      let s := n.val / 32
      match ax with
      | 0 => ⟨i, by change i < 4; omega⟩
      | 1 => ⟨j, by change j < 4; omega⟩
      | 2 => ⟨(5 + s - (i + j) % 5) % 5, by change (5 + s - (i + j) % 5) % 5 < 5; omega⟩ :=
  rfl

/-- Magnetic site set `ℐ_s ⊆ Fin 128` for magnetic species `s : Fin 4` in the `4 × 4 × 5`
BCC supercell. -/
def supercell445SpeciesSites (s : Fin 4) : Finset (Fin 128) :=
  Finset.univ.filter fun n ↦ supercell445SpeciesOf n = s

/-- Definitional expansion of `supercell445SpeciesSites`. -/
theorem supercell445SpeciesSites_def (s : Fin 4) :
    supercell445SpeciesSites s = Finset.univ.filter fun n ↦ supercell445SpeciesOf n = s :=
  rfl

/-- Layer-restricted magnetic site set `ℐ_{ax, l, s} ⊆ Fin 128` in the `4 × 4 × 5` BCC
supercell. -/
def supercell445LayerSites (ax : Fin 3) (l : Fin (![4, 4, 5] ax)) (s : Fin 4) :
    Finset (Fin 128) :=
  Finset.univ.filter fun n ↦ supercell445SpeciesOf n = s ∧ supercell445LayerOf ax n = l

/-- Definitional expansion of `supercell445LayerSites`. -/
theorem supercell445LayerSites_def (ax : Fin 3) (l : Fin (![4, 4, 5] ax)) (s : Fin 4) :
    supercell445LayerSites ax l s =
      Finset.univ.filter fun n ↦ supercell445SpeciesOf n = s ∧ supercell445LayerOf ax n = l :=
  rfl

/-- Alternating sublattice spin-up indicator vector on the `128` magnetic sites of the
`4 × 4 × 5` BCC supercell. -/
def supercell445SpinUp (n : Fin 128) : ℕ :=
  if n.val % 2 = 0 then 1 else 0

/-- Definitional expansion of `supercell445SpinUp`. -/
theorem supercell445SpinUp_def (n : Fin 128) :
    supercell445SpinUp n = if n.val % 2 = 0 then 1 else 0 :=
  rfl

/-- Each magnetic species occupies `32` sites in `supercell445SpeciesSites`. -/
theorem supercell445SpeciesSites_card (s : Fin 4) :
    (supercell445SpeciesSites s).card = 32 := by
  revert s; decide

/-- The species site sets `supercell445SpeciesSites` cover all `128` magnetic sites. -/
theorem biUnion_supercell445SpeciesSites :
    Finset.univ.biUnion supercell445SpeciesSites = Finset.univ := by
  ext n
  simp only [supercell445SpeciesSites, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter,
    true_and, iff_true]
  exact ⟨supercell445SpeciesOf n, rfl⟩

/-- The species site sets `supercell445SpeciesSites` are pairwise disjoint. -/
theorem supercell445SpeciesSites_disjoint :
    Pairwise (fun s₁ s₂ ↦
      Disjoint (supercell445SpeciesSites s₁) (supercell445SpeciesSites s₂)) := by
  intro s₁ s₂ hne
  rw [Finset.disjoint_left]
  intro n hn₁ hn₂
  simp only [supercell445SpeciesSites, Finset.mem_filter, Finset.mem_univ, true_and] at hn₁ hn₂
  exact hne (hn₁.symm.trans hn₂)

/-- Along every axis `ax` and for every magnetic species `s`, the layer site sets
`supercell445LayerSites ax l s` union to `supercell445SpeciesSites s`. -/
theorem biUnion_supercell445LayerSites (ax : Fin 3) (s : Fin 4) :
    Finset.univ.biUnion (fun l ↦ supercell445LayerSites ax l s) = supercell445SpeciesSites s := by
  ext n
  simp only [supercell445LayerSites, supercell445SpeciesSites, Finset.mem_biUnion,
    Finset.mem_univ, Finset.mem_filter, true_and]
  exact ⟨fun ⟨_, hs, _⟩ ↦ hs, fun hs ↦ ⟨supercell445LayerOf ax n, hs, rfl⟩⟩

/-- Along every axis `ax` and for every magnetic species `s`, the layer site sets
`supercell445LayerSites ax l s` are pairwise disjoint across layers `l`. -/
theorem supercell445LayerSites_disjoint (ax : Fin 3) (s : Fin 4) :
    Pairwise (fun l₁ l₂ ↦
      Disjoint (supercell445LayerSites ax l₁ s) (supercell445LayerSites ax l₂ s)) := by
  intro l₁ l₂ hne
  rw [Finset.disjoint_left]
  intro n hn₁ hn₂
  simp only [supercell445LayerSites, Finset.mem_filter, Finset.mem_univ, true_and] at hn₁ hn₂
  exact hne (hn₁.2.symm.trans hn₂.2)

private lemma supercell445_species_sum :
    ∀ s : Fin 4, (∑ n ∈ supercell445SpeciesSites s, supercell445SpinUp n) = 16 := by
  decide

private lemma supercell445_layer0_sum :
    ∀ (l : Fin (![4, 4, 5] 0)) (s : Fin 4),
      (∑ n ∈ supercell445LayerSites 0 l s, supercell445SpinUp n) = 4 := by
  decide

private lemma supercell445_layer1_sum :
    ∀ (l : Fin (![4, 4, 5] 1)) (s : Fin 4),
      (∑ n ∈ supercell445LayerSites 1 l s, supercell445SpinUp n) = 4 := by
  decide

private lemma supercell445_layer2_bounds :
    ∀ (l : Fin (![4, 4, 5] 2)) (s : Fin 4),
      3 ≤ (∑ n ∈ supercell445LayerSites 2 l s, supercell445SpinUp n) ∧
      (∑ n ∈ supercell445LayerSites 2 l s, supercell445SpinUp n) ≤ 4 := by
  decide

/-- `supercell445SpinUp` is an optimal solution of the spin-up binary integer program for the
`4 × 4 × 5` BCC supercell (`Smag = 4`, `Nmag = 128`, `numLayers = ![4, 4, 5]`,
`speciesCount = fun _ ↦ 32`, and `y0 = fun _ ↦ 0`). -/
theorem isSpinUpOptimal_supercell445 :
    IsSpinUpOptimal 4 128 ![4, 4, 5] (fun _ ↦ 32)
      supercell445SpeciesSites supercell445LayerSites (fun _ ↦ 0) supercell445SpinUp := by
  refine ⟨⟨fun n ↦ ?_, fun ax l s ↦ ?_, fun s ↦ ?_⟩, fun z _ ↦ ?_⟩
  · dsimp [supercell445SpinUp]
    split_ifs <;> simp
  · fin_cases ax
    · let l₀ : Fin (![4, 4, 5] 0) := l
      have hsum : (∑ n ∈ supercell445LayerSites 0 l₀ s, supercell445SpinUp n) = 4 :=
        supercell445_layer0_sum l₀ s
      change Int.floor (((32 : ℕ) : ℝ) / (2 * ((![4, 4, 5] 0 : ℕ) : ℝ))) ≤
          (∑ n ∈ supercell445LayerSites 0 l₀ s, supercell445SpinUp n : ℤ) ∧
        (∑ n ∈ supercell445LayerSites 0 l₀ s, supercell445SpinUp n : ℤ) ≤
          Int.ceil (((32 : ℕ) : ℝ) / (2 * ((![4, 4, 5] 0 : ℕ) : ℝ)))
      have hratio : ((32 : ℕ) : ℝ) / (2 * ((![4, 4, 5] 0 : ℕ) : ℝ)) = 4 := by norm_num
      rw [hratio, Int.floor_ofNat, Int.ceil_ofNat, ← Nat.cast_sum, hsum]
      exact ⟨le_rfl, le_rfl⟩
    · let l₁ : Fin (![4, 4, 5] 1) := l
      have hsum : (∑ n ∈ supercell445LayerSites 1 l₁ s, supercell445SpinUp n) = 4 :=
        supercell445_layer1_sum l₁ s
      change Int.floor (((32 : ℕ) : ℝ) / (2 * ((![4, 4, 5] 1 : ℕ) : ℝ))) ≤
          (∑ n ∈ supercell445LayerSites 1 l₁ s, supercell445SpinUp n : ℤ) ∧
        (∑ n ∈ supercell445LayerSites 1 l₁ s, supercell445SpinUp n : ℤ) ≤
          Int.ceil (((32 : ℕ) : ℝ) / (2 * ((![4, 4, 5] 1 : ℕ) : ℝ)))
      have hratio : ((32 : ℕ) : ℝ) / (2 * ((![4, 4, 5] 1 : ℕ) : ℝ)) = 4 := by norm_num
      rw [hratio, Int.floor_ofNat, Int.ceil_ofNat, ← Nat.cast_sum, hsum]
      exact ⟨le_rfl, le_rfl⟩
    · let l₂ : Fin (![4, 4, 5] 2) := l
      obtain ⟨hlo, hhi⟩ := supercell445_layer2_bounds l₂ s
      change Int.floor (((32 : ℕ) : ℝ) / (2 * ((![4, 4, 5] 2 : ℕ) : ℝ))) ≤
          (∑ n ∈ supercell445LayerSites 2 l₂ s, supercell445SpinUp n : ℤ) ∧
        (∑ n ∈ supercell445LayerSites 2 l₂ s, supercell445SpinUp n : ℤ) ≤
          Int.ceil (((32 : ℕ) : ℝ) / (2 * ((![4, 4, 5] 2 : ℕ) : ℝ)))
      have hratio : ((32 : ℕ) : ℝ) / (2 * ((![4, 4, 5] 2 : ℕ) : ℝ)) = 16 / 5 := by norm_num
      have hfl : Int.floor (16 / 5 : ℝ) = 3 := by norm_num
      have hce : Int.ceil (16 / 5 : ℝ) = 4 := by norm_num
      rw [hratio, hfl, hce, ← Nat.cast_sum]
      omega
  · have hsum : (∑ n ∈ supercell445SpeciesSites s, supercell445SpinUp n) = 16 :=
      supercell445_species_sum s
    rw [← Nat.cast_sum, hsum]
    norm_num
  · simp [spinUpObjective_def]

/-- Explicit witness for the `4 × 4 × 5` BCC supercell spin-up binary integer program with
`Smag = 4`, `Nmag = 128`, `numLayers = ![4, 4, 5]`, `speciesCount = fun _ ↦ 32`, and
`y0 = fun _ ↦ 0`, including a valid disjoint site partition across species and layers. -/
theorem exists_isSpinUpOptimal_supercell445 :
    ∃ (speciesSites : Fin 4 → Finset (Fin 128))
      (layerSites : (ax : Fin 3) → Fin (![4, 4, 5] ax) → Fin 4 → Finset (Fin 128))
      (yStar : Fin 128 → ℕ),
      (∀ s, (speciesSites s).card = 32) ∧
      Pairwise (fun s₁ s₂ ↦ Disjoint (speciesSites s₁) (speciesSites s₂)) ∧
      (∀ ax s, Finset.univ.biUnion (fun l ↦ layerSites ax l s) = speciesSites s) ∧
      (∀ ax s, Pairwise (fun l₁ l₂ ↦ Disjoint (layerSites ax l₁ s) (layerSites ax l₂ s))) ∧
      IsSpinUpOptimal 4 128 ![4, 4, 5] (fun _ ↦ 32)
        speciesSites layerSites (fun _ ↦ 0) yStar :=
  ⟨supercell445SpeciesSites, supercell445LayerSites, supercell445SpinUp,
    supercell445SpeciesSites_card, supercell445SpeciesSites_disjoint,
    biUnion_supercell445LayerSites, supercell445LayerSites_disjoint,
    isSpinUpOptimal_supercell445⟩

end SpinUpIntegerProgram

end Papers.arxiv_2405_02934
