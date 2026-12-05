module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André LeClair, "Thermodynamic formulation
   of vacuum energy density in flat spacetime and potential implications for the cosmological
   constant", arXiv:2404.02350 (v1), https://arxiv.org/abs/2404.02350. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02350.Thermodynamics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

import PaperLib.Analysis.SpecialFunctions.TangentSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Integrable 2D Theories and 4D Lattice QCD Vacuum Energy (Sections V.A–B, VI)

This module formalizes Sections V.A, V.B, and VI of André LeClair, *Thermodynamic formulation
of vacuum energy density in flat spacetime and potential implications for the cosmological
constant* (`arXiv:2404.02350v1`, JHEP 2024):

- **Section V.A — Diagonal TBA exact formula** (`eqs. Ss, Sf, cbulkb`): the elementary CDD/S-matrix
  building block `f_α(θ)`, unitarity on real rapidities, inversion `f_α(-θ) = f_α(θ)⁻¹`,
  statistical parameter `S(0) = (-1)^|A|` for diagonal S-matrices, the resonance sum `gcal`,
  and the `D = 2` vacuum energy identity `ρ_vac = m₁^2 / (2 gcal)`.
- **Section V.B — Sine-Gordon / massive Thirring model** (`eqs. Thirring, reflectionlessS,
  rhovacSineG, betahatlow, betap`): the Thirring coupling `g`, cosine UV scaling dimension
  `Γ_uv = 2 βhat^2`, closed-form cotangent evaluation of `gcal` at reflectionless couplings
  `βhat^2 = 1 / j`, analytic continuation `ρ_vac(m_s, βhat)`, positivity below the free-fermion
  point `βhat^2 < 1 / 2`, small-coupling `O(βhat^8)` Taylor expansion, quantum affine parameter
  `q = exp(-i π / βhat^2)`, vanishing at even `p` fractional-SUSY couplings (including the
  `N = 2` SUSY point `βhat^2 = 2 / 3`), and pole divergence at odd `p` resonance points.
- **Section VI — 4D QCD vacuum energy estimate** (`eqs. cuvQCD, cQCDfit, rhovacQCD`):
  the UV asymptotic freedom degree-of-freedom count `c_uv(n_f) = 16 + 21 n_f / 2` (`47.5` for
  `n_f = 3`), the UV lattice fit `cQCDFit(r)` satisfying `c'(r) < 0` and the `D = 4`
  thermodynamic c-theorem inequality `ρ > 3 p`, and the negative vacuum energy estimate
  `ρ_vac < 0` bounded strictly between `-(200 MeV)^4` and `-(198 MeV)^4`.

## Source correspondence

- Section V.A (`eqs. Ss, Sf, cbulkb`): `fAlpha`, `fAlpha_zero`, `fAlpha_inv`,
  `fAlpha_den_ne_zero_ofReal`, `norm_fAlpha_ofReal`, `diagS`, `gcalOfResonances`, `diagS_zero`,
  `cBulk`, `vacuumEnergy_two_diagTBA`, `freeEnergyOfScaling_two_cBulk`.
- Section V.B (`eqs. Thirring, reflectionlessS, rhovacSineG, betahatlow, betap`):
  `thirringCoupling`, `sgUVDimension`, `sgFreeFermion_iff`, `sgUVDimension_relevant_iff`,
  `sgReflectionlessGcal`, `sgReflectionlessGcal_eq_two_mul_cot`, `gcalOfResonances_reflectionless`,
  `rhovacSineGordon`, `rhovacSineGordon_eq_diagTBA_reflectionless`,
  `rhovacSineGordon_pos_of_lt_half`, `rhovacSineGordon_taylor`, `sgQuantumAffineQ`,
  `sgQuantumAffineQ_betap`, `rhovacSineGordon_zero_of_even_betap`, `rhovacSineGordon_n2_susy`,
  `rhovacSineGordon_cos_eq_zero_of_odd_betap`, `rhovacSineGordon_diverges_at_odd_betap`.
- Section VI (`eqs. cuvQCD, cQCDfit, rhovacQCD`): `cuvQCD`, `cuvQCD_from_dof`, `cuvQCD_three`,
  `cQCDFit`, `cQCDFit_deriv_neg_small`, `cQCDFit_c_theorem`, `rhovacQCD`, `rhovacQCD_neg`,
  `rhovacQCD_bounds`.

## Formalization Notes

None. (In Section VI, the text once prints `41.72` where equation `cQCDfit` gives `42.72`;
`cQCDFit` formalizes `42.72`.)
-/

public section

namespace Papers.arxiv_2404_02350

open Real Complex Filter
open scoped Topology Asymptotics

/-! ### Section V.A: Diagonal TBA exact formula -/

/-- Elementary diagonal S-matrix factor `f_α(θ) = sinh((θ + i π α) / 2) / sinh((θ - i π α) / 2)`
for rapidity `θ : ℂ` and resonance angle parameter `α : ℝ` (Section V.A, eq. `Sf`). -/
noncomputable def fAlpha (α : ℝ) (θ : ℂ) : ℂ :=
  Complex.sinh ((θ + Complex.I * (π : ℂ) * (α : ℂ)) / 2) /
    Complex.sinh ((θ - Complex.I * (π : ℂ) * (α : ℂ)) / 2)

@[simp]
theorem fAlpha_apply (α : ℝ) (θ : ℂ) :
    fAlpha α θ =
      Complex.sinh ((θ + Complex.I * (π : ℂ) * (α : ℂ)) / 2) /
        Complex.sinh ((θ - Complex.I * (π : ℂ) * (α : ℂ)) / 2) := by
  rw [fAlpha]

private lemma sinh_I_mul_ofReal (y : ℝ) :
    Complex.sinh (Complex.I * (y : ℂ)) = Complex.I * ((Real.sin y : ℝ) : ℂ) := by
  rw [mul_comm, Complex.sinh_mul_I, Complex.ofReal_sin, mul_comm]

private lemma sinh_ofReal_sub_I_mul_conj (α θ : ℝ) :
    Complex.sinh (((θ : ℂ) + Complex.I * (π : ℂ) * (α : ℂ)) / 2) =
      starRingEnd ℂ (Complex.sinh (((θ : ℂ) - Complex.I * (π : ℂ) * (α : ℂ)) / 2)) := by
  have hp : ((θ : ℂ) + Complex.I * (π : ℂ) * (α : ℂ)) / 2 =
      ((θ / 2 : ℝ) : ℂ) + ((π * α / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hm : ((θ : ℂ) - Complex.I * (π : ℂ) * (α : ℂ)) / 2 =
      ((θ / 2 : ℝ) : ℂ) - ((π * α / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hp, hm, Complex.sinh_add, Complex.sinh_sub, Complex.sinh_mul_I, Complex.cosh_mul_I]
  simp only [← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Zero-rapidity statistical value `f_α(0) = -1` whenever `sin(π α / 2) ≠ 0`
(Section V.A, eqs. `Ss, Sf`). -/
theorem fAlpha_zero {α : ℝ} (hα : Real.sin (π * α / 2) ≠ 0) :
    fAlpha α 0 = -1 := by
  rw [fAlpha]
  have harg1 : ((0 : ℂ) + Complex.I * (π : ℂ) * (α : ℂ)) / 2 =
      Complex.I * ((π * α / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have harg2 : ((0 : ℂ) - Complex.I * (π : ℂ) * (α : ℂ)) / 2 =
      -(Complex.I * ((π * α / 2 : ℝ) : ℂ)) := by
    push_cast; ring
  rw [harg1, harg2, Complex.sinh_neg, sinh_I_mul_ofReal]
  have hne : Complex.I * ((Real.sin (π * α / 2) : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hα)
  rw [div_neg, div_self hne]

/-- Crossing / inversion symmetry `f_α(-θ) = f_α(θ)⁻¹` (Section V.A, eq. `Sf`). -/
theorem fAlpha_inv (α : ℝ) (θ : ℂ) :
    fAlpha α (-θ) = (fAlpha α θ)⁻¹ := by
  rw [fAlpha, fAlpha]
  have h1 : (-θ + Complex.I * (π : ℂ) * (α : ℂ)) / 2 =
      -((θ - Complex.I * (π : ℂ) * (α : ℂ)) / 2) := by ring
  have h2 : (-θ - Complex.I * (π : ℂ) * (α : ℂ)) / 2 =
      -((θ + Complex.I * (π : ℂ) * (α : ℂ)) / 2) := by ring
  rw [h1, h2, Complex.sinh_neg, Complex.sinh_neg, neg_div_neg_eq, inv_div]

/-- Nonvanishing criterion for the denominator of `f_α(θ)` at real rapidity `θ`. -/
theorem fAlpha_den_ne_zero_ofReal {α θ : ℝ} (h : θ ≠ 0 ∨ Real.sin (π * α / 2) ≠ 0) :
    Complex.sinh (((θ : ℂ) - Complex.I * (π : ℂ) * (α : ℂ)) / 2) ≠ 0 := by
  intro hzero
  have harg : ((θ : ℂ) - Complex.I * (π : ℂ) * (α : ℂ)) / 2 =
      ((θ / 2 : ℝ) : ℂ) - ((π * α / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.sinh_sub, Complex.sinh_mul_I, Complex.cosh_mul_I] at hzero
  have hre := congrArg Complex.re hzero
  have him := congrArg Complex.im hzero
  simp only [← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im] at hre him
  have hsin : Real.sin (π * α / 2) = 0 := by
    have hcosh : 0 < Real.cosh (θ / 2) := Real.cosh_pos _
    nlinarith
  have hcos_sq : Real.cos (π * α / 2) ^ 2 = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (π * α / 2)]
  have hcos_ne : Real.cos (π * α / 2) ≠ 0 := by
    intro hc; rw [hc] at hcos_sq; norm_num at hcos_sq
  have hsinh : Real.sinh (θ / 2) = 0 := by
    have hre' : Real.sinh (θ / 2) * Real.cos (π * α / 2) = 0 := by linarith
    exact (mul_eq_zero.mp hre').resolve_right hcos_ne
  have hθ : θ = 0 := by
    rw [Real.sinh_eq] at hsinh
    have hexp : Real.exp (θ / 2) = Real.exp (-(θ / 2)) := by linarith
    have := Real.exp_injective hexp
    linarith
  rcases h with hθne | hsinne
  · exact hθne hθ
  · exact hsinne hsin

/-- Real-rapidity unitarity `‖f_α(θ)‖ = 1` whenever the denominator does not vanish
(Section V.A, eq. `Sf`). -/
theorem norm_fAlpha_ofReal (α : ℝ) {θ : ℝ}
    (hden : Complex.sinh (((θ : ℂ) - Complex.I * (π : ℂ) * (α : ℂ)) / 2) ≠ 0) :
    ‖fAlpha α (θ : ℂ)‖ = 1 := by
  rw [fAlpha, norm_div, sinh_ofReal_sub_I_mul_conj, Complex.norm_conj]
  exact div_self (norm_ne_zero_iff.mpr hden)

/-- Factorized diagonal two-body S-matrix `S(θ) = ∏_{α ∈ A} f_α(θ)` (Section V.A, eq. `Sf`). -/
noncomputable def diagS (αs : List ℝ) (θ : ℂ) : ℂ :=
  (αs.map (fAlpha · θ)).prod

@[simp]
theorem diagS_apply (αs : List ℝ) (θ : ℂ) :
    diagS αs θ = (αs.map (fAlpha · θ)).prod := by
  rw [diagS]

/-- Resonance coupling sum `gcal = 2 ∑_{α ∈ A} sin(π α)` determining the diagonal TBA
bulk vacuum energy (Section V.A, eq. `cbulkb`). -/
noncomputable def gcalOfResonances (αs : List ℝ) : ℝ :=
  2 * (αs.map fun α ↦ Real.sin (π * α)).sum

@[simp]
theorem gcalOfResonances_apply (αs : List ℝ) :
    gcalOfResonances αs = 2 * (αs.map fun α ↦ Real.sin (π * α)).sum := by
  rw [gcalOfResonances]

/-- Zero-rapidity value of a diagonal S-matrix: `S(0) = (-1)^|A|` when each factor satisfies
`sin(π α / 2) ≠ 0` (Section V.A, eqs. `Ss, Sf`). -/
theorem diagS_zero {αs : List ℝ} (hα : ∀ α ∈ αs, Real.sin (π * α / 2) ≠ 0) :
    diagS αs 0 = (-1 : ℂ) ^ αs.length := by
  rw [diagS]
  have hmap : αs.map (fAlpha · 0) = List.replicate αs.length (-1 : ℂ) := by
    induction αs with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.length_cons, List.replicate_succ]
      congr 1
      · exact fAlpha_zero (hα a (by simp))
      · exact ih fun b hb ↦ hα b (by simp [hb])
  rw [hmap, List.prod_replicate]

/-- Diagonal TBA bulk scaling function `c_bulk(r) = -3 r^2 / (π gcal)`
(Section V.A, eq. `cbulkb`). -/
noncomputable def cBulk (gcal r : ℝ) : ℝ :=
  -(3 * r ^ 2) / (π * gcal)

@[simp]
theorem cBulk_apply (gcal r : ℝ) :
    cBulk gcal r = -(3 * r ^ 2) / (π * gcal) := by
  rw [cBulk]

/-- Exact `D = 2` diagonal TBA vacuum energy `ρ_vac = m₁^2 / (2 gcal)` from
`c_2 = -3 / (π gcal)` and `χ(2) = π / 6` (Section V.A, eq. `cbulkb`). -/
theorem vacuumEnergy_two_diagTBA {gcal : ℝ} (hg : gcal ≠ 0) (m₁ : ℝ) :
    vacuumEnergy 2 (-3 / (π * gcal)) m₁ = m₁ ^ 2 / (2 * gcal) := by
  rw [vacuumEnergy_apply, show ((2 : ℕ) : ℝ) = 2 by norm_num, chiReal_two]
  field_simp [Real.pi_ne_zero, hg]
  ring

/-- The bulk scaling term `cBulk gcal` yields the constant free energy density
`F(β) = ρ_vac = m₁^2 / (2 gcal)` for `β ≠ 0` and `gcal ≠ 0` (Section V.A, eq. `cbulkb`). -/
theorem freeEnergyOfScaling_two_cBulk {gcal : ℝ} (hg : gcal ≠ 0) (m₁ : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    freeEnergyOfScaling 2 m₁ (cBulk gcal) β = m₁ ^ 2 / (2 * gcal) := by
  have hc : cBulk gcal = fun r ↦ (-3 / (π * gcal)) * r ^ 2 := by
    ext r; rw [cBulk]; ring
  rw [hc, vacuumTerm_freeEnergy_const hβ, vacuumEnergy_two_diagTBA hg m₁]

/-! ### Section V.B: Sine-Gordon / massive Thirring model -/

/-- Massive Thirring four-fermion coupling `g = π (1 / (2 βhat^2) - 1)` in terms of the
sine-Gordon parameter `βhat` (Section V.B, eq. `Thirring`). -/
noncomputable def thirringCoupling (βhat : ℝ) : ℝ :=
  π * (1 / (2 * βhat ^ 2) - 1)

@[simp]
theorem thirringCoupling_apply (βhat : ℝ) :
    thirringCoupling βhat = π * (1 / (2 * βhat ^ 2) - 1) := by
  rw [thirringCoupling]

/-- UV scaling dimension `Γ_uv = 2 βhat^2` of the cosine interaction
`cos(√2 βhat ϕ)` in the sine-Gordon action (Section V.B, eq. `shGaction`). -/
def sgUVDimension (βhat : ℝ) : ℝ :=
  2 * βhat ^ 2

@[simp]
theorem sgUVDimension_apply (βhat : ℝ) :
    sgUVDimension βhat = 2 * βhat ^ 2 := by
  rw [sgUVDimension]

/-- The free-fermion point `g = 0` occurs precisely at `βhat^2 = 1 / 2` (Section V.B). -/
theorem sgFreeFermion_iff {βhat : ℝ} (hβ : βhat ≠ 0) :
    thirringCoupling βhat = 0 ↔ βhat ^ 2 = 1 / 2 := by
  rw [thirringCoupling, mul_eq_zero, or_iff_right Real.pi_ne_zero, sub_eq_zero, one_div]
  have h2 : 2 * βhat ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hβ)
  constructor
  · intro h
    have h1 := congrArg (· * (2 * βhat ^ 2)) h
    rw [inv_mul_cancel₀ h2, one_mul] at h1
    linarith
  · intro h
    rw [h]
    norm_num

/-- The sine-Gordon cosine perturbation is relevant (`0 < Γ_uv < 2`) iff `0 < βhat^2 < 1`
(Section V.B, line 1203). -/
theorem sgUVDimension_relevant_iff (βhat : ℝ) :
    0 < sgUVDimension βhat ∧ sgUVDimension βhat < 2 ↔ 0 < βhat ^ 2 ∧ βhat ^ 2 < 1 := by
  rw [sgUVDimension]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Reflectionless sine-Gordon resonance parameter `gcal` at `βhat^2 = 1 / j` (`j ≥ 2`):
`gcal = 2 ∑_{k=1}^{j-2} sin(π k / (j - 1))` (Section V.B, eq. `reflectionlessS`). -/
noncomputable def sgReflectionlessGcal (j : ℕ) : ℝ :=
  2 * ∑ k ∈ Finset.Icc 1 (j - 2), Real.sin (π * (k : ℝ) / ((j : ℝ) - 1))

@[simp]
theorem sgReflectionlessGcal_apply (j : ℕ) :
    sgReflectionlessGcal j =
      2 * ∑ k ∈ Finset.Icc 1 (j - 2), Real.sin (π * (k : ℝ) / ((j : ℝ) - 1)) := by
  rw [sgReflectionlessGcal]

/-- Exact cotangent evaluation `gcal = 2 cot(π / (2 j - 2)) = 2 / tan(π / (2 j - 2))` for all
`j ≥ 2` (with both sides equal to `0` at `j = 2`; Section V.B, line 1224). -/
theorem sgReflectionlessGcal_eq_two_mul_cot {j : ℕ} (hj : 2 ≤ j) :
    sgReflectionlessGcal j = 2 / Real.tan (π / (2 * (j : ℝ) - 2)) := by
  rw [sgReflectionlessGcal]
  rcases eq_or_lt_of_le hj with rfl | hj3
  · rw [show (2 : ℕ) - 2 = 0 by rfl, Finset.Icc_eq_empty_of_lt (by decide), Finset.sum_empty,
      mul_zero, show (2 : ℝ) * (2 : ℕ) - 2 = 2 by norm_num, Real.tan_pi_div_two, div_zero]
  · set n : ℕ := j - 1
    have hj_sub_one : (j : ℝ) - 1 = (n : ℝ) := by
      have : j = n + 1 := by omega
      rw [this]; push_cast; ring
    have hsum_clean :
        ∑ k ∈ Finset.Icc 1 (j - 2), Real.sin (π * (k : ℝ) / ((j : ℝ) - 1)) =
          ∑ k ∈ Finset.range n, Real.sin ((π / (n : ℝ)) * (k : ℝ) + 0) := by
      have hIco : Finset.Icc 1 (j - 2) = Finset.Ico 1 n := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIco]
      symm
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n)]
      simp only [Nat.cast_zero, mul_zero, add_zero, Real.sin_zero, zero_add]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hj_sub_one]; ring_nf
    rw [hsum_clean]
    have ha : ∀ k : ℤ, π / (n : ℝ) ≠ (k : ℝ) * (2 * π) := by
      intro k hk
      have hdiv : (1 : ℝ) / (n : ℝ) = 2 * (k : ℝ) := by
        apply mul_left_cancel₀ Real.pi_ne_zero
        calc
          π * (1 / (n : ℝ)) = π / (n : ℝ) := by ring
          _ = (k : ℝ) * (2 * π) := hk
          _ = π * (2 * (k : ℝ)) := by ring
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hmul : (2 : ℤ) * k * (n : ℤ) = 1 := by
        have hmulR : 2 * (k : ℝ) * (n : ℝ) = 1 := by
          rw [← hdiv]; field_simp [hn_pos.ne']
        exact_mod_cast hmulR
      have hdiv2 : (2 : ℤ) ∣ (1 : ℤ) := ⟨k * (n : ℤ), by linarith⟩
      omega
    rw [Real.sum_sin n ha 0]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1 : (n : ℝ) * (π / (n : ℝ)) / 2 = π / 2 := by field_simp [hn_pos.ne']
    have h2 : ((n : ℝ) - 1) * (π / (n : ℝ)) / 2 + 0 = π / 2 - π / (2 * (n : ℝ)) := by
      field_simp [hn_pos.ne']; ring
    have h3 : (π / (n : ℝ)) / 2 = π / (2 * (n : ℝ)) := by ring
    have h4 : 2 * (j : ℝ) - 2 = 2 * (n : ℝ) := by
      have : (j : ℝ) = (n : ℝ) + 1 := by exact_mod_cast (by omega : j = n + 1)
      linarith
    rw [h1, h2, h3, h4, Real.sin_pi_div_two, one_mul, Real.sin_pi_div_two_sub,
      Real.tan_eq_sin_div_cos, div_div_eq_mul_div]
    ring

private lemma sum_map_list_range (f : ℕ → ℝ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ k ∈ Finset.range m, f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

/-- Connection between `gcalOfResonances` of the reflectionless breather parameters
`α_k = k / (j - 1)` (`1 ≤ k ≤ j - 2`) and `sgReflectionlessGcal j`
(Section V.B, eq. `reflectionlessS`). -/
theorem gcalOfResonances_reflectionless (j : ℕ) :
    gcalOfResonances ((List.range (j - 2)).map fun k ↦ ((k + 1 : ℕ) : ℝ) / ((j : ℝ) - 1)) =
      sgReflectionlessGcal j := by
  rw [gcalOfResonances, sgReflectionlessGcal, List.map_map, sum_map_list_range]
  congr 1
  have hIcc : Finset.Icc 1 (j - 2) = Finset.image (· + 1) (Finset.range (j - 2)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨m, hm, rfl⟩
      omega
  rw [hIcc, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Function.comp_apply]
  ring_nf

/-- Sine-Gordon vacuum energy density as a function of soliton mass `m_s` and coupling `βhat`:
`ρ_vac = (m_s^2 / 4) tan(π βhat^2 / (2 (1 - βhat^2)))` (Section V.B, eq. `rhovacSineG`). -/
noncomputable def rhovacSineGordon (ms βhat : ℝ) : ℝ :=
  (ms ^ 2 / 4) * Real.tan (π * βhat ^ 2 / (2 * (1 - βhat ^ 2)))

@[simp]
theorem rhovacSineGordon_apply (ms βhat : ℝ) :
    rhovacSineGordon ms βhat =
      (ms ^ 2 / 4) * Real.tan (π * βhat ^ 2 / (2 * (1 - βhat ^ 2))) := by
  rw [rhovacSineGordon]

/-- Agreement of the sine-Gordon vacuum energy formula with the `D = 2` diagonal TBA formula at
the reflectionless couplings `βhat^2 = 1 / j` for `j ≥ 3` (Section V.B, eq. `rhovacSineG`). -/
theorem rhovacSineGordon_eq_diagTBA_reflectionless {j : ℕ} (hj : 3 ≤ j) (ms : ℝ) {βhat : ℝ}
    (hβ : βhat ^ 2 = 1 / (j : ℝ)) :
    rhovacSineGordon ms βhat = vacuumEnergy 2 (-3 / (π * sgReflectionlessGcal j)) ms := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hj3 : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have h2j_pos : 0 < 2 * (j : ℝ) - 2 := by linarith
  have harg : π * βhat ^ 2 / (2 * (1 - βhat ^ 2)) = π / (2 * (j : ℝ) - 2) := by
    rw [hβ]
    field_simp [hj_pos.ne', h2j_pos.ne']
  have hlt : π / (2 * (j : ℝ) - 2) < π / 2 := by
    apply div_lt_div_of_pos_left Real.pi_pos (by norm_num)
    have : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hpos_arg : 0 < π / (2 * (j : ℝ) - 2) := div_pos Real.pi_pos h2j_pos
  have htan_pos : 0 < Real.tan (π / (2 * (j : ℝ) - 2)) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hpos_arg (by linarith [Real.pi_pos]))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩)
  have hgcal_eq := sgReflectionlessGcal_eq_two_mul_cot (by omega : 2 ≤ j)
  have hgcal_ne : sgReflectionlessGcal j ≠ 0 := by
    rw [hgcal_eq]
    exact div_ne_zero (by norm_num) htan_pos.ne'
  rw [rhovacSineGordon, harg, vacuumEnergy_two_diagTBA hgcal_ne, hgcal_eq]
  field_simp [htan_pos.ne']
  ring

/-- Below the free-fermion point (`0 < βhat^2 < 1 / 2`) with nonzero soliton mass `m_s ≠ 0`,
the sine-Gordon vacuum energy density is strictly positive (Section V.B, line 1243). -/
theorem rhovacSineGordon_pos_of_lt_half {ms βhat : ℝ} (hms : ms ≠ 0)
    (hpos : 0 < βhat ^ 2) (hlt : βhat ^ 2 < 1 / 2) :
    0 < rhovacSineGordon ms βhat := by
  have hden : 0 < 2 * (1 - βhat ^ 2) := by linarith
  have harg_pos : 0 < π * βhat ^ 2 / (2 * (1 - βhat ^ 2)) :=
    div_pos (mul_pos Real.pi_pos hpos) hden
  have harg_lt : π * βhat ^ 2 / (2 * (1 - βhat ^ 2)) < π / 2 := by
    rw [div_lt_div_iff₀ hden (by norm_num)]
    nlinarith [Real.pi_pos]
  have htan_pos : 0 < Real.tan (π * βhat ^ 2 / (2 * (1 - βhat ^ 2))) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi harg_pos (by linarith [Real.pi_pos]))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], harg_lt⟩)
  have hms_sq : 0 < ms ^ 2 / 4 := by positivity
  rw [rhovacSineGordon]
  exact mul_pos hms_sq htan_pos

private lemma tan_sub_cubic_bound {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ π / 4) :
    0 ≤ Real.tan u - (u + u ^ 3 / 3) ∧
      Real.tan u - (u + u ^ 3 / 3) ≤ ((4 / 3 : ℝ) * (2 / π) ^ 4 * (4 / 3)) * u ^ 5 := by
  have hu_abs_lt : |u| < π / 2 := by
    rw [abs_of_nonneg hu0]
    linarith [Real.pi_pos]
  have hsum := Real.hasSum_tan hu_abs_lt
  have hsumm : Summable fun n : ℕ ↦ Real.tanSeriesCoeff n * u ^ (2 * n + 1) := hsum.summable
  have hsumm1 : Summable fun n : ℕ ↦ Real.tanSeriesCoeff (n + 1) * u ^ (2 * (n + 1) + 1) :=
    (summable_nat_add_iff 1).mpr hsumm
  have hsumm2 : Summable fun n : ℕ ↦ Real.tanSeriesCoeff (n + 2) * u ^ (2 * (n + 2) + 1) :=
    (summable_nat_add_iff 2).mpr hsumm
  have htan_split : Real.tan u - (u + u ^ 3 / 3) =
      ∑' n : ℕ, Real.tanSeriesCoeff (n + 2) * u ^ (2 * (n + 2) + 1) := by
    rw [← hsum.tsum_eq, hsumm.tsum_eq_zero_add, hsumm1.tsum_eq_zero_add]
    simp only [Real.tanSeriesCoeff_zero, Real.tanSeriesCoeff_one, mul_zero, zero_add, pow_one,
      one_mul]
    ring_nf
  rw [htan_split]
  refine ⟨tsum_nonneg fun n ↦ mul_nonneg (Real.tanSeriesCoeff_nonneg _) (pow_nonneg hu0 _), ?_⟩
  have hgeom_summ : Summable fun n : ℕ ↦
      ((4 / 3 : ℝ) * (2 / π) ^ 4 * u ^ 5) * (1 / 4 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hterm_le : ∀ n : ℕ,
      Real.tanSeriesCoeff (n + 2) * u ^ (2 * (n + 2) + 1) ≤
        ((4 / 3 : ℝ) * (2 / π) ^ 4 * u ^ 5) * (1 / 4 : ℝ) ^ n := by
    intro n
    have hcoeff := Real.tanSeriesCoeff_le (n + 2)
    have hupow : u ^ (2 * n) ≤ (π / 4) ^ (2 * n) := pow_le_pow_left₀ hu0 hu _
    have hsplit : u ^ (2 * (n + 2) + 1) = u ^ (2 * n) * u ^ 5 := by
      rw [show 2 * (n + 2) + 1 = 2 * n + 5 by omega, pow_add]
    have hpow : (2 / π) ^ (2 * n) * (π / 4) ^ (2 * n) = (1 / 4 : ℝ) ^ n := by
      rw [← mul_pow, show (2 / π) * (π / 4) = 1 / 2 by
        field_simp [Real.pi_ne_zero]; norm_num, pow_mul]
      norm_num
    calc
      Real.tanSeriesCoeff (n + 2) * u ^ (2 * (n + 2) + 1)
        = Real.tanSeriesCoeff (n + 2) * u ^ (2 * n) * u ^ 5 := by rw [hsplit]; ring
      _ ≤ ((4 / 3 : ℝ) * (2 / π) ^ (2 * (n + 2))) * (π / 4) ^ (2 * n) * u ^ 5 := by gcongr
      _ = (4 / 3 : ℝ) * (2 / π) ^ 4 * u ^ 5 *
            ((2 / π) ^ (2 * n) * (π / 4) ^ (2 * n)) := by
          rw [show 2 * (n + 2) = 4 + 2 * n by omega, pow_add]; ring
      _ = ((4 / 3 : ℝ) * (2 / π) ^ 4 * u ^ 5) * (1 / 4 : ℝ) ^ n := by rw [hpow]
  calc
    ∑' n : ℕ, Real.tanSeriesCoeff (n + 2) * u ^ (2 * (n + 2) + 1)
      ≤ ∑' n : ℕ, ((4 / 3 : ℝ) * (2 / π) ^ 4 * u ^ 5) * (1 / 4 : ℝ) ^ n :=
        hsumm2.tsum_le_tsum hterm_le hgeom_summ
    _ = ((4 / 3 : ℝ) * (2 / π) ^ 4 * u ^ 5) * ∑' n : ℕ, (1 / 4 : ℝ) ^ n := tsum_mul_left
    _ = ((4 / 3 : ℝ) * (2 / π) ^ 4 * u ^ 5) * (1 - 1 / 4 : ℝ)⁻¹ := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = ((4 / 3 : ℝ) * (2 / π) ^ 4 * (4 / 3)) * u ^ 5 := by norm_num; ring

/-- Weak-coupling Taylor expansion of `rhovacSineGordon` as `βhat → 0`
(Section V.B, eq. `betahatlow`):
`ρ_vac = m_s^2 (π βhat^2 / 8 + π βhat^4 / 8 + (π^3 + 12 π) βhat^6 / 96 + O(βhat^8))`. -/
theorem rhovacSineGordon_taylor (ms : ℝ) :
    (fun βhat : ℝ ↦ rhovacSineGordon ms βhat -
      ms ^ 2 * (π * βhat ^ 2 / 8 + π * βhat ^ 4 / 8 +
        (π ^ 3 + 12 * π) * βhat ^ 6 / 96)) =O[𝓝 (0 : ℝ)] fun βhat ↦ βhat ^ 8 := by
  let C_tan : ℝ := (4 / 3 : ℝ) * (2 / π) ^ 4 * (4 / 3) * (2 * π / 3) ^ 5
  let C_rem : ℝ := ms ^ 2 / 4 * (C_tan + 2 * π / 3 + (π / 2) ^ 3 * 4 / (27 / 64) / 3)
  refine Asymptotics.isBigO_iff.mpr ⟨C_rem, ?_⟩
  have hball : ∀ᶠ βhat : ℝ in 𝓝 (0 : ℝ), βhat ∈ Metric.ball (0 : ℝ) (1 / 2) :=
    Metric.ball_mem_nhds 0 (by norm_num)
  filter_upwards [hball] with βhat hmem
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
  set x : ℝ := βhat ^ 2
  have hx_nonneg : 0 ≤ x := sq_nonneg βhat
  have hx_lt : x < 1 / 4 := by
    have hsq : |βhat| ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      exact sq_lt_sq' (by linarith [abs_nonneg βhat]) hmem
    norm_num at hsq
    simpa [x, sq_abs] using hsq
  have h1mx : (3 / 4 : ℝ) < 1 - x := by linarith
  have h1mx_ne : 1 - x ≠ 0 := by linarith
  set u : ℝ := π * x / (2 * (1 - x))
  have hu_nonneg : 0 ≤ u := div_nonneg (mul_nonneg Real.pi_pos.le hx_nonneg) (by linarith)
  have hu_le_lin : u ≤ (2 * π / 3) * x := by
    rw [show u = (π / 2) * (x / (1 - x)) by dsimp only [u]; field_simp [h1mx_ne]]
    calc
      (π / 2) * (x / (1 - x)) ≤ (π / 2) * (x / (3 / 4)) := by gcongr
      _ = (2 * π / 3) * x := by ring
  have hu_le_pi4 : u ≤ π / 4 := by
    calc
      u ≤ (2 * π / 3) * x := hu_le_lin
      _ ≤ (2 * π / 3) * (1 / 4) := by gcongr
      _ = π / 6 := by ring
      _ ≤ π / 4 := by linarith [Real.pi_pos]
  obtain ⟨hR0, hRu5⟩ := tan_sub_cubic_bound hu_nonneg hu_le_pi4
  set R_tan : ℝ := Real.tan u - (u + u ^ 3 / 3)
  have hu5_le : u ^ 5 ≤ (2 * π / 3) ^ 5 * x ^ 4 := by
    have hx5_le_x4 : x ^ 5 ≤ x ^ 4 := by
      calc
        x ^ 5 = x ^ 4 * x := by ring
        _ ≤ x ^ 4 * 1 := by gcongr; linarith
        _ = x ^ 4 := mul_one _
    calc
      u ^ 5 ≤ ((2 * π / 3) * x) ^ 5 := pow_le_pow_left₀ hu_nonneg hu_le_lin 5
      _ = (2 * π / 3) ^ 5 * x ^ 5 := mul_pow _ _ 5
      _ ≤ (2 * π / 3) ^ 5 * x ^ 4 := by gcongr
  have hR_tan_abs : |R_tan| ≤ C_tan * x ^ 4 := by
    rw [abs_of_nonneg hR0]
    calc
      R_tan ≤ ((4 / 3 : ℝ) * (2 / π) ^ 4 * (4 / 3)) * u ^ 5 := hRu5
      _ ≤ ((4 / 3 : ℝ) * (2 / π) ^ 4 * (4 / 3)) * ((2 * π / 3) ^ 5 * x ^ 4) := by gcongr
      _ = C_tan * x ^ 4 := by simp [C_tan]; ring
  have halg_lin : u - (π / 2) * (x + x ^ 2 + x ^ 3) = (π / 2) * x ^ 4 / (1 - x) := by
    dsimp only [u]; field_simp [h1mx_ne]; ring
  have halg_lin_abs : |u - (π / 2) * (x + x ^ 2 + x ^ 3)| ≤ (2 * π / 3) * x ^ 4 := by
    rw [halg_lin, abs_of_nonneg (div_nonneg (by positivity [Real.pi_pos]) (by linarith))]
    calc
      (π / 2) * x ^ 4 / (1 - x) ≤ (π / 2) * x ^ 4 / (3 / 4) := by gcongr
      _ = (2 * π / 3) * x ^ 4 := by ring
  have halg_cub : u ^ 3 - (π / 2) ^ 3 * x ^ 3 =
      (π / 2) ^ 3 * x ^ 4 * (3 - 3 * x + x ^ 2) / (1 - x) ^ 3 := by
    dsimp only [u]; field_simp [h1mx_ne]; ring
  have halg_cub_abs :
      |(u ^ 3 - (π / 2) ^ 3 * x ^ 3) / 3| ≤ ((π / 2) ^ 3 * 4 / (27 / 64) / 3) * x ^ 4 := by
    have hpoly_nonneg : 0 ≤ 3 - 3 * x + x ^ 2 := by nlinarith
    have hpoly_le : 3 - 3 * x + x ^ 2 ≤ 4 := by nlinarith
    have hden_ge : (27 / 64 : ℝ) ≤ (1 - x) ^ 3 := by
      have : (3 / 4 : ℝ) ^ 3 ≤ (1 - x) ^ 3 := pow_le_pow_left₀ (by norm_num) h1mx.le 3
      linarith
    rw [halg_cub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_nonneg (div_nonneg (by positivity [Real.pi_pos, hpoly_nonneg])
        (pow_nonneg (by linarith) 3))]
    calc
      (π / 2) ^ 3 * x ^ 4 * (3 - 3 * x + x ^ 2) / (1 - x) ^ 3 / 3
        ≤ (π / 2) ^ 3 * x ^ 4 * 4 / (27 / 64) / 3 := by gcongr
      _ = ((π / 2) ^ 3 * 4 / (27 / 64) / 3) * x ^ 4 := by ring
  have hdecomp : rhovacSineGordon ms βhat -
      ms ^ 2 * (π * βhat ^ 2 / 8 + π * βhat ^ 4 / 8 + (π ^ 3 + 12 * π) * βhat ^ 6 / 96) =
      (ms ^ 2 / 4) * (R_tan + (u - (π / 2) * (x + x ^ 2 + x ^ 3)) +
        (u ^ 3 - (π / 2) ^ 3 * x ^ 3) / 3) := by
    rw [rhovacSineGordon]
    have htan_u : Real.tan (π * βhat ^ 2 / (2 * (1 - βhat ^ 2))) = u + u ^ 3 / 3 + R_tan := by
      dsimp only [R_tan, u, x]; ring
    rw [htan_u]
    dsimp only [u, x]
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hdecomp, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ms ^ 2 / 4)]
  have hbx8 : |βhat ^ 8| = x ^ 4 := by
    rw [show βhat ^ 8 = (βhat ^ 2) ^ 4 by ring, abs_of_nonneg (by positivity)]
  rw [hbx8]
  have htri : |R_tan + (u - (π / 2) * (x + x ^ 2 + x ^ 3)) +
      (u ^ 3 - (π / 2) ^ 3 * x ^ 3) / 3| ≤
      |R_tan| + |u - (π / 2) * (x + x ^ 2 + x ^ 3)| + |(u ^ 3 - (π / 2) ^ 3 * x ^ 3) / 3| := by
    linarith [abs_add_le R_tan (u - (π / 2) * (x + x ^ 2 + x ^ 3)),
      abs_add_le (R_tan + (u - (π / 2) * (x + x ^ 2 + x ^ 3)))
        ((u ^ 3 - (π / 2) ^ 3 * x ^ 3) / 3)]
  calc
    (ms ^ 2 / 4) * |R_tan + (u - (π / 2) * (x + x ^ 2 + x ^ 3)) +
        (u ^ 3 - (π / 2) ^ 3 * x ^ 3) / 3|
      ≤ (ms ^ 2 / 4) * (|R_tan| + |u - (π / 2) * (x + x ^ 2 + x ^ 3)| +
          |(u ^ 3 - (π / 2) ^ 3 * x ^ 3) / 3|) := by gcongr
    _ ≤ (ms ^ 2 / 4) * (C_tan * x ^ 4 + (2 * π / 3) * x ^ 4 +
          ((π / 2) ^ 3 * 4 / (27 / 64) / 3) * x ^ 4) := by gcongr
    _ = C_rem * x ^ 4 := by simp [C_rem]; ring

/-- Quantum affine parameter `q = exp(-i π / βhat^2)` of the sine-Gordon non-local conserved
charges `U_q(su(2)_hat)` (Section V.B, line 1279). -/
noncomputable def sgQuantumAffineQ (βhat : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (π : ℂ) / ((βhat ^ 2 : ℝ) : ℂ))

@[simp]
theorem sgQuantumAffineQ_apply (βhat : ℝ) :
    sgQuantumAffineQ βhat = Complex.exp (-Complex.I * (π : ℂ) / ((βhat ^ 2 : ℝ) : ℂ)) := by
  rw [sgQuantumAffineQ]

/-- At the rational couplings `βhat^2 = p / (p + 1)` (`p ≥ 1`), the quantum affine parameter is a
root of unity `q = -exp(-i π / p)` (Section V.B, eq. `betap`, line 1284). -/
theorem sgQuantumAffineQ_betap {p : ℕ} (hp : 1 ≤ p) {βhat : ℝ}
    (hβ : βhat ^ 2 = (p : ℝ) / ((p : ℝ) + 1)) :
    sgQuantumAffineQ βhat = -Complex.exp (-Complex.I * (π : ℂ) / (p : ℂ)) := by
  rw [sgQuantumAffineQ, hβ]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1C : (p : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : p + 1 ≠ 0)
  have hexp_eq : -Complex.I * (π : ℂ) / ((((p : ℝ) / ((p : ℝ) + 1) : ℝ) : ℂ)) =
      (-Complex.I * (π : ℂ) / (p : ℂ)) - (π : ℂ) * Complex.I := by
    push_cast
    field_simp [hpC, hp1C]
    ring
  rw [hexp_eq, Complex.exp_sub, Complex.exp_pi_mul_I]
  ring

private lemma sgAngle_betap {p : ℕ} {βhat : ℝ} (hβ : βhat ^ 2 = (p : ℝ) / ((p : ℝ) + 1)) :
    π * βhat ^ 2 / (2 * (1 - βhat ^ 2)) = (p : ℝ) * π / 2 := by
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  rw [hβ]
  field_simp [hp1]
  ring

/-- Vanishing of the sine-Gordon vacuum energy at the even fractional-supersymmetry couplings
`βhat^2 = p / (p + 1)` with `p ≥ 2` even, including the `N = 2` SUSY point `p = 2`
(`βhat^2 = 2 / 3`) (Section V.B, eq. `betap`, lines 1275–1288). -/
theorem rhovacSineGordon_zero_of_even_betap {p : ℕ} (hp : 2 ≤ p) (heven : Even p)
    (ms : ℝ) {βhat : ℝ} (hβ : βhat ^ 2 = (p : ℝ) / ((p : ℝ) + 1)) :
    rhovacSineGordon ms βhat = 0 := by
  obtain ⟨k, hk⟩ := heven
  have hk_ge1 : 1 ≤ k := by omega
  have hp_eq : (p : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (by omega : p = 2 * k)
  have hk_pi : (k : ℝ) * π = ((k - 1 : ℕ) : ℝ) * π + π := by
    rw [Nat.cast_sub hk_ge1, Nat.cast_one]
    ring
  rw [rhovacSineGordon, sgAngle_betap hβ, hp_eq,
    show 2 * (k : ℝ) * π / 2 = (k : ℝ) * π by ring, hk_pi, Real.tan_add_pi,
    Real.tan_nat_mul_pi, mul_zero]

/-- Special case `p = 2` (`βhat^2 = 2 / 3`): vanishing of `rhovacSineGordon` at the hidden
`N = 2` supersymmetric point (Section V.B, line 1275). -/
theorem rhovacSineGordon_n2_susy (ms : ℝ) {βhat : ℝ} (hβ : βhat ^ 2 = 2 / 3) :
    rhovacSineGordon ms βhat = 0 :=
  rhovacSineGordon_zero_of_even_betap (p := 2) (by decide) ⟨1, rfl⟩ ms (by norm_num [hβ])

/-- At odd resonance couplings `βhat^2 = p / (p + 1)` (`p = 2 k + 1`), the tangent denominator
`cos(...)` vanishes while the numerator `sin(...)` is nonzero (Section V.B, lines 1292–1298). -/
theorem rhovacSineGordon_cos_eq_zero_of_odd_betap {p : ℕ} (hodd : Odd p) {βhat : ℝ}
    (hβ : βhat ^ 2 = (p : ℝ) / ((p : ℝ) + 1)) :
    Real.cos (π * βhat ^ 2 / (2 * (1 - βhat ^ 2))) = 0 ∧
      Real.sin (π * βhat ^ 2 / (2 * (1 - βhat ^ 2))) ≠ 0 := by
  obtain ⟨k, hk⟩ := hodd
  have hp_eq : (p : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
  rw [sgAngle_betap hβ, hp_eq]
  have hcos : Real.cos ((2 * (k : ℝ) + 1) * π / 2) = 0 :=
    Real.cos_eq_zero_iff.mpr ⟨k, by push_cast; ring⟩
  refine ⟨hcos, ?_⟩
  intro hsin
  have h1 := Real.sin_sq_add_cos_sq ((2 * (k : ℝ) + 1) * π / 2)
  rw [hsin, hcos] at h1
  norm_num at h1

/-- Divergence of `|rhovacSineGordon ms x|` at every odd resonance point
`βhat^2 = p / (p + 1)` (`p` odd, `0 < βhat`, `m_s ≠ 0`) (Section V.B, lines 1292–1298). -/
theorem rhovacSineGordon_diverges_at_odd_betap {p : ℕ} (hodd : Odd p) {ms βhat : ℝ}
    (hms : ms ≠ 0) (hpos : 0 < βhat) (hβ : βhat ^ 2 = (p : ℝ) / ((p : ℝ) + 1)) :
    Tendsto (fun x ↦ |rhovacSineGordon ms x|) (𝓝[≠] βhat) atTop := by
  let θ : ℝ → ℝ := fun x ↦ π * x ^ 2 / (2 * (1 - x ^ 2))
  have hβ_lt_one_sq : βhat ^ 2 < 1 := by
    rw [hβ, div_lt_one (by positivity)]
    linarith
  have hβ_lt_one : βhat < 1 := by nlinarith
  have h1mβ_ne : 1 - βhat ^ 2 ≠ 0 := by linarith
  have hθ_cont : ContinuousAt θ βhat := by
    refine ContinuousAt.div (continuousAt_const.mul (continuousAt_id.pow 2))
      (continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.pow 2))) ?_
    exact mul_ne_zero (by norm_num) h1mβ_ne
  obtain ⟨hcos0, hsin_ne⟩ := rhovacSineGordon_cos_eq_zero_of_odd_betap hodd hβ
  change Real.cos (θ βhat) = 0 at hcos0
  change Real.sin (θ βhat) ≠ 0 at hsin_ne
  have hev_Ioo : ∀ᶠ x in 𝓝[≠] βhat, x ∈ Set.Ioo (0 : ℝ) 1 :=
    nhdsWithin_le_nhds (Ioo_mem_nhds hpos hβ_lt_one)
  have hev_ball : ∀ᶠ x in 𝓝[≠] βhat, θ x ∈ Metric.ball (θ βhat) (π / 2) :=
    nhdsWithin_le_nhds (hθ_cont.preimage_mem_nhds (Metric.ball_mem_nhds _ Real.pi_div_two_pos))
  have hev_ne : ∀ᶠ x in 𝓝[≠] βhat, x ≠ βhat := self_mem_nhdsWithin
  have hcos_pos : ∀ᶠ x in 𝓝[≠] βhat, 0 < |Real.cos (θ x)| := by
    filter_upwards [hev_Ioo, hev_ball, hev_ne] with x hxIoo hxball hxne
    rw [abs_pos]
    intro hcosx
    have hθ_ne : θ x ≠ θ βhat := by
      have hdiff : θ x - θ βhat =
          π * (x - βhat) * (x + βhat) / (2 * (1 - x ^ 2) * (1 - βhat ^ 2)) := by
        have h1mx : 1 - x ^ 2 ≠ 0 := by nlinarith [hxIoo.1, hxIoo.2]
        dsimp only [θ]
        field_simp [h1mx, h1mβ_ne]
        ring
      intro heq
      rw [heq, sub_self, eq_comm, div_eq_zero_iff] at hdiff
      rcases hdiff with hnum | hden
      · have hxadd : 0 < x + βhat := by linarith [hxIoo.1]
        have hsub : x - βhat = 0 := by
          rcases mul_eq_zero.mp hnum with hpi | hadd
          · exact (mul_eq_zero.mp hpi).resolve_left Real.pi_ne_zero
          · exact absurd hadd hxadd.ne'
        exact hxne (sub_eq_zero.mp hsub)
      · have h1mβ_pos : 0 < 1 - βhat ^ 2 := by linarith
        have h1mx_pos : 0 < 1 - x ^ 2 := by nlinarith [hxIoo.1, hxIoo.2]
        nlinarith
    obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.mp hcosx
    obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.mp hcos0
    rw [Metric.mem_ball, Real.dist_eq, hm, hn] at hxball
    have hpi_diff : ((2 * (m : ℝ) + 1) * π / 2 - (2 * (n : ℝ) + 1) * π / 2) =
        ((m - n : ℤ) : ℝ) * π := by
      push_cast; ring
    rw [hpi_diff, abs_mul, abs_of_pos Real.pi_pos] at hxball
    have hlt_half : |((m - n : ℤ) : ℝ)| < 1 / 2 := by
      nlinarith [Real.pi_pos]
    have hmn_abs := abs_lt.mp hlt_half
    have hmn_gt : (-1 : ℤ) < m - n := by
      exact_mod_cast (by linarith [hmn_abs.1] : (-1 : ℝ) < ((m - n : ℤ) : ℝ))
    have hmn_lt1 : m - n < (1 : ℤ) := by
      exact_mod_cast (by linarith [hmn_abs.2] : ((m - n : ℤ) : ℝ) < 1)
    have hmn_eq : m = n := by omega
    apply hθ_ne
    rw [hm, hn, hmn_eq]
  have hcos_tend : Tendsto (fun x ↦ |Real.cos (θ x)|) (𝓝[≠] βhat) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hcos_pos⟩
    have hcont_abs : ContinuousAt (fun x ↦ |Real.cos (θ x)|) βhat :=
      (Real.continuous_cos.continuousAt.comp hθ_cont).abs
    have hlim0 : |Real.cos (θ βhat)| = 0 := by rw [hcos0, abs_zero]
    rw [← hlim0]
    exact hcont_abs.tendsto.mono_left nhdsWithin_le_nhds
  have hinv_tend : Tendsto (fun x ↦ |Real.cos (θ x)|⁻¹) (𝓝[≠] βhat) atTop :=
    tendsto_inv_nhdsGT_zero.comp hcos_tend
  have hnum_tend : Tendsto (fun x ↦ (ms ^ 2 / 4) * |Real.sin (θ x)|) (𝓝[≠] βhat)
      (𝓝 ((ms ^ 2 / 4) * |Real.sin (θ βhat)|)) := by
    have hcont : ContinuousAt (fun x ↦ (ms ^ 2 / 4) * |Real.sin (θ x)|) βhat :=
      continuousAt_const.mul (Real.continuous_sin.continuousAt.comp hθ_cont).abs
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hL_pos : 0 < (ms ^ 2 / 4) * |Real.sin (θ βhat)| :=
    mul_pos (div_pos (sq_pos_of_ne_zero hms) (by norm_num)) (abs_pos.mpr hsin_ne)
  have hprod : Tendsto (fun x ↦ ((ms ^ 2 / 4) * |Real.sin (θ x)|) * |Real.cos (θ x)|⁻¹)
      (𝓝[≠] βhat) atTop :=
    hnum_tend.pos_mul_atTop hL_pos hinv_tend
  refine hprod.congr fun x ↦ ?_
  rw [rhovacSineGordon, Real.tan_eq_sin_div_cos, abs_mul, abs_div (Real.sin _),
    abs_of_nonneg (by positivity : 0 ≤ ms ^ 2 / 4), div_eq_mul_inv]
  dsimp only [θ]
  ring

/-! ### Section VI: 4D QCD vacuum energy estimate -/

/-- UV central-charge / degree-of-freedom coefficient `c_uv(n_f) = 16 + 21 n_f / 2` for 4D QCD
with `n_f` quark flavors (Section VI, eq. `cuvQCD`). -/
noncomputable def cuvQCD (nf : ℝ) : ℝ :=
  16 + 21 * nf / 2

@[simp]
theorem cuvQCD_apply (nf : ℝ) :
    cuvQCD nf = 16 + 21 * nf / 2 := by
  rw [cuvQCD]

/-- Derivation of `c_uv(n_f)` from asymptotic freedom: `8` gluons × `2` polarizations ×
bosonic `1`, plus `n_f` flavors × `3` colors × `2` spins × `2` (quark/antiquark) × fermionic
`7 / 8` (Section VI, line 1462). -/
theorem cuvQCD_from_dof (nf : ℝ) :
    8 * 2 * (1 : ℝ) + nf * 3 * 2 * 2 * (7 / 8 : ℝ) = cuvQCD nf := by
  rw [cuvQCD]
  ring

/-- Three-flavor prediction `c_uv(3) = 47.5 = 95 / 2` (Section VI, eq. `cuvQCD`). -/
theorem cuvQCD_three : cuvQCD 3 = 95 / 2 := by
  rw [cuvQCD]
  norm_num

/-- Lattice QCD scaling-function fit `c(r) = 42.72 - 1.468e6 r^2 + 1.409e10 r^4`
(`r = M β`, `M = 1 MeV`; Section VI, eq. `cQCDfit`). -/
noncomputable def cQCDFit (r : ℝ) : ℝ :=
  42.72 - 1.468e6 * r ^ 2 + 1.409e10 * r ^ 4

@[simp]
theorem cQCDFit_apply (r : ℝ) :
    cQCDFit r = 42.72 - 1.468e6 * r ^ 2 + 1.409e10 * r ^ 4 := by
  rw [cQCDFit]

private lemma cQCDFit_hasDerivAt (r : ℝ) :
    HasDerivAt cQCDFit (-2 * 1.468e6 * r + 4 * 1.409e10 * r ^ 3) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (42.72 : ℝ) - 1.468e6 * x ^ 2)
      (0 - 1.468e6 * (2 * r ^ (2 - 1))) r :=
    (hasDerivAt_const r (42.72 : ℝ)).sub ((hasDerivAt_pow 2 r).const_mul (1.468e6 : ℝ))
  have h2 : HasDerivAt (fun x : ℝ ↦ (1.409e10 : ℝ) * x ^ 4)
      (1.409e10 * (4 * r ^ (4 - 1))) r :=
    (hasDerivAt_pow 4 r).const_mul (1.409e10 : ℝ)
  have hsum := h1.add h2
  convert hsum using 1
  · ext x; simp only [Pi.add_apply]; rw [cQCDFit]
  · ring

/-- In the high-temperature UV fit regime `0 < r` and `r^2 < 1.468e6 / (2 * 1.409e10)`,
the fitted QCD scaling function satisfies `c'(r) < 0` (Section VI, eqs. `ctheoremeq, cQCDfit`). -/
theorem cQCDFit_deriv_neg_small {r : ℝ} (hr : 0 < r)
    (hr_sq : r ^ 2 < 1.468e6 / (2 * 1.409e10)) :
    deriv cQCDFit r < 0 := by
  rw [(cQCDFit_hasDerivAt r).deriv]
  have hquad : 2 * 1.409e10 * r ^ 2 < 1.468e6 := by
    exact (lt_div_iff₀' (by norm_num : (0 : ℝ) < 2 * 1.409e10)).mp hr_sq
  have hfac : -2 * 1.468e6 * r + 4 * 1.409e10 * r ^ 3 =
      2 * r * (2 * 1.409e10 * r ^ 2 - 1.468e6) := by ring
  rw [hfac]
  exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

/-- Thermodynamic c-theorem consequence for the 4D lattice QCD fit: for `0 < r` with
`r^2 < 1.468e6 / (2 * 1.409e10)`, `ρ > 3 p` holds for `freeEnergyOfScaling 4 1 cQCDFit`
(Section VI, line 1450). -/
theorem cQCDFit_c_theorem {r : ℝ} (hr : 0 < r)
    (hr_sq : r ^ 2 < 1.468e6 / (2 * 1.409e10)) :
    3 * pressure (freeEnergyOfScaling 4 1 cQCDFit) r <
      energyDensity (freeEnergyOfScaling 4 1 cQCDFit) r := by
  have hdiff : DifferentiableAt ℝ cQCDFit (1 * r) := by
    rw [one_mul]
    exact (cQCDFit_hasDerivAt r).differentiableAt
  have hneg : deriv cQCDFit (1 * r) < 0 := by
    rw [one_mul]
    exact cQCDFit_deriv_neg_small hr hr_sq
  have hct := c_theorem_inequality (by decide : 2 ≤ 4) zero_lt_one hr hdiff hneg
  rw [show ((4 : ℕ) : ℝ) - 1 = 3 by norm_num] at hct
  exact hct

/-- 4D QCD vacuum energy density estimate `ρ_vac = -c_4 χ(4) M^4` with `c_4 = 1.409e10`
(where `M` is measured in `MeV`; Section VI, eq. `rhovacQCD`). -/
noncomputable def rhovacQCD (M : ℝ) : ℝ :=
  vacuumEnergy 4 (1.409e10 : ℝ) M

@[simp]
theorem rhovacQCD_apply (M : ℝ) :
    rhovacQCD M = vacuumEnergy 4 (1.409e10 : ℝ) M := by
  rw [rhovacQCD]

/-- Strict negativity of the 4D QCD vacuum energy density for `M ≠ 0`
(Section VI, eq. `rhovacQCD`). -/
theorem rhovacQCD_neg {M : ℝ} (hM : M ≠ 0) :
    rhovacQCD M < 0 := by
  rw [rhovacQCD, vacuumEnergy_apply, show ((4 : ℕ) : ℝ) = 4 by norm_num, chiReal_four]
  have hM4 : 0 < M ^ 4 := by
    have : M ^ 4 = (M ^ 2) ^ 2 := by ring
    rw [this]
    positivity
  have hpi2 : 0 < π ^ 2 := sq_pos_of_pos Real.pi_pos
  nlinarith

/-- Numerical bounds `-(200 MeV)^4 < ρ_vac(1 MeV) < -(198 MeV)^4` confirming
`ρ_vac ≈ -(200 MeV)^4` (Section VI, eq. `rhovacQCD`). -/
theorem rhovacQCD_bounds :
    -(200 : ℝ) ^ 4 < rhovacQCD 1 ∧ rhovacQCD 1 < -(198 : ℝ) ^ 4 := by
  rw [rhovacQCD, vacuumEnergy_apply, show ((4 : ℕ) : ℝ) = 4 by norm_num, chiReal_four]
  have hpi_lo : (3.14 : ℝ) ^ 2 < π ^ 2 :=
    pow_lt_pow_left₀ Real.pi_gt_d2 (by norm_num) (by decide)
  have hpi_hi : π ^ 2 < (3.15 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide)
  constructor <;> nlinarith

end Papers.arxiv_2404_02350
