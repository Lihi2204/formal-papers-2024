module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeni Grishin, "Irregular Fixation: I.
   Fixed points and librating orbits of the Brown Hamiltonian", arXiv:2407.05122 (v1),
   https://arxiv.org/abs/2407.05122, DOI: https://doi.org/10.1093/mnras/stae1833. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05122.Hamiltonian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Analytical Fixed Points of the Brown Hamiltonian

Formalizes the exact equilibrium eccentricity `e_fix` and mutual inclination `cos ι_fix` at
`ω₁ = π / 2` for the combined quadrupole and Brown Hamiltonians, the hierarchical limit
`ε_SA = 0`, uniqueness of the interior fixed point, and the prograde/retrograde symmetry
breaking from Sections 2.3 and 2.4 of Evgeni Grishin, *Irregular Fixation: I. Fixed points and
librating orbits of the Brown Hamiltonian* (`arXiv:2407.05122v1`).

## Main declarations

- `realSign`: real sign function `sign(j_z) ∈ {-1, 0, 1}`.
- `fixedPointRatio`, `fixedPointComplementSq`: `x_fix² = 1 - e_fix²`.
- `fixedPointEcc`, `fixedPointCosInc`: analytical fixed-point eccentricity `e_fix` and inclination
  cosine `cos ι_fix`.
- `HasInteriorFixedPoint`: admissibility domain (`0 < e_fix < 1` and `|cos ι_fix| < 1`).
- `totalHamiltonianDelaunay_G₁_fixedPoint_eq_zero`,
  `hasDerivAt_totalHamiltonianDelaunay_ω₁_fixedPoint`, `tauSecOmegaDot_fixedPoint_eq_zero`,
  `tauSecDeDtBrown_fixedPoint_eq_zero`: full Delaunay equilibrium (`∂ℋ/∂G₁ = 0` and `∂ℋ/∂ω₁ = 0`)
  at `(e_fix, ι_fix, π / 2)`.
- `fixedPoint_unique`: uniqueness of the interior fixed point at `ω₁ = π / 2`.
- `fixedPoint_hierarchical_limit`: specialization to `ε_SA = 0`.
- `fixedPointEcc_anti_prograde`, `fixedPointEcc_mono_retrograde`: prograde vs. retrograde
  monotonicity of `e_fix` with respect to `ε_SA` guarded on the interior fixed-point domain.

## Source correspondence

- `mnras_guide.tex`, Section 2.3 (`\label{s2.3}`, Eqs. `(12)–(18)`) and Section 2.4 (lines
  313–325, Fig. `\ref{fig3}`).

## Formalization notes

- In `mnras_guide.tex` line 259, `cos ι = j_z / x^{1/2}` is written in prose where `x² = 1 - e₁²`
  (instead of `cos ι = j_z / x`), and in `Eq. (16)` (line 275) the factor
  `((1 - (9/8) ε_SA j_z)/(1 + (9/8) ε_SA j_z))^{1/4}` is printed as a square root
  `(·)^{1/2}` (repaired in `fixedPointCosInc` and refuted in
  `fixedPointCosInc_paper_sqrt_counterexample`).
-/

public section

namespace Papers.arxiv_2407_05122

noncomputable section

/-- Real sign function `sign(x) ∈ {-1, 0, 1}`. -/
def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Dimensionless ratio `5(1 + (9/8) ε_SA j_z) / (3(1 - (9/8) ε_SA j_z))` governing the Brown
fixed point. -/
def fixedPointRatio (epsSA jz : ℝ) : ℝ :=
  5 * (1 + ((9 : ℝ) / 8) * epsSA * jz) / (3 * (1 - ((9 : ℝ) / 8) * epsSA * jz))

/-- Squared circularity `x_fix² = 1 - e_fix² = √(fixedPointRatio ε_SA j_z) |j_z|` at the Brown
fixed point. -/
def fixedPointComplementSq (epsSA jz : ℝ) : ℝ :=
  Real.sqrt (fixedPointRatio epsSA jz) * |jz|

/-- Fixed-point eccentricity `e_fix = √(1 - x_fix²)`. -/
def fixedPointEcc (epsSA jz : ℝ) : ℝ :=
  Real.sqrt (1 - fixedPointComplementSq epsSA jz)

/-- Fixed-point mutual inclination cosine `cos ι_fix`:
`sign(j_z) (3/5)^{1/4} ((1 - (9/8) ε_SA j_z)/(1 + (9/8) ε_SA j_z))^{1/4} |j_z|^{1/2}`. -/
def fixedPointCosInc (epsSA jz : ℝ) : ℝ :=
  realSign jz * ((3 : ℝ) / 5) ^ ((1 : ℝ) / 4) *
    ((1 - ((9 : ℝ) / 8) * epsSA * jz) / (1 + ((9 : ℝ) / 8) * epsSA * jz)) ^ ((1 : ℝ) / 4) *
    Real.sqrt |jz|

/-- Domain condition ensuring a non-degenerate interior fixed point (`0 < e_fix < 1` and
`|cos ι_fix| < 1`). -/
def HasInteriorFixedPoint (epsSA jz : ℝ) : Prop :=
  |((9 : ℝ) / 8) * epsSA * jz| < 1 ∧ jz ≠ 0 ∧
    fixedPointComplementSq epsSA jz < 1 ∧ |jz| < Real.sqrt (fixedPointRatio epsSA jz)

theorem realSign_def (x : ℝ) :
    realSign x = if 0 < x then 1 else if x < 0 then -1 else 0 := by
  unfold realSign; rfl

theorem fixedPointRatio_def (epsSA jz : ℝ) :
    fixedPointRatio epsSA jz =
      5 * (1 + ((9 : ℝ) / 8) * epsSA * jz) / (3 * (1 - ((9 : ℝ) / 8) * epsSA * jz)) := by
  unfold fixedPointRatio; rfl

theorem fixedPointComplementSq_def (epsSA jz : ℝ) :
    fixedPointComplementSq epsSA jz = Real.sqrt (fixedPointRatio epsSA jz) * |jz| := by
  unfold fixedPointComplementSq; rfl

theorem fixedPointEcc_def (epsSA jz : ℝ) :
    fixedPointEcc epsSA jz = Real.sqrt (1 - fixedPointComplementSq epsSA jz) := by
  unfold fixedPointEcc; rfl

theorem fixedPointCosInc_def (epsSA jz : ℝ) :
    fixedPointCosInc epsSA jz =
      realSign jz * ((3 : ℝ) / 5) ^ ((1 : ℝ) / 4) *
        ((1 - ((9 : ℝ) / 8) * epsSA * jz) / (1 + ((9 : ℝ) / 8) * epsSA * jz)) ^ ((1 : ℝ) / 4) *
        Real.sqrt |jz| := by
  unfold fixedPointCosInc; rfl

@[simp]
theorem hasInteriorFixedPoint_iff (epsSA jz : ℝ) :
    HasInteriorFixedPoint epsSA jz ↔
      |((9 : ℝ) / 8) * epsSA * jz| < 1 ∧ jz ≠ 0 ∧
        fixedPointComplementSq epsSA jz < 1 ∧ |jz| < Real.sqrt (fixedPointRatio epsSA jz) := by
  unfold HasInteriorFixedPoint; rfl

theorem realSign_mul_abs (x : ℝ) : realSign x * |x| = x := by
  rw [realSign_def]
  split_ifs with h1 h2
  · rw [abs_of_pos h1, one_mul]
  · rw [abs_of_neg h2]; ring
  · have hx : x = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
    subst hx; simp

theorem realSign_sq {x : ℝ} (hx : x ≠ 0) : realSign x ^ 2 = 1 := by
  rw [realSign_def]
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · have hx0 : x = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
    exact (hx hx0).elim

/-- Positivity of `fixedPointRatio` whenever `|(9/8) ε_SA j_z| < 1`. -/
theorem fixedPointRatio_pos {epsSA jz : ℝ} (hu : |((9 : ℝ) / 8) * epsSA * jz| < 1) :
    0 < fixedPointRatio epsSA jz := by
  rw [abs_lt] at hu
  rw [fixedPointRatio_def]
  have h1 : 0 < 1 + ((9 : ℝ) / 8) * epsSA * jz := by linarith
  have h2 : 0 < 1 - ((9 : ℝ) / 8) * epsSA * jz := by linarith
  positivity

/-- Positivity of `fixedPointComplementSq` on the interior fixed-point domain. -/
theorem fixedPointComplementSq_pos {epsSA jz : ℝ} (h : HasInteriorFixedPoint epsSA jz) :
    0 < fixedPointComplementSq epsSA jz := by
  rcases h with ⟨hu, hjz, _, _⟩
  have hr := fixedPointRatio_pos hu
  have ha : 0 < |jz| := abs_pos.mpr hjz
  rw [fixedPointComplementSq_def]
  positivity

/-- Whenever `-(1/4) ≤ (9/8) ε_SA j_z < 1` (covering all prograde systems `ε_SA j_z ≥ 0` and all
retrograde systems with `|ε_SA j_z| ≤ 2/9`), `fixedPointRatio ≥ 1`, so `x_fix² < 1` automatically
implies `|cos ι_fix| < 1`. -/
theorem hasInteriorFixedPoint_of_u_ge_neg_quarter {epsSA jz : ℝ}
    (hu : |((9 : ℝ) / 8) * epsSA * jz| < 1) (hu_low : -((1 : ℝ) / 4) ≤ ((9 : ℝ) / 8) * epsSA * jz)
    (hjz : jz ≠ 0) (hx : fixedPointComplementSq epsSA jz < 1) :
    HasInteriorFixedPoint epsSA jz := by
  refine ⟨hu, hjz, hx, ?_⟩
  rw [abs_lt] at hu
  have hden : 0 < 3 * (1 - ((9 : ℝ) / 8) * epsSA * jz) := by linarith
  have hr_ge : 1 ≤ fixedPointRatio epsSA jz := by
    rw [fixedPointRatio_def, one_le_div hden]
    linarith
  have hsqrt_ge : 1 ≤ Real.sqrt (fixedPointRatio epsSA jz) := by
    simpa using Real.sqrt_le_sqrt hr_ge
  have ha_pos : 0 < |jz| := abs_pos.mpr hjz
  rw [fixedPointComplementSq_def] at hx
  nlinarith

theorem fixedPointRatio_mul_denom {epsSA jz : ℝ} (hu : 1 - ((9 : ℝ) / 8) * epsSA * jz ≠ 0) :
    fixedPointRatio epsSA jz * (3 * (1 - ((9 : ℝ) / 8) * epsSA * jz)) =
      5 * (1 + ((9 : ℝ) / 8) * epsSA * jz) := by
  rw [fixedPointRatio_def]
  exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hu)

/-- Alternative form `cos ι_fix = j_z / √(x_fix²)` on the interior fixed-point domain. -/
theorem fixedPointCosInc_eq_jz_div_sqrt {epsSA jz : ℝ} (hu : |((9 : ℝ) / 8) * epsSA * jz| < 1)
    (hjz : jz ≠ 0) :
    fixedPointCosInc epsSA jz = jz / Real.sqrt (fixedPointComplementSq epsSA jz) := by
  have hr : 0 < fixedPointRatio epsSA jz := fixedPointRatio_pos hu
  rw [abs_lt] at hu
  have h1 : 0 < 1 + ((9 : ℝ) / 8) * epsSA * jz := by linarith
  have h2 : 0 < 1 - ((9 : ℝ) / 8) * epsSA * jz := by linarith
  have ha : 0 < |jz| := abs_pos.mpr hjz
  have h14 : ((1 : ℝ) / 4) = ((1 : ℝ) / 2) * ((1 : ℝ) / 2) := by norm_num
  have h35 : ((3 : ℝ) / 5) ^ ((1 : ℝ) / 4) =
      (Real.sqrt (Real.sqrt ((5 : ℝ) / 3)))⁻¹ := by
    rw [h14, Real.rpow_mul (by norm_num), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hinv : ((3 : ℝ) / 5) = ((5 : ℝ) / 3)⁻¹ := by norm_num
    rw [hinv, Real.sqrt_inv, Real.sqrt_inv]
  have hratio_inv :
      ((1 - ((9 : ℝ) / 8) * epsSA * jz) / (1 + ((9 : ℝ) / 8) * epsSA * jz)) ^ ((1 : ℝ) / 4) =
        (Real.sqrt (Real.sqrt (fixedPointRatio epsSA jz)))⁻¹ *
          Real.sqrt (Real.sqrt ((5 : ℝ) / 3)) := by
    rw [h14, Real.rpow_mul (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      eq_inv_mul_iff_mul_eq₀ (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hr)).ne']
    have hsq_eq :
        Real.sqrt (fixedPointRatio epsSA jz) *
          Real.sqrt ((1 - ((9 : ℝ) / 8) * epsSA * jz) / (1 + ((9 : ℝ) / 8) * epsSA * jz)) =
          Real.sqrt ((5 : ℝ) / 3) := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt hr.le, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
      have hmul := fixedPointRatio_mul_denom h2.ne'
      rw [← mul_div_assoc, div_eq_iff h1.ne']
      linear_combination ((1 : ℝ) / 3) * hmul
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (Real.sqrt_nonneg _), hsq_eq]
  rw [fixedPointCosInc_def, fixedPointComplementSq_def, Real.sqrt_mul (Real.sqrt_nonneg _),
    h35, hratio_inv]
  have hs1 : Real.sqrt (Real.sqrt ((5 : ℝ) / 3)) ≠ 0 :=
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by norm_num))).ne'
  have hs2 : Real.sqrt (Real.sqrt (fixedPointRatio epsSA jz)) ≠ 0 :=
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hr)).ne'
  have hs3 : Real.sqrt |jz| ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsign := realSign_mul_abs jz
  have habs_sq : Real.sqrt |jz| ^ 2 = |jz| := Real.sq_sqrt ha.le
  field_simp [hs1, hs2, hs3]
  rw [habs_sq, hsign]

/-- Counterexample showing that using the square-root exponent `1/2` instead of `1/4` in the
Brown inclination factor fails to preserve `√(1 - e_fix²) cos ι = j_z` for `ε_SA ≠ 0`, and that
`j_z / x^{1/2}` fails when `x² = 1 - e₁²` and `x ≠ 1`. -/
theorem fixedPointCosInc_paper_sqrt_counterexample :
    let epsSA : ℝ := (1 : ℝ) / 10
    let jz : ℝ := (1 : ℝ) / 2
    let paperCosInc := realSign jz * ((3 : ℝ) / 5) ^ ((1 : ℝ) / 4) *
      Real.sqrt ((1 - ((9 : ℝ) / 8) * epsSA * jz) / (1 + ((9 : ℝ) / 8) * epsSA * jz)) *
      Real.sqrt |jz|
    Real.sqrt (1 - fixedPointEcc epsSA jz ^ 2) * paperCosInc ≠ jz := by
  intro epsSA jz paperCosInc
  have hu : |((9 : ℝ) / 8) * epsSA * jz| < 1 := by norm_num [epsSA, jz]
  have hjz : jz ≠ 0 := by norm_num [jz]
  have hfix := fixedPointCosInc_eq_jz_div_sqrt hu hjz
  have hpos : 0 < fixedPointComplementSq epsSA jz := by
    rw [fixedPointComplementSq_def, fixedPointRatio_def]
    norm_num [epsSA, jz]
  have h1 : 1 - fixedPointEcc epsSA jz ^ 2 = fixedPointComplementSq epsSA jz := by
    rw [fixedPointEcc_def, Real.sq_sqrt]
    · ring
    · rw [fixedPointComplementSq_def, fixedPointRatio_def]
      have hrat : 5 * (1 + ((9 : ℝ) / 8) * epsSA * jz) /
          (3 * (1 - ((9 : ℝ) / 8) * epsSA * jz)) = (845 : ℝ) / 453 := by
        norm_num [epsSA, jz]
      rw [hrat]
      have habs : |jz| = (1 : ℝ) / 2 := by norm_num [jz]
      rw [habs]
      have hsq : (Real.sqrt ((845 : ℝ) / 453) * ((1 : ℝ) / 2)) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg ((845 : ℝ) / 453)]
  rw [h1]
  intro heq
  have hpaper_eq : paperCosInc = jz / Real.sqrt (fixedPointComplementSq epsSA jz) :=
    eq_div_of_mul_eq (Real.sqrt_pos.mpr hpos).ne'
      (mul_comm (Real.sqrt (fixedPointComplementSq epsSA jz)) paperCosInc ▸ heq)
  have hcos_eq : paperCosInc = fixedPointCosInc epsSA jz := hpaper_eq.trans hfix.symm
  rw [fixedPointCosInc_def] at hcos_eq
  dsimp [paperCosInc] at hcos_eq
  have hsign1 : realSign jz = 1 := by rw [realSign_def]; norm_num [jz]
  have habs1 : |jz| = (1 : ℝ) / 2 := by norm_num [jz]
  rw [hsign1, habs1] at hcos_eq
  have hc1 : 1 * ((3 : ℝ) / 5) ^ ((1 : ℝ) / 4) ≠ 0 := by
    rw [one_mul]
    exact (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hc2 : Real.sqrt ((1 : ℝ) / 2) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpow_eq :
      Real.sqrt ((1 - ((9 : ℝ) / 8) * epsSA * jz) / (1 + ((9 : ℝ) / 8) * epsSA * jz)) =
        ((1 - ((9 : ℝ) / 8) * epsSA * jz) / (1 + ((9 : ℝ) / 8) * epsSA * jz)) ^ ((1 : ℝ) / 4) :=
    mul_left_cancel₀ hc1 (mul_right_cancel₀ hc2 hcos_eq)
  have hsq_eq :
      (Real.sqrt ((1 - ((9 : ℝ) / 8) * epsSA * jz) / (1 + ((9 : ℝ) / 8) * epsSA * jz))) ^ 4 =
        (((1 - ((9 : ℝ) / 8) * epsSA * jz) /
          (1 + ((9 : ℝ) / 8) * epsSA * jz)) ^ ((1 : ℝ) / 4)) ^ 4 := by
    rw [hpow_eq]
  conv_rhs at hsq_eq =>
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num [epsSA, jz])]
  norm_num [epsSA, jz] at hsq_eq
  have hsq2 : (Real.sqrt 151 / Real.sqrt 169) ^ 4 = ((151 : ℝ) / 169) ^ 2 := by
    have h4 : (Real.sqrt 151 / Real.sqrt 169) ^ 4 =
        ((Real.sqrt 151 ^ 2) / (Real.sqrt 169 ^ 2)) ^ 2 := by ring
    rw [h4, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  linarith

/-- Bounds `0 < e_fix < 1`, `|cos ι_fix| < 1`, `1 - e_fix² = x_fix²`, and conservation
`√(1 - e_fix²) cos ι_fix = j_z` on the interior fixed-point domain. -/
theorem fixedPoint_bounds {epsSA jz : ℝ} (h : HasInteriorFixedPoint epsSA jz) :
    0 < fixedPointEcc epsSA jz ∧ fixedPointEcc epsSA jz < 1 ∧
      1 - fixedPointEcc epsSA jz ^ 2 = fixedPointComplementSq epsSA jz ∧
      |fixedPointCosInc epsSA jz| < 1 ∧
      verticalAngularMomentum (fixedPointEcc epsSA jz)
        (Real.arccos (fixedPointCosInc epsSA jz)) = jz := by
  have hx_pos : 0 < fixedPointComplementSq epsSA jz := fixedPointComplementSq_pos h
  rcases h with ⟨hu, hjz, hx_lt, hratio_lt⟩
  have hcos_eq := fixedPointCosInc_eq_jz_div_sqrt hu hjz
  have he_pos : 0 < fixedPointEcc epsSA jz := by
    rw [fixedPointEcc_def]
    exact Real.sqrt_pos.mpr (by linarith)
  have he_lt : fixedPointEcc epsSA jz < 1 := by
    rw [fixedPointEcc_def, Real.sqrt_lt' (by norm_num)]
    linarith
  have he_sq : 1 - fixedPointEcc epsSA jz ^ 2 = fixedPointComplementSq epsSA jz := by
    rw [fixedPointEcc_def, Real.sq_sqrt (by linarith)]
    ring
  have hcos_abs : |fixedPointCosInc epsSA jz| < 1 := by
    rw [hcos_eq, abs_div, abs_of_pos (Real.sqrt_pos.mpr hx_pos),
      div_lt_one (Real.sqrt_pos.mpr hx_pos)]
    rw [fixedPointComplementSq_def, Real.sqrt_mul (Real.sqrt_nonneg _)]
    have ha_pos : 0 < |jz| := abs_pos.mpr hjz
    have habs_factor : |jz| = Real.sqrt |jz| * Real.sqrt |jz| := (Real.mul_self_sqrt ha_pos.le).symm
    have hrt_lt : Real.sqrt |jz| < Real.sqrt (Real.sqrt (fixedPointRatio epsSA jz)) :=
      Real.sqrt_lt_sqrt ha_pos.le hratio_lt
    calc
      |jz| = Real.sqrt |jz| * Real.sqrt |jz| := habs_factor
      _ < Real.sqrt (Real.sqrt (fixedPointRatio epsSA jz)) * Real.sqrt |jz| := by
        nlinarith [Real.sqrt_pos.mpr ha_pos]
  have hcos_arccos : Real.cos (Real.arccos (fixedPointCosInc epsSA jz)) =
      fixedPointCosInc epsSA jz := by
    rw [abs_lt] at hcos_abs
    exact Real.cos_arccos hcos_abs.1.le hcos_abs.2.le
  have hvam : verticalAngularMomentum (fixedPointEcc epsSA jz)
      (Real.arccos (fixedPointCosInc epsSA jz)) = jz := by
    rw [verticalAngularMomentum_apply, he_sq, hcos_arccos, hcos_eq]
    exact mul_div_cancel₀ jz (Real.sqrt_pos.mpr hx_pos).ne'
  exact ⟨he_pos, he_lt, he_sq, hcos_abs, hvam⟩

/-- Main fixed-point theorem: at `ω₁ = π / 2`, `e₁ = e_fix`, and `cos ι = cos ι_fix`, the
normalized apsidal precession rate `τ_sec dω₁/dt` vanishes. -/
theorem tauSecOmegaDot_fixedPoint_eq_zero {epsSA jz inc : ℝ} (h : HasInteriorFixedPoint epsSA jz)
    (hinc : Real.cos inc = fixedPointCosInc epsSA jz) :
    tauSecOmegaDot epsSA jz (fixedPointEcc epsSA jz) inc (Real.pi / 2) = 0 := by
  have hb := fixedPoint_bounds h
  have hx_pos : 0 < fixedPointComplementSq epsSA jz := fixedPointComplementSq_pos h
  rcases h with ⟨hu, hjz, _, _⟩
  have hr_pos : 0 < fixedPointRatio epsSA jz := fixedPointRatio_pos hu
  have hcos_eq : Real.cos inc = jz / Real.sqrt (fixedPointComplementSq epsSA jz) :=
    hinc.trans (fixedPointCosInc_eq_jz_div_sqrt hu hjz)
  rw [abs_lt] at hu
  have hu1 : 1 - ((9 : ℝ) / 8) * epsSA * jz ≠ 0 := by linarith
  have hsin_sq : Real.sin inc ^ 2 = 1 - Real.cos inc ^ 2 := Real.sin_sq inc
  have he_sq : 1 - fixedPointEcc epsSA jz ^ 2 = fixedPointComplementSq epsSA jz := hb.2.2.1
  have hx_sq : Real.sqrt (fixedPointComplementSq epsSA jz) ^ 2 = fixedPointComplementSq epsSA jz :=
    Real.sq_sqrt hx_pos.le
  have hx4 : fixedPointComplementSq epsSA jz ^ 2 = fixedPointRatio epsSA jz * jz ^ 2 := by
    rw [fixedPointComplementSq_def, mul_pow, Real.sq_sqrt hr_pos.le, sq_abs]
  rw [tauSecOmegaDot_apply, Real.sin_pi_div_two]
  norm_num
  rw [hsin_sq, hcos_eq]
  have hxs_ne : Real.sqrt (fixedPointComplementSq epsSA jz) ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
  have h1 : fixedPointEcc epsSA jz ^ 2 = 1 - fixedPointComplementSq epsSA jz := by linarith
  rw [h1]
  field_simp [hxs_ne]
  rw [hx_sq]
  have hmul := fixedPointRatio_mul_denom hu1
  have halg :
      3 * (-1 + ((9 : ℝ) / 8) * epsSA * jz) * fixedPointComplementSq epsSA jz ^ 2 +
        5 * (1 + ((9 : ℝ) / 8) * epsSA * jz) * jz ^ 2 = 0 := by
    rw [hx4]
    linear_combination -(jz ^ 2) * hmul
  linear_combination 8 * halg

/-- Direct Delaunay Hamiltonian equilibrium for `G₁` at the fixed point: both `∂ℋ_tot/∂G₁ = 0`
and `∂ℋ_tot/∂ω₁ = 0` hold at `(G₁, H₁, ω₁) = (L₁ √(1 - e_fix²), L₁ j_z, π / 2)`. -/
theorem totalHamiltonianDelaunay_fixedPoint_equilibrium {C epsSA L₁ jz inc : ℝ}
    (h : HasInteriorFixedPoint epsSA jz) (hC : C ≠ 0) (hL : L₁ ≠ 0)
    (hinc : Real.cos inc = fixedPointCosInc epsSA jz) :
    let G₁ := L₁ * Real.sqrt (1 - fixedPointEcc epsSA jz ^ 2)
    let H₁ := L₁ * Real.sqrt (1 - fixedPointEcc epsSA jz ^ 2) * Real.cos inc
    dOmegaDtQuadDelaunay C L₁ G₁ H₁ (Real.pi / 2) +
        dOmegaDtBrownDelaunay C epsSA L₁ G₁ H₁ (Real.pi / 2) = 0 ∧
      HasDerivAt (fun ω ↦ totalHamiltonianDelaunay C epsSA L₁ G₁ H₁ ω) 0 (Real.pi / 2) := by
  intro G₁ H₁
  have hb := fixedPoint_bounds h
  have he_lt_sq : fixedPointEcc epsSA jz ^ 2 < 1 := by nlinarith [hb.1, hb.2.1]
  have hx_pos : 0 < 1 - fixedPointEcc epsSA jz ^ 2 := by linarith
  have hs_pos : 0 < Real.sqrt (1 - fixedPointEcc epsSA jz ^ 2) := Real.sqrt_pos.mpr hx_pos
  have hbridge := tauSecOmegaDot_eq_total_deriv C epsSA L₁ (fixedPointEcc epsSA jz) inc
    (Real.pi / 2) hC hL he_lt_sq
  have hvam : verticalAngularMomentum (fixedPointEcc epsSA jz) inc = jz := by
    have hcos_eq := fixedPointCosInc_eq_jz_div_sqrt h.1 h.2.1
    rw [verticalAngularMomentum_apply, hinc, hcos_eq, hb.2.2.1]
    exact mul_div_cancel₀ jz (Real.sqrt_pos.mpr (fixedPointComplementSq_pos h)).ne'
  rw [hvam, tauSecOmegaDot_fixedPoint_eq_zero h hinc] at hbridge
  have hpref : (L₁ / (6 * C)) * Real.sqrt (1 - fixedPointEcc epsSA jz ^ 2) ≠ 0 :=
    mul_ne_zero (div_ne_zero hL (mul_ne_zero (by norm_num) hC)) hs_pos.ne'
  exact ⟨mul_left_cancel₀ hpref (by simpa [mul_zero] using hbridge),
    hasDerivAt_totalHamiltonianDelaunay_ω₁_pi_div_two C epsSA L₁ G₁ H₁⟩

/-- At `ω₁ = π / 2`, the normalized Brown eccentricity derivative `τ_sec de₁/dt|_B` vanishes. -/
theorem tauSecDeDtBrown_fixedPoint_eq_zero (epsSA jz inc : ℝ) :
    tauSecDeDtBrown epsSA (fixedPointEcc epsSA jz) inc (Real.pi / 2) = 0 := by
  rw [tauSecDeDtBrown_apply]
  have h : 2 * (Real.pi / 2) = Real.pi := by ring
  rw [h, Real.sin_pi]
  ring

/-- Uniqueness of the interior fixed point at `ω₁ = π / 2`: any `(e₁, ι)` with `0 ≤ e₁ < 1`,
`√(1 - e₁²) cos ι = j_z ≠ 0`, and `τ_sec dω₁/dt = 0` at `ω₁ = π / 2` satisfies `e₁ = e_fix`
and `cos ι = cos ι_fix`. -/
theorem fixedPoint_unique {epsSA jz e₁ inc : ℝ} (hu : |((9 : ℝ) / 8) * epsSA * jz| < 1)
    (he0 : 0 ≤ e₁) (he1 : e₁ < 1) (hjz : jz ≠ 0)
    (hvam : verticalAngularMomentum e₁ inc = jz)
    (hstat : tauSecOmegaDot epsSA jz e₁ inc (Real.pi / 2) = 0) :
    e₁ = fixedPointEcc epsSA jz ∧ Real.cos inc = fixedPointCosInc epsSA jz := by
  have hr_pos : 0 < fixedPointRatio epsSA jz := fixedPointRatio_pos hu
  have hcos_fix := fixedPointCosInc_eq_jz_div_sqrt hu hjz
  rw [abs_lt] at hu
  have hu1 : 1 - ((9 : ℝ) / 8) * epsSA * jz ≠ 0 := by linarith
  have hx_pos : 0 < 1 - e₁ ^ 2 := by nlinarith
  have hxs_pos : 0 < Real.sqrt (1 - e₁ ^ 2) := Real.sqrt_pos.mpr hx_pos
  have hcos : Real.cos inc = jz / Real.sqrt (1 - e₁ ^ 2) := by
    rw [verticalAngularMomentum_apply] at hvam
    exact eq_div_of_mul_eq hxs_pos.ne' (mul_comm (Real.sqrt (1 - e₁ ^ 2)) (Real.cos inc) ▸ hvam)
  have hsin_sq : Real.sin inc ^ 2 = 1 - Real.cos inc ^ 2 := Real.sin_sq inc
  rw [tauSecOmegaDot_apply, Real.sin_pi_div_two] at hstat
  norm_num at hstat
  rw [hsin_sq, hcos] at hstat
  have hsq : Real.sqrt (1 - e₁ ^ 2) ^ 2 = 1 - e₁ ^ 2 := Real.sq_sqrt hx_pos.le
  have hx4 : (1 - e₁ ^ 2) ^ 2 = fixedPointRatio epsSA jz * jz ^ 2 := by
    have hpoly :
        3 * (-1 + ((9 : ℝ) / 8) * epsSA * jz) * (1 - e₁ ^ 2) ^ 2 +
          5 * (1 + ((9 : ℝ) / 8) * epsSA * jz) * jz ^ 2 = 0 := by
      have hxs_ne := hxs_pos.ne'
      have h1 :
          (2 * (1 - e₁ ^ 2) + 5 * (e₁ ^ 2 - (1 - (jz / Real.sqrt (1 - e₁ ^ 2)) ^ 2)) -
            9 * epsSA * jz * (e₁ ^ 2 - 1 + 5 / 8 * (1 - e₁ ^ 2) -
              5 / 8 * (jz / Real.sqrt (1 - e₁ ^ 2)) ^ 2)) *
            Real.sqrt (1 - e₁ ^ 2) ^ 2 = 0 :=
        mul_eq_zero.mpr (Or.inl hstat)
      field_simp [hxs_ne] at h1
      rw [hsq] at h1
      linarith
    have hmul := fixedPointRatio_mul_denom hu1
    have hden : 3 * (1 - ((9 : ℝ) / 8) * epsSA * jz) ≠ 0 := mul_ne_zero (by norm_num) hu1
    refine mul_right_cancel₀ hden ?_
    linear_combination -hpoly - (jz ^ 2) * hmul
  have hx_eq : 1 - e₁ ^ 2 = fixedPointComplementSq epsSA jz := by
    have hsqrt_sq :
        Real.sqrt (fixedPointRatio epsSA jz * jz ^ 2) = fixedPointComplementSq epsSA jz := by
      rw [fixedPointComplementSq_def, Real.sqrt_mul hr_pos.le, Real.sqrt_sq_eq_abs]
    rw [← hsqrt_sq, ← hx4, Real.sqrt_sq hx_pos.le]
  have he_eq : e₁ = fixedPointEcc epsSA jz := by
    rw [fixedPointEcc_def, ← hx_eq]
    have hsub : 1 - (1 - e₁ ^ 2) = e₁ ^ 2 := by ring
    rw [hsub, Real.sqrt_sq he0]
  refine ⟨he_eq, ?_⟩
  rw [hcos, hx_eq, hcos_fix]

/-- Hierarchical double-averaging limit (`ε_SA = 0`): `e_fix` and `cos ι_fix` reduce to the
classical Lidov–Kozai fixed point. -/
theorem fixedPoint_hierarchical_limit (jz : ℝ) :
    fixedPointEcc 0 jz = Real.sqrt (1 - Real.sqrt ((5 : ℝ) / 3) * |jz|) ∧
      fixedPointCosInc 0 jz =
        realSign jz * ((3 : ℝ) / 5) ^ ((1 : ℝ) / 4) * Real.sqrt |jz| := by
  constructor
  · rw [fixedPointEcc_def, fixedPointComplementSq_def, fixedPointRatio_def]
    norm_num
  · rw [fixedPointCosInc_def]
    norm_num

/-- Prograde symmetry breaking (`j_z > 0`): on the interior fixed-point domain, increasing `ε_SA`
decreases `e_fix` (driving the system toward ZLK resonance death). -/
theorem fixedPointEcc_anti_prograde {jz eps₁ eps₂ : ℝ} (hjz : 0 < jz) (heps : eps₁ ≤ eps₂)
    (h₁ : HasInteriorFixedPoint eps₁ jz) (h₂ : HasInteriorFixedPoint eps₂ jz) :
    fixedPointEcc eps₂ jz ≤ fixedPointEcc eps₁ jz := by
  have hu₁ := h₁.1
  have hu₂ := h₂.1
  rw [abs_lt] at hu₁ hu₂
  have hd₁ : 0 < 3 * (1 - ((9 : ℝ) / 8) * eps₁ * jz) := by linarith
  have hd₂ : 0 < 3 * (1 - ((9 : ℝ) / 8) * eps₂ * jz) := by linarith
  have hr_le : fixedPointRatio eps₁ jz ≤ fixedPointRatio eps₂ jz := by
    rw [fixedPointRatio_def, fixedPointRatio_def, div_le_div_iff₀ hd₁ hd₂]
    nlinarith
  have hx_le : fixedPointComplementSq eps₁ jz ≤ fixedPointComplementSq eps₂ jz := by
    rw [fixedPointComplementSq_def, fixedPointComplementSq_def]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hr_le) (abs_nonneg jz)
  rw [fixedPointEcc_def, fixedPointEcc_def]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Retrograde symmetry breaking (`j_z < 0`): on the interior fixed-point domain, increasing `ε_SA`
increases `e_fix` (enabling birth of a ZLK fixed point at larger `ε_SA`). -/
theorem fixedPointEcc_mono_retrograde {jz eps₁ eps₂ : ℝ} (hjz : jz < 0) (heps : eps₁ ≤ eps₂)
    (h₁ : HasInteriorFixedPoint eps₁ jz) (h₂ : HasInteriorFixedPoint eps₂ jz) :
    fixedPointEcc eps₁ jz ≤ fixedPointEcc eps₂ jz := by
  have hu₁ := h₁.1
  have hu₂ := h₂.1
  rw [abs_lt] at hu₁ hu₂
  have hd₁ : 0 < 3 * (1 - ((9 : ℝ) / 8) * eps₁ * jz) := by linarith
  have hd₂ : 0 < 3 * (1 - ((9 : ℝ) / 8) * eps₂ * jz) := by linarith
  have hr_le : fixedPointRatio eps₂ jz ≤ fixedPointRatio eps₁ jz := by
    rw [fixedPointRatio_def, fixedPointRatio_def, div_le_div_iff₀ hd₂ hd₁]
    nlinarith
  have hx_le : fixedPointComplementSq eps₂ jz ≤ fixedPointComplementSq eps₁ jz := by
    rw [fixedPointComplementSq_def, fixedPointComplementSq_def]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hr_le) (abs_nonneg jz)
  rw [fixedPointEcc_def, fixedPointEcc_def]
  exact Real.sqrt_le_sqrt (by linarith)

end

end Papers.arxiv_2407_05122
