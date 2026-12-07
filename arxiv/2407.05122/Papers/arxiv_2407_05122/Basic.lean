module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeni Grishin, "Irregular Fixation: I.
   Fixed points and librating orbits of the Brown Hamiltonian", arXiv:2407.05122 (v3),
   https://arxiv.org/abs/2407.05122, DOI: https://doi.org/10.1093/mnras/stae1833. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Hierarchical Triple Systems and Delaunay Elements

Formalizes the hierarchical triple orbital parameters, Delaunay action-angle variables,
mutual inclination reduction on the invariable plane, secular quadrupole timescale, and mild
hierarchy parameter `ε_SA` from Section 2.1 of Evgeni Grishin, *Irregular Fixation: I. Fixed
points and librating orbits of the Brown Hamiltonian* (`arXiv:2407.05122v3`).

## Main declarations

- `TripleParams`: physical parameters `(G, m₀, m₁, m₂, a₁, a₂, e₁, e₂)` of a hierarchical triple.
- `TripleParams.IsPhysical`: positivity and eccentricity bounds (`0 ≤ e₁ < 1`, `0 ≤ e₂ < 1`).
- `TripleParams.reducedMassIn`, `TripleParams.reducedMassOut`: inner and outer reduced masses.
- `TripleParams.quadrupoleCoupling`: double-averaged quadrupole coupling constant `C`.
- `TripleParams.delaunayL₁`, `TripleParams.delaunayL₂`, `TripleParams.delaunayG₁`,
  `TripleParams.delaunayG₂`, `delaunayH`: canonical Delaunay action variables.
- `mutualInclinationCos_invariable`: reduction `cos ι = cos (i₁ + i₂)` on the invariable plane.
- `TripleParams.secularTimescale`, `TripleParams.mildHierarchyParam`: secular timescale `τ_sec`
  and mild hierarchy parameter `ε_SA = 2 P₂ / (3 π τ_sec)`.

## Source correspondence

- `mnras_guide.tex`, Section 2.1 (Eq. `(2)`, Eq. `(3)`), Section 2.1.1 (Eq. `(5)`, Eq. `(6)`),
  and Section 3 (line 329 Hill-radius scaling). In `Eq. (6)` (`mnras_guide.tex:181`), `τ_sec` is
  written with `ℓ₂³` under the standing circular-outer-orbit assumption `e₂ = 0` (line 189);
  `TripleParams.secularTimescale_eq` proves the general `e₂ ∈ [0, 1)` formula and
  `TripleParams.secularTimescale_circular_eq` recovers the `e₂ = 0` specialization.
-/

public section

namespace Papers.arxiv_2407_05122

/-- Physical parameters of a hierarchical triple system: gravitational constant `G`, inner
binary masses `m₀, m₁`, distant tertiary mass `m₂`, semi-major axes `a₁, a₂`, and orbital
eccentricities `e₁, e₂`. -/
@[ext]
structure TripleParams where
  /-- Newtonian gravitational constant. -/
  G : ℝ
  /-- Primary inner body mass. -/
  m₀ : ℝ
  /-- Secondary inner body mass. -/
  m₁ : ℝ
  /-- Distant tertiary perturber mass. -/
  m₂ : ℝ
  /-- Inner binary semi-major axis. -/
  a₁ : ℝ
  /-- Outer binary semi-major axis. -/
  a₂ : ℝ
  /-- Inner orbital eccentricity. -/
  e₁ : ℝ
  /-- Outer orbital eccentricity. -/
  e₂ : ℝ

/-- Physical validity conditions for a hierarchical triple: positive gravitational constant,
masses, and semi-major axes, with elliptic eccentricities in `[0, 1)`. -/
def TripleParams.IsPhysical (p : TripleParams) : Prop :=
  0 < p.G ∧ 0 < p.m₀ ∧ 0 < p.m₁ ∧ 0 < p.m₂ ∧ 0 < p.a₁ ∧ 0 < p.a₂ ∧
    0 ≤ p.e₁ ∧ p.e₁ < 1 ∧ 0 ≤ p.e₂ ∧ p.e₂ < 1

noncomputable section

/-- Inner reduced mass `μ_in = m₀ m₁ / (m₀ + m₁)`. -/
def TripleParams.reducedMassIn (p : TripleParams) : ℝ :=
  p.m₀ * p.m₁ / (p.m₀ + p.m₁)

/-- Outer reduced mass `μ_out = (m₀ + m₁) m₂ / (m₀ + m₁ + m₂)`. -/
def TripleParams.reducedMassOut (p : TripleParams) : ℝ :=
  (p.m₀ + p.m₁) * p.m₂ / (p.m₀ + p.m₁ + p.m₂)

/-- Outer orbit semi-latus rectum `ℓ₂ = a₂ (1 - e₂²)`. -/
def TripleParams.semiLatusRectumOut (p : TripleParams) : ℝ :=
  p.a₂ * (1 - p.e₂ ^ 2)

/-- Double-averaged quadrupole Hamiltonian prefactor
`C = G μ_in m₂ / (8 a₂ (1 - e₂²)^{3/2}) * (a₁ / a₂)²`. -/
def TripleParams.quadrupoleCoupling (p : TripleParams) : ℝ :=
  p.G * p.reducedMassIn * p.m₂ / (8 * p.a₂ * (1 - p.e₂ ^ 2) ^ ((3 : ℝ) / 2)) *
    (p.a₁ / p.a₂) ^ 2

/-- Inner Delaunay action `L₁ = μ_in √(G (m₀ + m₁) a₁)`. -/
def TripleParams.delaunayL₁ (p : TripleParams) : ℝ :=
  p.reducedMassIn * Real.sqrt (p.G * (p.m₀ + p.m₁) * p.a₁)

/-- Outer Delaunay action `L₂ = μ_out √(G (m₀ + m₁ + m₂) a₂)`. -/
def TripleParams.delaunayL₂ (p : TripleParams) : ℝ :=
  p.reducedMassOut * Real.sqrt (p.G * (p.m₀ + p.m₁ + p.m₂) * p.a₂)

/-- Inner angular momentum Delaunay action `G₁ = L₁ √(1 - e₁²)`. -/
def TripleParams.delaunayG₁ (p : TripleParams) : ℝ :=
  p.delaunayL₁ * Real.sqrt (1 - p.e₁ ^ 2)

/-- Outer angular momentum Delaunay action `G₂ = L₂ √(1 - e₂²)`. -/
def TripleParams.delaunayG₂ (p : TripleParams) : ℝ :=
  p.delaunayL₂ * Real.sqrt (1 - p.e₂ ^ 2)

/-- Z-component Delaunay action `H = G cos i`. -/
def delaunayH (G_act inc : ℝ) : ℝ :=
  G_act * Real.cos inc

/-- Cosine of the mutual inclination `cos ι = cos i₁ cos i₂ + sin i₁ sin i₂ cos(Ω₁ - Ω₂)`. -/
def mutualInclinationCos (i₁ i₂ Ω₁ Ω₂ : ℝ) : ℝ :=
  Real.cos i₁ * Real.cos i₂ + Real.sin i₁ * Real.sin i₂ * Real.cos (Ω₁ - Ω₂)

/-- Dimensionless vertical angular momentum `j_z = √(1 - e₁²) cos ι`. -/
def verticalAngularMomentum (e₁ inc : ℝ) : ℝ :=
  Real.sqrt (1 - e₁ ^ 2) * Real.cos inc

/-- Inner Keplerian orbital period `P₁ = 2 π √(a₁³ / (G (m₀ + m₁)))`. -/
def TripleParams.periodIn (p : TripleParams) : ℝ :=
  2 * Real.pi * Real.sqrt (p.a₁ ^ 3 / (p.G * (p.m₀ + p.m₁)))

/-- Outer Keplerian orbital period `P₂ = 2 π √(a₂³ / (G (m₀ + m₁ + m₂)))`. -/
def TripleParams.periodOut (p : TripleParams) : ℝ :=
  2 * Real.pi * Real.sqrt (p.a₂ ^ 3 / (p.G * (p.m₀ + p.m₁ + p.m₂)))

/-- Secular quadrupole timescale `τ_sec = L₁ / (6 C)`. -/
def TripleParams.secularTimescale (p : TripleParams) : ℝ :=
  p.delaunayL₁ / (6 * p.quadrupoleCoupling)

/-- Mild hierarchy parameter
`ε_SA = (a₁ / ℓ₂)^{3/2} (m₂² / ((m₀ + m₁)(m₀ + m₁ + m₂)))^{1/2}`. -/
def TripleParams.mildHierarchyParam (p : TripleParams) : ℝ :=
  (p.a₁ / p.semiLatusRectumOut) ^ ((3 : ℝ) / 2) *
    (p.m₂ ^ 2 / ((p.m₀ + p.m₁) * (p.m₀ + p.m₁ + p.m₂))) ^ ((1 : ℝ) / 2)

/-- Hill radius `r_H = a₂ ((m₀ + m₁) / (3 m₂))^{1/3}` of the inner binary relative to `m₂`. -/
def hillRadius (a₂ m₀ m₁ m₂ : ℝ) : ℝ :=
  a₂ * ((m₀ + m₁) / (3 * m₂)) ^ ((1 : ℝ) / 3)

@[simp]
theorem TripleParams.isPhysical_iff (p : TripleParams) :
    p.IsPhysical ↔
      0 < p.G ∧ 0 < p.m₀ ∧ 0 < p.m₁ ∧ 0 < p.m₂ ∧ 0 < p.a₁ ∧ 0 < p.a₂ ∧
        0 ≤ p.e₁ ∧ p.e₁ < 1 ∧ 0 ≤ p.e₂ ∧ p.e₂ < 1 := by
  unfold TripleParams.IsPhysical; rfl

theorem reducedMassIn_def (p : TripleParams) :
    p.reducedMassIn = p.m₀ * p.m₁ / (p.m₀ + p.m₁) := by
  unfold TripleParams.reducedMassIn; rfl

theorem reducedMassOut_def (p : TripleParams) :
    p.reducedMassOut = (p.m₀ + p.m₁) * p.m₂ / (p.m₀ + p.m₁ + p.m₂) := by
  unfold TripleParams.reducedMassOut; rfl

theorem semiLatusRectumOut_def (p : TripleParams) :
    p.semiLatusRectumOut = p.a₂ * (1 - p.e₂ ^ 2) := by
  unfold TripleParams.semiLatusRectumOut; rfl

theorem quadrupoleCoupling_def (p : TripleParams) :
    p.quadrupoleCoupling =
      p.G * p.reducedMassIn * p.m₂ / (8 * p.a₂ * (1 - p.e₂ ^ 2) ^ ((3 : ℝ) / 2)) *
        (p.a₁ / p.a₂) ^ 2 := by
  unfold TripleParams.quadrupoleCoupling; rfl

theorem delaunayL₁_def (p : TripleParams) :
    p.delaunayL₁ = p.reducedMassIn * Real.sqrt (p.G * (p.m₀ + p.m₁) * p.a₁) := by
  unfold TripleParams.delaunayL₁; rfl

theorem TripleParams.delaunayL₂_def (p : TripleParams) :
    p.delaunayL₂ = p.reducedMassOut * Real.sqrt (p.G * (p.m₀ + p.m₁ + p.m₂) * p.a₂) := by
  unfold TripleParams.delaunayL₂; rfl

theorem delaunayG₁_def (p : TripleParams) :
    p.delaunayG₁ = p.delaunayL₁ * Real.sqrt (1 - p.e₁ ^ 2) := by
  unfold TripleParams.delaunayG₁; rfl

theorem TripleParams.delaunayG₂_def (p : TripleParams) :
    p.delaunayG₂ = p.delaunayL₂ * Real.sqrt (1 - p.e₂ ^ 2) := by
  unfold TripleParams.delaunayG₂; rfl

@[simp]
theorem delaunayH_apply (G_act inc : ℝ) :
    delaunayH G_act inc = G_act * Real.cos inc := by
  unfold delaunayH; rfl

@[simp]
theorem mutualInclinationCos_apply (i₁ i₂ Ω₁ Ω₂ : ℝ) :
    mutualInclinationCos i₁ i₂ Ω₁ Ω₂ =
      Real.cos i₁ * Real.cos i₂ + Real.sin i₁ * Real.sin i₂ * Real.cos (Ω₁ - Ω₂) := by
  unfold mutualInclinationCos; rfl

@[simp]
theorem verticalAngularMomentum_apply (e₁ inc : ℝ) :
    verticalAngularMomentum e₁ inc = Real.sqrt (1 - e₁ ^ 2) * Real.cos inc := by
  unfold verticalAngularMomentum; rfl

theorem TripleParams.periodIn_def (p : TripleParams) :
    p.periodIn = 2 * Real.pi * Real.sqrt (p.a₁ ^ 3 / (p.G * (p.m₀ + p.m₁))) := by
  unfold TripleParams.periodIn; rfl

theorem TripleParams.periodOut_def (p : TripleParams) :
    p.periodOut = 2 * Real.pi * Real.sqrt (p.a₂ ^ 3 / (p.G * (p.m₀ + p.m₁ + p.m₂))) := by
  unfold TripleParams.periodOut; rfl

theorem secularTimescale_def (p : TripleParams) :
    p.secularTimescale = p.delaunayL₁ / (6 * p.quadrupoleCoupling) := by
  unfold TripleParams.secularTimescale; rfl

theorem mildHierarchyParam_def (p : TripleParams) :
    p.mildHierarchyParam =
      (p.a₁ / p.semiLatusRectumOut) ^ ((3 : ℝ) / 2) *
        (p.m₂ ^ 2 / ((p.m₀ + p.m₁) * (p.m₀ + p.m₁ + p.m₂))) ^ ((1 : ℝ) / 2) := by
  unfold TripleParams.mildHierarchyParam; rfl

theorem hillRadius_def (a₂ m₀ m₁ m₂ : ℝ) :
    hillRadius a₂ m₀ m₁ m₂ = a₂ * ((m₀ + m₁) / (3 * m₂)) ^ ((1 : ℝ) / 3) := by
  unfold hillRadius; rfl

/-- On the invariable plane, where the ascending nodes satisfy `Ω₂ - Ω₁ = π`, the mutual
inclination cosine reduces to `cos ι = cos(i₁ + i₂)`. -/
theorem mutualInclinationCos_invariable (i₁ i₂ Ω₁ Ω₂ : ℝ) (hΩ : Ω₂ - Ω₁ = Real.pi) :
    mutualInclinationCos i₁ i₂ Ω₁ Ω₂ = Real.cos (i₁ + i₂) := by
  have hdiff : Ω₁ - Ω₂ = -Real.pi := by linarith
  simp only [mutualInclinationCos_apply, hdiff, Real.cos_neg, Real.cos_pi, Real.cos_add]
  ring

/-- Positivity of the inner reduced mass for physical triples. -/
theorem TripleParams.reducedMassIn_pos {p : TripleParams} (hp : p.IsPhysical) :
    0 < p.reducedMassIn := by
  rcases hp with ⟨_, hm₀, hm₁, _, _, _, _, _, _, _⟩
  rw [reducedMassIn_def]
  positivity

/-- Positivity of `1 - e₁²` for physical triples. -/
theorem TripleParams.one_sub_e₁_sq_pos {p : TripleParams} (hp : p.IsPhysical) :
    0 < 1 - p.e₁ ^ 2 := by
  rcases hp with ⟨_, _, _, _, _, _, he₁0, he₁1, _, _⟩
  nlinarith

/-- Positivity of `1 - e₂²` for physical triples. -/
theorem TripleParams.one_sub_e₂_sq_pos {p : TripleParams} (hp : p.IsPhysical) :
    0 < 1 - p.e₂ ^ 2 := by
  rcases hp with ⟨_, _, _, _, _, _, _, _, he₂0, he₂1⟩
  nlinarith

/-- Positivity of the outer semi-latus rectum `ℓ₂` for physical triples. -/
theorem TripleParams.semiLatusRectumOut_pos {p : TripleParams} (hp : p.IsPhysical) :
    0 < p.semiLatusRectumOut := by
  have h2 := p.one_sub_e₂_sq_pos hp
  rcases hp with ⟨_, _, _, _, _, ha₂, _, _, _, _⟩
  rw [semiLatusRectumOut_def]
  positivity

/-- Positivity of the quadrupole coupling constant `C` for physical triples. -/
theorem TripleParams.quadrupoleCoupling_pos {p : TripleParams} (hp : p.IsPhysical) :
    0 < p.quadrupoleCoupling := by
  have hμ := p.reducedMassIn_pos hp
  have h2 := p.one_sub_e₂_sq_pos hp
  rcases hp with ⟨hG, _, _, hm₂, ha₁, ha₂, _, _, _, _⟩
  rw [quadrupoleCoupling_def]
  positivity

/-- Positivity of `L₁` for physical triples. -/
theorem TripleParams.delaunayL₁_pos {p : TripleParams} (hp : p.IsPhysical) :
    0 < p.delaunayL₁ := by
  have hμ := p.reducedMassIn_pos hp
  rcases hp with ⟨hG, hm₀, hm₁, _, ha₁, _, _, _, _, _⟩
  rw [delaunayL₁_def]
  positivity

/-- Positivity of `G₁` for physical triples. -/
theorem TripleParams.delaunayG₁_pos {p : TripleParams} (hp : p.IsPhysical) :
    0 < p.delaunayG₁ := by
  have hL := p.delaunayL₁_pos hp
  have h1 := p.one_sub_e₁_sq_pos hp
  rw [delaunayG₁_def]
  positivity

/-- Positivity of `τ_sec` for physical triples. -/
theorem TripleParams.secularTimescale_pos {p : TripleParams} (hp : p.IsPhysical) :
    0 < p.secularTimescale := by
  have hL := p.delaunayL₁_pos hp
  have hC := p.quadrupoleCoupling_pos hp
  rw [secularTimescale_def]
  positivity

/-- Ratio `G₁ / L₁ = √(1 - e₁²)` in Delaunay variables. -/
theorem TripleParams.delaunayG₁_div_L₁ {p : TripleParams} (hp : p.IsPhysical) :
    p.delaunayG₁ / p.delaunayL₁ = Real.sqrt (1 - p.e₁ ^ 2) := by
  have hL : p.delaunayL₁ ≠ 0 := (p.delaunayL₁_pos hp).ne'
  rw [delaunayG₁_def, mul_div_cancel_left₀ _ hL]

/-- In the test-particle limit (`i₁ = ι`), the normalized vertical Delaunay action equals
`j_z = H₁ / L₁ = √(1 - e₁²) cos ι`. -/
theorem TripleParams.delaunayH₁_div_L₁ {p : TripleParams} (inc : ℝ) (hp : p.IsPhysical) :
    delaunayH p.delaunayG₁ inc / p.delaunayL₁ = verticalAngularMomentum p.e₁ inc := by
  rw [delaunayH_apply, mul_div_right_comm, p.delaunayG₁_div_L₁ hp, verticalAngularMomentum_apply]

/-- Closed-form expression for the secular timescale `τ_sec = L₁ / (6 C)` in terms of masses
and orbital elements. -/
theorem TripleParams.secularTimescale_eq {p : TripleParams} (hp : p.IsPhysical) :
    p.secularTimescale =
      4 * Real.sqrt (p.m₀ + p.m₁) * (p.a₂ * p.semiLatusRectumOut) ^ ((3 : ℝ) / 2) /
        (3 * Real.sqrt p.G * p.m₂ * p.a₁ ^ ((3 : ℝ) / 2)) := by
  have hμ : p.reducedMassIn ≠ 0 := (p.reducedMassIn_pos hp).ne'
  have h2 : 0 < 1 - p.e₂ ^ 2 := p.one_sub_e₂_sq_pos hp
  rcases hp with ⟨hG, hm₀, hm₁, hm₂, ha₁, ha₂, _, _, _, _⟩
  have hm01 : 0 < p.m₀ + p.m₁ := by linarith
  have hL1 : p.delaunayL₁ =
      p.reducedMassIn * Real.sqrt p.G * Real.sqrt (p.m₀ + p.m₁) * Real.sqrt p.a₁ := by
    rw [delaunayL₁_def, Real.sqrt_mul (by positivity), Real.sqrt_mul hG.le]
    ring
  have ha1_pow : p.a₁ ^ ((3 : ℝ) / 2) = p.a₁ * Real.sqrt p.a₁ := by
    have hsplit : (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 := by norm_num
    rw [hsplit, Real.rpow_add ha₁, Real.rpow_one, Real.sqrt_eq_rpow]
  have ha2_pow : (p.a₂ * p.semiLatusRectumOut) ^ ((3 : ℝ) / 2) =
      p.a₂ ^ 3 * (1 - p.e₂ ^ 2) ^ ((3 : ℝ) / 2) := by
    rw [semiLatusRectumOut_def, ← mul_assoc, ← sq,
      Real.mul_rpow (by positivity) (by positivity)]
    have h3 : (p.a₂ ^ 2) ^ ((3 : ℝ) / 2) = p.a₂ ^ 3 := by
      rw [← Real.rpow_natCast p.a₂ 2, ← Real.rpow_mul ha₂.le]
      norm_num
    rw [h3]
  rw [secularTimescale_def, quadrupoleCoupling_def, hL1, ha1_pow, ha2_pow]
  have hG_ne : Real.sqrt p.G ≠ 0 := (Real.sqrt_pos.mpr hG).ne'
  have ha1_ne : p.a₁ ≠ 0 := ha₁.ne'
  have ha1s_ne : Real.sqrt p.a₁ ≠ 0 := (Real.sqrt_pos.mpr ha₁).ne'
  have ha2_ne : p.a₂ ≠ 0 := ha₂.ne'
  have hm2_ne : p.m₂ ≠ 0 := hm₂.ne'
  have h2p_ne : (1 - p.e₂ ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h2 _).ne'
  have hsqG : Real.sqrt p.G ^ 2 = p.G := Real.sq_sqrt hG.le
  have hsqa1 : Real.sqrt p.a₁ ^ 2 = p.a₁ := Real.sq_sqrt ha₁.le
  field_simp [hμ, hG_ne, ha1_ne, ha1s_ne, ha2_ne, hm2_ne, h2p_ne]
  rw [hsqG, hsqa1]
  ring

/-- For a circular outer orbit (`e₂ = 0`, so `ℓ₂ = a₂`), `τ_sec` simplifies to
`4 (m₀ + m₁)^{1/2} ℓ₂³ / (3 G^{1/2} m₂ a₁^{3/2})`. -/
theorem TripleParams.secularTimescale_circular_eq {p : TripleParams} (hp : p.IsPhysical)
    (he₂ : p.e₂ = 0) :
    p.secularTimescale =
      4 * Real.sqrt (p.m₀ + p.m₁) * p.semiLatusRectumOut ^ 3 /
        (3 * Real.sqrt p.G * p.m₂ * p.a₁ ^ ((3 : ℝ) / 2)) := by
  have ha₂ : 0 < p.a₂ := hp.2.2.2.2.2.1
  have hℓ : p.semiLatusRectumOut = p.a₂ := by
    rw [semiLatusRectumOut_def, he₂]
    ring
  rw [p.secularTimescale_eq hp, hℓ, ← sq, ← Real.rpow_natCast p.a₂ 2, ← Real.rpow_mul ha₂.le]
  norm_num

/-- Exact relation between the mild hierarchy parameter `ε_SA`, outer orbital period `P₂`, and
secular timescale `τ_sec`: `ε_SA = 2 P₂ / (3 π τ_sec)`. -/
theorem TripleParams.mildHierarchyParam_eq_periodOut_div_secularTimescale {p : TripleParams}
    (hp : p.IsPhysical) :
    p.mildHierarchyParam = 2 * p.periodOut / (3 * Real.pi * p.secularTimescale) := by
  have hℓ : 0 < p.semiLatusRectumOut := p.semiLatusRectumOut_pos hp
  have hτ := p.secularTimescale_eq hp
  rcases hp with ⟨hG, hm₀, hm₁, hm₂, ha₁, ha₂, _, _, _, _⟩
  have hm01 : 0 < p.m₀ + p.m₁ := by linarith
  have hm012 : 0 < p.m₀ + p.m₁ + p.m₂ := by linarith
  have hP2 : p.periodOut =
      2 * Real.pi * p.a₂ ^ ((3 : ℝ) / 2) /
        (Real.sqrt p.G * Real.sqrt (p.m₀ + p.m₁ + p.m₂)) := by
    rw [periodOut, Real.sqrt_div (by positivity), Real.sqrt_mul hG.le,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast p.a₂ 3, ← Real.rpow_mul ha₂.le]
    norm_num
    ring
  rw [mildHierarchyParam_def, hP2, hτ]
  rw [Real.div_rpow ha₁.le hℓ.le, Real.mul_rpow ha₂.le hℓ.le]
  have hm_sq : (p.m₂ ^ 2 / ((p.m₀ + p.m₁) * (p.m₀ + p.m₁ + p.m₂))) ^ ((1 : ℝ) / 2) =
      p.m₂ / (Real.sqrt (p.m₀ + p.m₁) * Real.sqrt (p.m₀ + p.m₁ + p.m₂)) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hm₂.le,
      Real.sqrt_mul hm01.le]
  rw [hm_sq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hG_ne : Real.sqrt p.G ≠ 0 := (Real.sqrt_pos.mpr hG).ne'
  have hm01_ne : Real.sqrt (p.m₀ + p.m₁) ≠ 0 := (Real.sqrt_pos.mpr hm01).ne'
  have hm012_ne : Real.sqrt (p.m₀ + p.m₁ + p.m₂) ≠ 0 := (Real.sqrt_pos.mpr hm012).ne'
  have ha2p_ne : p.a₂ ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ha₂ _).ne'
  have hℓp_ne : p.semiLatusRectumOut ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hℓ _).ne'
  field_simp [hpi, hG_ne, hm01_ne, hm012_ne, ha2p_ne, hℓp_ne]
  norm_num

/-- Hill-radius parameterization: for a circular outer orbit (`e₂ = 0`) with `a₁ = k r_H`,
`ε_SA = 3^{-1/2} k^{3/2} √(m₂ / (m₀ + m₁ + m₂))` (approaching `3^{-1/2} k^{3/2}` in the
test-particle limit `m₀ + m₁ ≪ m₂`). -/
theorem TripleParams.mildHierarchyParam_hillRadius {p : TripleParams} (k : ℝ) (hp : p.IsPhysical)
    (hk : 0 ≤ k) (he₂ : p.e₂ = 0) (ha₁ : p.a₁ = k * hillRadius p.a₂ p.m₀ p.m₁ p.m₂) :
    p.mildHierarchyParam =
      (3 : ℝ) ^ (-(1 : ℝ) / 2) * k ^ ((3 : ℝ) / 2) *
        Real.sqrt (p.m₂ / (p.m₀ + p.m₁ + p.m₂)) := by
  rcases hp with ⟨_, hm₀, hm₁, hm₂, _, ha₂, _, _, _, _⟩
  have hm01 : 0 < p.m₀ + p.m₁ := by linarith
  have hm012 : 0 < p.m₀ + p.m₁ + p.m₂ := by linarith
  have hℓ : p.semiLatusRectumOut = p.a₂ := by
    rw [semiLatusRectumOut_def, he₂]
    ring
  have ha₁_div : p.a₁ / p.semiLatusRectumOut =
      k * ((p.m₀ + p.m₁) / (3 * p.m₂)) ^ ((1 : ℝ) / 3) := by
    rw [hℓ, ha₁, hillRadius_def]
    have ha₂_ne : p.a₂ ≠ 0 := ha₂.ne'
    field_simp [ha₂_ne]
  rw [mildHierarchyParam_def, ha₁_div,
    Real.mul_rpow hk (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul (by positivity)]
  have hexp : ((1 : ℝ) / 3) * ((3 : ℝ) / 2) = (1 : ℝ) / 2 := by norm_num
  rw [hexp, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  rw [Real.sqrt_div hm01.le, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hm₂.le,
    Real.sqrt_mul (by positivity), Real.sqrt_mul hm01.le, Real.sqrt_div hm₂.le]
  have h3_pow : (3 : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt 3)⁻¹ := by
    rw [neg_div, Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow]
  rw [h3_pow]
  have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hm01_ne : Real.sqrt (p.m₀ + p.m₁) ≠ 0 := (Real.sqrt_pos.mpr hm01).ne'
  have hm2_ne : Real.sqrt p.m₂ ≠ 0 := (Real.sqrt_pos.mpr hm₂).ne'
  have hm012_ne : Real.sqrt (p.m₀ + p.m₁ + p.m₂) ≠ 0 := (Real.sqrt_pos.mpr hm012).ne'
  have hsq_m2 : Real.sqrt p.m₂ ^ 2 = p.m₂ := Real.sq_sqrt hm₂.le
  field_simp [h3_ne, hm01_ne, hm2_ne, hm012_ne]
  rw [hsq_m2]

end

end Papers.arxiv_2407_05122
