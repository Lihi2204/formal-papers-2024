module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rainey Lyons, Grigor Nika, Adrian Muntean,
   "A Bound Preserving Energy Stable Scheme for a Nonlocal Cahn-Hilliard Equation",
   arXiv:2404.03990, https://arxiv.org/abs/2404.03990. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03990.PeriodicGrid

/-!
# Upwind Finite-Volume Scheme, Discrete Energies, and Mass/Bound Preservation

This module formalizes the upwind finite-volume discretization with split degenerate mobility,
the discrete free energy and pseudo-energy functionals, and Theorem 3.1 (unconditional conservation
of mass and preservation of the analytical phase-field bound $|\rho_{i,j}^k| \le 1$) of Rainey
Lyons, Grigor Nika, and Adrian Muntean, *A Bound Preserving Energy Stable Scheme for a Nonlocal
Cahn-Hilliard Equation* (`arXiv:2404.03990`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_03990.posPart`, `negPart`: positive and negative parts $[u]^+ = \max(u, 0)$
  and $[u]^- = \min(u, 0)$.
- `Papers.arxiv_2404_03990.splitMobility`: split discrete degenerate mobility
  $M(x, y) = \beta [1 + x]^+ [1 - y]^+$.
- `Papers.arxiv_2404_03990.discreteChemPot`, `velX`, `velY`, `upwindFlux`, `fluxX`, `fluxY`,
  `fluxDiv`: convex-splitting chemical potential, interface velocities, upwind fluxes, and
  finite-volume flux divergence.
- `Papers.arxiv_2404_03990.IsSchemeStep`, `IsSchemeTrajectory`: single-step and multi-step
  implicit upwind finite-volume scheme relations.
- `Papers.arxiv_2404_03990.discreteFreeEnergy`, `pseudoEnergy`: discrete nonlocal Cahn-Hilliard
  free energy $\mathcal{E}_h(\rho)$ and modified pseudo-energy
  $\hat{\mathcal{E}}_h(\rho^{k+1}, \rho^k)$.
- `Papers.arxiv_2404_03990.IsSchemeStep.sum_eq`, `IsSchemeStep.abs_le_one`,
  `IsSchemeStep.mass_and_bound_preservation`: unconditional discrete mass conservation and
  preservation of $|\rho_{i,j}^k| \le 1$ (Theorem 3.1).

## Source correspondence

- Section 3.3, `\label{Eq:CL_Scheme}` and `\label{Eq:Mobility_Split}` (lines 304--316):
  `posPart`, `negPart`, `splitMobility`, `discreteChemPot`, `velX`, `velY`, `upwindFlux`,
  `fluxX`, `fluxY`, `fluxDiv`, `IsSchemeStep`, `IsSchemeTrajectory`.
- Section 3.4, Theorem 3.1 (lines 323--355): `IsSchemeStep.sum_eq`, `IsSchemeStep.abs_le_one`,
  `IsSchemeStep.mass_and_bound_preservation`, `IsSchemeTrajectory.sum_eq`,
  `IsSchemeTrajectory.abs_le_one`.
- Section 3.4, `\label{Eq:Discrete_FreeEnergy}` and `\label{Eq:PseudoEnergy}` (lines 360, 365):
  `discreteFreeEnergy`, `pseudoEnergy`.

## Formalization Notes

None in Section 3.3 or Theorem 3.1.
-/

public section

namespace Papers.arxiv_2404_03990

/-! ### Section 3.3: Upwind Finite-Volume Scheme and Discrete Energies -/

/-- Positive part $[u]^+ = \max(u, 0)$ of a real scalar. -/
def posPart (u : ℝ) : ℝ := max u 0

/-- Negative part $[u]^- = \min(u, 0)$ of a real scalar. -/
def negPart (u : ℝ) : ℝ := min u 0

section PosNegPart

theorem posPart_def (u : ℝ) : posPart u = max u 0 := by
  delta posPart; rfl

theorem negPart_def (u : ℝ) : negPart u = min u 0 := by
  delta negPart; rfl

@[simp]
theorem posPart_zero : posPart 0 = 0 := by
  rw [posPart_def, max_self]

@[simp]
theorem negPart_zero : negPart 0 = 0 := by
  rw [negPart_def, min_self]

@[simp]
theorem posPart_nonneg (u : ℝ) : 0 ≤ posPart u := by
  rw [posPart_def]; exact le_max_right u 0

@[simp]
theorem negPart_nonpos (u : ℝ) : negPart u ≤ 0 := by
  rw [negPart_def]; exact min_le_right u 0

theorem posPart_eq_self {u : ℝ} (hu : 0 ≤ u) : posPart u = u := by
  rw [posPart_def, max_eq_left hu]

theorem posPart_eq_zero {u : ℝ} (hu : u ≤ 0) : posPart u = 0 := by
  rw [posPart_def, max_eq_right hu]

theorem negPart_eq_self {u : ℝ} (hu : u ≤ 0) : negPart u = u := by
  rw [negPart_def, min_eq_left hu]

theorem negPart_eq_zero {u : ℝ} (hu : 0 ≤ u) : negPart u = 0 := by
  rw [negPart_def, min_eq_right hu]

@[simp]
theorem posPart_add_negPart (u : ℝ) : posPart u + negPart u = u := by
  simp [posPart_def, negPart_def]

@[simp]
theorem posPart_mul_negPart (u : ℝ) : posPart u * negPart u = 0 := by
  rcases le_total u 0 with hu | hu
  · simp [posPart_eq_zero hu]
  · simp [negPart_eq_zero hu]

@[simp]
theorem negPart_mul_posPart (u : ℝ) : negPart u * posPart u = 0 := by
  rw [mul_comm, posPart_mul_negPart]

theorem mul_posPart (u : ℝ) : u * posPart u = (posPart u) ^ 2 := by
  rcases le_total u 0 with hu | hu
  · simp [posPart_eq_zero hu]
  · simp [posPart_eq_self hu, sq]

theorem mul_negPart (u : ℝ) : u * negPart u = (negPart u) ^ 2 := by
  rcases le_total u 0 with hu | hu
  · simp [negPart_eq_self hu, sq]
  · simp [negPart_eq_zero hu]

@[simp]
theorem posPart_sq_add_negPart_sq (u : ℝ) : (posPart u) ^ 2 + (negPart u) ^ 2 = u ^ 2 := by
  rcases le_total u 0 with hu | hu
  · simp [posPart_eq_zero hu, negPart_eq_self hu]
  · simp [posPart_eq_self hu, negPart_eq_zero hu]

/-- Continuity of the positive-part map $u \mapsto [u]^+$. -/
theorem continuous_posPart : Continuous posPart := by
  have heq : posPart = fun u : ℝ ↦ max u 0 := funext posPart_def
  rw [heq]
  exact continuous_id.max continuous_const

/-- Continuity of the negative-part map $u \mapsto [u]^-$. -/
theorem continuous_negPart : Continuous negPart := by
  have heq : negPart = fun u : ℝ ↦ min u 0 := funext negPart_def
  rw [heq]
  exact continuous_id.min continuous_const

end PosNegPart

/-- Split discrete degenerate mobility $M(x, y) = \beta [1 + x]^+ [1 - y]^+$. -/
def splitMobility (β x y : ℝ) : ℝ :=
  β * posPart (1 + x) * posPart (1 - y)

section SplitMobility

theorem splitMobility_def (β x y : ℝ) :
    splitMobility β x y = β * posPart (1 + x) * posPart (1 - y) := by
  delta splitMobility; rfl

/-- Nonnegativity of `splitMobility β x y` for $\beta \ge 0$. -/
theorem splitMobility_nonneg {β : ℝ} (hβ : 0 ≤ β) (x y : ℝ) :
    0 ≤ splitMobility β x y := by
  rw [splitMobility_def]
  exact mul_nonneg (mul_nonneg hβ (posPart_nonneg (1 + x))) (posPart_nonneg (1 - y))

/-- Consistency of the split discrete mobility with the continuum degenerate mobility
$\beta (1 + \rho)(1 - \rho)$ whenever $|\rho| \le 1$. -/
theorem splitMobility_self (β : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    splitMobility β ρ ρ = β * (1 + ρ) * (1 - ρ) := by
  obtain ⟨h1, h2⟩ := abs_le.mp hρ
  rw [splitMobility_def, posPart_eq_self (by linarith), posPart_eq_self (by linarith)]

/-- Upper cutoff property $M(x, y) = 0$ whenever $y \ge 1$. -/
theorem splitMobility_eq_zero_of_one_le_right (β x : ℝ) {y : ℝ} (hy : 1 ≤ y) :
    splitMobility β x y = 0 := by
  have hy0 : posPart (1 - y) = 0 := posPart_eq_zero (by linarith)
  rw [splitMobility_def, hy0, mul_zero]

/-- Lower cutoff property $M(x, y) = 0$ whenever $x \le -1$. -/
theorem splitMobility_eq_zero_of_le_neg_one_left (β : ℝ) {x : ℝ} (hx : x ≤ -1) (y : ℝ) :
    splitMobility β x y = 0 := by
  have hx0 : posPart (1 + x) = 0 := posPart_eq_zero (by linarith)
  rw [splitMobility_def, hx0, mul_zero, zero_mul]

/-- Strict positivity of `splitMobility β x y` on the open phase interior $(-1, 1)^2$ for
$\beta > 0$. -/
theorem splitMobility_pos {β x y : ℝ} (hβ : 0 < β) (hx : -1 < x) (hy : y < 1) :
    0 < splitMobility β x y := by
  have hx0 : 0 < posPart (1 + x) := by
    rw [posPart_eq_self (by linarith)]
    linarith
  have hy0 : 0 < posPart (1 - y) := by
    rw [posPart_eq_self (by linarith)]
    linarith
  rw [splitMobility_def]
  positivity

/-- Continuity of $(x, y) \mapsto M(x, y)$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_splitMobility (β : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ splitMobility β p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ splitMobility β p.1 p.2) =
      fun p ↦ β * posPart (1 + p.1) * posPart (1 - p.2) :=
    funext fun p ↦ splitMobility_def β p.1 p.2
  rw [heq]
  exact (continuous_const.mul (continuous_posPart.comp (continuous_const.add continuous_fst))).mul
    (continuous_posPart.comp (continuous_const.sub continuous_snd))

end SplitMobility

/-- Convex-splitting discrete chemical potential
$w_{i,j}^{k+1} = f_c'(\rho_{i,j}^{k+1}) - f_e'(\rho_{i,j}^k) + 2 \rho_{i,j}^{k+1} -
2 (J \star \rho^k)_{i,j}$. -/
noncomputable def discreteChemPot {N : ℕ} [NeZero N] (h : ℝ) (fc' fe' : ℝ → ℝ)
    (J ρ_next ρ_curr : Grid2D N → ℝ) (p : Grid2D N) : ℝ :=
  fc' (ρ_next p) - fe' (ρ_curr p) + 2 * ρ_next p - 2 * circConv h J ρ_curr p

/-- Horizontal cell-interface discrete velocity
$u_{i+1/2, j} = -\frac{1}{h}(w_{i+1, j} - w_{i, j})$. -/
noncomputable def velX {N : ℕ} (h : ℝ) (w : Grid2D N → ℝ) (p : Grid2D N) : ℝ :=
  -(1 / h) * (w (shiftX p) - w p)

/-- Vertical cell-interface discrete velocity
$u_{i, j+1/2} = -\frac{1}{h}(w_{i, j+1} - w_{i, j})$. -/
noncomputable def velY {N : ℕ} (h : ℝ) (w : Grid2D N → ℝ) (p : Grid2D N) : ℝ :=
  -(1 / h) * (w (shiftY p) - w p)

/-- One-dimensional upwind numerical flux
$F(\rho_L, \rho_R, u) = M(\rho_L, \rho_R) [u]^+ + M(\rho_R, \rho_L) [u]^-$. -/
def upwindFlux (β ρL ρR u : ℝ) : ℝ :=
  splitMobility β ρL ρR * posPart u + splitMobility β ρR ρL * negPart u

/-- Horizontal interface numerical flux $F_{i+1/2, j}$. -/
noncomputable def fluxX {N : ℕ} (β h : ℝ) (ρ w : Grid2D N → ℝ) (p : Grid2D N) : ℝ :=
  upwindFlux β (ρ p) (ρ (shiftX p)) (velX h w p)

/-- Vertical interface numerical flux $F_{i, j+1/2}$. -/
noncomputable def fluxY {N : ℕ} (β h : ℝ) (ρ w : Grid2D N → ℝ) (p : Grid2D N) : ℝ :=
  upwindFlux β (ρ p) (ρ (shiftY p)) (velY h w p)

/-- Two-dimensional discrete finite-volume flux divergence
$\frac{1}{h}[F_{i+1/2,j} - F_{i-1/2,j} + F_{i,j+1/2} - F_{i,j-1/2}]$. -/
noncomputable def fluxDiv {N : ℕ} (β h : ℝ) (ρ w : Grid2D N → ℝ) (p : Grid2D N) : ℝ :=
  (1 / h) * (fluxX β h ρ w p - fluxX β h ρ w (shiftXInv p) +
    fluxY β h ρ w p - fluxY β h ρ w (shiftYInv p))

/-- One time-step relation of the fully discrete upwind finite-volume scheme
$\frac{\rho_p^{k+1} - \rho_p^k}{\Delta t} + (\nabla_h \cdot F^{k+1})_p = 0$. -/
def IsSchemeStep {N : ℕ} [NeZero N] (β dt h : ℝ) (fc' fe' : ℝ → ℝ)
    (J ρ_curr ρ_next : Grid2D N → ℝ) : Prop :=
  ∀ p : Grid2D N,
    (ρ_next p - ρ_curr p) / dt +
      fluxDiv β h ρ_next (discreteChemPot h fc' fe' J ρ_next ρ_curr) p = 0

/-- Multi-step discrete trajectory $(\rho^k)_{k \in \mathbb{N}}$ of the upwind finite-volume
scheme. -/
def IsSchemeTrajectory {N : ℕ} [NeZero N] (β dt h : ℝ) (fc' fe' : ℝ → ℝ)
    (J : Grid2D N → ℝ) (ρ : ℕ → Grid2D N → ℝ) : Prop :=
  ∀ k : ℕ, IsSchemeStep β dt h fc' fe' J (ρ k) (ρ (k + 1))

/-- Discrete nonlocal Cahn--Hilliard free energy functional
$\mathcal{E}_h(\rho) = h^2 \sum_p [f_c(\rho_p) - f_e(\rho_p) + \rho_p^2] -
\langle J \star \rho, \rho \rangle_h$. -/
noncomputable def discreteFreeEnergy {N : ℕ} [NeZero N] (h : ℝ) (fc fe : ℝ → ℝ)
    (J ρ : Grid2D N → ℝ) : ℝ :=
  h ^ 2 * ∑ p : Grid2D N, (fc (ρ p) - fe (ρ p) + (ρ p) ^ 2) -
    discreteInner h (circConv h J ρ) ρ

/-- Modified discrete pseudo-energy functional
$\hat{\mathcal{E}}_h(\rho^{k+1}, \rho^k) = \mathcal{E}_h(\rho^{k+1}) +
\|\rho^{k+1} - \rho^k\|_{\ell^2}^2 +
\langle J \star (\rho^{k+1} - \rho^k), \rho^{k+1} - \rho^k \rangle_h$. -/
noncomputable def pseudoEnergy {N : ℕ} [NeZero N] (h : ℝ) (fc fe : ℝ → ℝ)
    (J ρ_next ρ_curr : Grid2D N → ℝ) : ℝ :=
  discreteFreeEnergy h fc fe J ρ_next +
    (discreteL2Norm h (ρ_next - ρ_curr)) ^ 2 +
    discreteInner h (circConv h J (ρ_next - ρ_curr)) (ρ_next - ρ_curr)

section SchemeAPI

theorem discreteChemPot_def {N : ℕ} [NeZero N] (h : ℝ) (fc' fe' : ℝ → ℝ)
    (J ρ_next ρ_curr : Grid2D N → ℝ) (p : Grid2D N) :
    discreteChemPot h fc' fe' J ρ_next ρ_curr p =
      fc' (ρ_next p) - fe' (ρ_curr p) + 2 * ρ_next p - 2 * circConv h J ρ_curr p := by
  delta discreteChemPot; rfl

theorem velX_def {N : ℕ} (h : ℝ) (w : Grid2D N → ℝ) (p : Grid2D N) :
    velX h w p = -(1 / h) * (w (shiftX p) - w p) := by
  delta velX; rfl

theorem velY_def {N : ℕ} (h : ℝ) (w : Grid2D N → ℝ) (p : Grid2D N) :
    velY h w p = -(1 / h) * (w (shiftY p) - w p) := by
  delta velY; rfl

theorem upwindFlux_def (β ρL ρR u : ℝ) :
    upwindFlux β ρL ρR u =
      splitMobility β ρL ρR * posPart u + splitMobility β ρR ρL * negPart u := by
  delta upwindFlux; rfl

@[simp]
theorem upwindFlux_zero_vel (β ρL ρR : ℝ) : upwindFlux β ρL ρR 0 = 0 := by
  simp [upwindFlux_def]

/-- Pointwise upwind dissipation lower bound
$\min\{M(\rho_L, \rho_R), M(\rho_R, \rho_L)\}\,u^2 \le u\,F(\rho_L, \rho_R, u)$. -/
theorem min_splitMobility_mul_sq_le_mul_upwindFlux (β ρL ρR u : ℝ) :
    min (splitMobility β ρL ρR) (splitMobility β ρR ρL) * u ^ 2 ≤
      u * upwindFlux β ρL ρR u := by
  have heq : u * upwindFlux β ρL ρR u =
      splitMobility β ρL ρR * (posPart u) ^ 2 +
        splitMobility β ρR ρL * (negPart u) ^ 2 := by
    rw [upwindFlux_def, mul_add, ← mul_assoc, mul_comm u (splitMobility β ρL ρR), mul_assoc,
      mul_posPart, ← mul_assoc, mul_comm u (splitMobility β ρR ρL), mul_assoc, mul_negPart]
  rw [heq, ← posPart_sq_add_negPart_sq u, mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

/-- For $\beta \ge 0$, velocity-flux pairing $u\,F(\rho_L, \rho_R, u)$ is everywhere nonnegative. -/
theorem mul_upwindFlux_nonneg {β : ℝ} (hβ : 0 ≤ β) (ρL ρR u : ℝ) :
    0 ≤ u * upwindFlux β ρL ρR u := by
  have hmin : 0 ≤ min (splitMobility β ρL ρR) (splitMobility β ρR ρL) * u ^ 2 :=
    mul_nonneg (le_min (splitMobility_nonneg hβ ρL ρR) (splitMobility_nonneg hβ ρR ρL))
      (sq_nonneg u)
  exact hmin.trans (min_splitMobility_mul_sq_le_mul_upwindFlux β ρL ρR u)

theorem fluxX_def {N : ℕ} (β h : ℝ) (ρ w : Grid2D N → ℝ) (p : Grid2D N) :
    fluxX β h ρ w p = upwindFlux β (ρ p) (ρ (shiftX p)) (velX h w p) := by
  delta fluxX; rfl

theorem fluxY_def {N : ℕ} (β h : ℝ) (ρ w : Grid2D N → ℝ) (p : Grid2D N) :
    fluxY β h ρ w p = upwindFlux β (ρ p) (ρ (shiftY p)) (velY h w p) := by
  delta fluxY; rfl

theorem fluxDiv_def {N : ℕ} (β h : ℝ) (ρ w : Grid2D N → ℝ) (p : Grid2D N) :
    fluxDiv β h ρ w p =
      (1 / h) * (fluxX β h ρ w p - fluxX β h ρ w (shiftXInv p) +
        fluxY β h ρ w p - fluxY β h ρ w (shiftYInv p)) := by
  delta fluxDiv; rfl

/-- Discrete summation-by-parts identity pairing `fluxDiv` against a periodic grid potential $w$. -/
theorem sum_fluxDiv_mul_eq {N : ℕ} [NeZero N] (β h : ℝ) (ρ w : Grid2D N → ℝ) :
    ∑ p : Grid2D N, fluxDiv β h ρ w p * w p =
      (∑ p : Grid2D N, velX h w p * fluxX β h ρ w p) +
        ∑ p : Grid2D N, velY h w p * fluxY β h ρ w p := by
  have hx : ∑ p : Grid2D N, (1 / h) * (fluxX β h ρ w p - fluxX β h ρ w (shiftXInv p)) * w p =
      ∑ p : Grid2D N, velX h w p * fluxX β h ρ w p := by
    have hshift : ∑ p : Grid2D N, (1 / h) * fluxX β h ρ w (shiftXInv p) * w p =
        ∑ p : Grid2D N, (1 / h) * fluxX β h ρ w p * w (shiftX p) := by
      rw [← sum_shiftX (fun p ↦ (1 / h) * fluxX β h ρ w (shiftXInv p) * w p)]
      simp
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, hshift, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [velX_def]
    ring
  have hy : ∑ p : Grid2D N, (1 / h) * (fluxY β h ρ w p - fluxY β h ρ w (shiftYInv p)) * w p =
      ∑ p : Grid2D N, velY h w p * fluxY β h ρ w p := by
    have hshift : ∑ p : Grid2D N, (1 / h) * fluxY β h ρ w (shiftYInv p) * w p =
        ∑ p : Grid2D N, (1 / h) * fluxY β h ρ w p * w (shiftY p) := by
      rw [← sum_shiftY (fun p ↦ (1 / h) * fluxY β h ρ w (shiftYInv p) * w p)]
      simp
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, hshift, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [velY_def]
    ring
  rw [← hx, ← hy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [fluxDiv_def]
  ring

theorem isSchemeStep_def {N : ℕ} [NeZero N] (β dt h : ℝ) (fc' fe' : ℝ → ℝ)
    (J ρ_curr ρ_next : Grid2D N → ℝ) :
    IsSchemeStep β dt h fc' fe' J ρ_curr ρ_next =
      ∀ p : Grid2D N,
        (ρ_next p - ρ_curr p) / dt +
          fluxDiv β h ρ_next (discreteChemPot h fc' fe' J ρ_next ρ_curr) p = 0 := by
  delta IsSchemeStep; rfl

@[simp]
theorem isSchemeStep_iff {N : ℕ} [NeZero N] {β dt h : ℝ} {fc' fe' : ℝ → ℝ}
    {J ρ_curr ρ_next : Grid2D N → ℝ} :
    IsSchemeStep β dt h fc' fe' J ρ_curr ρ_next ↔
      ∀ p : Grid2D N,
        (ρ_next p - ρ_curr p) / dt +
          fluxDiv β h ρ_next (discreteChemPot h fc' fe' J ρ_next ρ_curr) p = 0 := by
  delta IsSchemeStep; exact Iff.rfl

/-- Explicit increment representation
$\rho_p^{k+1} - \rho_p^k = -\Delta t\,(\nabla_h \cdot F^{k+1})_p$ when $\Delta t \ne 0$. -/
theorem IsSchemeStep.sub_eq {N : ℕ} [NeZero N] {β dt h : ℝ} {fc' fe' : ℝ → ℝ}
    {J ρ_curr ρ_next : Grid2D N → ℝ} (hdt : dt ≠ 0)
    (hstep : IsSchemeStep β dt h fc' fe' J ρ_curr ρ_next) (p : Grid2D N) :
    ρ_next p - ρ_curr p =
      -dt * fluxDiv β h ρ_next (discreteChemPot h fc' fe' J ρ_next ρ_curr) p := by
  have hp := hstep p
  have hdiv : (ρ_next p - ρ_curr p) / dt =
      -fluxDiv β h ρ_next (discreteChemPot h fc' fe' J ρ_next ρ_curr) p := by linarith
  calc
    ρ_next p - ρ_curr p = dt * ((ρ_next p - ρ_curr p) / dt) := by field_simp
    _ = -dt * fluxDiv β h ρ_next (discreteChemPot h fc' fe' J ρ_next ρ_curr) p := by
      rw [hdiv]; ring

theorem isSchemeTrajectory_def {N : ℕ} [NeZero N] (β dt h : ℝ) (fc' fe' : ℝ → ℝ)
    (J : Grid2D N → ℝ) (ρ : ℕ → Grid2D N → ℝ) :
    IsSchemeTrajectory β dt h fc' fe' J ρ =
      ∀ k : ℕ, IsSchemeStep β dt h fc' fe' J (ρ k) (ρ (k + 1)) := by
  delta IsSchemeTrajectory; rfl

@[simp]
theorem isSchemeTrajectory_iff {N : ℕ} [NeZero N] {β dt h : ℝ} {fc' fe' : ℝ → ℝ}
    {J : Grid2D N → ℝ} {ρ : ℕ → Grid2D N → ℝ} :
    IsSchemeTrajectory β dt h fc' fe' J ρ ↔
      ∀ k : ℕ, IsSchemeStep β dt h fc' fe' J (ρ k) (ρ (k + 1)) := by
  delta IsSchemeTrajectory; exact Iff.rfl

theorem discreteFreeEnergy_def {N : ℕ} [NeZero N] (h : ℝ) (fc fe : ℝ → ℝ)
    (J ρ : Grid2D N → ℝ) :
    discreteFreeEnergy h fc fe J ρ =
      h ^ 2 * ∑ p : Grid2D N, (fc (ρ p) - fe (ρ p) + (ρ p) ^ 2) -
        discreteInner h (circConv h J ρ) ρ := by
  delta discreteFreeEnergy; rfl

theorem pseudoEnergy_def {N : ℕ} [NeZero N] (h : ℝ) (fc fe : ℝ → ℝ)
    (J ρ_next ρ_curr : Grid2D N → ℝ) :
    pseudoEnergy h fc fe J ρ_next ρ_curr =
      discreteFreeEnergy h fc fe J ρ_next +
        (discreteL2Norm h (ρ_next - ρ_curr)) ^ 2 +
        discreteInner h (circConv h J (ρ_next - ρ_curr)) (ρ_next - ρ_curr) := by
  delta pseudoEnergy; rfl

end SchemeAPI

/-! ### Section 3.4: Mass Conservation and Bound Preservation -/

section MassAndBounds

/-- On the periodic grid `Grid2D N`, the finite-volume flux divergence sums identically to zero. -/
theorem sum_fluxDiv_eq_zero {N : ℕ} [NeZero N] (β h : ℝ) (ρ w : Grid2D N → ℝ) :
    ∑ p : Grid2D N, fluxDiv β h ρ w p = 0 := by
  simp_rw [fluxDiv_def, ← Finset.mul_sum]
  have hsum : ∑ p : Grid2D N,
      (fluxX β h ρ w p - fluxX β h ρ w (shiftXInv p) +
        fluxY β h ρ w p - fluxY β h ρ w (shiftYInv p)) = 0 := by
    have hsplit : ∀ p : Grid2D N,
        fluxX β h ρ w p - fluxX β h ρ w (shiftXInv p) +
          fluxY β h ρ w p - fluxY β h ρ w (shiftYInv p) =
        (fluxX β h ρ w p - fluxX β h ρ w (shiftXInv p)) +
          (fluxY β h ρ w p - fluxY β h ρ w (shiftYInv p)) := fun _ ↦ by ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      sum_shiftXInv, sum_shiftYInv, sub_self, sub_self, add_zero]
  rw [hsum, mul_zero]

/-- At any grid point $p$ where $\rho_p \ge 1$, the upwind flux divergence is nonnegative for
$\beta \ge 0$ and $h > 0$. -/
theorem fluxDiv_nonneg_of_one_le {N : ℕ} {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 < h)
    {ρ w : Grid2D N → ℝ} {p : Grid2D N} (hp : 1 ≤ ρ p) :
    0 ≤ fluxDiv β h ρ w p := by
  rw [fluxDiv_def]
  refine mul_nonneg (by positivity) ?_
  have hx_pos : 0 ≤ fluxX β h ρ w p := by
    rw [fluxX_def, upwindFlux_def, splitMobility_eq_zero_of_one_le_right β _ hp, zero_mul, add_zero]
    exact mul_nonneg (splitMobility_nonneg hβ _ _) (posPart_nonneg _)
  have hx_neg : fluxX β h ρ w (shiftXInv p) ≤ 0 := by
    rw [fluxX_def, shiftX_shiftXInv, upwindFlux_def,
      splitMobility_eq_zero_of_one_le_right β _ hp, zero_mul, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (splitMobility_nonneg hβ _ _) (negPart_nonpos _)
  have hy_pos : 0 ≤ fluxY β h ρ w p := by
    rw [fluxY_def, upwindFlux_def, splitMobility_eq_zero_of_one_le_right β _ hp, zero_mul, add_zero]
    exact mul_nonneg (splitMobility_nonneg hβ _ _) (posPart_nonneg _)
  have hy_neg : fluxY β h ρ w (shiftYInv p) ≤ 0 := by
    rw [fluxY_def, shiftY_shiftYInv, upwindFlux_def,
      splitMobility_eq_zero_of_one_le_right β _ hp, zero_mul, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (splitMobility_nonneg hβ _ _) (negPart_nonpos _)
  linarith

/-- At any grid point $p$ where $\rho_p \le -1$, the upwind flux divergence is nonpositive for
$\beta \ge 0$ and $h > 0$. -/
theorem fluxDiv_nonpos_of_le_neg_one {N : ℕ} {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 < h)
    {ρ w : Grid2D N → ℝ} {p : Grid2D N} (hp : ρ p ≤ -1) :
    fluxDiv β h ρ w p ≤ 0 := by
  rw [fluxDiv_def]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  have hx_neg : fluxX β h ρ w p ≤ 0 := by
    rw [fluxX_def, upwindFlux_def, splitMobility_eq_zero_of_le_neg_one_left β hp _, zero_mul,
      zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (splitMobility_nonneg hβ _ _) (negPart_nonpos _)
  have hx_pos : 0 ≤ fluxX β h ρ w (shiftXInv p) := by
    rw [fluxX_def, shiftX_shiftXInv, upwindFlux_def,
      splitMobility_eq_zero_of_le_neg_one_left β hp _, zero_mul, add_zero]
    exact mul_nonneg (splitMobility_nonneg hβ _ _) (posPart_nonneg _)
  have hy_neg : fluxY β h ρ w p ≤ 0 := by
    rw [fluxY_def, upwindFlux_def, splitMobility_eq_zero_of_le_neg_one_left β hp _, zero_mul,
      zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (splitMobility_nonneg hβ _ _) (negPart_nonpos _)
  have hy_pos : 0 ≤ fluxY β h ρ w (shiftYInv p) := by
    rw [fluxY_def, shiftY_shiftYInv, upwindFlux_def,
      splitMobility_eq_zero_of_le_neg_one_left β hp _, zero_mul, add_zero]
    exact mul_nonneg (splitMobility_nonneg hβ _ _) (posPart_nonneg _)
  linarith

/-- Unconditional conservation of discrete mass $\sum_p \rho_p^{k+1} = \sum_p \rho_p^k$ across one
step of the periodic finite-volume scheme for any $\Delta t > 0$ and $h > 0$. -/
theorem IsSchemeStep.sum_eq {N : ℕ} [NeZero N] {β dt h : ℝ} {fc' fe' : ℝ → ℝ}
    {J ρ_curr ρ_next : Grid2D N → ℝ} (hdt : 0 < dt) (hh : 0 < h)
    (hstep : IsSchemeStep β dt h fc' fe' J ρ_curr ρ_next) :
    ∑ p : Grid2D N, ρ_next p = ∑ p : Grid2D N, ρ_curr p := by
  set w := discreteChemPot h fc' fe' J ρ_next ρ_curr
  have hclear : ∀ p : Grid2D N,
      h * (ρ_next p - ρ_curr p) =
        -dt * (fluxX β h ρ_next w p - fluxX β h ρ_next w (shiftXInv p) +
          fluxY β h ρ_next w p - fluxY β h ρ_next w (shiftYInv p)) := fun p ↦ by
    have hp := hstep.sub_eq hdt.ne' p
    calc
      h * (ρ_next p - ρ_curr p) = h * (-dt * fluxDiv β h ρ_next w p) := by rw [hp]
      _ = -dt * (h * ((1 / h) * (fluxX β h ρ_next w p - fluxX β h ρ_next w (shiftXInv p) +
            fluxY β h ρ_next w p - fluxY β h ρ_next w (shiftYInv p)))) := by
        rw [fluxDiv_def]; ring
      _ = -dt * (fluxX β h ρ_next w p - fluxX β h ρ_next w (shiftXInv p) +
            fluxY β h ρ_next w p - fluxY β h ρ_next w (shiftYInv p)) := by
        congr 1
        field_simp [hh.ne']
  have hsum_zero : h * ∑ p : Grid2D N, (ρ_next p - ρ_curr p) = 0 := by
    rw [Finset.mul_sum]
    simp_rw [hclear, ← Finset.mul_sum]
    have htel : ∑ p : Grid2D N,
        (fluxX β h ρ_next w p - fluxX β h ρ_next w (shiftXInv p) +
          fluxY β h ρ_next w p - fluxY β h ρ_next w (shiftYInv p)) = 0 := by
      have hsplit : ∀ p : Grid2D N,
          fluxX β h ρ_next w p - fluxX β h ρ_next w (shiftXInv p) +
            fluxY β h ρ_next w p - fluxY β h ρ_next w (shiftYInv p) =
          (fluxX β h ρ_next w p - fluxX β h ρ_next w (shiftXInv p)) +
            (fluxY β h ρ_next w p - fluxY β h ρ_next w (shiftYInv p)) := fun _ ↦ by ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        sum_shiftXInv, sum_shiftYInv, sub_self, sub_self, add_zero]
    rw [htel, mul_zero]
  have hdiff : ∑ p : Grid2D N, ρ_next p - ∑ p : Grid2D N, ρ_curr p = 0 := by
    rw [← Finset.sum_sub_distrib]
    exact (mul_eq_zero.mp hsum_zero).resolve_left hh.ne'
  linarith

/-- Unconditional preservation of the analytical phase-field bound $|\rho_p| \le 1$ across one
step of the finite-volume scheme for any $\beta \ge 0$, $\Delta t > 0$, and $h > 0$. -/
theorem IsSchemeStep.abs_le_one {N : ℕ} [NeZero N] {β dt h : ℝ} {fc' fe' : ℝ → ℝ}
    {J ρ_curr ρ_next : Grid2D N → ℝ} (hβ : 0 ≤ β) (hdt : 0 < dt) (hh : 0 < h)
    (hstep : IsSchemeStep β dt h fc' fe' J ρ_curr ρ_next) (hbdd : ∀ p, |ρ_curr p| ≤ 1) :
    ∀ p, |ρ_next p| ≤ 1 := by
  intro p
  obtain ⟨hlo_curr, hhi_curr⟩ := abs_le.mp (hbdd p)
  rw [abs_le]
  constructor
  · by_contra! hlt
    have hdiv_neg : (ρ_next p - ρ_curr p) / dt < 0 :=
      div_neg_of_neg_of_pos (by linarith) hdt
    have hflux_le :
        fluxDiv β h ρ_next (discreteChemPot h fc' fe' J ρ_next ρ_curr) p ≤ 0 :=
      fluxDiv_nonpos_of_le_neg_one hβ hh hlt.le
    linarith [hstep p]
  · by_contra! hgt
    have hdiv_pos : 0 < (ρ_next p - ρ_curr p) / dt :=
      div_pos (by linarith) hdt
    have hflux_ge :
        0 ≤ fluxDiv β h ρ_next (discreteChemPot h fc' fe' J ρ_next ρ_curr) p :=
      fluxDiv_nonneg_of_one_le hβ hh hgt.le
    linarith [hstep p]

/-- Combined mass-conservation and bound-preservation theorem for a single step of the upwind
finite-volume scheme whenever $\beta \ge 0$, $\Delta t > 0$, and $h > 0$. -/
theorem IsSchemeStep.mass_and_bound_preservation {N : ℕ} [NeZero N] {β dt h : ℝ}
    {fc' fe' : ℝ → ℝ} {J ρ_curr ρ_next : Grid2D N → ℝ}
    (hβ : 0 ≤ β) (hdt : 0 < dt) (hh : 0 < h)
    (hstep : IsSchemeStep β dt h fc' fe' J ρ_curr ρ_next) :
    (∑ p : Grid2D N, ρ_next p = ∑ p : Grid2D N, ρ_curr p) ∧
      ((∀ p, |ρ_curr p| ≤ 1) → ∀ p, |ρ_next p| ≤ 1) :=
  ⟨hstep.sum_eq hdt hh, hstep.abs_le_one hβ hdt hh⟩

/-- Conservation of discrete mass $\sum_p \rho_p^k = \sum_p \rho_p^0$ at every step
$k \in \mathbb{N}$ of a scheme trajectory. -/
theorem IsSchemeTrajectory.sum_eq {N : ℕ} [NeZero N] {β dt h : ℝ} {fc' fe' : ℝ → ℝ}
    {J : Grid2D N → ℝ} {ρ : ℕ → Grid2D N → ℝ} (hdt : 0 < dt) (hh : 0 < h)
    (htraj : IsSchemeTrajectory β dt h fc' fe' J ρ) (k : ℕ) :
    ∑ p : Grid2D N, ρ k p = ∑ p : Grid2D N, ρ 0 p := by
  induction k with
  | zero => rfl
  | succ m hm => exact ((htraj m).sum_eq hdt hh).trans hm

/-- Preservation of $|\rho_p^k| \le 1$ at every step $k \in \mathbb{N}$ of a scheme trajectory
starting from bounded initial data $|\rho_p^0| \le 1$. -/
theorem IsSchemeTrajectory.abs_le_one {N : ℕ} [NeZero N] {β dt h : ℝ} {fc' fe' : ℝ → ℝ}
    {J : Grid2D N → ℝ} {ρ : ℕ → Grid2D N → ℝ} (hβ : 0 ≤ β) (hdt : 0 < dt) (hh : 0 < h)
    (htraj : IsSchemeTrajectory β dt h fc' fe' J ρ) (hbdd : ∀ p, |ρ 0 p| ≤ 1) (k : ℕ) :
    ∀ p : Grid2D N, |ρ k p| ≤ 1 := by
  induction k with
  | zero => exact hbdd
  | succ m hm => exact (htraj m).abs_le_one hβ hdt hh hm

end MassAndBounds

end Papers.arxiv_2404_03990
