module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. S. Boxonov, U. A. Rozikov, "Stability
   analysis of a three-dimensional system of Topp model with diabetes", arXiv:2405.00323,
   https://arxiv.org/abs/2405.00323v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Function

/-!
# Discrete-Time Topp Model: Parameters, Evolution Operator, and Invariant Box

This module formalizes the positive parameter structure, derived constants, parameter regimes,
state-space regions, discrete-time evolution operator $W$, forward invariance of the compact
box $\Omega$, and concrete numerical parameter witnesses for the three-dimensional discrete-time
Topp model of glucose ($x$), insulin ($y$), and pancreatic $\beta$-cell mass ($z$).

## Main declarations

- `ToppParams`: positive model parameters $(g_0, g_1, c, s_1, s_2, k, d_0, r_1, r_2)$.
- `ToppParams.A`, `ToppParams.B`, `ToppParams.C`: upper-bound constants of the invariant box
  $\Omega$.
- `ToppParams.xStar`, `ToppParams.yStar`, `ToppParams.zStar`: coordinates of the interior
  physiological equilibrium $(x^*, y^*, z^*)$.
- `IsAdmissibleParams`: parameter admissibility regime ensuring $\Omega$ is forward invariant.
- `HasTwoFixedPointsParams`: parameter regime ensuring $(x^*, y^*, z^*) \in \Omega$.
- `state`, `nonnegOctant`, `invariantBox`, `invariantSubbox₁`, `invariantSubbox₂`: state vector
  constructor on `Fin 3 → ℝ` and invariant sets $\mathbb{R}_+^3$, $\Omega$, $\Omega_1$,
  $\Omega_2$.
- `toppOp`: discrete-time evolution operator $W : \mathbb{R}^3 \to \mathbb{R}^3$.
- `toppOp_mapsTo_invariantBox`, `toppOp_image_subset_invariantBox`: forward invariance of
  $\Omega$ under $W$ when `IsAdmissibleParams p` holds.
- `fig1Params`, `fig2Params`: concrete parameter configurations from the numerical examples.

## Source correspondence

- Source file: `RB-GIB.tex`.
- Discrete-time evolution operator $W$: Section 1, Eq. (1.2).
- Invariant box $\Omega$ and constants $A, B, C$: Section 2, immediately preceding Lemma 1.
- Admissibility conditions and forward invariance of $\Omega$: Section 2, Eq. (2.1) and
  Lemma 1.
- Two-fixed-point parameter conditions and equilibrium coordinates $(x^*, y^*, z^*)$:
  Proposition 1 item 2, Eq. (2.2), and Eq. (2.4).
- Invariant subboxes $\Omega_1$ and $\Omega_2$: Section 4, immediately preceding Proposition 2.
- Numerical parameter examples: Figure 1 and Figure 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_00323

/-! ### Model parameters and derived constants -/

/-- Positive physiological parameters of the three-dimensional discrete-time Topp model:
- `g₀`: basal glucose infusion rate;
- `g₁`: insulin-independent glucose uptake rate;
- `c`: insulin sensitivity;
- `s₁`: insulin secretory capacity per $\beta$-cell;
- `s₂`: half-saturation square glucose constant in the Hill secretion term;
- `k`: insulin clearance rate;
- `d₀`: $\beta$-cell death rate at zero glucose;
- `r₁`, `r₂`: linear and quadratic glucose-response coefficients for $\beta$-cell mass. -/
structure ToppParams where
  /-- Basal glucose infusion rate $g_0 > 0$. -/
  g₀ : ℝ
  /-- Insulin-independent glucose uptake rate $g_1 > 0$. -/
  g₁ : ℝ
  /-- Insulin sensitivity $c > 0$. -/
  c : ℝ
  /-- Insulin secretory capacity per $\beta$-cell $s_1 > 0$. -/
  s₁ : ℝ
  /-- Square glucose constant $s_2 > 0$ in the Hill secretion function. -/
  s₂ : ℝ
  /-- Insulin clearance rate $k > 0$. -/
  k : ℝ
  /-- $\beta$-cell death rate $d_0 > 0$ at zero glucose. -/
  d₀ : ℝ
  /-- Linear glucose-response coefficient $r_1 > 0$ for $\beta$-cell mass. -/
  r₁ : ℝ
  /-- Quadratic glucose-response coefficient $r_2 > 0$ for $\beta$-cell mass. -/
  r₂ : ℝ
  /-- Positivity of $g_0$. -/
  g₀_pos : 0 < g₀
  /-- Positivity of $g_1$. -/
  g₁_pos : 0 < g₁
  /-- Positivity of $c$. -/
  c_pos : 0 < c
  /-- Positivity of $s_1$. -/
  s₁_pos : 0 < s₁
  /-- Positivity of $s_2$. -/
  s₂_pos : 0 < s₂
  /-- Positivity of $k$. -/
  k_pos : 0 < k
  /-- Positivity of $d_0$. -/
  d₀_pos : 0 < d₀
  /-- Positivity of $r_1$. -/
  r₁_pos : 0 < r₁
  /-- Positivity of $r_2$. -/
  r₂_pos : 0 < r₂

/-- Upper glucose bound $A = (r_1 + \sqrt{r_1^2 + 4 r_2 (1 - d_0)}) / (2 r_2)$ of $\Omega$. -/
@[expose] noncomputable def ToppParams.A (p : ToppParams) : ℝ :=
  (p.r₁ + Real.sqrt (p.r₁ ^ 2 + 4 * p.r₂ * (1 - p.d₀))) / (2 * p.r₂)

/-- Definitional unfolding of `ToppParams.A`. -/
theorem ToppParams.A_def (p : ToppParams) :
    p.A = (p.r₁ + Real.sqrt (p.r₁ ^ 2 + 4 * p.r₂ * (1 - p.d₀))) / (2 * p.r₂) := rfl

/-- Upper insulin bound $B = (1 - g_1) / c$ of $\Omega$. -/
@[expose] noncomputable def ToppParams.B (p : ToppParams) : ℝ :=
  (1 - p.g₁) / p.c

/-- Definitional unfolding of `ToppParams.B`. -/
theorem ToppParams.B_def (p : ToppParams) :
    p.B = (1 - p.g₁) / p.c := rfl

/-- Upper $\beta$-cell mass bound $C = (1 - g_1) k / (s_1 c)$ of $\Omega$. -/
@[expose] noncomputable def ToppParams.C (p : ToppParams) : ℝ :=
  (1 - p.g₁) * p.k / (p.s₁ * p.c)

/-- Definitional unfolding of `ToppParams.C`. -/
theorem ToppParams.C_def (p : ToppParams) :
    p.C = (1 - p.g₁) * p.k / (p.s₁ * p.c) := rfl

/-- Equilibrium glucose level $x^* = r_1 / (2 r_2)$ of the interior fixed point. -/
@[expose] noncomputable def ToppParams.xStar (p : ToppParams) : ℝ :=
  p.r₁ / (2 * p.r₂)

/-- Definitional unfolding of `ToppParams.xStar`. -/
theorem ToppParams.xStar_def (p : ToppParams) :
    p.xStar = p.r₁ / (2 * p.r₂) := rfl

/-- Equilibrium insulin level $y^* = (g_0 - g_1 x^*) / (c x^*)$ of the interior fixed point. -/
@[expose] noncomputable def ToppParams.yStar (p : ToppParams) : ℝ :=
  (p.g₀ - p.g₁ * p.xStar) / (p.c * p.xStar)

/-- Definitional unfolding of `ToppParams.yStar`. -/
theorem ToppParams.yStar_def (p : ToppParams) :
    p.yStar = (p.g₀ - p.g₁ * p.xStar) / (p.c * p.xStar) := rfl

/-- Equilibrium $\beta$-cell mass $z^* = k y^* (s_2 + (x^*)^2) / (s_1 (x^*)^2)$ of the interior
fixed point. -/
@[expose] noncomputable def ToppParams.zStar (p : ToppParams) : ℝ :=
  p.k * p.yStar * (p.s₂ + p.xStar ^ 2) / (p.s₁ * p.xStar ^ 2)

/-- Definitional unfolding of `ToppParams.zStar`. -/
theorem ToppParams.zStar_def (p : ToppParams) :
    p.zStar = p.k * p.yStar * (p.s₂ + p.xStar ^ 2) / (p.s₁ * p.xStar ^ 2) := rfl

/-! ### Parameter regimes -/

/-- Parameter admissibility condition ensuring that the compact box $\Omega$ is forward invariant
under the discrete-time Topp operator $W$: $g_1 < 1$, $k \le 1$, $d_0 \le 1$, $g_0 / g_1 \le A$,
and $r_1^2 \le 4 r_2 d_0$. -/
@[expose] def IsAdmissibleParams (p : ToppParams) : Prop :=
  p.g₁ < 1 ∧ p.k ≤ 1 ∧ p.d₀ ≤ 1 ∧ p.g₀ / p.g₁ ≤ p.A ∧ p.r₁ ^ 2 ≤ 4 * p.r₂ * p.d₀

/-- Characterization of `IsAdmissibleParams`. -/
theorem isAdmissibleParams_iff (p : ToppParams) :
    IsAdmissibleParams p ↔
      p.g₁ < 1 ∧ p.k ≤ 1 ∧ p.d₀ ≤ 1 ∧ p.g₀ / p.g₁ ≤ p.A ∧
        p.r₁ ^ 2 ≤ 4 * p.r₂ * p.d₀ := by rfl

/-- Parameter regime in which the discrete-time Topp operator admits a second fixed point
$(x^*, y^*, z^*) \in \Omega$ alongside $(g_0 / g_1, 0, 0)$: $r_1^2 = 4 r_2 d_0$,
$g_1 r_1 / (2 r_2) < g_0 < r_1 / (2 r_2)$, and
$s_2 r_2 (2 r_2 g_0 - g_1 r_1) \le d_0 (r_1 - 2 r_2 g_0)$. -/
@[expose] def HasTwoFixedPointsParams (p : ToppParams) : Prop :=
  p.r₁ ^ 2 = 4 * p.r₂ * p.d₀ ∧
    p.g₁ * p.r₁ / (2 * p.r₂) < p.g₀ ∧
    p.g₀ < p.r₁ / (2 * p.r₂) ∧
    p.s₂ * p.r₂ * (2 * p.r₂ * p.g₀ - p.g₁ * p.r₁) ≤ p.d₀ * (p.r₁ - 2 * p.r₂ * p.g₀)

/-- Characterization of `HasTwoFixedPointsParams`. -/
theorem hasTwoFixedPointsParams_iff (p : ToppParams) :
    HasTwoFixedPointsParams p ↔
      p.r₁ ^ 2 = 4 * p.r₂ * p.d₀ ∧
        p.g₁ * p.r₁ / (2 * p.r₂) < p.g₀ ∧
        p.g₀ < p.r₁ / (2 * p.r₂) ∧
        p.s₂ * p.r₂ * (2 * p.r₂ * p.g₀ - p.g₁ * p.r₁) ≤
          p.d₀ * (p.r₁ - 2 * p.r₂ * p.g₀) := by rfl

/-- Equivalent division form of `HasTwoFixedPointsParams` expressing the upper bound on $s_2$
explicitly. -/
theorem hasTwoFixedPointsParams_iff_div (p : ToppParams) :
    HasTwoFixedPointsParams p ↔
      p.r₁ ^ 2 = 4 * p.r₂ * p.d₀ ∧
        p.g₁ * p.r₁ / (2 * p.r₂) < p.g₀ ∧
        p.g₀ < p.r₁ / (2 * p.r₂) ∧
        p.s₂ ≤ p.d₀ * (p.r₁ - 2 * p.r₂ * p.g₀) / (p.r₂ * (2 * p.r₂ * p.g₀ - p.g₁ * p.r₁)) := by
  have hr₂ : 0 < p.r₂ := p.r₂_pos
  refine ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, ?_⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, ?_⟩⟩
  · have hpos1 : 0 < 2 * p.r₂ * p.g₀ - p.g₁ * p.r₁ := by
      have h2' : p.g₁ * p.r₁ < p.g₀ * (2 * p.r₂) := (div_lt_iff₀ (by positivity)).mp h2
      linarith
    have hdenom : 0 < p.r₂ * (2 * p.r₂ * p.g₀ - p.g₁ * p.r₁) := mul_pos hr₂ hpos1
    rw [le_div_iff₀ hdenom]
    linarith [mul_assoc p.s₂ p.r₂ (2 * p.r₂ * p.g₀ - p.g₁ * p.r₁)]
  · have hpos1 : 0 < 2 * p.r₂ * p.g₀ - p.g₁ * p.r₁ := by
      have h2' : p.g₁ * p.r₁ < p.g₀ * (2 * p.r₂) := (div_lt_iff₀ (by positivity)).mp h2
      linarith
    have hdenom : 0 < p.r₂ * (2 * p.r₂ * p.g₀ - p.g₁ * p.r₁) := mul_pos hr₂ hpos1
    have h4' := (le_div_iff₀ hdenom).mp h4
    linarith [mul_assoc p.s₂ p.r₂ (2 * p.r₂ * p.g₀ - p.g₁ * p.r₁)]

/-! ### State space and invariant regions -/

/-- Construct a three-dimensional state vector $(x, y, z) \in \mathbb{R}^3$ as a function on
`Fin 3`. -/
@[expose] def state (x y z : ℝ) : Fin 3 → ℝ :=
  ![x, y, z]

/-- First coordinate (glucose $x$) of `state x y z`. -/
@[simp] theorem state_zero (x y z : ℝ) : state x y z 0 = x := rfl

/-- Second coordinate (insulin $y$) of `state x y z`. -/
@[simp] theorem state_one (x y z : ℝ) : state x y z 1 = y := rfl

/-- Third coordinate ($\beta$-cell mass $z$) of `state x y z`. -/
@[simp] theorem state_two (x y z : ℝ) : state x y z 2 = z := rfl

/-- Extensionality for state vectors in `Fin 3 → ℝ`. -/
theorem state_ext {u v : Fin 3 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by
  funext i
  fin_cases i <;> assumption

/-- Every vector in `Fin 3 → ℝ` is equal to `state (u 0) (u 1) (u 2)`. -/
theorem eq_state (u : Fin 3 → ℝ) : u = state (u 0) (u 1) (u 2) :=
  state_ext rfl rfl rfl

/-- Nonnegative octant $\mathbb{R}_+^3 = \{(x, y, z) \in \mathbb{R}^3 : x \ge 0, y \ge 0,
z \ge 0\}$. -/
@[expose] def nonnegOctant : Set (Fin 3 → ℝ) :=
  {u | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2}

/-- Membership characterization for `nonnegOctant`. -/
@[simp] theorem mem_nonnegOctant_iff (u : Fin 3 → ℝ) :
    u ∈ nonnegOctant ↔ 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2 :=
  Iff.rfl

/-- Compact invariant box $\Omega = \{(x, y, z) \in \mathbb{R}_+^3 : g_0 \le x \le A,
0 \le y \le B, 0 \le z \le C\}$. -/
@[expose] def invariantBox (p : ToppParams) : Set (Fin 3 → ℝ) :=
  {u | p.g₀ ≤ u 0 ∧ u 0 ≤ p.A ∧ 0 ≤ u 1 ∧ u 1 ≤ p.B ∧ 0 ≤ u 2 ∧ u 2 ≤ p.C}

/-- Membership characterization for `invariantBox`. -/
@[simp] theorem mem_invariantBox_iff (p : ToppParams) (u : Fin 3 → ℝ) :
    u ∈ invariantBox p ↔
      p.g₀ ≤ u 0 ∧ u 0 ≤ p.A ∧ 0 ≤ u 1 ∧ u 1 ≤ p.B ∧ 0 ≤ u 2 ∧ u 2 ≤ p.C := by rfl

/-- Invariant subbox $\Omega_1 = \{(x, y, z) \in \Omega : x \le g_0 / g_1\}$. -/
@[expose] def invariantSubbox₁ (p : ToppParams) : Set (Fin 3 → ℝ) :=
  {u ∈ invariantBox p | u 0 ≤ p.g₀ / p.g₁}

/-- Membership characterization for `invariantSubbox₁`. -/
@[simp] theorem mem_invariantSubbox₁_iff (p : ToppParams) (u : Fin 3 → ℝ) :
    u ∈ invariantSubbox₁ p ↔ u ∈ invariantBox p ∧ u 0 ≤ p.g₀ / p.g₁ := by rfl

/-- Invariant subbox $\Omega_2 = \{(x, y, z) \in \Omega_1 : z < z^*\}$. -/
@[expose] def invariantSubbox₂ (p : ToppParams) : Set (Fin 3 → ℝ) :=
  {u ∈ invariantSubbox₁ p | u 2 < p.zStar}

/-- Membership characterization for `invariantSubbox₂`. -/
@[simp] theorem mem_invariantSubbox₂_iff (p : ToppParams) (u : Fin 3 → ℝ) :
    u ∈ invariantSubbox₂ p ↔ u ∈ invariantSubbox₁ p ∧ u 2 < p.zStar := by rfl

/-! ### Discrete-time evolution operator -/

/-- Discrete-time evolution operator $W : \mathbb{R}^3 \to \mathbb{R}^3$ associated with the
three-dimensional Topp model:
- $x' = g_0 - g_1 x - c x y + x$,
- $y' = \frac{s_1 x^2}{s_2 + x^2} z - k y + y$,
- $z' = (-d_0 + r_1 x - r_2 x^2) z + z$. -/
@[expose] noncomputable def toppOp (p : ToppParams) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  state
    (p.g₀ - p.g₁ * u 0 - p.c * u 0 * u 1 + u 0)
    (p.s₁ * (u 0) ^ 2 / (p.s₂ + (u 0) ^ 2) * u 2 - p.k * u 1 + u 1)
    ((-p.d₀ + p.r₁ * u 0 - p.r₂ * (u 0) ^ 2) * u 2 + u 2)

/-- First coordinate of `toppOp p u`. -/
@[simp] theorem toppOp_zero (p : ToppParams) (u : Fin 3 → ℝ) :
    toppOp p u 0 = p.g₀ - p.g₁ * u 0 - p.c * u 0 * u 1 + u 0 := rfl

/-- Second coordinate of `toppOp p u`. -/
@[simp] theorem toppOp_one (p : ToppParams) (u : Fin 3 → ℝ) :
    toppOp p u 1 = p.s₁ * (u 0) ^ 2 / (p.s₂ + (u 0) ^ 2) * u 2 - p.k * u 1 + u 1 := rfl

/-- Third coordinate of `toppOp p u`. -/
@[simp] theorem toppOp_two (p : ToppParams) (u : Fin 3 → ℝ) :
    toppOp p u 2 = (-p.d₀ + p.r₁ * u 0 - p.r₂ * (u 0) ^ 2) * u 2 + u 2 := rfl

/-- Definitional unfolding of `toppOp`. -/
theorem toppOp_def (p : ToppParams) (u : Fin 3 → ℝ) :
    toppOp p u =
      state
        (p.g₀ - p.g₁ * u 0 - p.c * u 0 * u 1 + u 0)
        (p.s₁ * (u 0) ^ 2 / (p.s₂ + (u 0) ^ 2) * u 2 - p.k * u 1 + u 1)
        ((-p.d₀ + p.r₁ * u 0 - p.r₂ * (u 0) ^ 2) * u 2 + u 2) := rfl

/-! ### Helper bounds and forward invariance of the box -/

/-- Positivity of the upper glucose bound $A$. -/
theorem ToppParams.A_pos (p : ToppParams) : 0 < p.A := by
  rw [ToppParams.A_def]
  have hr₁ : 0 < p.r₁ := p.r₁_pos
  have hr₂ : 0 < p.r₂ := p.r₂_pos
  have hsqrt : 0 ≤ Real.sqrt (p.r₁ ^ 2 + 4 * p.r₂ * (1 - p.d₀)) := Real.sqrt_nonneg _
  positivity

/-- Positivity of the equilibrium glucose coordinate $x^* = r_1 / (2 r_2)$. -/
theorem ToppParams.xStar_pos (p : ToppParams) : 0 < p.xStar := by
  rw [ToppParams.xStar_def]
  have hr₁ : 0 < p.r₁ := p.r₁_pos
  have hr₂ : 0 < p.r₂ := p.r₂_pos
  positivity

/-- Positivity of the upper insulin bound $B = (1 - g_1) / c$ under admissible parameters. -/
theorem ToppParams.B_pos (p : ToppParams) (hp : IsAdmissibleParams p) : 0 < p.B := by
  rw [ToppParams.B_def]
  have hg₁ : 0 < 1 - p.g₁ := sub_pos.mpr hp.1
  have hc : 0 < p.c := p.c_pos
  positivity

/-- Positivity of the upper $\beta$-cell mass bound $C = (1 - g_1) k / (s_1 c)$ under admissible
parameters. -/
theorem ToppParams.C_pos (p : ToppParams) (hp : IsAdmissibleParams p) : 0 < p.C := by
  rw [ToppParams.C_def]
  have hg₁ : 0 < 1 - p.g₁ := sub_pos.mpr hp.1
  have hk : 0 < p.k := p.k_pos
  have hs₁ : 0 < p.s₁ := p.s₁_pos
  have hc : 0 < p.c := p.c_pos
  positivity

/-- Positivity of the equilibrium insulin coordinate $y^*$ under the two-fixed-point regime. -/
theorem ToppParams.yStar_pos (p : ToppParams) (hp : HasTwoFixedPointsParams p) : 0 < p.yStar := by
  rw [ToppParams.yStar_def, ToppParams.xStar_def]
  have hr₁ : 0 < p.r₁ := p.r₁_pos
  have hr₂ : 0 < p.r₂ := p.r₂_pos
  have hc : 0 < p.c := p.c_pos
  have hnum : 0 < p.g₀ - p.g₁ * (p.r₁ / (2 * p.r₂)) := by
    have h := hp.2.1
    rw [mul_div_assoc] at h
    linarith
  positivity

/-- Positivity of the equilibrium $\beta$-cell mass coordinate $z^*$ under the two-fixed-point
regime. -/
theorem ToppParams.zStar_pos (p : ToppParams) (hp : HasTwoFixedPointsParams p) : 0 < p.zStar := by
  rw [ToppParams.zStar_def]
  have hk : 0 < p.k := p.k_pos
  have hy : 0 < p.yStar := p.yStar_pos hp
  have hs₂ : 0 < p.s₂ := p.s₂_pos
  have hs₁ : 0 < p.s₁ := p.s₁_pos
  have hx : 0 < p.xStar := p.xStar_pos
  positivity

/-- Nonnegativity of the quadratic $\beta$-cell growth factor $1 - d_0 + r_1 x - r_2 x^2$ on
$[0, A]$ whenever $d_0 \le 1$. -/
theorem quadFactor_nonneg_of_mem_Icc (p : ToppParams) (hd₀ : p.d₀ ≤ 1) {x : ℝ}
    (hx : x ∈ Set.Icc 0 p.A) :
    0 ≤ 1 - p.d₀ + p.r₁ * x - p.r₂ * x ^ 2 := by
  have hr₁ : 0 < p.r₁ := p.r₁_pos
  have hr₂ : 0 < p.r₂ := p.r₂_pos
  set D : ℝ := p.r₁ ^ 2 + 4 * p.r₂ * (1 - p.d₀)
  have hD_ge : p.r₁ ^ 2 ≤ D := by
    dsimp [D]
    nlinarith
  have hD_nonneg : 0 ≤ D := le_trans (sq_nonneg p.r₁) hD_ge
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_nonneg
  have hA_def : p.A = (p.r₁ + Real.sqrt D) / (2 * p.r₂) := ToppParams.A_def p
  have hA_eq : 2 * p.r₂ * p.A - p.r₁ = Real.sqrt D := by
    rw [hA_def]
    field_simp
    ring
  have hroot : 1 - p.d₀ + p.r₁ * p.A - p.r₂ * p.A ^ 2 = 0 := by
    have hsq' : (2 * p.r₂ * p.A - p.r₁) ^ 2 = p.r₁ ^ 2 + 4 * p.r₂ * (1 - p.d₀) := by
      rw [hA_eq, hsq]
    have h4r₂ : 4 * p.r₂ ≠ 0 := by positivity
    apply mul_left_cancel₀ h4r₂
    linarith [show 4 * p.r₂ * (1 - p.d₀ + p.r₁ * p.A - p.r₂ * p.A ^ 2) =
        p.r₁ ^ 2 + 4 * p.r₂ * (1 - p.d₀) - (2 * p.r₂ * p.A - p.r₁) ^ 2 by ring]
  have hsqrt_ge : p.r₁ ≤ Real.sqrt D := by
    calc
      p.r₁ = Real.sqrt (p.r₁ ^ 2) := (Real.sqrt_sq (le_of_lt hr₁)).symm
      _ ≤ Real.sqrt D := Real.sqrt_le_sqrt hD_ge
  have hlin : 0 ≤ p.r₂ * (p.A + x) - p.r₁ := by
    have hx0 : 0 ≤ x := hx.1
    nlinarith
  have hxA : 0 ≤ p.A - x := sub_nonneg.mpr hx.2
  have hprod : 0 ≤ (p.A - x) * (p.r₂ * (p.A + x) - p.r₁) := mul_nonneg hxA hlin
  linarith [show 1 - p.d₀ + p.r₁ * x - p.r₂ * x ^ 2 =
      (1 - p.d₀ + p.r₁ * p.A - p.r₂ * p.A ^ 2) + (p.A - x) * (p.r₂ * (p.A + x) - p.r₁) by ring]

/-- Upper bound $1 - d_0 + r_1 x - r_2 x^2 \le 1$ under admissible parameters
($r_1^2 \le 4 r_2 d_0$). -/
theorem quadFactor_le_one (p : ToppParams) (hp : IsAdmissibleParams p) (x : ℝ) :
    1 - p.d₀ + p.r₁ * x - p.r₂ * x ^ 2 ≤ 1 := by
  have hr₂ : 0 < p.r₂ := p.r₂_pos
  have hdisc : p.r₁ ^ 2 ≤ 4 * p.r₂ * p.d₀ := hp.2.2.2.2
  have hsq : 0 ≤ p.r₂ * (x - p.r₁ / (2 * p.r₂)) ^ 2 :=
    mul_nonneg (le_of_lt hr₂) (sq_nonneg _)
  have hid :
      4 * p.r₂ * (1 - (1 - p.d₀ + p.r₁ * x - p.r₂ * x ^ 2)) =
        4 * p.r₂ * (p.r₂ * (x - p.r₁ / (2 * p.r₂)) ^ 2) + (4 * p.r₂ * p.d₀ - p.r₁ ^ 2) := by
    field_simp
    ring
  nlinarith

/-- The compact box $\Omega$ lies inside the nonnegative octant $\mathbb{R}_+^3$. -/
theorem invariantBox_subset_nonnegOctant (p : ToppParams) :
    invariantBox p ⊆ nonnegOctant := by
  intro u hu
  rcases hu with ⟨hx0, _, hy0, _, hz0, _⟩
  exact ⟨le_trans (le_of_lt p.g₀_pos) hx0, hy0, hz0⟩

/-- Under admissible parameters, the compact box $\Omega$ is nonempty (containing $(g_0, 0, 0)$). -/
theorem invariantBox_nonempty (p : ToppParams) (hp : IsAdmissibleParams p) :
    (invariantBox p).Nonempty := by
  refine ⟨state p.g₀ 0 0, ?_⟩
  simp only [mem_invariantBox_iff, state_zero, state_one, state_two]
  have hg₀ : 0 < p.g₀ := p.g₀_pos
  have hg₁ : 0 < p.g₁ := p.g₁_pos
  have hg₁_lt : p.g₁ < 1 := hp.1
  have hg₀_le : p.g₀ ≤ p.A := by
    have h1 : p.g₀ ≤ p.g₀ / p.g₁ := (le_div_iff₀ hg₁).mpr (by nlinarith)
    exact le_trans h1 hp.2.2.2.1
  exact ⟨le_rfl, hg₀_le, le_rfl, le_of_lt (p.B_pos hp), le_rfl, le_of_lt (p.C_pos hp)⟩

/-- Inclusion $\Omega_1 \subseteq \Omega$. -/
theorem invariantSubbox₁_subset_invariantBox (p : ToppParams) :
    invariantSubbox₁ p ⊆ invariantBox p := by
  intro u hu
  exact ((mem_invariantSubbox₁_iff p u).mp hu).1

/-- Inclusion $\Omega_2 \subseteq \Omega_1$. -/
theorem invariantSubbox₂_subset_invariantSubbox₁ (p : ToppParams) :
    invariantSubbox₂ p ⊆ invariantSubbox₁ p := by
  intro u hu
  exact ((mem_invariantSubbox₂_iff p u).mp hu).1

/-- Forward invariance of the compact box $\Omega$ under the discrete-time Topp operator $W$
whenever the parameters satisfy `IsAdmissibleParams p`. -/
theorem toppOp_mapsTo_invariantBox (p : ToppParams) (hp : IsAdmissibleParams p) :
    Set.MapsTo (toppOp p) (invariantBox p) (invariantBox p) := by
  intro u hu
  rcases hu with ⟨hx0, hxA, hy0, hyB, hz0, hzC⟩
  rcases hp with ⟨hg₁_lt, hk_le, hd₀_le, hratio, hdisc⟩
  have hg₀_pos : 0 < p.g₀ := p.g₀_pos
  have hg₁_pos : 0 < p.g₁ := p.g₁_pos
  have hc_pos : 0 < p.c := p.c_pos
  have hs₁_pos : 0 < p.s₁ := p.s₁_pos
  have hs₂_pos : 0 < p.s₂ := p.s₂_pos
  have hk_pos : 0 < p.k := p.k_pos
  have hx_nonneg : 0 ≤ u 0 := le_trans (le_of_lt hg₀_pos) hx0
  simp only [mem_invariantBox_iff, toppOp_zero, toppOp_one, toppOp_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcy : p.c * u 1 ≤ 1 - p.g₁ := by
      have hyB' : u 1 ≤ (1 - p.g₁) / p.c := hyB
      exact (le_div_iff₀' hc_pos).mp hyB'
    have hprod : 0 ≤ u 0 * (1 - p.g₁ - p.c * u 1) := mul_nonneg hx_nonneg (sub_nonneg.mpr hcy)
    linarith [show p.g₀ - p.g₁ * u 0 - p.c * u 0 * u 1 + u 0 =
        p.g₀ + u 0 * (1 - p.g₁ - p.c * u 1) by ring]
  · have hg₀A : p.g₀ ≤ p.g₁ * p.A := (div_le_iff₀' hg₁_pos).mp hratio
    have hcxy : 0 ≤ p.c * u 0 * u 1 := by positivity
    have hxA' : (1 - p.g₁) * u 0 ≤ (1 - p.g₁) * p.A :=
      mul_le_mul_of_nonneg_left hxA (sub_nonneg.mpr (le_of_lt hg₁_lt))
    linarith
  · have hterm1 : 0 ≤ p.s₁ * (u 0) ^ 2 / (p.s₂ + (u 0) ^ 2) * u 2 := by positivity
    have hterm2 : 0 ≤ (1 - p.k) * u 1 := mul_nonneg (sub_nonneg.mpr hk_le) hy0
    linarith
  · have hdenom_pos : 0 < p.s₂ + (u 0) ^ 2 := by positivity
    have hhill_le : p.s₁ * (u 0) ^ 2 / (p.s₂ + (u 0) ^ 2) ≤ p.s₁ := by
      rw [div_le_iff₀ hdenom_pos]
      nlinarith
    have hterm1 : p.s₁ * (u 0) ^ 2 / (p.s₂ + (u 0) ^ 2) * u 2 ≤ p.s₁ * p.C := by
      calc
        p.s₁ * (u 0) ^ 2 / (p.s₂ + (u 0) ^ 2) * u 2
            ≤ p.s₁ * u 2 := mul_le_mul_of_nonneg_right hhill_le hz0
        _ ≤ p.s₁ * p.C := mul_le_mul_of_nonneg_left hzC (le_of_lt hs₁_pos)
    have hs₁C : p.s₁ * p.C = p.k * p.B := by
      rw [ToppParams.C_def, ToppParams.B_def]
      field_simp
    have hterm2 : (1 - p.k) * u 1 ≤ (1 - p.k) * p.B :=
      mul_le_mul_of_nonneg_left hyB (sub_nonneg.mpr hk_le)
    linarith
  · have hfac : 0 ≤ 1 - p.d₀ + p.r₁ * u 0 - p.r₂ * (u 0) ^ 2 :=
      quadFactor_nonneg_of_mem_Icc p hd₀_le ⟨hx_nonneg, hxA⟩
    have hprod : 0 ≤ (1 - p.d₀ + p.r₁ * u 0 - p.r₂ * (u 0) ^ 2) * u 2 := mul_nonneg hfac hz0
    linarith [show (-p.d₀ + p.r₁ * u 0 - p.r₂ * (u 0) ^ 2) * u 2 + u 2 =
        (1 - p.d₀ + p.r₁ * u 0 - p.r₂ * (u 0) ^ 2) * u 2 by ring]
  · have hfac : 1 - p.d₀ + p.r₁ * u 0 - p.r₂ * (u 0) ^ 2 ≤ 1 :=
      quadFactor_le_one p ⟨hg₁_lt, hk_le, hd₀_le, hratio, hdisc⟩ (u 0)
    have hprod : (1 - p.d₀ + p.r₁ * u 0 - p.r₂ * (u 0) ^ 2) * u 2 ≤ 1 * u 2 :=
      mul_le_mul_of_nonneg_right hfac hz0
    linarith [show (-p.d₀ + p.r₁ * u 0 - p.r₂ * (u 0) ^ 2) * u 2 + u 2 =
        (1 - p.d₀ + p.r₁ * u 0 - p.r₂ * (u 0) ^ 2) * u 2 by ring]

/-- Image formulation of forward invariance: $W(\Omega) \subseteq \Omega$ under admissible
parameters. -/
theorem toppOp_image_subset_invariantBox (p : ToppParams) (hp : IsAdmissibleParams p) :
    toppOp p '' invariantBox p ⊆ invariantBox p :=
  Set.mapsTo_iff_image_subset.mp (toppOp_mapsTo_invariantBox p hp)

/-! ### Numerical parameter witnesses -/

/-- Parameter configuration for the unique-fixed-point regime ($r_1^2 < 4 r_2 d_0$):
$g_0 = 0.1$, $g_1 = 0.15$, $c = 0.6$, $s_1 = 1$, $s_2 = 0.2$, $k = 0.1$, $d_0 = 0.4$,
$r_1 = r_2 = 1$. -/
@[expose] noncomputable def fig1Params : ToppParams where
  g₀ := 1 / 10
  g₁ := 3 / 20
  c := 3 / 5
  s₁ := 1
  s₂ := 1 / 5
  k := 1 / 10
  d₀ := 2 / 5
  r₁ := 1
  r₂ := 1
  g₀_pos := by norm_num
  g₁_pos := by norm_num
  c_pos := by norm_num
  s₁_pos := by norm_num
  s₂_pos := by norm_num
  k_pos := by norm_num
  d₀_pos := by norm_num
  r₁_pos := by norm_num
  r₂_pos := by norm_num

/-- `fig1Params` satisfies the admissibility conditions `IsAdmissibleParams`. -/
theorem fig1Params_isAdmissible : IsAdmissibleParams fig1Params := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [fig1Params]
  · norm_num [fig1Params]
  · norm_num [fig1Params]
  · rw [ToppParams.A_def]
    have hsqrt : (1 / 3 : ℝ) ≤ Real.sqrt (1 ^ 2 + 4 * 1 * (1 - 2 / 5)) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    dsimp [fig1Params]
    linarith
  · norm_num [fig1Params]

/-- `fig1Params` lies in the strict-discriminant regime $r_1^2 < 4 r_2 d_0$. -/
theorem fig1Params_disc_lt :
    fig1Params.r₁ ^ 2 < 4 * fig1Params.r₂ * fig1Params.d₀ := by
  norm_num [fig1Params]

/-- Parameter configuration for the two-fixed-point regime ($r_1^2 = 4 r_2 d_0$):
$g_0 = 0.1$, $g_1 = 0.15$, $c = 0.6$, $s_1 = 1$, $s_2 = 0.2$, $k = 0.1$, $d_0 = 0.25$,
$r_1 = r_2 = 1$. -/
@[expose] noncomputable def fig2Params : ToppParams where
  g₀ := 1 / 10
  g₁ := 3 / 20
  c := 3 / 5
  s₁ := 1
  s₂ := 1 / 5
  k := 1 / 10
  d₀ := 1 / 4
  r₁ := 1
  r₂ := 1
  g₀_pos := by norm_num
  g₁_pos := by norm_num
  c_pos := by norm_num
  s₁_pos := by norm_num
  s₂_pos := by norm_num
  k_pos := by norm_num
  d₀_pos := by norm_num
  r₁_pos := by norm_num
  r₂_pos := by norm_num

/-- `fig2Params` satisfies the admissibility conditions `IsAdmissibleParams`. -/
theorem fig2Params_isAdmissible : IsAdmissibleParams fig2Params := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [fig2Params]
  · norm_num [fig2Params]
  · norm_num [fig2Params]
  · rw [ToppParams.A_def]
    have hsqrt : (1 / 3 : ℝ) ≤ Real.sqrt (1 ^ 2 + 4 * 1 * (1 - 1 / 4)) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    dsimp [fig2Params]
    linarith
  · norm_num [fig2Params]

/-- `fig2Params` satisfies the two-fixed-point parameter regime `HasTwoFixedPointsParams`. -/
theorem fig2Params_hasTwoFixedPoints : HasTwoFixedPointsParams fig2Params := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [fig2Params]

/-- Exact value $x^* = 1/2$ for `fig2Params`. -/
theorem fig2Params_xStar : fig2Params.xStar = 1 / 2 := by
  norm_num [ToppParams.xStar, fig2Params]

/-- Exact value $y^* = 1/12$ for `fig2Params`. -/
theorem fig2Params_yStar : fig2Params.yStar = 1 / 12 := by
  norm_num [ToppParams.yStar, ToppParams.xStar, fig2Params]

/-- Exact value $z^* = 3/200$ for `fig2Params`. -/
theorem fig2Params_zStar : fig2Params.zStar = 3 / 200 := by
  norm_num [ToppParams.zStar, ToppParams.yStar, ToppParams.xStar, fig2Params]

end Papers.arxiv_2405_00323

end
