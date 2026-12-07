module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shuvojit Mondal and Nandadulal Bairagi,
"On the stability of fractional order Leslie-Gower type model with non-monotone functional
response of intermediate predator", arXiv:2401.06734 (v2), https://arxiv.org/abs/2401.06734.
Original paper copyright (c) 2024 Shuvojit Mondal and Nandadulal Bairagi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.FractionalStability
public import Papers.arxiv_2401_06734.Defs

import Mathlib.Topology.Order.IntermediateValue

/-!
# Equilibrium Classification, Coexistence Uniqueness, and Linearization Spectra

Classifies all boundary and interior equilibria of the dimensionless fractional-order modified
Leslie–Gower food chain system (`arXiv:2401.06734v2`, Section 3), establishes existence, uniqueness
and multiplicity regimes for planar and interior coexistence equilibria, proves the sharp ecological
upper bound $y^* < \beta / (4 b)$ excluding simultaneous coexistence and global simplex trapping,
and evaluates the explicit $3 \times 3$ Jacobian matrices, characteristic polynomials, eigenvalues,
non-hyperbolicity properties, and $5 \times 5$ Sylvester cubic discriminant identity.

## Main declarations

- `Papers.arxiv_2401_06734.Params.isEquilibrium_iff_coords`, `E₀_mem_nonnegOctant`,
  `isEquilibrium_E₀`, `Params.IsPositive.isEquilibrium_E₀`, `E₁_mem_nonnegOctant`,
  `isEquilibrium_E₁`, `Params.IsPositive.isEquilibrium_E₁`: coordinate equilibrium equations and
  existence of the trivial ($E_0$) and axial ($E_1$) boundary equilibria.
- `not_isEquilibrium_of_x_eq_zero_y_pos`, `isEquilibrium_x_eq_zero_iff_of_ne`,
  `not_isEquilibrium_xz_pos_of_ne`, `isEquilibrium_y_eq_zero_iff_of_ne`,
  `isEquilibrium_one_zero_z_of_eq`: boundary classifications on the $yz$- and $xz$-planes, plus the
  resonant equilibrium line $(1, 0, z)$ at $q = p r$.
- `isEquilibrium_planar_iff`, `planarX_pos`, `planarY_pos`, `E₂_mem_nonnegOctant`,
  `isEquilibrium_E₂`, `eq_E₂_of_isEquilibrium_planar`, `isEquilibrium_planar_iff_eq_E₂`,
  `not_isEquilibrium_planar_of_disc_neg`, `exists_two_planar_equilibria_of_disc_pos`,
  `exists_dimParams_two_planar_equilibria`: planar equilibrium $E_2$ under tangency and complete
  quadratic classification across all three discriminant signs.
- `isInteriorEq_iff_coords`, `DimParams.toParams_ystar_pos_iff`, `interiorCubic_zero_mul_one`,
  `interiorCubic_zero_mul_one_neg`, `exists_xstar_mem_Ioo_of_ystar_lt`, `exists_isInteriorEq`,
  `strictMono_interiorCubic_of_one_third_le`, `isInteriorEq_unique_of_one_third_le`,
  `exists_dimParams_three_interior_equilibria`, `ystar_lt_β_div_four_b_of_isInteriorEq`,
  `not_trapping_cond_of_isInteriorEq`: interior equilibrium characterization, existence, uniqueness
  for $a \ge 1 / 3$, three-equilibrium counterexample for $a = 29 / 100$, and $y^* < \beta / (4 b)$.
- `jacobian_E₀`, `charpoly_jacobian_E₀`, `aeval_zero_charpoly_jacobian_E₀`,
  `aeval_one_charpoly_jacobian_E₀`, `not_isHurwitzStable_jacobian_E₀`, `jacobian_E₁`,
  `charpoly_jacobian_E₁`, `aeval_zero_charpoly_jacobian_E₁`, `not_isHurwitzStable_jacobian_E₁`,
  `jacobian_of_isEquilibrium_planar`, `jacobian_E₂`, `charpoly_jacobian_of_isEquilibrium_planar`,
  `aeval_zero_charpoly_jacobian_planar`, `not_isHurwitzStable_jacobian_of_isEquilibrium_planar`,
  `jacobian_interiorEq`, `charpoly_jacobian_interiorEq`, `sylvesterCubicMatrix`,
  `neg_det_sylvesterMatrix_eq_charDiscriminant`: explicit Jacobians, characteristic polynomials,
  zero-eigenvalue non-hyperbolicity of boundary equilibria, and the $5 \times 5$ Sylvester formula.

## Source correspondence

- Source file: `Paper_6_Arxiv_January_24.tex` (`arXiv:2401.06734v2`).
- Section 3 (`Existence and stability of equilibria`, pp. 6–8):
  - Boundary equilibria $E_0$, $E_1$, $yz$- and $xz$-planes, and `\label{cond}` ($E_2$):
    `isEquilibrium_E₀`, `isEquilibrium_E₁`, `not_isEquilibrium_of_x_eq_zero_y_pos`,
    `not_isEquilibrium_xz_pos_of_ne`, `isEquilibrium_E₂`, `eq_E₂_of_isEquilibrium_planar`,
    `isEquilibrium_planar_iff`.
  - Interior coexistence equilibrium (`\label{Equilibrium relation_1}`–
    `\label{Equilibrium relation_4}`): `isInteriorEq_iff_coords`,
    `DimParams.toParams_ystar_pos_iff`, `interiorCubic_zero_mul_one`,
    `exists_xstar_mem_Ioo_of_ystar_lt`, `exists_isInteriorEq`,
    `strictMono_interiorCubic_of_one_third_le`, `ystar_lt_β_div_four_b_of_isInteriorEq`.
  - Linearization and cubic discriminant:
    `jacobian_E₀`, `jacobian_E₁`, `jacobian_of_isEquilibrium_planar`, `jacobian_E₂`,
    `jacobian_interiorEq`, `charpoly_jacobian_interiorEq`, `sylvesterCubicMatrix`,
    `neg_det_sylvesterMatrix_eq_charDiscriminant`.

## Formalization Notes

- **Resonant equilibrium line on the $xz$-plane (`arXiv:2401.06734v2`, Section 3, p. 6)**:
  Excluding positive top-predator equilibria on the $xz$-plane ($y = 0$, $z > 0$) requires the
  non-resonance condition $q \ne p r$ (which holds in particular whenever $y^* = q / p - r > 0$,
  `not_isEquilibrium_xz_pos_of_ne`). When $q = p r$, every state $(1, 0, z)$ satisfies
  $F_P(1, 0, z) = 0$ (`isEquilibrium_one_zero_z_of_eq`).
- **Planar top-predator-free equilibria beyond tangency (`arXiv:2401.06734v2`, Section 3)**:
  Condition `\label{cond}` ($c / (2 b) < 1$ and $c^2 - 4 a b^2 = 0$) characterizes the tangency
  locus where $E_2 = (\bar{x}, \bar{y}, 0)$ is the unique equilibrium in the open $xy$-quadrant
  (`isEquilibrium_planar_iff_eq_E₂`). When $c^2 - 4 a b^2 > 0$ and
  $(c + \sqrt{c^2 - 4 a b^2}) / (2 b) < 1$, two distinct positive planar equilibria exist in the
  open $xy$-quadrant (`exists_two_planar_equilibria_of_disc_pos`,
  `exists_dimParams_two_planar_equilibria`).
- **Uniqueness vs. multiplicity of the interior equilibrium $E^*$ (`arXiv:2401.06734v2`, Section 3,
  `\label{Equilibrium relation_1}`–`\label{Equilibrium relation_4}`)**:
  The prey cubic $f(x) = x^3 - x^2 + a x + (s y^* - a)$ is strictly increasing on $\mathbb{R}$ when
  $a \ge 1 / 3$ (`strictMono_interiorCubic_of_one_third_le`), ensuring uniqueness of $E^*$
  (`isInteriorEq_unique_of_one_third_le`). For $a < 1 / 3$, however, positive dimensional parameter
  sets with $d_0 = d_1$, $0 < y^* < a / s$, and $c_3 d_3 < v_3$ can admit three distinct positive
  interior equilibria (`exists_dimParams_three_interior_equilibria`, at $a = 29 / 100$ with roots
  $x^* = 1 / 10, 2 / 5, 1 / 2$).
- **Incompatibility of interior coexistence with `\label{cond_1}` (`arXiv:2401.06734v2`, Sections 2
  and 3)**:
  Every interior equilibrium satisfies $y^* < \beta / (4 b)$
  (`ystar_lt_β_div_four_b_of_isInteriorEq`) and hence $q / p = y^* + r < \beta + \beta / (4 b) + r$,
  so the sufficient boundedness inequality $\beta + \beta / (4 b) + r < q / p$
  cannot hold simultaneously with `Params.IsInteriorEq` (`not_trapping_cond_of_isInteriorEq`).
-/

@[expose] public section

open Matrix Polynomial Set

namespace Papers.arxiv_2401_06734

/-! ### 1. Coordinate Equilibrium Equations, `E₀`, `E₁`, and Boundary Planes -/

/-- Componentwise characterization of `Params.IsEquilibrium`. -/
theorem Params.isEquilibrium_iff_coords {P : Params} {u : Fin 3 → ℝ} :
    P.IsEquilibrium u ↔
      u 0 * (1 - u 0) - P.s * u 0 * u 1 / (u 0 ^ 2 + P.a) = 0 ∧
      P.c * u 0 * u 1 / (u 0 ^ 2 + P.a) - P.b * u 1 - u 1 * u 2 / (u 1 + P.d) = 0 ∧
      P.p * u 2 ^ 2 - P.q * u 2 ^ 2 / (u 1 + P.r) = 0 := by
  rw [Params.isEquilibrium_iff]
  refine ⟨fun h ↦
    ⟨by simpa only [Params.vectorField_apply_zero, Pi.zero_apply] using congrFun h 0,
     by simpa only [Params.vectorField_apply_one, Pi.zero_apply] using congrFun h 1,
     by simpa only [Params.vectorField_apply_two, Pi.zero_apply] using congrFun h 2⟩,
    fun ⟨h0, h1, h2⟩ ↦ funext (forall_fin3
      (by simpa only [Params.vectorField_apply_zero, Pi.zero_apply] using h0)
      (by simpa only [Params.vectorField_apply_one, Pi.zero_apply] using h1)
      (by simpa only [Params.vectorField_apply_two, Pi.zero_apply] using h2))⟩

/-- The trivial equilibrium $E_0 = (0, 0, 0)$ belongs to the nonnegative octant. -/
theorem E₀_mem_nonnegOctant : E₀ ∈ nonnegOctant := by
  rw [mem_nonnegOctant_iff, E₀_apply_zero, E₀_apply_one, E₀_apply_two]
  exact ⟨le_rfl, le_rfl, le_rfl⟩

/-- When $a \ne 0$, $d \ne 0$, and $r \ne 0$ (so all denominators of `P.vectorField` at $E_0$ are
nonzero), $E_0 = (0, 0, 0)$ is an equilibrium point. -/
theorem isEquilibrium_E₀ {P : Params} (ha : P.a ≠ 0) (hd : P.d ≠ 0) (hr : P.r ≠ 0) :
    P.IsEquilibrium E₀ := by
  have ha' : (0 : ℝ) ^ 2 + P.a ≠ 0 := by simpa only [ne_eq, zero_pow two_ne_zero, zero_add] using ha
  have hd' : (0 : ℝ) + P.d ≠ 0 := by simpa only [zero_add] using hd
  have hr' : (0 : ℝ) + P.r ≠ 0 := by simpa only [zero_add] using hr
  rw [Params.isEquilibrium_iff_coords, E₀_apply_zero, E₀_apply_one, E₀_apply_two]
  exact ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring⟩

/-- For positive parameters `P`, $E_0 = (0, 0, 0)$ is an equilibrium point. -/
theorem Params.IsPositive.isEquilibrium_E₀ {P : Params} (hP : P.IsPositive) : P.IsEquilibrium E₀ :=
  Papers.arxiv_2401_06734.isEquilibrium_E₀ hP.a_pos.ne' hP.d_pos.ne' hP.r_pos.ne'

/-- The axial predator-free equilibrium $E_1 = (1, 0, 0)$ belongs to the nonnegative octant. -/
theorem E₁_mem_nonnegOctant : E₁ ∈ nonnegOctant := by
  rw [mem_nonnegOctant_iff, E₁_apply_zero, E₁_apply_one, E₁_apply_two]
  exact ⟨zero_le_one, le_rfl, le_rfl⟩

/-- When $1 + a \ne 0$, $d \ne 0$, and $r \ne 0$ (so all denominators of `P.vectorField` at $E_1$
are nonzero), $E_1 = (1, 0, 0)$ is an equilibrium point. -/
theorem isEquilibrium_E₁ {P : Params} (ha : 1 + P.a ≠ 0) (hd : P.d ≠ 0) (hr : P.r ≠ 0) :
    P.IsEquilibrium E₁ := by
  have ha' : (1 : ℝ) ^ 2 + P.a ≠ 0 := by simpa only [one_pow] using ha
  have hd' : (0 : ℝ) + P.d ≠ 0 := by simpa only [zero_add] using hd
  have hr' : (0 : ℝ) + P.r ≠ 0 := by simpa only [zero_add] using hr
  rw [Params.isEquilibrium_iff_coords, E₁_apply_zero, E₁_apply_one, E₁_apply_two]
  exact ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring⟩

/-- For positive parameters `P`, $E_1 = (1, 0, 0)$ is an equilibrium point. -/
theorem Params.IsPositive.isEquilibrium_E₁ {P : Params} (hP : P.IsPositive) : P.IsEquilibrium E₁ :=
  Papers.arxiv_2401_06734.isEquilibrium_E₁ (by linarith [hP.a_pos]) hP.d_pos.ne' hP.r_pos.ne'

/-- The trivial equilibrium $E_0$ and axial equilibrium $E_1$ are distinct. -/
theorem E₀_ne_E₁ : E₀ ≠ E₁ := fun h ↦
  zero_ne_one (by simpa only [E₀_apply_zero, E₁_apply_zero] using congrFun h 0)

/-- In the absence of prey ($u_0 = 0$), any state $u \in \mathbb{R}^3_+$ with positive intermediate
predator density $u_1 > 0$ has strictly negative intermediate-predator growth rate
`P.vectorField u 1 < 0`. -/
theorem vectorField_one_neg_of_x_eq_zero_y_pos {P : Params} (hP : P.IsPositive)
    {u : Fin 3 → ℝ} (hu : u ∈ nonnegOctant) (hx : u 0 = 0) (hy : 0 < u 1) :
    P.vectorField u 1 < 0 := by
  obtain ⟨_, _, hz⟩ := mem_nonnegOctant_iff.mp hu
  rw [Params.vectorField_apply_one, hx]
  have h0 : P.c * 0 * u 1 / (0 ^ 2 + P.a) = 0 := by ring
  have hby : 0 < P.b * u 1 := mul_pos hP.b_pos hy
  have hyd : 0 ≤ u 1 * u 2 / (u 1 + P.d) :=
    div_nonneg (mul_nonneg hy.le hz) (by linarith [hP.d_pos])
  linarith

/-- **No positive-$y$ equilibrium on the $yz$-plane**: for positive parameters `P`, no state
$u \in \mathbb{R}^3_+$ with $u_0 = 0$ and $u_1 > 0$ is an equilibrium. -/
theorem not_isEquilibrium_of_x_eq_zero_y_pos {P : Params} (hP : P.IsPositive)
    {u : Fin 3 → ℝ} (hu : u ∈ nonnegOctant) (hx : u 0 = 0) (hy : 0 < u 1) :
    ¬ P.IsEquilibrium u := fun heq ↦
  (vectorField_one_neg_of_x_eq_zero_y_pos hP hu hx hy).ne
    (by simpa only [Params.isEquilibrium_iff, Pi.zero_apply] using congrFun heq 1)

/-- Positivity of $y^* = q / p - r$ implies the non-resonance inequality $q \ne p r$. -/
theorem q_ne_p_mul_r_of_ystar_pos {P : Params} (hP : P.IsPositive) (hy : 0 < P.ystar) :
    P.q ≠ P.p * P.r := by
  rw [Params.ystar_def, sub_pos, lt_div_iff₀ hP.p_pos] at hy; linarith

/-- **Complete $yz$-plane classification ($q \ne p r$)**: for positive parameters `P` with
$q \ne p r$, the only equilibrium in $\mathbb{R}^3_+$ with $u_0 = 0$ is $E_0 = (0, 0, 0)$. -/
theorem isEquilibrium_x_eq_zero_iff_of_ne {P : Params} (hP : P.IsPositive) (hq : P.q ≠ P.p * P.r)
    {u : Fin 3 → ℝ} : u ∈ nonnegOctant ∧ u 0 = 0 ∧ P.IsEquilibrium u ↔ u = E₀ := by
  refine ⟨?_, fun h ↦ h ▸ ⟨E₀_mem_nonnegOctant, E₀_apply_zero, hP.isEquilibrium_E₀⟩⟩
  rintro ⟨hu, hx, heq⟩
  have hy : u 1 = 0 := by
    rcases (mem_nonnegOctant_iff.mp hu).2.1.eq_or_lt with h0 | hpos
    · exact h0.symm
    · exact absurd heq (not_isEquilibrium_of_x_eq_zero_y_pos hP hu hx hpos)
  have hz_eq := (Params.isEquilibrium_iff_coords.mp heq).2.2; rw [hy, zero_add] at hz_eq
  have hr : P.r ≠ 0 := hP.r_pos.ne'
  have hfac : (P.p * P.r - P.q) * u 2 ^ 2 = 0 := by
    have hclear : (P.p * u 2 ^ 2 - P.q * u 2 ^ 2 / P.r) * P.r = 0 := by rw [hz_eq, zero_mul]
    linear_combination (norm := (field_simp; ring)) hclear
  exact funext (forall_fin3 hx hy
    (sq_eq_zero_iff.mp ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hq.symm))))

/-- Specialization of `isEquilibrium_x_eq_zero_iff_of_ne` when $y^* > 0$. -/
theorem isEquilibrium_x_eq_zero_iff_of_ystar_pos {P : Params} (hP : P.IsPositive)
    (hy : 0 < P.ystar) {u : Fin 3 → ℝ} :
    u ∈ nonnegOctant ∧ u 0 = 0 ∧ P.IsEquilibrium u ↔ u = E₀ :=
  isEquilibrium_x_eq_zero_iff_of_ne hP (q_ne_p_mul_r_of_ystar_pos hP hy)

/-- **No positive-$z$ equilibrium on the $xz$-plane when $q \ne p r$**. -/
theorem not_isEquilibrium_xz_pos_of_ne {P : Params} (hP : P.IsPositive) (hq : P.q ≠ P.p * P.r)
    {u : Fin 3 → ℝ} (hy : u 1 = 0) (hz : 0 < u 2) : ¬ P.IsEquilibrium u := by
  intro heq
  have hz_eq := (Params.isEquilibrium_iff_coords.mp heq).2.2; rw [hy, zero_add] at hz_eq
  have hr : P.r ≠ 0 := hP.r_pos.ne'
  have hfac : (P.p * P.r - P.q) * u 2 ^ 2 = 0 := by
    have hclear : (P.p * u 2 ^ 2 - P.q * u 2 ^ 2 / P.r) * P.r = 0 := by rw [hz_eq, zero_mul]
    linear_combination (norm := (field_simp; ring)) hclear
  exact mul_ne_zero (sub_ne_zero.mpr hq.symm) (pow_ne_zero 2 hz.ne') hfac

/-- Specialization of `not_isEquilibrium_xz_pos_of_ne` when $y^* > 0$. -/
theorem not_isEquilibrium_xz_pos_of_ystar_pos {P : Params} (hP : P.IsPositive)
    (hystar : 0 < P.ystar) {u : Fin 3 → ℝ} (hy : u 1 = 0) (hz : 0 < u 2) : ¬ P.IsEquilibrium u :=
  not_isEquilibrium_xz_pos_of_ne hP (q_ne_p_mul_r_of_ystar_pos hP hystar) hy hz

/-- **Complete $xz$-plane classification ($q \ne p r$)**: equilibria in $\mathbb{R}^3_+$ with
$u_1 = 0$ are precisely $E_0$ and $E_1$. -/
theorem isEquilibrium_y_eq_zero_iff_of_ne {P : Params} (hP : P.IsPositive) (hq : P.q ≠ P.p * P.r)
    {u : Fin 3 → ℝ} : u ∈ nonnegOctant ∧ u 1 = 0 ∧ P.IsEquilibrium u ↔ u = E₀ ∨ u = E₁ := by
  refine ⟨?_, fun h ↦ h.elim (fun h0 ↦ h0 ▸ ⟨E₀_mem_nonnegOctant, E₀_apply_one,
      hP.isEquilibrium_E₀⟩) (fun h1 ↦ h1 ▸ ⟨E₁_mem_nonnegOctant, E₁_apply_one,
      hP.isEquilibrium_E₁⟩)⟩
  rintro ⟨hu, hy, heq⟩
  have hz : u 2 = 0 := by
    rcases (mem_nonnegOctant_iff.mp hu).2.2.eq_or_lt with h0 | hpos
    · exact h0.symm
    · exact absurd heq (not_isEquilibrium_xz_pos_of_ne hP hq hy hpos)
  have hx_eq := (Params.isEquilibrium_iff_coords.mp heq).1
  rw [hy, mul_zero, zero_div, sub_zero, mul_eq_zero] at hx_eq
  exact hx_eq.elim (fun hx0 ↦ Or.inl (funext (forall_fin3 hx0 hy hz)))
    (fun hx1 ↦ Or.inr (funext (forall_fin3 (by rw [E₁_apply_zero]; linarith) hy hz)))

/-- Specialization of `isEquilibrium_y_eq_zero_iff_of_ne` when $y^* > 0$. -/
theorem isEquilibrium_y_eq_zero_iff_of_ystar_pos {P : Params} (hP : P.IsPositive)
    (hystar : 0 < P.ystar) {u : Fin 3 → ℝ} :
    u ∈ nonnegOctant ∧ u 1 = 0 ∧ P.IsEquilibrium u ↔ u = E₀ ∨ u = E₁ :=
  isEquilibrium_y_eq_zero_iff_of_ne hP (q_ne_p_mul_r_of_ystar_pos hP hystar)

/-- **Resonant line of equilibria on the $xz$-plane**: when $q = p r$, every point $(1, 0, z)$ is
an equilibrium of `P.vectorField`. -/
theorem isEquilibrium_one_zero_z_of_eq {P : Params} (hP : P.IsPositive) (hq : P.q = P.p * P.r)
    (z : ℝ) : P.IsEquilibrium ![1, 0, z] := by
  have ha : 1 + P.a ≠ 0 := by positivity [hP.a_pos]
  have hd : P.d ≠ 0 := hP.d_pos.ne'; have hr : P.r ≠ 0 := hP.r_pos.ne'
  rw [Params.isEquilibrium_iff_coords]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, zero_add, hq]
  exact ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring⟩

/-! ### 2. Planar Equilibrium $E_2 = (\bar{x}, \bar{y}, 0)$ and Quadratic Classification -/

/-- **Complete planar quadratic equilibrium characterization**: for positive parameters `P` and any
state $u$ in the open $xy$-quadrant ($u_0 > 0$, $u_1 > 0$, $u_2 = 0$), `P.IsEquilibrium u` holds if
and only if $u_0 < 1$, $b u_0^2 - c u_0 + a b = 0$, and
$u_1 = \frac{1}{s} (1 - u_0) (a + u_0^2)$. -/
theorem isEquilibrium_planar_iff {P : Params} (hP : P.IsPositive) {u : Fin 3 → ℝ}
    (hx : 0 < u 0) (hy : 0 < u 1) (hz : u 2 = 0) :
    P.IsEquilibrium u ↔
      u 0 < 1 ∧ P.b * u 0 ^ 2 - P.c * u 0 + P.a * P.b = 0 ∧
        u 1 = (1 / P.s) * (1 - u 0) * (P.a + u 0 ^ 2) := by
  have ha_ne : u 0 ^ 2 + P.a ≠ 0 := by positivity [hP.a_pos]
  have hs_ne : P.s ≠ 0 := hP.s_pos.ne'
  have hyd_ne : u 1 + P.d ≠ 0 := by positivity [hP.d_pos]
  have hyr_ne : u 1 + P.r ≠ 0 := by positivity [hP.r_pos]
  rw [Params.isEquilibrium_iff_coords, hz]
  constructor
  · rintro ⟨heq0, heq1, _⟩
    have hsy : P.s * u 1 = (1 - u 0) * (P.a + u 0 ^ 2) := by
      have hmul : (u 0 * (1 - u 0) - P.s * u 0 * u 1 / (u 0 ^ 2 + P.a)) * (u 0 ^ 2 + P.a) = 0 := by
        rw [heq0, zero_mul]
      have hprod : u 0 * ((1 - u 0) * (P.a + u 0 ^ 2) - P.s * u 1) = 0 := by
        linear_combination (norm := (field_simp; ring)) hmul
      linarith [(mul_eq_zero.mp hprod).resolve_left hx.ne']
    have hu1 : u 1 = (1 / P.s) * (1 - u 0) * (P.a + u 0 ^ 2) := by
      calc u 1 = (1 / P.s) * (P.s * u 1) := by field_simp
        _ = (1 / P.s) * (1 - u 0) * (P.a + u 0 ^ 2) := by rw [hsy]; ring
    have hx_lt : u 0 < 1 := by
      have hpos : 0 < (1 - u 0) * (P.a + u 0 ^ 2) := by rw [← hsy]; positivity [hP.s_pos]
      linarith [pos_of_mul_pos_left hpos (by positivity [hP.a_pos])]
    have hquad : P.b * u 0 ^ 2 - P.c * u 0 + P.a * P.b = 0 := by
      rw [mul_zero, zero_div, sub_zero] at heq1
      have hmul : (P.c * u 0 * u 1 / (u 0 ^ 2 + P.a) - P.b * u 1) * (u 0 ^ 2 + P.a) = 0 := by
        rw [heq1, zero_mul]
      have hprod : u 1 * (P.c * u 0 - (P.b * u 0 ^ 2 + P.a * P.b)) = 0 := by
        linear_combination (norm := (field_simp; ring)) hmul
      linarith [(mul_eq_zero.mp hprod).resolve_left hy.ne']
    exact ⟨hx_lt, hquad, hu1⟩
  · rintro ⟨_, hquad, hu1⟩
    refine ⟨by rw [hu1]; field_simp; ring, ?_, by field_simp; ring⟩
    have hcb : P.c * u 0 = P.b * (u 0 ^ 2 + P.a) := by linarith
    field_simp; linear_combination u 1 * (u 1 + P.d) * hcb

/-- Completing-the-square identity for the planar prey quadratic $b x^2 - c x + a b$. -/
private lemma sq_two_b_mul_sub_c (P : Params) (x : ℝ) :
    (2 * P.b * x - P.c) ^ 2 =
      4 * P.b * (P.b * x ^ 2 - P.c * x + P.a * P.b) + (P.c ^ 2 - 4 * P.a * P.b ^ 2) := by ring

/-- Positivity of $\bar{x} = c / (2 b)$ for positive parameters `P`. -/
theorem planarX_pos {P : Params} (hP : P.IsPositive) : 0 < P.planarX := by
  rw [Params.planarX_def]; positivity [hP.b_pos, hP.c_pos]

/-- Positivity of $\bar{y} = \frac{1}{s} (1 - \bar{x}) (a + \bar{x}^2)$ when $P$ is positive and
$c / (2 b) < 1$. -/
theorem planarY_pos {P : Params} (hP : P.IsPositive) (hx : P.c / (2 * P.b) < 1) :
    0 < P.planarY := by
  rw [Params.planarY_def, Params.planarX_def]
  have : 0 < 1 - P.c / (2 * P.b) := sub_pos.mpr hx
  positivity [hP.a_pos, hP.s_pos]

/-- Under `P.IsPositive` and $c / (2 b) < 1$, the planar equilibrium $E_2 = (\bar{x}, \bar{y}, 0)$
belongs to `nonnegOctant`. -/
theorem E₂_mem_nonnegOctant {P : Params} (hP : P.IsPositive) (hx : P.c / (2 * P.b) < 1) :
    P.E₂ ∈ nonnegOctant := by
  rw [mem_nonnegOctant_iff, Params.E₂_apply_zero, Params.E₂_apply_one, Params.E₂_apply_two]
  exact ⟨(planarX_pos hP).le, (planarY_pos hP hx).le, le_rfl⟩

/-- **Existence of the planar equilibrium $E_2$ under `\label{cond}`**: if `P` is positive,
$c / (2 b) < 1$, and $c^2 - 4 a b^2 = 0$, then `P.E₂` is an equilibrium of `P.vectorField`. -/
theorem isEquilibrium_E₂ {P : Params} (hP : P.IsPositive) (hx : P.c / (2 * P.b) < 1)
    (hdisc : P.c ^ 2 - 4 * P.a * P.b ^ 2 = 0) : P.IsEquilibrium P.E₂ := by
  rw [isEquilibrium_planar_iff hP (by simpa only [Params.E₂_apply_zero] using planarX_pos hP)
    (by simpa only [Params.E₂_apply_one] using planarY_pos hP hx) (Params.E₂_apply_two P),
    Params.E₂_apply_zero, Params.E₂_apply_one]
  refine ⟨by rwa [Params.planarX_def], ?_, Params.planarY_def P⟩
  have hb : P.b ≠ 0 := hP.b_pos.ne'
  rw [Params.planarX_def]; field_simp; linarith

/-- **Uniqueness of $E_2$ under tangency**: when `P` is positive and $c^2 - 4 a b^2 = 0$, every
equilibrium $u$ with $u_0 > 0$, $u_1 > 0$, and $u_2 = 0$ equals `P.E₂`. -/
theorem eq_E₂_of_isEquilibrium_planar {P : Params} (hP : P.IsPositive)
    (hdisc : P.c ^ 2 - 4 * P.a * P.b ^ 2 = 0) {u : Fin 3 → ℝ}
    (hx : 0 < u 0) (hy : 0 < u 1) (hz : u 2 = 0) (heq : P.IsEquilibrium u) : u = P.E₂ := by
  obtain ⟨_, hquad, hu1⟩ := (isEquilibrium_planar_iff hP hx hy hz).mp heq
  have hsq : (2 * P.b * u 0 - P.c) ^ 2 = 0 := by rw [sq_two_b_mul_sub_c, hquad, hdisc]; ring
  have hlin : 2 * P.b * u 0 - P.c = 0 := sq_eq_zero_iff.mp hsq
  have hb : 2 * P.b ≠ 0 := by positivity [hP.b_pos]
  have hu0 : u 0 = P.planarX := by rw [Params.planarX_def, eq_div_iff hb]; linarith
  have hu1' : u 1 = P.planarY := by rw [hu1, hu0, ← Params.planarY_def]
  exact funext (forall_fin3
    (by simpa only [Params.E₂_apply_zero] using hu0)
    (by simpa only [Params.E₂_apply_one] using hu1')
    (by simpa only [Params.E₂_apply_two] using hz))

/-- **Combined existence and uniqueness of $E_2$ in the open $xy$-quadrant under `\label{cond}`**:
for positive parameters `P` with $c / (2 b) < 1$ and $c^2 - 4 a b^2 = 0$, $E_2$ is the unique
point in $\{u \in \mathbb{R}^3_+ \mid u_0 > 0,\, u_1 > 0,\, u_2 = 0\}$ satisfying
`P.IsEquilibrium u`. -/
theorem isEquilibrium_planar_iff_eq_E₂ {P : Params} (hP : P.IsPositive)
    (hx_lt : P.c / (2 * P.b) < 1) (hdisc : P.c ^ 2 - 4 * P.a * P.b ^ 2 = 0) {u : Fin 3 → ℝ} :
    u ∈ nonnegOctant ∧ 0 < u 0 ∧ 0 < u 1 ∧ u 2 = 0 ∧ P.IsEquilibrium u ↔ u = P.E₂ := by
  refine ⟨fun ⟨_, hx, hy, hz, heq⟩ ↦ eq_E₂_of_isEquilibrium_planar hP hdisc hx hy hz heq, ?_⟩
  rintro rfl
  exact ⟨E₂_mem_nonnegOctant hP hx_lt, planarX_pos hP, planarY_pos hP hx_lt,
    Params.E₂_apply_two P, isEquilibrium_E₂ hP hx_lt hdisc⟩

/-- **Absence of positive planar equilibria for negative discriminant**: when $c^2 - 4 a b^2 < 0$
and `P` is positive, there is no equilibrium in the open $xy$-quadrant. -/
theorem not_isEquilibrium_planar_of_disc_neg {P : Params} (hP : P.IsPositive)
    (hdisc : P.c ^ 2 - 4 * P.a * P.b ^ 2 < 0) {u : Fin 3 → ℝ}
    (hx : 0 < u 0) (hy : 0 < u 1) (hz : u 2 = 0) : ¬ P.IsEquilibrium u := by
  intro heq
  obtain ⟨_, hquad, _⟩ := (isEquilibrium_planar_iff hP hx hy hz).mp heq
  have hsq : (2 * P.b * u 0 - P.c) ^ 2 < 0 := by rw [sq_two_b_mul_sub_c, hquad]; linarith
  linarith [sq_nonneg (2 * P.b * u 0 - P.c)]

/-- **Two distinct positive planar equilibria for positive discriminant**: when `P` is positive,
$0 < c^2 - 4 a b^2$, and $(c + \sqrt{c^2 - 4 a b^2}) / (2 b) < 1$, there exist two distinct
equilibria $u_1 \ne u_2$ in $\{u \in \mathbb{R}^3_+ \mid u_0 > 0,\, u_1 > 0,\, u_2 = 0\}$, and
every equilibrium in that open quadrant equals $u_1$ or $u_2$. -/
theorem exists_two_planar_equilibria_of_disc_pos {P : Params} (hP : P.IsPositive)
    (hdisc : 0 < P.c ^ 2 - 4 * P.a * P.b ^ 2)
    (hroot : (P.c + Real.sqrt (P.c ^ 2 - 4 * P.a * P.b ^ 2)) / (2 * P.b) < 1) :
    ∃ u₁ u₂ : Fin 3 → ℝ,
      u₁ ≠ u₂ ∧
      (u₁ ∈ nonnegOctant ∧ 0 < u₁ 0 ∧ 0 < u₁ 1 ∧ u₁ 2 = 0 ∧ P.IsEquilibrium u₁) ∧
      (u₂ ∈ nonnegOctant ∧ 0 < u₂ 0 ∧ 0 < u₂ 1 ∧ u₂ 2 = 0 ∧ P.IsEquilibrium u₂) ∧
      ∀ u : Fin 3 → ℝ, 0 < u 0 → 0 < u 1 → u 2 = 0 → P.IsEquilibrium u → u = u₁ ∨ u = u₂ := by
  set Δ : ℝ := P.c ^ 2 - 4 * P.a * P.b ^ 2; set sΔ : ℝ := Real.sqrt Δ
  have hsΔ_pos : 0 < sΔ := Real.sqrt_pos.mpr hdisc
  have hsΔ_sq : sΔ ^ 2 = Δ := Real.sq_sqrt hdisc.le
  have h2b_pos : 0 < 2 * P.b := by positivity [hP.b_pos]
  have hsΔ_lt_c : sΔ < P.c := by
    have h4ab : 0 < 4 * P.a * P.b ^ 2 := by positivity [hP.a_pos, hP.b_pos]
    have hlt_sq : sΔ ^ 2 < P.c ^ 2 := by dsimp only [Δ] at hsΔ_sq; linarith
    nlinarith [hP.c_pos]
  let x₁ : ℝ := (P.c - sΔ) / (2 * P.b); let x₂ : ℝ := (P.c + sΔ) / (2 * P.b)
  have hx₁_pos : 0 < x₁ := div_pos (sub_pos.mpr hsΔ_lt_c) h2b_pos
  have hx₁_lt_x₂ : x₁ < x₂ := (div_lt_div_iff_of_pos_right h2b_pos).mpr (by linarith)
  have hx₂_pos : 0 < x₂ := hx₁_pos.trans hx₁_lt_x₂
  have hx₁_lt_one : x₁ < 1 := hx₁_lt_x₂.trans hroot
  let y₁ : ℝ := (1 / P.s) * (1 - x₁) * (P.a + x₁ ^ 2)
  let y₂ : ℝ := (1 / P.s) * (1 - x₂) * (P.a + x₂ ^ 2)
  have hy₁_pos : 0 < y₁ := by
    have : 0 < 1 - x₁ := sub_pos.mpr hx₁_lt_one; positivity [hP.s_pos, hP.a_pos]
  have hy₂_pos : 0 < y₂ := by
    have : 0 < 1 - x₂ := sub_pos.mpr hroot; positivity [hP.s_pos, hP.a_pos]
  have hquad₁ : P.b * x₁ ^ 2 - P.c * x₁ + P.a * P.b = 0 := by
    have hlin : 2 * P.b * x₁ - P.c = -sΔ := by
      dsimp only [x₁]; rw [mul_div_cancel₀ _ h2b_pos.ne']; ring
    have hsq := sq_two_b_mul_sub_c P x₁; rw [hlin, neg_sq, hsΔ_sq] at hsq
    exact (mul_eq_zero.mp (by linarith : 4 * P.b * (P.b * x₁ ^ 2 - P.c * x₁ + P.a * P.b) = 0))
      |>.resolve_left (by positivity [hP.b_pos])
  have hquad₂ : P.b * x₂ ^ 2 - P.c * x₂ + P.a * P.b = 0 := by
    have hlin : 2 * P.b * x₂ - P.c = sΔ := by
      dsimp only [x₂]; rw [mul_div_cancel₀ _ h2b_pos.ne']; ring
    have hsq := sq_two_b_mul_sub_c P x₂; rw [hlin, hsΔ_sq] at hsq
    exact (mul_eq_zero.mp (by linarith : 4 * P.b * (P.b * x₂ ^ 2 - P.c * x₂ + P.a * P.b) = 0))
      |>.resolve_left (by positivity [hP.b_pos])
  let u₁ : Fin 3 → ℝ := ![x₁, y₁, 0]; let u₂ : Fin 3 → ℝ := ![x₂, y₂, 0]
  have hu₁_eq : P.IsEquilibrium u₁ :=
    (isEquilibrium_planar_iff hP hx₁_pos hy₁_pos rfl).mpr ⟨hx₁_lt_one, hquad₁, rfl⟩
  have hu₂_eq : P.IsEquilibrium u₂ :=
    (isEquilibrium_planar_iff hP hx₂_pos hy₂_pos rfl).mpr ⟨hroot, hquad₂, rfl⟩
  refine ⟨u₁, u₂, fun h ↦ hx₁_lt_x₂.ne (congrFun h 0),
    ⟨⟨hx₁_pos.le, hy₁_pos.le, le_rfl⟩, hx₁_pos, hy₁_pos, rfl, hu₁_eq⟩,
    ⟨⟨hx₂_pos.le, hy₂_pos.le, le_rfl⟩, hx₂_pos, hy₂_pos, rfl, hu₂_eq⟩, fun u hx hy hz heq ↦ ?_⟩
  obtain ⟨_, hquad, hu1⟩ := (isEquilibrium_planar_iff hP hx hy hz).mp heq
  have hsq : (2 * P.b * u 0 - P.c) ^ 2 = sΔ ^ 2 := by
    rw [hsΔ_sq, sq_two_b_mul_sub_c, hquad]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · have hu0 : u 0 = x₂ := by dsimp only [x₂]; rw [eq_div_iff h2b_pos.ne']; linarith
    exact Or.inr (funext (forall_fin3 hu0 (by rw [hu1, hu0]; rfl) hz))
  · have hu0 : u 0 = x₁ := by dsimp only [x₁]; rw [eq_div_iff h2b_pos.ne']; linarith
    exact Or.inl (funext (forall_fin3 hu0 (by rw [hu1, hu0]; rfl) hz))

/-- Positive dimensional parameter set giving $a = 1 / 8$, $b = 1$, $c = 1$ with two distinct
positive planar equilibria ($c^2 - 4 a b^2 = 1 / 2 > 0$). -/
noncomputable def twoPlanarEqDimParams : DimParams :=
  { a₀ := 1, b₀ := 1, v₀ := 1, v₁ := 1, v₂ := 1, v₃ := 1,
    d₀ := 1 / 8, d₁ := 1 / 8, d₂ := 1, d₃ := 1, a₁ := 1, c₃ := 1 }

/-- Positivity of `twoPlanarEqDimParams`. -/
theorem twoPlanarEqDimParams_isPositive : twoPlanarEqDimParams.IsPositive := by
  rw [DimParams.isPositive_iff]; norm_num [twoPlanarEqDimParams]

/-- **Concrete positive dimensional witness for two distinct planar equilibria**. -/
theorem exists_dimParams_two_planar_equilibria :
    ∃ (D : DimParams) (u₁ u₂ : Fin 3 → ℝ),
      D.IsPositive ∧ D.d₀ = D.d₁ ∧
      D.toParams.a = 1 / 8 ∧ D.toParams.b = 1 ∧ D.toParams.c = 1 ∧
      0 < D.toParams.c ^ 2 - 4 * D.toParams.a * D.toParams.b ^ 2 ∧ u₁ ≠ u₂ ∧
      (u₁ ∈ nonnegOctant ∧ 0 < u₁ 0 ∧ 0 < u₁ 1 ∧ u₁ 2 = 0 ∧ D.toParams.IsEquilibrium u₁) ∧
      (u₂ ∈ nonnegOctant ∧ 0 < u₂ 0 ∧ 0 < u₂ 1 ∧ u₂ 2 = 0 ∧ D.toParams.IsEquilibrium u₂) := by
  let D := twoPlanarEqDimParams; have hD := twoPlanarEqDimParams_isPositive
  have ha : D.toParams.a = 1 / 8 := by norm_num [D, twoPlanarEqDimParams]
  have hb : D.toParams.b = 1 := by norm_num [D, twoPlanarEqDimParams]
  have hc : D.toParams.c = 1 := by norm_num [D, twoPlanarEqDimParams]
  have hdisc_eq : D.toParams.c ^ 2 - 4 * D.toParams.a * D.toParams.b ^ 2 = 1 / 2 := by
    rw [ha, hb, hc]; norm_num
  have hdisc : 0 < D.toParams.c ^ 2 - 4 * D.toParams.a * D.toParams.b ^ 2 := by
    rw [hdisc_eq]; norm_num
  have hroot : (D.toParams.c +
      Real.sqrt (D.toParams.c ^ 2 - 4 * D.toParams.a * D.toParams.b ^ 2)) /
        (2 * D.toParams.b) < 1 := by
    rw [hdisc_eq, hc, hb]
    have hsq : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hlt : Real.sqrt (1 / 2) < 1 := by nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ)]
    linarith
  obtain ⟨u₁, u₂, hne, hu₁, hu₂, _⟩ :=
    exists_two_planar_equilibria_of_disc_pos hD.toParams hdisc hroot
  exact ⟨D, u₁, u₂, hD, rfl, ha, hb, hc, hdisc, hne, hu₁, hu₂⟩

/-! ### 3. Interior Coexistence Equilibrium $E^* = (x^*, y^*, z^*)$ -/

/-- **Exact coordinate characterization of interior coexistence equilibria**
(`\label{Equilibrium relation_1}`–`\label{Equilibrium relation_4}`): for positive parameters `P`,
`P.IsInteriorEq u` holds if and only if $y^* > 0$, $u_1 = y^*$, $u_0 \in (0, 1)$,
`P.interiorCubic (u 0) = 0`, $b < c u_0 / (a + u_0^2)$, and $u_2 = z^*(u_0)$. -/
theorem isInteriorEq_iff_coords {P : Params} (hP : P.IsPositive) {u : Fin 3 → ℝ} :
    P.IsInteriorEq u ↔
      0 < P.ystar ∧ u 1 = P.ystar ∧ u 0 ∈ Ioo 0 1 ∧ P.interiorCubic (u 0) = 0 ∧
        P.b < P.c * u 0 / (P.a + u 0 ^ 2) ∧ u 2 = P.zstarOf (u 0) := by
  rw [Params.isInteriorEq_iff, mem_posOctant_iff, Params.isEquilibrium_iff_coords]
  have hp_pos : 0 < P.p := hP.p_pos; have ha_pos : 0 < P.a := hP.a_pos
  have hd_pos : 0 < P.d := hP.d_pos; have hr_pos : 0 < P.r := hP.r_pos
  have hs_pos : 0 < P.s := hP.s_pos
  constructor
  · rintro ⟨⟨hx_pos, hy_pos, hz_pos⟩, heq0, heq1, heq2⟩
    have hxa_ne : u 0 ^ 2 + P.a ≠ 0 := by positivity
    have hax_ne : P.a + u 0 ^ 2 ≠ 0 := by positivity
    have hyd_ne : u 1 + P.d ≠ 0 := by positivity
    have hyr_ne : u 1 + P.r ≠ 0 := by positivity
    have hu1 : u 1 = P.ystar := by
      have hmul : (P.p * u 2 ^ 2 - P.q * u 2 ^ 2 / (u 1 + P.r)) * (u 1 + P.r) = 0 := by
        rw [heq2, zero_mul]
      have hprod : u 2 ^ 2 * (P.p * (u 1 + P.r) - P.q) = 0 := by
        linear_combination (norm := (field_simp; ring)) hmul
      have hpq := (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 2 hz_pos.ne')
      have hdiv : P.q / P.p = u 1 + P.r := (div_eq_iff hp_pos.ne').mpr (by linarith)
      rw [Params.ystar_def]; linarith
    have hystar_pos : 0 < P.ystar := hu1 ▸ hy_pos
    have hsy : P.s * P.ystar = (1 - u 0) * (P.a + u 0 ^ 2) := by
      have hmul : (u 0 * (1 - u 0) - P.s * u 0 * u 1 / (u 0 ^ 2 + P.a)) * (u 0 ^ 2 + P.a) = 0 := by
        rw [heq0, zero_mul]
      have hprod : u 0 * ((1 - u 0) * (P.a + u 0 ^ 2) - P.s * u 1) = 0 := by
        linear_combination (norm := (field_simp; ring)) hmul
      rw [← hu1]; linarith [(mul_eq_zero.mp hprod).resolve_left hx_pos.ne']
    have hx_lt_one : u 0 < 1 := by
      have hpos : 0 < (1 - u 0) * (P.a + u 0 ^ 2) := by rw [← hsy]; positivity
      linarith [pos_of_mul_pos_left hpos (by positivity)]
    have hcub : P.interiorCubic (u 0) = 0 := by
      rw [Params.interiorCubic_def]; linear_combination hsy
    have hu2 : u 2 = P.zstarOf (u 0) := by
      have hmul : (P.c * u 0 * u 1 / (u 0 ^ 2 + P.a) - P.b * u 1 - u 1 * u 2 / (u 1 + P.d)) *
          (u 1 + P.d) = 0 := by rw [heq1, zero_mul]
      rw [show u 0 ^ 2 + P.a = P.a + u 0 ^ 2 from add_comm _ _] at hmul
      have hprod : u 1 * ((-P.b + P.c * u 0 / (P.a + u 0 ^ 2)) * (u 1 + P.d) - u 2) = 0 := by
        linear_combination (norm := (field_simp; ring)) hmul
      rw [Params.zstarOf_def, ← hu1]; linarith [(mul_eq_zero.mp hprod).resolve_left hy_pos.ne']
    have hb_lt : P.b < P.c * u 0 / (P.a + u 0 ^ 2) := by
      have hz_pos' : 0 < (-P.b + P.c * u 0 / (P.a + u 0 ^ 2)) * (P.ystar + P.d) := by
        rwa [← Params.zstarOf_def, ← hu2]
      linarith [pos_of_mul_pos_left hz_pos' (by positivity)]
    exact ⟨hystar_pos, hu1, ⟨hx_pos, hx_lt_one⟩, hcub, hb_lt, hu2⟩
  · rintro ⟨hystar_pos, hu1, ⟨hx_pos, hx_lt_one⟩, hcub, hb_lt, hu2⟩
    have hy_pos : 0 < u 1 := hu1 ▸ hystar_pos
    have hz_pos : 0 < u 2 := by
      rw [hu2, Params.zstarOf_def]; exact mul_pos (by linarith) (by positivity)
    have hxa_ne : u 0 ^ 2 + P.a ≠ 0 := by positivity
    have hyd_ne : u 1 + P.d ≠ 0 := by positivity
    have hsy : P.s * u 1 = (1 - u 0) * (u 0 ^ 2 + P.a) := by
      rw [hu1]; rw [Params.interiorCubic_def] at hcub; linear_combination hcub
    refine ⟨⟨hx_pos, hy_pos, hz_pos⟩, by field_simp; linear_combination -u 0 * hsy, ?_, ?_⟩
    · rw [hu2, Params.zstarOf_def, ← hu1, show P.a + u 0 ^ 2 = u 0 ^ 2 + P.a from add_comm _ _]
      field_simp; ring
    · have hp_ne : P.p ≠ 0 := hp_pos.ne'; have hq_ne : P.q ≠ 0 := hP.q_pos.ne'
      rw [show u 1 + P.r = P.q / P.p by rw [hu1, Params.ystar_def]; ring]; field_simp; ring

/-- Explicit dimensional formula for $y^* = q / p - r$ under `DimParams.IsPositive`. -/
theorem DimParams.toParams_ystar_eq {D : DimParams} (hD : D.IsPositive) :
    D.toParams.ystar = D.b₀ * D.v₀ * (D.v₃ - D.c₃ * D.d₃) / (D.c₃ * D.a₀ ^ 2) := by
  have := hD.a₀_pos.ne'; have := hD.b₀_pos.ne'; have := hD.v₀_pos.ne'
  have := hD.v₂_pos.ne'; have := hD.c₃_pos.ne'
  rw [Params.ystar_def, DimParams.toParams_q, DimParams.toParams_p, DimParams.toParams_r]
  field_simp

/-- **Dimensional positivity bridge for $y^*$**: for positive dimensional parameters `D`,
`0 < D.toParams.ystar` holds if and only if $c_3 d_3 < v_3$. -/
theorem DimParams.toParams_ystar_pos_iff {D : DimParams} (hD : D.IsPositive) :
    0 < D.toParams.ystar ↔ D.c₃ * D.d₃ < D.v₃ := by
  rw [DimParams.toParams_ystar_eq hD, div_pos_iff_of_pos_right (by positivity [hD.c₃_pos,
    hD.a₀_pos]), mul_pos_iff_of_pos_left (by positivity [hD.b₀_pos, hD.v₀_pos]), sub_pos]

/-- Value of `P.interiorCubic` at $x = 0$. -/
@[simp] theorem interiorCubic_zero (P : Params) : P.interiorCubic 0 = P.s * P.ystar - P.a := by
  rw [Params.interiorCubic_def]; ring

/-- Value of `P.interiorCubic` at $x = 1$. -/
@[simp] theorem interiorCubic_one (P : Params) : P.interiorCubic 1 = P.s * P.ystar := by
  rw [Params.interiorCubic_def]; ring

/-- Endpoint product identity $f(0) f(1) = s y^* (s y^* - a)$ for `P.interiorCubic`. -/
theorem interiorCubic_zero_mul_one (P : Params) :
    P.interiorCubic 0 * P.interiorCubic 1 = P.s * P.ystar * (P.s * P.ystar - P.a) := by
  rw [interiorCubic_zero, interiorCubic_one, mul_comm]

/-- Endpoint sign change $f(0) f(1) < 0$ when $0 < y^* < a / s$ and `P` is positive. -/
theorem interiorCubic_zero_mul_one_neg {P : Params} (hP : P.IsPositive) (hy0 : 0 < P.ystar)
    (hylt : P.ystar < P.a / P.s) : P.interiorCubic 0 * P.interiorCubic 1 < 0 := by
  rw [interiorCubic_zero_mul_one]
  have hs : 0 < P.s := hP.s_pos
  exact mul_neg_of_pos_of_neg (mul_pos hs hy0) (by linarith [(lt_div_iff₀ hs).mp hylt])

/-- **Existence of an interior prey root $x^* \in (0, 1)$**: when `P` is positive and
$0 < y^* < a / s$, `P.interiorCubic` vanishes at some $x^* \in (0, 1)$. -/
theorem exists_xstar_mem_Ioo_of_ystar_lt {P : Params} (hP : P.IsPositive) (hy0 : 0 < P.ystar)
    (hylt : P.ystar < P.a / P.s) : ∃ xstar ∈ Ioo 0 1, P.interiorCubic xstar = 0 := by
  have hs : 0 < P.s := hP.s_pos
  have hf0 : P.interiorCubic 0 < 0 := by
    rw [interiorCubic_zero]; linarith [(lt_div_iff₀ hs).mp hylt]
  have hf1 : 0 < P.interiorCubic 1 := by rw [interiorCubic_one]; exact mul_pos hs hy0
  have hcont : Continuous P.interiorCubic := by
    rw [show P.interiorCubic = fun x ↦ x ^ 3 - x ^ 2 + P.a * x + (P.s * P.ystar - P.a) from
      funext P.interiorCubic_def]; fun_prop
  exact intermediate_value_Ioo zero_le_one hcont.continuousOn ⟨hf0, hf1⟩

/-- **Constructing an interior equilibrium from a cubic root**. -/
theorem isInteriorEq_of_interiorCubic_eq_zero {P : Params} (hP : P.IsPositive) (hy0 : 0 < P.ystar)
    {xstar : ℝ} (hx : xstar ∈ Ioo 0 1) (hcub : P.interiorCubic xstar = 0)
    (hb : P.b < P.c * xstar / (P.a + xstar ^ 2)) :
    P.IsInteriorEq ![xstar, P.ystar, P.zstarOf xstar] :=
  (isInteriorEq_iff_coords hP).mpr ⟨hy0, rfl, hx, hcub, hb, rfl⟩

/-- **Existence of an interior coexistence equilibrium $E^*$**. -/
theorem exists_isInteriorEq {P : Params} (hP : P.IsPositive) (hy0 : 0 < P.ystar)
    {xstar : ℝ} (hx : xstar ∈ Ioo 0 1) (hcub : P.interiorCubic xstar = 0)
    (hb : P.b < P.c * xstar / (P.a + xstar ^ 2)) :
    ∃ u : Fin 3 → ℝ,
      P.IsInteriorEq u ∧ u 0 = xstar ∧ u 1 = P.ystar ∧ u 2 = P.zstarOf xstar :=
  ⟨![xstar, P.ystar, P.zstarOf xstar],
    isInteriorEq_of_interiorCubic_eq_zero hP hy0 hx hcub hb, rfl, rfl, rfl⟩

/-- **Strict monotonicity of `P.interiorCubic` when $a \ge 1 / 3$**. -/
theorem strictMono_interiorCubic_of_one_third_le {P : Params} (ha : 1 / 3 ≤ P.a) :
    StrictMono P.interiorCubic := fun x y hxy ↦ by
  have hsub : P.interiorCubic y - P.interiorCubic x =
      (y - x) * ((y - x) ^ 2 / 4 + 3 * (x + y - 2 / 3) ^ 2 / 4 + (P.a - 1 / 3)) := by
    rw [Params.interiorCubic_def, Params.interiorCubic_def]; ring
  have hdx : 0 < y - x := sub_pos.mpr hxy
  have hdx2 : 0 < (y - x) ^ 2 / 4 := by positivity
  nlinarith [show 0 ≤ 3 * (x + y - 2 / 3) ^ 2 / 4 by positivity]

/-- **Uniqueness of the interior coexistence equilibrium when $a \ge 1 / 3$**. -/
theorem isInteriorEq_unique_of_one_third_le {P : Params} (hP : P.IsPositive) (ha : 1 / 3 ≤ P.a)
    {u₁ u₂ : Fin 3 → ℝ} (hu₁ : P.IsInteriorEq u₁) (hu₂ : P.IsInteriorEq u₂) : u₁ = u₂ := by
  obtain ⟨_, hy₁, _, hcub₁, _, hz₁⟩ := (isInteriorEq_iff_coords hP).mp hu₁
  obtain ⟨_, hy₂, _, hcub₂, _, hz₂⟩ := (isInteriorEq_iff_coords hP).mp hu₂
  have hx := (strictMono_interiorCubic_of_one_third_le ha).injective (hcub₁.trans hcub₂.symm)
  exact funext (forall_fin3 hx (hy₁.trans hy₂.symm) (by rw [hz₁, hz₂, hx]))

/-- **Unique interior prey root $x^* \in (0, 1)$ when $a \ge 1 / 3$ and $0 < y^* < a / s$**. -/
theorem existsUnique_xstar_mem_Ioo_of_one_third_le {P : Params} (hP : P.IsPositive)
    (ha : 1 / 3 ≤ P.a) (hy0 : 0 < P.ystar) (hylt : P.ystar < P.a / P.s) :
    ∃! xstar : ℝ, xstar ∈ Ioo 0 1 ∧ P.interiorCubic xstar = 0 := by
  obtain ⟨xstar, hx, hcub⟩ := exists_xstar_mem_Ioo_of_ystar_lt hP hy0 hylt
  exact ⟨xstar, ⟨hx, hcub⟩, fun y ⟨_, hy⟩ ↦
    (strictMono_interiorCubic_of_one_third_le ha).injective (hy.trans hcub.symm)⟩

/-- Positive dimensional parameter set with $a = 29 / 100 < 1 / 3$ admitting three interior
equilibria at $x^* = 1 / 10, 2 / 5, 1 / 2$. -/
noncomputable def threeInteriorEqDimParams : DimParams :=
  { a₀ := 1, b₀ := 1, v₀ := 1, v₁ := 20, v₂ := 1, v₃ := 127 / 100,
    d₀ := 29 / 100, d₁ := 29 / 100, d₂ := 1, d₃ := 1, a₁ := 1, c₃ := 1 }

/-- Positivity of `threeInteriorEqDimParams`. -/
theorem threeInteriorEqDimParams_isPositive : threeInteriorEqDimParams.IsPositive := by
  rw [DimParams.isPositive_iff]; norm_num [threeInteriorEqDimParams]

/-- **Counterexample to unconditional interior-equilibrium uniqueness when $a < 1 / 3$**:
positive dimensional witness with $d_0 = d_1$, $c_3 d_3 < v_3$, $0 < y^* < a / s$, $a = 29 / 100$,
and three distinct positive interior equilibria at $x^* = 1 / 10, 2 / 5, 1 / 2$. -/
theorem exists_dimParams_three_interior_equilibria :
    ∃ (D : DimParams) (u₁ u₂ u₃ : Fin 3 → ℝ),
      D.IsPositive ∧ D.d₀ = D.d₁ ∧ D.c₃ * D.d₃ < D.v₃ ∧
      0 < D.toParams.ystar ∧ D.toParams.ystar < D.toParams.a / D.toParams.s ∧
      D.toParams.a = 29 / 100 ∧
      (∀ x, D.toParams.interiorCubic x = (x - 1 / 10) * (x - 2 / 5) * (x - 1 / 2)) ∧
      u₁ 0 = 1 / 10 ∧ u₂ 0 = 2 / 5 ∧ u₃ 0 = 1 / 2 ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
      D.toParams.IsInteriorEq u₁ ∧ D.toParams.IsInteriorEq u₂ ∧ D.toParams.IsInteriorEq u₃ := by
  let D := threeInteriorEqDimParams; have hD := threeInteriorEqDimParams_isPositive
  let P := D.toParams; have hP : P.IsPositive := hD.toParams
  have ha : P.a = 29 / 100 := by norm_num [P, D, threeInteriorEqDimParams]
  have hb : P.b = 1 := by norm_num [P, D, threeInteriorEqDimParams]
  have hc : P.c = 20 := by norm_num [P, D, threeInteriorEqDimParams]
  have hs : P.s = 1 := by norm_num [P, D, threeInteriorEqDimParams]
  have hystar : P.ystar = 27 / 100 := by
    rw [Params.ystar_def]; norm_num [P, D, threeInteriorEqDimParams]
  have hy0 : 0 < P.ystar := by rw [hystar]; norm_num
  have hylt : P.ystar < P.a / P.s := by rw [hystar, ha, hs]; norm_num
  have hcub_fac : ∀ x, P.interiorCubic x = (x - 1 / 10) * (x - 2 / 5) * (x - 1 / 2) := fun x ↦ by
    rw [Params.interiorCubic_def, ha, hs, hystar]; ring
  let u₁ : Fin 3 → ℝ := ![1 / 10, P.ystar, P.zstarOf (1 / 10)]
  let u₂ : Fin 3 → ℝ := ![2 / 5, P.ystar, P.zstarOf (2 / 5)]
  let u₃ : Fin 3 → ℝ := ![1 / 2, P.ystar, P.zstarOf (1 / 2)]
  refine ⟨D, u₁, u₂, u₃, hD, rfl, by norm_num [D, threeInteriorEqDimParams], hy0, hylt, ha,
    hcub_fac, rfl, rfl, rfl,
    fun h ↦ by have := congrFun h 0; norm_num [u₁, u₂] at this,
    fun h ↦ by have := congrFun h 0; norm_num [u₁, u₃] at this,
    fun h ↦ by have := congrFun h 0; norm_num [u₂, u₃] at this,
    isInteriorEq_of_interiorCubic_eq_zero hP hy0 ⟨by norm_num, by norm_num⟩
      (by rw [hcub_fac]; ring) (by rw [hb, hc, ha]; norm_num),
    isInteriorEq_of_interiorCubic_eq_zero hP hy0 ⟨by norm_num, by norm_num⟩
      (by rw [hcub_fac]; ring) (by rw [hb, hc, ha]; norm_num),
    isInteriorEq_of_interiorCubic_eq_zero hP hy0 ⟨by norm_num, by norm_num⟩
      (by rw [hcub_fac]; ring) (by rw [hb, hc, ha]; norm_num)⟩

/-- **Key ecological upper bound at any interior coexistence equilibrium**: $u_1 = y^* < \beta /
(4 b)$. -/
theorem ystar_lt_β_div_four_b_of_isInteriorEq {P : Params} (hP : P.IsPositive)
    {u : Fin 3 → ℝ} (hu : P.IsInteriorEq u) :
    u 1 < P.β / (4 * P.b) ∧ P.ystar < P.β / (4 * P.b) := by
  obtain ⟨_, hu1, ⟨_, hx1⟩, hcub, hb_lt, _⟩ := (isInteriorEq_iff_coords hP).mp hu
  have hax_pos : 0 < P.a + u 0 ^ 2 := by positivity [hP.a_pos]
  have hsy : P.s * P.ystar = (1 - u 0) * (P.a + u 0 ^ 2) := by
    rw [Params.interiorCubic_def] at hcub; linear_combination hcub
  have hbc : P.b * (P.a + u 0 ^ 2) < P.c * u 0 := (lt_div_iff₀ hax_pos).mp hb_lt
  have hmul : P.b * (P.s * P.ystar) < P.c * (u 0 * (1 - u 0)) := by
    rw [hsy]; nlinarith [mul_lt_mul_of_pos_right hbc (sub_pos.mpr hx1)]
  have hlog_le : u 0 * (1 - u 0) ≤ 1 / 4 := by nlinarith [sq_nonneg (u 0 - 1 / 2)]
  have hbsy_lt : P.b * (P.s * P.ystar) < P.c / 4 := by
    linarith [mul_le_mul_of_nonneg_left hlog_le hP.c_pos.le]
  have hystar_lt : P.ystar < P.β / (4 * P.b) := by
    rw [Params.β_def, div_div, lt_div_iff₀ (by positivity [hP.s_pos, hP.b_pos])]; linarith
  exact ⟨hu1 ▸ hystar_lt, hystar_lt⟩

/-- **Incompatibility of `\label{cond_1}` with interior coexistence**. -/
theorem not_trapping_cond_of_isInteriorEq {P : Params} (hP : P.IsPositive)
    {u : Fin 3 → ℝ} (hu : P.IsInteriorEq u) : ¬ (P.β + P.β / (4 * P.b) + P.r < P.q / P.p) := by
  have hystar := (ystar_lt_β_div_four_b_of_isInteriorEq hP hu).2
  have hqp : P.q / P.p = P.ystar + P.r := by rw [Params.ystar_def]; ring
  linarith [hP.β_pos]

/-! ### 4. Explicit Jacobians, Characteristic Polynomials, Eigenvalues, and Sylvester Matrix -/

/-- Entrywise builder equating a $3 \times 3$ matrix to an explicit `Matrix.of ![![...], ...]`
literal without leaving `vecHead`/`vecTail` terms in subgoals. -/
private lemma eq_matrix_of_fin3 {A : Matrix (Fin 3) (Fin 3) ℝ}
    {b00 b01 b02 b10 b11 b12 b20 b21 b22 : ℝ}
    (h00 : A 0 0 = b00) (h01 : A 0 1 = b01) (h02 : A 0 2 = b02)
    (h10 : A 1 0 = b10) (h11 : A 1 1 = b11) (h12 : A 1 2 = b12)
    (h20 : A 2 0 = b20) (h21 : A 2 1 = b21) (h22 : A 2 2 = b22) :
    A = Matrix.of ![![b00, b01, b02], ![b10, b11, b12], ![b20, b21, b22]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simpa only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private lemma trace_matrix_of_fin3 (b00 b01 b02 b10 b11 b12 b20 b21 b22 : ℝ) :
    (Matrix.of ![![b00, b01, b02], ![b10, b11, b12], ![b20, b21, b22]]).trace =
      b00 + b11 + b22 := by
  rw [Matrix.trace_fin_three]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private lemma principalMinorSum_two_matrix_of_fin3 (b00 b01 b02 b10 b11 b12 b20 b21 b22 : ℝ) :
    (Matrix.of ![![b00, b01, b02], ![b10, b11, b12], ![b20, b21, b22]]).principalMinorSum 2 =
      (b00 * b11 - b01 * b10) + (b00 * b22 - b02 * b20) + (b11 * b22 - b12 * b21) := by
  rw [Matrix.principalMinorSum_two_fin_three]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private lemma det_matrix_of_fin3 (b00 b01 b02 b10 b11 b12 b20 b21 b22 : ℝ) :
    (Matrix.of ![![b00, b01, b02], ![b10, b11, b12], ![b20, b21, b22]]).det =
      (b00 * b11 - b01 * b10) * b22 - (b00 * b21 - b01 * b20) * b12 +
        (b10 * b21 - b11 * b20) * b02 := by
  rw [Matrix.det_fin_three]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

private lemma charpoly_matrix_of_fin3 (b00 b01 b02 b10 b11 b12 b20 b21 b22 : ℝ) :
    (Matrix.of ![![b00, b01, b02], ![b10, b11, b12], ![b20, b21, b22]]).charpoly =
      X ^ 3 - C (b00 + b11 + b22) * X ^ 2 +
        C ((b00 * b11 - b01 * b10) + (b00 * b22 - b02 * b20) + (b11 * b22 - b12 * b21)) * X -
        C ((b00 * b11 - b01 * b10) * b22 - (b00 * b21 - b01 * b20) * b12 +
          (b10 * b21 - b11 * b20) * b02) := by
  rw [Matrix.charpoly_fin_three, trace_matrix_of_fin3, principalMinorSum_two_matrix_of_fin3,
    det_matrix_of_fin3]

/-- **Explicit Jacobian at $E_0 = (0, 0, 0)$**: when $a \ne 0$, $d \ne 0$, and $r \ne 0$,
`P.jacobian E₀` equals $\mathrm{diag}(1, -b, 0)$. -/
theorem jacobian_E₀ {P : Params} (ha : P.a ≠ 0) (hd : P.d ≠ 0) (hr : P.r ≠ 0) :
    P.jacobian E₀ = Matrix.of ![![1, 0, 0], ![0, -P.b, 0], ![0, 0, 0]] := by
  have ha' : P.a + (0 : ℝ) ^ 2 ≠ 0 := by simpa only [ne_eq, zero_pow two_ne_zero, add_zero] using ha
  have hd' : P.d + (0 : ℝ) ≠ 0 := by simpa only [add_zero] using hd
  have hr' : P.r + (0 : ℝ) ≠ 0 := by simpa only [add_zero] using hr
  have hr'' : (0 : ℝ) + P.r ≠ 0 := by simpa only [zero_add] using hr
  exact eq_matrix_of_fin3
    (by rw [Params.jacobian_zero_zero, E₀_apply_zero, E₀_apply_one]; field_simp; ring)
    (by rw [Params.jacobian_zero_one, E₀_apply_zero]; field_simp; ring) rfl
    (by rw [Params.jacobian_one_zero, E₀_apply_zero, E₀_apply_one]; field_simp; ring)
    (by rw [Params.jacobian_one_one, E₀_apply_zero, E₀_apply_one, E₀_apply_two]; field_simp; ring)
    (by rw [Params.jacobian_one_two, E₀_apply_one]; field_simp; ring) rfl
    (by rw [Params.jacobian_two_one, E₀_apply_one, E₀_apply_two]; field_simp; ring)
    (by rw [Params.jacobian_two_two, E₀_apply_one, E₀_apply_two]; field_simp; ring)

/-- Specialization of `jacobian_E₀` to positive parameters `P`. -/
theorem Params.IsPositive.jacobian_E₀ {P : Params} (hP : P.IsPositive) :
    P.jacobian E₀ = Matrix.of ![![1, 0, 0], ![0, -P.b, 0], ![0, 0, 0]] :=
  Papers.arxiv_2401_06734.jacobian_E₀ hP.a_pos.ne' hP.d_pos.ne' hP.r_pos.ne'

/-- **Characteristic polynomial of $J(E_0)$**. -/
theorem charpoly_jacobian_E₀ {P : Params} (ha : P.a ≠ 0) (hd : P.d ≠ 0) (hr : P.r ≠ 0) :
    (P.jacobian E₀).charpoly = (X - 1) * (X + C P.b) * X := by
  rw [jacobian_E₀ ha hd hr, charpoly_matrix_of_fin3]
  simp only [map_add, map_sub, map_mul, map_neg, map_one, map_zero]; ring

/-- Complex eigenvalues of $J(E_0)$: roots of `(P.jacobian E₀).charpoly` are $\{1, -b, 0\}$. -/
theorem aeval_charpoly_jacobian_E₀_eq_zero_iff {P : Params} (ha : P.a ≠ 0) (hd : P.d ≠ 0)
    (hr : P.r ≠ 0) (z : ℂ) :
    aeval z (P.jacobian E₀).charpoly = 0 ↔ z = 1 ∨ z = -(P.b : ℂ) ∨ z = 0 := by
  rw [charpoly_jacobian_E₀ ha hd hr]
  simp only [map_mul, map_sub, map_add, map_one, aeval_X, aeval_C, mul_eq_zero, sub_eq_zero]
  change ((z = 1 ∨ z + (P.b : ℂ) = 0) ∨ z = 0) ↔ z = 1 ∨ z = -(P.b : ℂ) ∨ z = 0
  exact ⟨fun h ↦ h.elim (fun h12 ↦ h12.elim Or.inl fun hb ↦ Or.inr (Or.inl
      (eq_neg_of_add_eq_zero_left hb))) (fun hz ↦ Or.inr (Or.inr hz)),
    fun h ↦ h.elim (fun h1 ↦ Or.inl (Or.inl h1)) (fun h23 ↦ h23.elim
      (fun hb ↦ Or.inl (Or.inr (by rw [hb, neg_add_cancel]))) Or.inr)⟩

/-- **Zero eigenvalue (non-hyperbolicity) of $J(E_0)$**. -/
theorem aeval_zero_charpoly_jacobian_E₀ {P : Params} (ha : P.a ≠ 0) (hd : P.d ≠ 0) (hr : P.r ≠ 0) :
    aeval (0 : ℂ) (P.jacobian E₀).charpoly = 0 :=
  (aeval_charpoly_jacobian_E₀_eq_zero_iff ha hd hr 0).mpr (Or.inr (Or.inr rfl))

/-- **Positive eigenvalue (instability) of $J(E_0)$**. -/
theorem aeval_one_charpoly_jacobian_E₀ {P : Params} (ha : P.a ≠ 0) (hd : P.d ≠ 0) (hr : P.r ≠ 0) :
    aeval (1 : ℂ) (P.jacobian E₀).charpoly = 0 :=
  (aeval_charpoly_jacobian_E₀_eq_zero_iff ha hd hr 1).mpr (Or.inl rfl)

/-- **Instability of $J(E_0)$**: $J(E_0)$ has eigenvalue $1 > 0$ and is never Hurwitz stable. -/
theorem not_isHurwitzStable_jacobian_E₀ {P : Params} (ha : P.a ≠ 0) (hd : P.d ≠ 0) (hr : P.r ≠ 0) :
    ¬ (P.jacobian E₀).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]; intro h
  have h1 := h 1 (aeval_one_charpoly_jacobian_E₀ ha hd hr); norm_num at h1

/-- **Explicit Jacobian at $E_1 = (1, 0, 0)$** when $a + 1 \ne 0$, $d \ne 0$, and $r \ne 0$. -/
theorem jacobian_E₁ {P : Params} (ha : P.a + 1 ≠ 0) (hd : P.d ≠ 0) (hr : P.r ≠ 0) :
    P.jacobian E₁ =
      Matrix.of ![![-1, -P.s / (P.a + 1), 0], ![0, -P.b + P.c / (P.a + 1), 0], ![0, 0, 0]] := by
  have ha' : P.a + (1 : ℝ) ^ 2 ≠ 0 := by simpa only [one_pow] using ha
  have hd' : P.d + (0 : ℝ) ≠ 0 := by simpa only [add_zero] using hd
  have hr' : P.r + (0 : ℝ) ≠ 0 := by simpa only [add_zero] using hr
  have hr'' : (0 : ℝ) + P.r ≠ 0 := by simpa only [zero_add] using hr
  exact eq_matrix_of_fin3
    (by rw [Params.jacobian_zero_zero, E₁_apply_zero, E₁_apply_one]; field_simp; ring)
    (by rw [Params.jacobian_zero_one, E₁_apply_zero, one_pow]; ring) rfl
    (by rw [Params.jacobian_one_zero, E₁_apply_zero, E₁_apply_one]; field_simp; ring)
    (by rw [Params.jacobian_one_one, E₁_apply_zero, E₁_apply_one, E₁_apply_two, one_pow]
        field_simp; ring)
    (by rw [Params.jacobian_one_two, E₁_apply_one]; field_simp; ring) rfl
    (by rw [Params.jacobian_two_one, E₁_apply_one, E₁_apply_two]; field_simp; ring)
    (by rw [Params.jacobian_two_two, E₁_apply_one, E₁_apply_two]; field_simp; ring)

/-- Specialization of `jacobian_E₁` to positive parameters `P`. -/
theorem Params.IsPositive.jacobian_E₁ {P : Params} (hP : P.IsPositive) :
    P.jacobian E₁ =
      Matrix.of ![![-1, -P.s / (P.a + 1), 0], ![0, -P.b + P.c / (P.a + 1), 0], ![0, 0, 0]] :=
  Papers.arxiv_2401_06734.jacobian_E₁ (by linarith [hP.a_pos]) hP.d_pos.ne' hP.r_pos.ne'

/-- **Characteristic polynomial of $J(E_1)$**. -/
theorem charpoly_jacobian_E₁ {P : Params} (ha : P.a + 1 ≠ 0) (hd : P.d ≠ 0) (hr : P.r ≠ 0) :
    (P.jacobian E₁).charpoly =
      (X + 1) * (X - C ((P.c - P.b - P.a * P.b) / (1 + P.a))) * X := by
  have h1a : 1 + P.a ≠ 0 := by rwa [add_comm]
  set μ : ℝ := (P.c - P.b - P.a * P.b) / (1 + P.a)
  have hμ : -P.b + P.c / (P.a + 1) = μ := by
    dsimp only [μ]; rw [show P.a + 1 = 1 + P.a from add_comm _ _]; field_simp; ring
  rw [jacobian_E₁ ha hd hr, charpoly_matrix_of_fin3, hμ]
  simp only [map_add, map_sub, map_mul, map_neg, map_one, map_zero]; ring

/-- Complex eigenvalues of $J(E_1)$: roots are $\{-1, (c - b - a b) / (1 + a), 0\}$. -/
theorem aeval_charpoly_jacobian_E₁_eq_zero_iff {P : Params} (ha : P.a + 1 ≠ 0) (hd : P.d ≠ 0)
    (hr : P.r ≠ 0) (z : ℂ) :
    aeval z (P.jacobian E₁).charpoly = 0 ↔
      z = -1 ∨ z = (((P.c - P.b - P.a * P.b) / (1 + P.a) : ℝ) : ℂ) ∨ z = 0 := by
  rw [charpoly_jacobian_E₁ ha hd hr]
  simp only [map_mul, map_sub, map_add, map_one, aeval_X, aeval_C, mul_eq_zero, sub_eq_zero]
  change ((z + 1 = 0 ∨ z = (((P.c - P.b - P.a * P.b) / (1 + P.a) : ℝ) : ℂ)) ∨ z = 0) ↔ _
  exact ⟨fun h ↦ h.elim (fun h12 ↦ h12.elim (fun h1 ↦ Or.inl (eq_neg_of_add_eq_zero_left h1))
      (fun h2 ↦ Or.inr (Or.inl h2))) (fun hz ↦ Or.inr (Or.inr hz)),
    fun h ↦ h.elim (fun h1 ↦ Or.inl (Or.inl (by rw [h1, neg_add_cancel]))) (fun h23 ↦ h23.elim
      (fun h2 ↦ Or.inl (Or.inr h2)) Or.inr)⟩

/-- **Zero eigenvalue (non-hyperbolicity) of $J(E_1)$**. -/
theorem aeval_zero_charpoly_jacobian_E₁ {P : Params} (ha : P.a + 1 ≠ 0) (hd : P.d ≠ 0)
    (hr : P.r ≠ 0) : aeval (0 : ℂ) (P.jacobian E₁).charpoly = 0 :=
  (aeval_charpoly_jacobian_E₁_eq_zero_iff ha hd hr 0).mpr (Or.inr (Or.inr rfl))

/-- **Failure of Hurwitz stability of $J(E_1)$** due to its zero eigenvalue. -/
theorem not_isHurwitzStable_jacobian_E₁ {P : Params} (ha : P.a + 1 ≠ 0) (hd : P.d ≠ 0)
    (hr : P.r ≠ 0) : ¬ (P.jacobian E₁).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]; intro h
  have h0 := h 0 (aeval_zero_charpoly_jacobian_E₁ ha hd hr); norm_num at h0

/-- Sign criterion for positivity of $\xi_2 = (c - b - a b) / (1 + a)$ when `P` is positive. -/
theorem eigenvalue_E₁_pos_iff {P : Params} (hP : P.IsPositive) :
    0 < (P.c - P.b - P.a * P.b) / (1 + P.a) ↔ P.a * P.b < P.c - P.b := by
  rw [div_pos_iff_of_pos_right (by linarith [hP.a_pos]), sub_pos]

/-- Sign criterion for negativity of $\xi_2 = (c - b - a b) / (1 + a)$ when `P` is positive. -/
theorem eigenvalue_E₁_neg_iff {P : Params} (hP : P.IsPositive) :
    (P.c - P.b - P.a * P.b) / (1 + P.a) < 0 ↔ P.c - P.b < P.a * P.b := by
  rw [div_neg_iff]; have ha : 0 < 1 + P.a := by linarith [hP.a_pos]
  exact ⟨fun h ↦ by rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith,
    fun h ↦ Or.inr ⟨by linarith, ha⟩⟩

/-- **Explicit Jacobian at any positive planar equilibrium** ($u_0 > 0$, $u_1 > 0$, $u_2 = 0$). -/
theorem jacobian_of_isEquilibrium_planar {P : Params} (hP : P.IsPositive) {u : Fin 3 → ℝ}
    (hx : 0 < u 0) (hy : 0 < u 1) (hz : u 2 = 0) (heq : P.IsEquilibrium u) :
    P.jacobian u = Matrix.of
      ![![1 - 2 * u 0 - (1 - u 0) * (P.a - u 0 ^ 2) / (P.a + u 0 ^ 2),
          -P.s * u 0 / (P.a + u 0 ^ 2), 0],
        ![P.c * (1 - u 0) * (P.a - u 0 ^ 2) / (P.s * (P.a + u 0 ^ 2)), 0, -u 1 / (P.d + u 1)],
        ![0, 0, 0]] := by
  obtain ⟨_, hquad, hu1⟩ := (isEquilibrium_planar_iff hP hx hy hz).mp heq
  have hax_ne : P.a + u 0 ^ 2 ≠ 0 := by positivity [hP.a_pos]
  have hs_ne : P.s ≠ 0 := hP.s_pos.ne'
  have hdy_ne : P.d + u 1 ≠ 0 := by positivity [hP.d_pos]
  have hry_ne : P.r + u 1 ≠ 0 := by positivity [hP.r_pos]
  have hcb : P.c * u 0 = P.b * (P.a + u 0 ^ 2) := by linarith
  exact eq_matrix_of_fin3
    (by rw [Params.jacobian_zero_zero, hu1]; field_simp)
    (by rw [Params.jacobian_zero_one]; ring) rfl
    (by rw [Params.jacobian_one_zero, hu1]; field_simp)
    (by rw [Params.jacobian_one_one, hz]; field_simp; linear_combination (P.d + u 1) ^ 2 * hcb)
    (by rw [Params.jacobian_one_two]; ring) rfl
    (by rw [Params.jacobian_two_one, hz]; field_simp; ring)
    (by rw [Params.jacobian_two_two, hz]; ring)

/-- **Explicit Jacobian at $E_2 = (\bar{x}, \bar{y}, 0)$ under `\label{cond}`**. -/
theorem jacobian_E₂ {P : Params} (hP : P.IsPositive) (hx : P.c / (2 * P.b) < 1)
    (hdisc : P.c ^ 2 - 4 * P.a * P.b ^ 2 = 0) :
    P.jacobian P.E₂ = Matrix.of
      ![![1 - 2 * P.planarX - (1 - P.planarX) * (P.a - P.planarX ^ 2) / (P.a + P.planarX ^ 2),
          -P.s * P.planarX / (P.a + P.planarX ^ 2), 0],
        ![P.c * (1 - P.planarX) * (P.a - P.planarX ^ 2) / (P.s * (P.a + P.planarX ^ 2)),
          0, -P.planarY / (P.d + P.planarY)],
        ![0, 0, 0]] :=
  jacobian_of_isEquilibrium_planar hP (planarX_pos hP) (planarY_pos hP hx) (Params.E₂_apply_two P)
    (isEquilibrium_E₂ hP hx hdisc)

/-- **Characteristic polynomial at any positive planar equilibrium**:
`(P.jacobian u).charpoly = (X ^ 2 - C P_tr * X + C Q_det) * X` with planar trace $P_{\mathrm{tr}}$
and planar determinant $Q_{\mathrm{det}}$. -/
theorem charpoly_jacobian_of_isEquilibrium_planar {P : Params} (hP : P.IsPositive)
    {u : Fin 3 → ℝ} (hx : 0 < u 0) (hy : 0 < u 1) (hz : u 2 = 0) (heq : P.IsEquilibrium u) :
    (P.jacobian u).charpoly =
      (X ^ 2 -
        C (1 - 2 * u 0 - (1 - u 0) * (P.a - u 0 ^ 2) / (P.a + u 0 ^ 2)) * X +
        C (P.c * u 0 * (1 - u 0) * (P.a - u 0 ^ 2) / (P.a + u 0 ^ 2) ^ 2)) * X := by
  have hs_ne : P.s ≠ 0 := hP.s_pos.ne'
  have hax_ne : P.a + u 0 ^ 2 ≠ 0 := by positivity [hP.a_pos]
  set P_tr : ℝ := 1 - 2 * u 0 - (1 - u 0) * (P.a - u 0 ^ 2) / (P.a + u 0 ^ 2)
  set Q_det : ℝ := P.c * u 0 * (1 - u 0) * (P.a - u 0 ^ 2) / (P.a + u 0 ^ 2) ^ 2
  have htr : P_tr + 0 + 0 = P_tr := by ring
  have hmin : (P_tr * 0 - -P.s * u 0 / (P.a + u 0 ^ 2) *
      (P.c * (1 - u 0) * (P.a - u 0 ^ 2) / (P.s * (P.a + u 0 ^ 2)))) +
      (P_tr * 0 - 0 * 0) + (0 * 0 - -u 1 / (P.d + u 1) * 0) = Q_det := by
    dsimp only [Q_det]; field_simp; ring
  have hdet : (P_tr * 0 - -P.s * u 0 / (P.a + u 0 ^ 2) *
      (P.c * (1 - u 0) * (P.a - u 0 ^ 2) / (P.s * (P.a + u 0 ^ 2)))) * 0 -
      (P_tr * 0 - -P.s * u 0 / (P.a + u 0 ^ 2) * 0) * (-u 1 / (P.d + u 1)) +
      (P.c * (1 - u 0) * (P.a - u 0 ^ 2) / (P.s * (P.a + u 0 ^ 2)) * 0 - 0 * 0) * 0 = 0 := by ring
  rw [jacobian_of_isEquilibrium_planar hP hx hy hz heq, charpoly_matrix_of_fin3]
  change X ^ 3 - C (P_tr + 0 + 0) * X ^ 2 + C _ * X - C _ = (X ^ 2 - C P_tr * X + C Q_det) * X
  rw [htr, hmin, hdet, map_zero]; ring

/-- **Characteristic polynomial of $J(E_2)$ under `\label{cond}`**. -/
theorem charpoly_jacobian_E₂ {P : Params} (hP : P.IsPositive) (hx : P.c / (2 * P.b) < 1)
    (hdisc : P.c ^ 2 - 4 * P.a * P.b ^ 2 = 0) :
    (P.jacobian P.E₂).charpoly =
      (X ^ 2 - C (1 - 2 * P.planarX - (1 - P.planarX) * (P.a - P.planarX ^ 2) /
        (P.a + P.planarX ^ 2)) * X + C (P.c * P.planarX * (1 - P.planarX) *
        (P.a - P.planarX ^ 2) / (P.a + P.planarX ^ 2) ^ 2)) * X :=
  charpoly_jacobian_of_isEquilibrium_planar hP (planarX_pos hP) (planarY_pos hP hx)
    (Params.E₂_apply_two P) (isEquilibrium_E₂ hP hx hdisc)

/-- **Zero eigenvalue (non-hyperbolicity) at any positive planar equilibrium**. -/
theorem aeval_zero_charpoly_jacobian_planar {P : Params} (hP : P.IsPositive) {u : Fin 3 → ℝ}
    (hx : 0 < u 0) (hy : 0 < u 1) (hz : u 2 = 0) (heq : P.IsEquilibrium u) :
    aeval (0 : ℂ) (P.jacobian u).charpoly = 0 := by
  rw [charpoly_jacobian_of_isEquilibrium_planar hP hx hy hz heq, map_mul, aeval_X, mul_zero]

/-- **Zero eigenvalue (non-hyperbolicity) of $J(E_2)$ under `\label{cond}`**. -/
theorem aeval_zero_charpoly_jacobian_E₂ {P : Params} (hP : P.IsPositive)
    (hx : P.c / (2 * P.b) < 1) (hdisc : P.c ^ 2 - 4 * P.a * P.b ^ 2 = 0) :
    aeval (0 : ℂ) (P.jacobian P.E₂).charpoly = 0 :=
  aeval_zero_charpoly_jacobian_planar hP (planarX_pos hP) (planarY_pos hP hx)
    (Params.E₂_apply_two P) (isEquilibrium_E₂ hP hx hdisc)

/-- **Failure of Hurwitz stability at any positive planar equilibrium** due to eigenvalue $0$. -/
theorem not_isHurwitzStable_jacobian_of_isEquilibrium_planar {P : Params}
    (hP : P.IsPositive) {u : Fin 3 → ℝ} (hx : 0 < u 0) (hy : 0 < u 1) (hz : u 2 = 0)
    (heq : P.IsEquilibrium u) : ¬ (P.jacobian u).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]; intro h
  have h0 := h 0 (aeval_zero_charpoly_jacobian_planar hP hx hy hz heq); norm_num at h0

/-- **Failure of Hurwitz stability of $J(E_2)$ under `\label{cond}`**. -/
theorem not_isHurwitzStable_jacobian_E₂ {P : Params} (hP : P.IsPositive)
    (hx : P.c / (2 * P.b) < 1) (hdisc : P.c ^ 2 - 4 * P.a * P.b ^ 2 = 0) :
    ¬ (P.jacobian P.E₂).IsHurwitzStable :=
  not_isHurwitzStable_jacobian_of_isEquilibrium_planar hP (planarX_pos hP)
    (planarY_pos hP hx) (Params.E₂_apply_two P) (isEquilibrium_E₂ hP hx hdisc)

/-- **Explicit Jacobian at any interior coexistence equilibrium $E^* = (x^*, y^*, z^*)$**. -/
theorem jacobian_interiorEq {P : Params} (hP : P.IsPositive) {u : Fin 3 → ℝ}
    (hu : P.IsInteriorEq u) : P.jacobian u = Matrix.of
      ![![1 - 2 * u 0 - (1 - u 0) * (P.a - u 0 ^ 2) / (P.a + u 0 ^ 2),
          -P.s * u 0 / (P.a + u 0 ^ 2), 0],
        ![P.c * (1 - u 0) * (P.a - u 0 ^ 2) / (P.s * (P.a + u 0 ^ 2)),
          u 1 * u 2 / (u 1 + P.d) ^ 2, -u 1 / (P.d + u 1)],
        ![0, P.p * u 2 ^ 2 / (u 1 + P.r), 0]] := by
  obtain ⟨_, hu1, _, hcub, _, hu2⟩ := (isInteriorEq_iff_coords hP).mp hu
  obtain ⟨_, hy_pos, _⟩ := mem_posOctant_iff.mp (Params.isInteriorEq_iff.mp hu).1
  have hax_ne : P.a + u 0 ^ 2 ≠ 0 := by positivity [hP.a_pos]
  have hs_ne : P.s ≠ 0 := hP.s_pos.ne'
  have hyd_ne : u 1 + P.d ≠ 0 := by positivity [hP.d_pos]
  have hyr_ne : u 1 + P.r ≠ 0 := by positivity [hP.r_pos]
  have hsy : P.s * u 1 = (1 - u 0) * (P.a + u 0 ^ 2) := by
    rw [hu1]; rw [Params.interiorCubic_def] at hcub; linear_combination hcub
  have hz_rel : -P.b + P.c * u 0 / (P.a + u 0 ^ 2) = u 2 / (u 1 + P.d) := by
    rw [hu2, Params.zstarOf_def, ← hu1]; field_simp
  have hq_rel : P.q = P.p * (u 1 + P.r) := by
    rw [show u 1 + P.r = P.q / P.p by rw [hu1, Params.ystar_def]; ring,
      mul_div_cancel₀ _ hP.p_pos.ne']
  exact eq_matrix_of_fin3
    (by rw [Params.jacobian_zero_zero,
          show P.s * u 1 * (P.a - u 0 ^ 2) = (P.s * u 1) * (P.a - u 0 ^ 2) by ring, hsy]
        field_simp)
    (by rw [Params.jacobian_zero_one]; ring) rfl
    (by have hu1_eq : u 1 = (1 - u 0) * (P.a + u 0 ^ 2) / P.s := by
          rw [eq_div_iff hs_ne]; linear_combination hsy
        rw [Params.jacobian_one_zero, hu1_eq]; field_simp)
    (by rw [Params.jacobian_one_one, hz_rel, show P.d + u 1 = u 1 + P.d from add_comm _ _]
        field_simp; ring)
    (by rw [Params.jacobian_one_two]; ring) rfl
    (by rw [Params.jacobian_two_one, hq_rel, show P.r + u 1 = u 1 + P.r from add_comm _ _]
        field_simp)
    (by rw [Params.jacobian_two_two, hq_rel, mul_div_cancel_right₀ _ hyr_ne, sub_self, mul_zero])

/-- Trace identity `(P.jacobian u).trace = -P.charA1 u` at any interior equilibrium. -/
theorem trace_jacobian_interiorEq {P : Params} (hP : P.IsPositive) {u : Fin 3 → ℝ}
    (hu : P.IsInteriorEq u) : (P.jacobian u).trace = -P.charA1 u := by
  rw [jacobian_interiorEq hP hu, trace_matrix_of_fin3, Params.charA1_def]; ring

/-- Order-$2$ principal minor sum identity `(P.jacobian u).principalMinorSum 2 = P.charA2 u` at
any interior equilibrium. -/
theorem principalMinorSum_two_jacobian_interiorEq {P : Params} (hP : P.IsPositive)
    {u : Fin 3 → ℝ} (hu : P.IsInteriorEq u) : (P.jacobian u).principalMinorSum 2 = P.charA2 u := by
  have hy_pos : 0 < u 1 := (mem_posOctant_iff.mp (Params.isInteriorEq_iff.mp hu).1).2.1
  have hs_ne : P.s ≠ 0 := hP.s_pos.ne'; have hax_ne : P.a + u 0 ^ 2 ≠ 0 := by positivity [hP.a_pos]
  have hyd_ne : u 1 + P.d ≠ 0 := by positivity [hP.d_pos]
  have hyr_ne : u 1 + P.r ≠ 0 := by positivity [hP.r_pos]
  have hm01 : -P.s * u 0 / (P.a + u 0 ^ 2) *
      (P.c * (1 - u 0) * (P.a - u 0 ^ 2) / (P.s * (P.a + u 0 ^ 2))) =
      -(P.c * u 0 * (1 - u 0) * (P.a - u 0 ^ 2) / (P.a + u 0 ^ 2) ^ 2) := by field_simp
  have hm12 : -u 1 / (P.d + u 1) * (P.p * u 2 ^ 2 / (u 1 + P.r)) =
      -(P.p * u 1 * u 2 ^ 2 / ((u 1 + P.d) * (u 1 + P.r))) := by
    rw [show P.d + u 1 = u 1 + P.d from add_comm _ _]; field_simp
  rw [jacobian_interiorEq hP hu, principalMinorSum_two_matrix_of_fin3, Params.charA2_def]
  linear_combination -hm01 - hm12

/-- Determinant identity `(P.jacobian u).det = -P.charA3 u` at any interior equilibrium. -/
theorem det_jacobian_interiorEq {P : Params} (hP : P.IsPositive) {u : Fin 3 → ℝ}
    (hu : P.IsInteriorEq u) : (P.jacobian u).det = -P.charA3 u := by
  have hy_pos : 0 < u 1 := (mem_posOctant_iff.mp (Params.isInteriorEq_iff.mp hu).1).2.1
  have hyd_ne : u 1 + P.d ≠ 0 := by positivity [hP.d_pos]
  have hyr_ne : u 1 + P.r ≠ 0 := by positivity [hP.r_pos]
  rw [jacobian_interiorEq hP hu, det_matrix_of_fin3, Params.charA3_def,
    show P.d + u 1 = u 1 + P.d from add_comm _ _]; field_simp; ring

/-- **Cubic characteristic polynomial of $J(E^*)$**. -/
theorem charpoly_jacobian_interiorEq {P : Params} (hP : P.IsPositive) {u : Fin 3 → ℝ}
    (hu : P.IsInteriorEq u) : (P.jacobian u).charpoly =
      X ^ 3 + C (P.charA1 u) * X ^ 2 + C (P.charA2 u) * X + C (P.charA3 u) := by
  rw [Matrix.charpoly_fin_three, trace_jacobian_interiorEq hP hu,
    principalMinorSum_two_jacobian_interiorEq hP hu, det_jacobian_interiorEq hP hu,
    map_neg, map_neg]; ring

/-- The $5 \times 5$ Sylvester matrix of $F(\xi) = \xi^3 + A_1 \xi^2 + A_2 \xi + A_3$ and
$F'(\xi) = 3 \xi^2 + 2 A_1 \xi + A_2$, defined via `Polynomial.sylvesterMatrixMonicCubic`. -/
abbrev sylvesterCubicMatrix (A₁ A₂ A₃ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Polynomial.sylvesterMatrixMonicCubic A₁ A₂ A₃

/-- Explicit $5 \times 5$ entry representation of `sylvesterCubicMatrix`. -/
theorem sylvesterCubicMatrix_eq_matrix (A₁ A₂ A₃ : ℝ) :
    sylvesterCubicMatrix A₁ A₂ A₃ = Matrix.of ![![1, A₁, A₂, A₃, 0], ![0, 1, A₁, A₂, A₃],
      ![3, 2 * A₁, A₂, 0, 0], ![0, 3, 2 * A₁, A₂, 0], ![0, 0, 3, 2 * A₁, A₂]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- **Exact $5 \times 5$ Sylvester determinant formula for the monic cubic discriminant**. -/
theorem neg_det_sylvesterCubicMatrix (A₁ A₂ A₃ : ℝ) :
    -(sylvesterCubicMatrix A₁ A₂ A₃).det =
      18 * A₁ * A₂ * A₃ + (A₁ * A₂) ^ 2 - 4 * A₃ * A₁ ^ 3 - 4 * A₂ ^ 3 - 27 * A₃ ^ 2 := by
  rw [sylvesterCubicMatrix, Polynomial.det_sylvesterMatrixMonicCubic_eq, neg_neg,
    Polynomial.monicCubicDiscriminant_def]

/-- **Sylvester determinant representation of `Params.charDiscriminant`**. -/
theorem neg_det_sylvesterMatrix_eq_charDiscriminant (P : Params) (u : Fin 3 → ℝ) :
    -(sylvesterCubicMatrix (P.charA1 u) (P.charA2 u) (P.charA3 u)).det =
      P.charDiscriminant u := by
  rw [Params.charDiscriminant_def, neg_det_sylvesterCubicMatrix]

end Papers.arxiv_2401_06734

end
