module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shuvojit Mondal and Nandadulal Bairagi,
"On the stability of fractional order Leslie-Gower type model with non-monotone functional
response of intermediate predator", arXiv:2401.06734 (v1), https://arxiv.org/abs/2401.06734.
Original paper copyright (c) 2024 Shuvojit Mondal and Nandadulal Bairagi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.CaputoODE.Matignon
public import PaperLib.Analysis.ODE.CaputoODE.MatignonInstability
public import PaperLib.Analysis.ODE.FractionalStability
public import Papers.arxiv_2401_06734.Equilibria
public import Papers.arxiv_2401_06734.WellPosedness

import Mathlib.Analysis.Complex.Arg

/-!
# Local Stability of Boundary and Interior Equilibria and Numerical Examples

Formalizes Section 3 local stability analysis and Section 4 numerical stability examples of
Mondal and Bairagi (`arXiv:2401.06734v1`):

1. **Matignon sectorial linearization criteria (Theorem 3)**:
   - `paper_theorem3_matignon_stability`,
     `Params.IsPositive.isCaputoAsymptoticallyStable_on_safeDomain_of_sectorial`,
     `Params.IsPositive.isCaputoAsymptoticallyStable_of_sectorial`, and
     `paper_theorem3_matignon_instability`.
2. **Boundary equilibria $E_0$, $E_1$, $E_2$ (Section 3, pp. 7–8)**:
   - $E_0 = (0, 0, 0)$: universal Lyapunov instability for all $m \in (0, 1]$ via $\xi_1 = 1 > 0$
     (`Params.IsPositive.not_isCaputoLyapunovStable_E₀`), with $\xi_2 = -b < 0$ and $\xi_3 = 0$.
   - $E_1 = (1, 0, 0)$: instability when $a b < c - b$
     (`Params.IsPositive.not_isCaputoLyapunovStable_E₁_of_gt`) and sectorial angle bounds
     $|\arg(\xi_1)| = |\arg(\xi_2)| = \pi > m \pi / 2$ along the nonzero eigenvalues when
     $c - b < a b$ (`Params.IsPositive.eigenvalues_E₁_xy_sector_of_lt`).
   - $E_2 = (\bar{x}, \bar{y}, 0)$ under `\label{cond}`: proof that $a = \bar{x}^2$
     (`Params.IsPositive.a_eq_planarX_sq`), characteristic polynomial factorization
     $(X - C(1 - 2\bar{x})) X^2$ (`Params.IsPositive.charpoly_jacobian_E₂_of_cond`), and
     instability for $\bar{x} < 1 / 2$
     (`Params.IsPositive.not_isCaputoLyapunovStable_E₂_of_planarX_lt_half`).
3. **Interior coexistence stability criteria (Theorem 4, (i)–(iv))**:
   - `Params.charDiscriminant_eq_monicCubicDiscriminant`,
     `Params.IsPositive.isCaputoAsymptoticallyStable_interiorEq_of_disc_pos`,
     `Params.IsPositive.isCaputoAsymptoticallyStable_interiorEq_of_disc_neg_lt_two_thirds`,
     `Params.IsPositive.not_isCaputoLyapunovStable_interiorEq_of_disc_neg_gt_two_thirds`,
     `Params.IsPositive.isCaputoAsymptoticallyStable_interiorEq_of_disc_neg_hopf`, and the
     positive-discriminant witness `exists_dimParams_interiorEq_disc_pos`.
4. **Section 4 numerical stability examples (Examples 3 and 4)**:
   - `existsUnique_interiorEq_example3`, `example3_dimensional_equilibrium_bounds`,
     `example3_interiorEq_asymptoticallyStable`, `existsUnique_interiorEq_example4`,
     `example4_dimensional_equilibrium_bounds`, and `example4_interiorEq_not_lyapunovStable`.

## Main declarations

- `Params.IsPositive.posOctant_subset_safeDomain`, `Params.IsPositive.E₀_mem_safeDomain`,
  `Params.IsPositive.E₁_mem_safeDomain`, `Params.IsPositive.E₂_mem_safeDomain`,
  `Params.IsPositive.continuousOn_vectorField_posOctant`,
  `Params.IsPositive.hasFDerivAt_vectorField_of_mem_safeDomain`.
- `paper_theorem3_matignon_stability`,
  `Params.IsPositive.isCaputoAsymptoticallyStable_on_safeDomain_of_sectorial`,
  `Params.IsPositive.isCaputoAsymptoticallyStable_of_sectorial`,
  `paper_theorem3_matignon_instability`.
- `Params.IsPositive.not_isCaputoLyapunovStable_E₀`,
  `Params.IsPositive.not_isCaputoLyapunovStable_E₁_of_gt`,
  `Params.IsPositive.eigenvalues_E₁_xy_sector_of_lt`,
  `Params.IsPositive.a_eq_planarX_sq`,
  `Params.IsPositive.charpoly_jacobian_E₂_of_cond`,
  `Params.IsPositive.not_isCaputoLyapunovStable_E₂_of_planarX_lt_half`,
  `Params.IsPositive.eigenvalue_E₂_sector_of_half_lt_planarX`.
- `Params.charDiscriminant_eq_monicCubicDiscriminant`,
  `Params.IsPositive.isCaputoAsymptoticallyStable_interiorEq_of_disc_pos`,
  `Params.IsPositive.isCaputoAsymptoticallyStable_interiorEq_of_disc_neg_lt_two_thirds`,
  `Params.IsPositive.not_isCaputoLyapunovStable_interiorEq_of_disc_neg_gt_two_thirds`,
  `Params.IsPositive.isCaputoAsymptoticallyStable_interiorEq_of_disc_neg_hopf`,
  `discPosInteriorEqDimParams`, `exists_dimParams_interiorEq_disc_pos`.
- `existsUnique_interiorEq_example3`, `example3_dimensional_equilibrium_bounds`,
  `example3_char_invariants_signs`, `example3_interiorEq_asymptoticallyStable`,
  `existsUnique_interiorEq_example4`, `example4_dimensional_equilibrium_bounds`,
  `example4_char_invariants_signs`, `example4_interiorEq_not_lyapunovStable`.

## Source correspondence

- Source file: `Paper_6_Arxiv_January_24.tex` (`arXiv:2401.06734v1`).
- Section 3 (`Existence and stability of equilibria`, pp. 6–8):
  - Theorem 3: `paper_theorem3_matignon_stability`,
    `Params.IsPositive.isCaputoAsymptoticallyStable_of_sectorial`,
    `paper_theorem3_matignon_instability`.
  - Stability/instability of $E_0$, $E_1$, and $E_2$:
    `Params.IsPositive.not_isCaputoLyapunovStable_E₀`,
    `Params.IsPositive.not_isCaputoLyapunovStable_E₁_of_gt`,
    `Params.IsPositive.eigenvalues_E₁_xy_sector_of_lt`,
    `Params.IsPositive.charpoly_jacobian_E₂_of_cond`,
    `Params.IsPositive.not_isCaputoLyapunovStable_E₂_of_planarX_lt_half`.
  - Theorem 4 (`\label{Interior Stability}`, (i)–(iv)):
    `Params.IsPositive.isCaputoAsymptoticallyStable_interiorEq_of_disc_pos`,
    `Params.IsPositive.isCaputoAsymptoticallyStable_interiorEq_of_disc_neg_lt_two_thirds`,
    `Params.IsPositive.not_isCaputoLyapunovStable_interiorEq_of_disc_neg_gt_two_thirds`,
    `Params.IsPositive.isCaputoAsymptoticallyStable_interiorEq_of_disc_neg_hopf`.
- Section 4 (`Numerical Simulations`, Examples 3 and 4, p. 12):
  - Example 3: `existsUnique_interiorEq_example3`, `example3_dimensional_equilibrium_bounds`,
    `example3_interiorEq_asymptoticallyStable`.
  - Example 4: `existsUnique_interiorEq_example4`, `example4_dimensional_equilibrium_bounds`,
    `example4_interiorEq_not_lyapunovStable`.

## Formalization Notes

- **Spectrum and stability of $E_2$ under `\label{cond}` (`arXiv:2401.06734v1`, Section 3, p. 7)**:
  Under `\label{cond}` ($c / (2 b) < 1$ and $c^2 - 4 a b^2 = 0$), $\bar{x} = c / (2 b)$ satisfies
  $a = \bar{x}^2$ (`Params.IsPositive.a_eq_planarX_sq`). Consequently, the planar determinant
  invariant $Q = c \bar{x} (1 - \bar{x}) (a - \bar{x}^2) / (a + \bar{x}^2)^2$ vanishes identically
  and $P = 1 - 2 \bar{x}$, so $(P.\mathrm{jacobian}\ P.E_2).\mathrm{charpoly} =
  (X - C(1 - 2\bar{x})) X^2$ (`Params.IsPositive.charpoly_jacobian_E₂_of_cond`). Whenever
  $\bar{x} < 1 / 2$ (equivalently $c < b$), $\xi_1 = 1 - 2 \bar{x} > 0$ and $E_2$ is Lyapunov
  unstable for all $m \in (0, 1]$
  (`Params.IsPositive.not_isCaputoLyapunovStable_E₂_of_planarX_lt_half`).
- **Dimensional vs. dimensionless equilibrium coordinates in Example 3 (`arXiv:2401.06734v1`,
  Section 4, Example 3, p. 12)**:
  For `example3DimParams`, the dimensionless interior equilibrium is
  $(x^*, y^*, z^*) \approx (0.7159, 1.3134, 8.7966)$ (`existsUnique_interiorEq_example3`) while
  the rescaled dimensional equilibrium is $(X^*, Y^*, Z^*) \approx (2.5772, 1.2766, 5.7002)$
  (`example3_dimensional_equilibrium_bounds`). In Example 3, the text lists the dimensional triple
  first and the dimensionless triple second when applying Theorem 4(ii) to $A_1, A_2, A_3$ and
  $D(F)$ evaluated at $(x^*, y^*, z^*)$.
-/

public section

open Filter Matrix PaperLib Polynomial Set
open scoped ContDiff Real Topology

namespace Papers.arxiv_2401_06734

/-! ### 1. Open Regularity Domain and Matignon Linearization Criteria (Theorem 3) -/

/-- For positive parameters `P`, `posOctant` is contained in `P.safeDomain`. -/
theorem Params.IsPositive.posOctant_subset_safeDomain {P : Params} (hP : P.IsPositive) :
    posOctant ⊆ P.safeDomain :=
  posOctant_subset_nonnegOctant.trans hP.nonnegOctant_subset_safeDomain

/-- `E₀` belongs to `P.safeDomain` for positive parameters `P`. -/
theorem Params.IsPositive.E₀_mem_safeDomain {P : Params} (hP : P.IsPositive) :
    E₀ ∈ P.safeDomain :=
  hP.nonnegOctant_subset_safeDomain E₀_mem_nonnegOctant

/-- `E₁` belongs to `P.safeDomain` for positive parameters `P`. -/
theorem Params.IsPositive.E₁_mem_safeDomain {P : Params} (hP : P.IsPositive) :
    E₁ ∈ P.safeDomain :=
  hP.nonnegOctant_subset_safeDomain E₁_mem_nonnegOctant

/-- `P.E₂` belongs to `P.safeDomain` when `P` is positive and $c / (2 b) < 1$. -/
theorem Params.IsPositive.E₂_mem_safeDomain {P : Params} (hP : P.IsPositive)
    (hx : P.c / (2 * P.b) < 1) : P.E₂ ∈ P.safeDomain :=
  hP.nonnegOctant_subset_safeDomain (E₂_mem_nonnegOctant hP hx)

/-- `P.vectorField` is continuous on `posOctant` for positive parameters `P`. -/
theorem Params.IsPositive.continuousOn_vectorField_posOctant {P : Params} (hP : P.IsPositive) :
    ContinuousOn P.vectorField posOctant :=
  hP.continuousOn_vectorField_safeDomain.mono hP.posOctant_subset_safeDomain

/-- `P.vectorField` has Fréchet derivative `(P.jacobian u).mulVecLin` at every
`u ∈ P.safeDomain`. -/
theorem Params.IsPositive.hasFDerivAt_vectorField_of_mem_safeDomain {P : Params} (hP : P.IsPositive)
    {u : Fin 3 → ℝ} (hu : u ∈ P.safeDomain) :
    HasFDerivAt P.vectorField (LinearMap.toContinuousLinearMap (P.jacobian u).mulVecLin) u := by
  have hd : u 1 + P.d ≠ 0 := by
    have := hP.d_pos; linarith [P.mem_safeDomain_iff.mp hu, min_le_left P.d P.r]
  have hr : u 1 + P.r ≠ 0 := by
    have := hP.r_pos; linarith [P.mem_safeDomain_iff.mp hu, min_le_right P.d P.r]
  exact P.hasFDerivAt_vectorField hP.a_pos hd hr

/-- **Theorem 3 (`\label{Stability condition}`, Matignon sectorial stability)**:
for an autonomous Caputo fractional system $({}^C_{t_0} D^m_t x)(t) = f(x(t))$ of order
$m \in (0, 1]$ on an open set $U \subseteq \mathbb{R}^n$, if $x^* \in U$ satisfies $f(x^*) = 0$,
$f$ is continuous on $U$ and Fréchet differentiable at $x^*$, and every eigenvalue $\lambda$ of
$J = D f(x^*)$ satisfies $\lambda \ne 0$ and $|\arg(\lambda)| > m \pi / 2$, then $x^*$ is both
Lyapunov stable and locally asymptotically stable in $U$. -/
theorem paper_theorem3_matignon_stability {n : ℕ} {m t₀ : ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {xstar : Fin n → ℝ} (hxstar : xstar ∈ U)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf_cont : ContinuousOn f U) (hf_eq : f xstar = 0)
    {J : Matrix (Fin n) (Fin n) ℝ}
    (hf_deriv : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) xstar)
    (heig : ∀ lam : ℂ, aeval lam J.charpoly = 0 →
      lam ≠ 0 ∧ m * Real.pi / 2 < |Complex.arg lam|) :
    ODE.IsCaputoLyapunovStableOn m f t₀ U xstar ∧
      ODE.IsCaputoAsymptoticallyStable m f t₀ U xstar :=
  ODE.isCaputoAsymptoticallyStable_of_hasFDerivAt_sectorial
    hm0 hm1 hU hxstar hf_cont hf_eq hf_deriv heig

/-- Specialization of Theorem 3 to `P.vectorField` on
`P.safeDomain`. -/
theorem Params.IsPositive.isCaputoAsymptoticallyStable_on_safeDomain_of_sectorial
    {P : Params} (hP : P.IsPositive) {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    {ustar : Fin 3 → ℝ} (hu_dom : ustar ∈ P.safeDomain) (heq : P.IsEquilibrium ustar)
    (heig : ∀ lam : ℂ, aeval lam (P.jacobian ustar).charpoly = 0 →
      lam ≠ 0 ∧ m * Real.pi / 2 < |Complex.arg lam|) :
    ODE.IsCaputoLyapunovStableOn m P.vectorField 0 P.safeDomain ustar ∧
      ODE.IsCaputoAsymptoticallyStable m P.vectorField 0 P.safeDomain ustar :=
  paper_theorem3_matignon_stability hm0 hm1 P.isOpen_safeDomain hu_dom
    hP.continuousOn_vectorField_safeDomain heq
    (hP.hasFDerivAt_vectorField_of_mem_safeDomain hu_dom) heig

/-- Specialization of Theorem 3 to `P.vectorField` on
`posOctant`. -/
theorem Params.IsPositive.isCaputoAsymptoticallyStable_of_sectorial
    {P : Params} (hP : P.IsPositive) {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    {ustar : Fin 3 → ℝ} (hu_pos : ustar ∈ posOctant) (heq : P.IsEquilibrium ustar)
    (heig : ∀ lam : ℂ, aeval lam (P.jacobian ustar).charpoly = 0 →
      lam ≠ 0 ∧ m * Real.pi / 2 < |Complex.arg lam|) :
    ODE.IsCaputoLyapunovStableOn m P.vectorField 0 posOctant ustar ∧
      ODE.IsCaputoAsymptoticallyStable m P.vectorField 0 posOctant ustar :=
  paper_theorem3_matignon_stability hm0 hm1 isOpen_posOctant hu_pos
    hP.continuousOn_vectorField_posOctant heq
    (hP.hasFDerivAt_vectorField_of_mem_safeDomain (hP.posOctant_subset_safeDomain hu_pos)) heig

/-- **Matignon sectorial instability criterion (Theorem 3 converse)**:
if $J = D f(x^*)$ at $x^*$ admits a nonzero eigenvalue $\lambda \in \mathbb{C}$ with
$|\arg(\lambda)| < m \pi / 2$, then $x^*$ is not Lyapunov stable in $U$. -/
theorem paper_theorem3_matignon_instability {n : ℕ} {m t₀ : ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1)
    {U : Set (Fin n → ℝ)} {xstar : Fin n → ℝ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf_eq : f xstar = 0)
    {J : Matrix (Fin n) (Fin n) ℝ}
    (hf_deriv : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) xstar)
    {lam : ℂ} (hlam_ne : lam ≠ 0) (hlam_eig : aeval lam J.charpoly = 0)
    (harg : |Complex.arg lam| < m * Real.pi / 2) :
    ¬ ODE.IsCaputoLyapunovStableOn m f t₀ U xstar :=
  ODE.not_isCaputoLyapunovStable_of_hasFDerivAt_unstable
    hm0 hm1 hf_eq hf_deriv ⟨lam, hlam_eig, hlam_ne, harg⟩

/-! ### 2. Local Stability and Instability of Boundary Equilibria $E_0, E_1, E_2$ -/

private lemma abs_arg_ofReal_of_neg_gt_half_mul_pi {x m : ℝ} (hx : x < 0) (hm1 : m ≤ 1) :
    ((x : ℝ) : ℂ) ≠ 0 ∧ m * Real.pi / 2 < |Complex.arg ((x : ℝ) : ℂ)| := by
  refine ⟨Complex.ofReal_ne_zero.mpr hx.ne, ?_⟩
  rw [Complex.arg_ofReal_of_neg hx, abs_of_pos Real.pi_pos]
  nlinarith [Real.pi_pos]

/-- At $E_0 = (0, 0, 0)$, the eigenvalue $\xi_2 = -b < 0$ satisfies
$|\arg(-b)| = \pi > m \pi / 2$ for every $m \le 1$. -/
theorem Params.IsPositive.eigenvalue_E₀_neg_sector {P : Params} (hP : P.IsPositive)
    {m : ℝ} (hm1 : m ≤ 1) :
    aeval ((-P.b : ℝ) : ℂ) (P.jacobian E₀).charpoly = 0 ∧
      ((-P.b : ℝ) : ℂ) ≠ 0 ∧ m * Real.pi / 2 < |Complex.arg ((-P.b : ℝ) : ℂ)| := by
  refine ⟨?_, abs_arg_ofReal_of_neg_gt_half_mul_pi (neg_lt_zero.mpr hP.b_pos) hm1⟩
  exact (aeval_charpoly_jacobian_E₀_eq_zero_iff
    hP.a_pos.ne' hP.d_pos.ne' hP.r_pos.ne' _).mpr (Or.inr (Or.inl (by push_cast; rfl)))

/-- **Unconditional instability of the trivial equilibrium $E_0 = (0, 0, 0)$**:
for all positive parameters `P` and every fractional order $m \in (0, 1]$, $E_0$ is not Lyapunov
stable (having eigenvalue $\xi_1 = 1 > 0$ alongside $\xi_2 = -b < 0$ and $\xi_3 = 0$). -/
theorem Params.IsPositive.not_isCaputoLyapunovStable_E₀ {P : Params} (hP : P.IsPositive)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) :
    ¬ ODE.IsCaputoLyapunovStableOn m P.vectorField 0 P.safeDomain E₀ :=
  ODE.not_isCaputoLyapunovStable_of_hasFDerivAt_pos_eigenvalue
    hm0 hm1 hP.isEquilibrium_E₀
    (hP.hasFDerivAt_vectorField_of_mem_safeDomain hP.E₀_mem_safeDomain)
    ⟨1, zero_lt_one, by rw [charpoly_jacobian_E₀ hP.a_pos.ne' hP.d_pos.ne' hP.r_pos.ne']; simp⟩

/-- **Instability of the axial equilibrium $E_1 = (1, 0, 0)$ when $a b < c - b$**:
when $P$ is positive and $a b < c - b$, the eigenvalue $\xi_2 = (c - b - a b)/(1 + a)$ is strictly
positive, so $E_1$ is not Lyapunov stable for any $m \in (0, 1]$. -/
theorem Params.IsPositive.not_isCaputoLyapunovStable_E₁_of_gt {P : Params} (hP : P.IsPositive)
    (hgt : P.a * P.b < P.c - P.b) {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) :
    ¬ ODE.IsCaputoLyapunovStableOn m P.vectorField 0 P.safeDomain E₁ := by
  have h1a : P.a + 1 ≠ 0 := by linarith [hP.a_pos]
  have hlam_pos : 0 < (P.c - P.b - P.a * P.b) / (1 + P.a) :=
    (eigenvalue_E₁_pos_iff hP).mpr hgt
  exact ODE.not_isCaputoLyapunovStable_of_hasFDerivAt_pos_eigenvalue
    hm0 hm1 hP.isEquilibrium_E₁
    (hP.hasFDerivAt_vectorField_of_mem_safeDomain hP.E₁_mem_safeDomain)
    ⟨_, hlam_pos, by rw [charpoly_jacobian_E₁ h1a hP.d_pos.ne' hP.r_pos.ne']; simp⟩

/-- **Sectorial angle bounds along the $xy$-directions at $E_1 = (1, 0, 0)$ when $c - b < a b$**:
when $P$ is positive and $c - b < a b$, both nonzero eigenvalues $\xi_1 = -1$ and
$\xi_2 = (c - b - a b)/(1 + a)$ are strictly negative real and satisfy $|\arg(\xi_i)| = \pi >
m \pi / 2$ for every $m \le 1$, while $\xi_3 = 0$ is a zero eigenvalue (non-hyperbolic). -/
theorem Params.IsPositive.eigenvalues_E₁_xy_sector_of_lt {P : Params} (hP : P.IsPositive)
    (hlt : P.c - P.b < P.a * P.b) {m : ℝ} (hm1 : m ≤ 1) :
    ((-1 : ℝ) : ℂ) ≠ 0 ∧ m * Real.pi / 2 < |Complex.arg ((-1 : ℝ) : ℂ)| ∧
      (((P.c - P.b - P.a * P.b) / (1 + P.a) : ℝ) : ℂ) ≠ 0 ∧
      m * Real.pi / 2 < |Complex.arg (((P.c - P.b - P.a * P.b) / (1 + P.a) : ℝ) : ℂ)| ∧
      ∀ lam : ℂ, aeval lam (P.jacobian E₁).charpoly = 0 → lam ≠ 0 →
        m * Real.pi / 2 < |Complex.arg lam| := by
  have h1a : P.a + 1 ≠ 0 := by linarith [hP.a_pos]
  have hxi1 := abs_arg_ofReal_of_neg_gt_half_mul_pi (neg_lt_zero.mpr zero_lt_one) hm1
  have hxi2 := abs_arg_ofReal_of_neg_gt_half_mul_pi ((eigenvalue_E₁_neg_iff hP).mpr hlt) hm1
  refine ⟨hxi1.1, hxi1.2, hxi2.1, hxi2.2, fun lam hlam hne ↦ ?_⟩
  rcases (aeval_charpoly_jacobian_E₁_eq_zero_iff h1a hP.d_pos.ne' hP.r_pos.ne' lam).mp hlam with
    rfl | rfl | rfl
  · simpa using hxi1.2
  · exact hxi2.2
  · exact absurd rfl hne

/-- Under the planar tangency condition $c^2 - 4 a b^2 = 0$, the prey protection constant equals
$\bar{x}^2 = (c / (2 b))^2$. -/
theorem Params.IsPositive.a_eq_planarX_sq {P : Params} (hP : P.IsPositive)
    (hdisc : P.c ^ 2 - 4 * P.a * P.b ^ 2 = 0) :
    P.a = P.planarX ^ 2 := by
  have hb : P.b ≠ 0 := hP.b_pos.ne'
  rw [Params.planarX_def]
  field_simp
  linarith

/-- **Characteristic polynomial of $J(E_2)$ under `\label{cond}`**:
when $P$ is positive, $c / (2 b) < 1$, and $c^2 - 4 a b^2 = 0$, the planar determinant invariant
vanishes and `(P.jacobian P.E₂).charpoly = (X - C (1 - 2 * P.planarX)) * X ^ 2`. -/
theorem Params.IsPositive.charpoly_jacobian_E₂_of_cond {P : Params} (hP : P.IsPositive)
    (hx : P.c / (2 * P.b) < 1) (hdisc : P.c ^ 2 - 4 * P.a * P.b ^ 2 = 0) :
    (P.jacobian P.E₂).charpoly = (X - C (1 - 2 * P.planarX)) * X ^ 2 := by
  rw [charpoly_jacobian_E₂ hP hx hdisc, hP.a_eq_planarX_sq hdisc]
  simp only [sub_self, mul_zero, zero_div, sub_zero, map_zero, add_zero]
  ring

/-- Complete complex eigenvalue characterization for $J(E_2)$ under `\label{cond}`: the
eigenvalues are $\{1 - 2 \bar{x}, 0, 0\}$. -/
theorem Params.IsPositive.aeval_charpoly_jacobian_E₂_eq_zero_iff {P : Params} (hP : P.IsPositive)
    (hx : P.c / (2 * P.b) < 1) (hdisc : P.c ^ 2 - 4 * P.a * P.b ^ 2 = 0) (z : ℂ) :
    aeval z (P.jacobian P.E₂).charpoly = 0 ↔
      z = ((1 - 2 * P.planarX : ℝ) : ℂ) ∨ z = 0 := by
  rw [hP.charpoly_jacobian_E₂_of_cond hx hdisc]
  simp only [map_mul, map_sub, map_pow, aeval_X, aeval_C, mul_eq_zero, sub_eq_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff]
  norm_cast

/-- **Instability of $E_2$ under `\label{cond}` when $\bar{x} < 1 / 2$**:
whenever $P$ is positive, $c / (2 b) < 1$, $c^2 - 4 a b^2 = 0$, and $\bar{x} = c / (2 b) < 1 / 2$,
the eigenvalue $\xi_1 = 1 - 2 \bar{x}$ is strictly positive real, so $E_2$ is not Lyapunov stable
for any $m \in (0, 1]$. -/
theorem Params.IsPositive.not_isCaputoLyapunovStable_E₂_of_planarX_lt_half {P : Params}
    (hP : P.IsPositive) (hx : P.c / (2 * P.b) < 1) (hdisc : P.c ^ 2 - 4 * P.a * P.b ^ 2 = 0)
    (hhalf : P.planarX < 1 / 2) {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) :
    ¬ ODE.IsCaputoLyapunovStableOn m P.vectorField 0 P.safeDomain P.E₂ := by
  have hlam_pos : 0 < 1 - 2 * P.planarX := by linarith
  exact ODE.not_isCaputoLyapunovStable_of_hasFDerivAt_pos_eigenvalue
    hm0 hm1 (isEquilibrium_E₂ hP hx hdisc)
    (hP.hasFDerivAt_vectorField_of_mem_safeDomain (hP.E₂_mem_safeDomain hx))
    ⟨_, hlam_pos, by rw [hP.charpoly_jacobian_E₂_of_cond hx hdisc]; simp⟩

/-- **Sectorial angle bound on the nonzero eigenvalue of $J(E_2)$ under `\label{cond}` when
$1 / 2 < \bar{x}$**:
when $P$ is positive, $c / (2 b) < 1$, $c^2 - 4 a b^2 = 0$, and $1 / 2 < \bar{x}$, the nonzero
eigenvalue $\xi_1 = 1 - 2 \bar{x} < 0$ satisfies $|\arg(\xi_1)| = \pi > m \pi / 2$ for every
$m \le 1$, alongside the double zero eigenvalue. -/
theorem Params.IsPositive.eigenvalue_E₂_sector_of_half_lt_planarX {P : Params}
    (hP : P.IsPositive) (hx : P.c / (2 * P.b) < 1) (hdisc : P.c ^ 2 - 4 * P.a * P.b ^ 2 = 0)
    (hhalf : 1 / 2 < P.planarX) {m : ℝ} (hm1 : m ≤ 1) :
    ((1 - 2 * P.planarX : ℝ) : ℂ) ≠ 0 ∧
      m * Real.pi / 2 < |Complex.arg ((1 - 2 * P.planarX : ℝ) : ℂ)| ∧
      ∀ lam : ℂ, aeval lam (P.jacobian P.E₂).charpoly = 0 → lam ≠ 0 →
        m * Real.pi / 2 < |Complex.arg lam| := by
  have hxi1 := abs_arg_ofReal_of_neg_gt_half_mul_pi (by linarith : 1 - 2 * P.planarX < 0) hm1
  refine ⟨hxi1.1, hxi1.2, fun lam hlam hne ↦ ?_⟩
  rcases (hP.aeval_charpoly_jacobian_E₂_eq_zero_iff hx hdisc lam).mp hlam with rfl | rfl
  · exact hxi1.2
  · exact absurd rfl hne

/-! ### 3. Interior Coexistence Stability Criteria (Theorem 4) -/

/-- Definitional bridge identifying `P.charDiscriminant u` with
`Polynomial.monicCubicDiscriminant (P.charA1 u) (P.charA2 u) (P.charA3 u)`. -/
theorem Params.charDiscriminant_eq_monicCubicDiscriminant (P : Params) (u : Fin 3 → ℝ) :
    P.charDiscriminant u =
      Polynomial.monicCubicDiscriminant (P.charA1 u) (P.charA2 u) (P.charA3 u) := rfl

private lemma cubic_root_ne_zero_of_a3_pos {a₁ a₂ a₃ : ℝ} (ha₃ : 0 < a₃) {lam : ℂ}
    (hlam : lam ^ 3 + (a₁ : ℂ) * lam ^ 2 + (a₂ : ℂ) * lam + (a₃ : ℂ) = 0) :
    lam ≠ 0 := by
  rintro rfl
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_add] at hlam
  linarith [Complex.ofReal_eq_zero.mp hlam]

/-- **Theorem 4(i) (`\label{Interior Stability}` on `P.safeDomain`)**:
if $D(F) > 0$, $A_1 > 0$, $A_3 > 0$, and $A_1 A_2 - A_3 > 0$ at an interior equilibrium $E^*$,
then $E^*$ is locally asymptotically stable on `P.safeDomain` for every $m \in (0, 1]$. -/
theorem Params.IsPositive.isCaputoAsymptoticallyStable_interiorEq_on_safeDomain_of_disc_pos
    {P : Params} (hP : P.IsPositive) {ustar : Fin 3 → ℝ} (hu : P.IsInteriorEq ustar)
    (_hdisc : 0 < P.charDiscriminant ustar)
    (ha1 : 0 < P.charA1 ustar) (ha3 : 0 < P.charA3 ustar)
    (hprod : 0 < P.charA1 ustar * P.charA2 ustar - P.charA3 ustar)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) :
    ODE.IsCaputoLyapunovStableOn m P.vectorField 0 P.safeDomain ustar ∧
      ODE.IsCaputoAsymptoticallyStable m P.vectorField 0 P.safeDomain ustar := by
  refine hP.isCaputoAsymptoticallyStable_on_safeDomain_of_sectorial hm0 hm1
    (hP.posOctant_subset_safeDomain hu.1) hu.2 fun lam hlam ↦ ?_
  rw [charpoly_jacobian_interiorEq hP hu] at hlam
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at hlam
  exact ⟨cubic_root_ne_zero_of_a3_pos ha3 hlam,
    Polynomial.forall_abs_arg_gt_of_cubic_routhHurwitz ha1 ha3 (sub_pos.mp hprod) hm1 lam hlam⟩

/-- **Theorem 4(i)**:
if $D(F) > 0$, $A_1 > 0$, $A_3 > 0$, and $A_1 A_2 - A_3 > 0$ at an interior equilibrium $E^*$,
then $E^*$ is locally asymptotically stable in `posOctant` for every $m \in (0, 1]$. -/
theorem Params.IsPositive.isCaputoAsymptoticallyStable_interiorEq_of_disc_pos
    {P : Params} (hP : P.IsPositive) {ustar : Fin 3 → ℝ} (hu : P.IsInteriorEq ustar)
    (_hdisc : 0 < P.charDiscriminant ustar)
    (ha1 : 0 < P.charA1 ustar) (ha3 : 0 < P.charA3 ustar)
    (hprod : 0 < P.charA1 ustar * P.charA2 ustar - P.charA3 ustar)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) :
    ODE.IsCaputoLyapunovStableOn m P.vectorField 0 posOctant ustar ∧
      ODE.IsCaputoAsymptoticallyStable m P.vectorField 0 posOctant ustar := by
  refine hP.isCaputoAsymptoticallyStable_of_sectorial hm0 hm1 hu.1 hu.2 fun lam hlam ↦ ?_
  rw [charpoly_jacobian_interiorEq hP hu] at hlam
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at hlam
  exact ⟨cubic_root_ne_zero_of_a3_pos ha3 hlam,
    Polynomial.forall_abs_arg_gt_of_cubic_routhHurwitz ha1 ha3 (sub_pos.mp hprod) hm1 lam hlam⟩

/-- **Theorem 4(ii)**:
if $D(F) < 0$, $A_1 \ge 0$, $A_2 \ge 0$, and $A_3 > 0$ at an interior equilibrium $E^*$, then
$E^*$ is locally asymptotically stable in `posOctant` for every fractional order $0 < m < 2 / 3$. -/
theorem Params.IsPositive.isCaputoAsymptoticallyStable_interiorEq_of_disc_neg_lt_two_thirds
    {P : Params} (hP : P.IsPositive) {ustar : Fin 3 → ℝ} (hu : P.IsInteriorEq ustar)
    (hdisc : P.charDiscriminant ustar < 0)
    (ha1 : 0 ≤ P.charA1 ustar) (ha2 : 0 ≤ P.charA2 ustar) (ha3 : 0 < P.charA3 ustar)
    {m : ℝ} (hm0 : 0 < m) (hm23 : m < 2 / 3) :
    ODE.IsCaputoLyapunovStableOn m P.vectorField 0 posOctant ustar ∧
      ODE.IsCaputoAsymptoticallyStable m P.vectorField 0 posOctant ustar := by
  rw [P.charDiscriminant_eq_monicCubicDiscriminant] at hdisc
  refine hP.isCaputoAsymptoticallyStable_of_sectorial hm0 (by linarith) hu.1 hu.2 fun lam hlam ↦ ?_
  rw [charpoly_jacobian_interiorEq hP hu] at hlam
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at hlam
  exact ⟨cubic_root_ne_zero_of_a3_pos ha3 hlam,
    Polynomial.forall_abs_arg_gt_of_cubic_discriminant_neg_nonneg
      hdisc ha1 ha2 ha3 hm23 lam hlam⟩

/-- **Theorem 4(iii)**:
if $D(F) < 0$, $A_1 < 0$, and $A_2 < 0$ at an interior equilibrium $E^*$, then $E^*$ is not
Lyapunov stable in `posOctant` for any fractional order $2 / 3 < m \le 1$. -/
theorem Params.IsPositive.not_isCaputoLyapunovStable_interiorEq_of_disc_neg_gt_two_thirds
    {P : Params} (hP : P.IsPositive) {ustar : Fin 3 → ℝ} (hu : P.IsInteriorEq ustar)
    (hdisc : P.charDiscriminant ustar < 0)
    (ha1 : P.charA1 ustar < 0) (ha2 : P.charA2 ustar < 0)
    {m : ℝ} (hm23 : 2 / 3 < m) (hm1 : m ≤ 1) :
    ¬ ODE.IsCaputoLyapunovStableOn m P.vectorField 0 posOctant ustar := by
  have hdisc' : Polynomial.monicCubicDiscriminant
      (P.charA1 ustar) (P.charA2 ustar) (P.charA3 ustar) < 0 := by
    rwa [← P.charDiscriminant_eq_monicCubicDiscriminant]
  obtain ⟨lam, hlam_root, harg⟩ :=
    Polynomial.exists_abs_arg_lt_of_cubic_discriminant_neg_neg hdisc' ha1 ha2 hm23
  have hlam_ne : lam ≠ 0 := by
    rintro rfl
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add] at hlam_root
    have ha3 : P.charA3 ustar = 0 := Complex.ofReal_eq_zero.mp hlam_root
    have hdisc_nn : 0 ≤ P.charDiscriminant ustar := by
      rw [Params.charDiscriminant_def, ha3]
      have hsq : 0 ≤ (P.charA1 ustar * P.charA2 ustar) ^ 2 := sq_nonneg _
      have hcube : 0 ≤ -4 * P.charA2 ustar ^ 3 := by nlinarith [sq_nonneg (P.charA2 ustar)]
      linarith
    linarith
  have hlam_eig : aeval lam (P.jacobian ustar).charpoly = 0 := by
    rw [charpoly_jacobian_interiorEq hP hu]
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]
    exact hlam_root
  exact paper_theorem3_matignon_instability (by linarith) hm1 hu.2
    (hP.hasFDerivAt_vectorField_of_mem_safeDomain (hP.posOctant_subset_safeDomain hu.1))
    hlam_ne hlam_eig harg

/-- **Theorem 4(iv)**:
if $D(F) < 0$, $A_1 > 0$, $A_2 > 0$, and $A_1 A_2 = A_3$ at an interior equilibrium $E^*$, then
$E^*$ is locally asymptotically stable in `posOctant` for every fractional order $0 < m < 1$. -/
theorem Params.IsPositive.isCaputoAsymptoticallyStable_interiorEq_of_disc_neg_hopf
    {P : Params} (hP : P.IsPositive) {ustar : Fin 3 → ℝ} (hu : P.IsInteriorEq ustar)
    (_hdisc : P.charDiscriminant ustar < 0)
    (ha1 : 0 < P.charA1 ustar) (ha2 : 0 < P.charA2 ustar)
    (hhopf : P.charA1 ustar * P.charA2 ustar = P.charA3 ustar)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    ODE.IsCaputoLyapunovStableOn m P.vectorField 0 posOctant ustar ∧
      ODE.IsCaputoAsymptoticallyStable m P.vectorField 0 posOctant ustar := by
  have ha3 : 0 < P.charA3 ustar := by rw [← hhopf]; exact mul_pos ha1 ha2
  refine hP.isCaputoAsymptoticallyStable_of_sectorial hm0 hm1.le hu.1 hu.2 fun lam hlam ↦ ?_
  rw [charpoly_jacobian_interiorEq hP hu] at hlam
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at hlam
  exact ⟨cubic_root_ne_zero_of_a3_pos ha3 hlam,
    Polynomial.forall_abs_arg_gt_of_cubic_hopf_boundary ha1 ha2 hhopf hm1 lam hlam⟩

/-- Positive dimensional parameter set with $d_0 = d_1 = 1$ admitting an interior equilibrium
$E^* = (1 / 2, 5 / 8, 1 / 650)$ with strictly positive cubic discriminant $D(F) > 0$. -/
noncomputable def discPosInteriorEqDimParams : DimParams where
  a₀ := 1
  b₀ := 1
  v₀ := 1
  v₁ := 1 / 10
  v₂ := 1
  v₃ := 13 / 8
  d₀ := 1
  d₁ := 1
  d₂ := 3 / 8
  d₃ := 1
  a₁ := 1 / 26
  c₃ := 1

/-- Positivity of `discPosInteriorEqDimParams`. -/
theorem discPosInteriorEqDimParams_isPositive : discPosInteriorEqDimParams.IsPositive := by
  rw [DimParams.isPositive_iff]; norm_num [discPosInteriorEqDimParams]

/-- **Non-vacuity witness for Theorem 4(i) ($\Delta > 0$)**:
`discPosInteriorEqDimParams` is positive with $d_0 = d_1$, admits the unique interior equilibrium
$E^* = (1 / 2, 5 / 8, 1 / 650)$, satisfies $D(F) > 0$, $A_1 > 0$, $A_3 > 0$, and
$A_1 A_2 - A_3 > 0$, and is locally asymptotically stable for all $m \in (0, 1]$. -/
theorem exists_dimParams_interiorEq_disc_pos :
    ∃ (D : DimParams) (ustar : Fin 3 → ℝ),
      D.IsPositive ∧ D.d₀ = D.d₁ ∧ D.toParams.IsInteriorEq ustar ∧
      0 < D.toParams.charDiscriminant ustar ∧
      0 < D.toParams.charA1 ustar ∧
      0 < D.toParams.charA3 ustar ∧
      0 < D.toParams.charA1 ustar * D.toParams.charA2 ustar - D.toParams.charA3 ustar ∧
      ∀ {m : ℝ}, 0 < m → m ≤ 1 →
        ODE.IsCaputoLyapunovStableOn m D.toParams.vectorField 0 posOctant ustar ∧
          ODE.IsCaputoAsymptoticallyStable m D.toParams.vectorField 0 posOctant ustar := by
  let D := discPosInteriorEqDimParams
  have hD : D.IsPositive := discPosInteriorEqDimParams_isPositive
  let P := D.toParams
  have hP : P.IsPositive := hD.toParams
  let ustar : Fin 3 → ℝ := ![1 / 2, 5 / 8, 1 / 650]
  have hu0 : ustar 0 = 1 / 2 := rfl
  have hu1 : ustar 1 = 5 / 8 := rfl
  have hu2 : ustar 2 = 1 / 650 := rfl
  have hy : P.ystar = 5 / 8 := by
    rw [Params.ystar_def]; norm_num [P, D, discPosInteriorEqDimParams]
  have hz : P.zstarOf (1 / 2) = 1 / 650 := by
    rw [Params.zstarOf_def, hy]; norm_num [P, D, discPosInteriorEqDimParams]
  have hu : P.IsInteriorEq ustar := by
    refine (isInteriorEq_iff_coords hP).mpr ⟨by norm_num [hy], ?_, ?_, ?_, ?_, ?_⟩
    · rw [hu1, hy]
    · rw [hu0, mem_Ioo]; norm_num
    · rw [hu0, Params.interiorCubic_def, hy]; norm_num [P, D, discPosInteriorEqDimParams]
    · rw [hu0]; norm_num [P, D, discPosInteriorEqDimParams]
    · rw [hu2, hu0, hz]
  have ha1_val : P.charA1 ustar = 311 / 1040 := by
    rw [Params.charA1_def, hu0, hu1, hu2]; norm_num [P, D, discPosInteriorEqDimParams]
  have ha2_val : P.charA2 ustar = 102929 / 8788000 := by
    rw [Params.charA2_def, hu0, hu1, hu2]; norm_num [P, D, discPosInteriorEqDimParams]
  have ha3_val : P.charA3 ustar = 3 / 10985000 := by
    rw [Params.charA3_def, hu0, hu1, hu2]; norm_num [P, D, discPosInteriorEqDimParams]
  have hdisc : 0 < P.charDiscriminant ustar := by
    rw [Params.charDiscriminant_def, ha1_val, ha2_val, ha3_val]; norm_num
  have ha1 : 0 < P.charA1 ustar := by rw [ha1_val]; norm_num
  have ha3 : 0 < P.charA3 ustar := by rw [ha3_val]; norm_num
  have hprod : 0 < P.charA1 ustar * P.charA2 ustar - P.charA3 ustar := by
    rw [ha1_val, ha2_val, ha3_val]; norm_num
  exact ⟨D, ustar, hD, rfl, hu, hdisc, ha1, ha3, hprod, fun hm0 hm1 ↦
    hP.isCaputoAsymptoticallyStable_interiorEq_of_disc_pos hu hdisc ha1 ha3 hprod hm0 hm1⟩

/-! ### 4. Numerical Stability Examples (Section 4, Examples 3 and 4) -/

/-! #### Example 3 (`example3DimParams`, Section 4, p. 12) -/

private lemma ex3_a₀ : example3DimParams.a₀ = 27 / 100 := rfl
private lemma ex3_b₀ : example3DimParams.b₀ = 75 / 1000 := rfl
private lemma ex3_v₀ : example3DimParams.v₀ = 1 := rfl
private lemma ex3_v₁ : example3DimParams.v₁ = 2 := rfl
private lemma ex3_v₂ : example3DimParams.v₂ = 405 / 1000 := rfl
private lemma ex3_v₃ : example3DimParams.v₃ = 1 := rfl
private lemma ex3_d₁ : example3DimParams.d₁ = 10 := rfl
private lemma ex3_d₂ : example3DimParams.d₂ = 10 := rfl
private lemma ex3_d₃ : example3DimParams.d₃ = 20 := rfl
private lemma ex3_a₁ : example3DimParams.a₁ = 105 / 1000 := rfl
private lemma ex3_c₃ : example3DimParams.c₃ = 47 / 1000 := rfl

/-- Exact rational values of the dimensionless parameters `example3DimParams.toParams`. -/
theorem example3_toParams_values :
    let P := example3DimParams.toParams
    P.a = 125 / 162 ∧ P.b = 7 / 18 ∧ P.c = 500 / 243 ∧ P.d = 2500 / 243 ∧
      P.p = 141 / 1250 ∧ P.q = 200 / 81 ∧ P.r = 5000 / 243 ∧ P.s = 5 / 18 ∧
      P.ystar = 5000 / 3807 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [DimParams.toParams_a, ex3_b₀, ex3_d₁, ex3_a₀]; norm_num
  · rw [DimParams.toParams_b, ex3_a₁, ex3_a₀]; norm_num
  · rw [DimParams.toParams_c, ex3_b₀, ex3_v₁, ex3_a₀]; norm_num
  · rw [DimParams.toParams_d, ex3_d₂, ex3_v₀, ex3_b₀, ex3_a₀]; norm_num
  · rw [DimParams.toParams_p, ex3_c₃, ex3_a₀, ex3_b₀, ex3_v₀, ex3_v₂]; norm_num
  · rw [DimParams.toParams_q, ex3_v₃, ex3_v₂]; norm_num
  · rw [DimParams.toParams_r, ex3_d₃, ex3_v₀, ex3_b₀, ex3_a₀]; norm_num
  · rw [DimParams.toParams_s, ex3_b₀, ex3_a₀]; norm_num
  · rw [Params.ystar_def, DimParams.toParams_q, DimParams.toParams_p, DimParams.toParams_r,
      ex3_v₃, ex3_v₂, ex3_c₃, ex3_a₀, ex3_b₀, ex3_v₀, ex3_d₃]; norm_num

/-- Tight rational enclosure for any interior equilibrium of `example3DimParams.toParams`. -/
private lemma example3_interiorEq_tight_bounds {ustar : Fin 3 → ℝ}
    (hu : example3DimParams.toParams.IsInteriorEq ustar) :
    ustar 0 ∈ Ioo (7158 / 10000 : ℝ) (7159 / 10000) ∧
      ustar 1 = 5000 / 3807 ∧
      ustar 2 ∈ Ioo (8796 / 1000 : ℝ) (8797 / 1000) := by
  set P := example3DimParams.toParams
  have hP : P.IsPositive := example3DimParams_isPositive.toParams
  obtain ⟨ha, hb, hc, hd, _, _, _, hs, hy⟩ := example3_toParams_values
  have ha13 : (1 / 3 : ℝ) ≤ P.a := by rw [ha]; norm_num
  obtain ⟨_, hu1, _, hcub, _, hu2⟩ := (isInteriorEq_iff_coords hP).mp hu
  have hmono := strictMono_interiorCubic_of_one_third_le ha13
  have hf0 : P.interiorCubic (7158 / 10000) < 0 := by
    rw [Params.interiorCubic_def, ha, hs, hy]; norm_num
  have hf1 : 0 < P.interiorCubic (7159 / 10000) := by
    rw [Params.interiorCubic_def, ha, hs, hy]; norm_num
  have hx_lo : (7158 / 10000 : ℝ) < ustar 0 := by
    by_contra hle; push Not at hle
    have := hmono.monotone hle; linarith
  have hx_hi : ustar 0 < (7159 / 10000 : ℝ) := by
    by_contra hle; push Not at hle
    have := hmono.monotone hle; linarith
  have hden : 0 < (125 / 162 : ℝ) + ustar 0 ^ 2 := by positivity
  have hnum_lo : (8796 / 1000 : ℝ) * ((125 / 162) + ustar 0 ^ 2) <
      (-(7 / 18) * ((125 / 162) + ustar 0 ^ 2) + (500 / 243) * ustar 0) *
        (5000 / 3807 + 2500 / 243) := by
    nlinarith [sq_nonneg (ustar 0 - 71585 / 100000)]
  have hnum_hi : (-(7 / 18) * ((125 / 162) + ustar 0 ^ 2) + (500 / 243) * ustar 0) *
      (5000 / 3807 + 2500 / 243) <
      (8797 / 1000 : ℝ) * ((125 / 162) + ustar 0 ^ 2) := by
    nlinarith [sq_nonneg (ustar 0 - 71585 / 100000)]
  have hz_eq : P.zstarOf (ustar 0) =
      (-(7 / 18) * ((125 / 162) + ustar 0 ^ 2) + (500 / 243) * ustar 0) *
        (5000 / 3807 + 2500 / 243) / ((125 / 162) + ustar 0 ^ 2) := by
    rw [Params.zstarOf_def, ha, hb, hc, hd, hy]; field_simp [hden.ne']
  refine ⟨⟨hx_lo, hx_hi⟩, hu1.trans hy,
    by rw [hu2, hz_eq, lt_div_iff₀ hden]; exact hnum_lo,
    by rw [hu2, hz_eq, div_lt_iff₀ hden]; exact hnum_hi⟩

/-- **Existence, uniqueness, and coordinate enclosure of $E^*$ in Example 3**:
for `example3DimParams`, $a = 125 / 162 \ge 1 / 3$, $v_3 - c_3 d_3 = 3 / 50 > 0$,
$y^* - a / s = -5575 / 3807 < 0$, and there exists a unique interior coexistence equilibrium
$E^* = (x^*, y^*, z^*)$ with $x^* \in (715 / 1000, 717 / 1000)$, $y^* = 5000 / 3807 \in
(1313 / 1000, 1314 / 1000)$, and $z^* \in (8795 / 1000, 8798 / 1000)$. -/
theorem existsUnique_interiorEq_example3 :
    let P := example3DimParams.toParams
    (1 / 3 : ℝ) ≤ P.a ∧
      0 < example3DimParams.v₃ - example3DimParams.c₃ * example3DimParams.d₃ ∧
      0 < P.ystar ∧ P.ystar < P.a / P.s ∧
      ∃! ustar : Fin 3 → ℝ, P.IsInteriorEq ustar ∧
        ustar 0 ∈ Ioo (715 / 1000 : ℝ) (717 / 1000) ∧
        ustar 1 = 5000 / 3807 ∧
        ustar 2 ∈ Ioo (8795 / 1000 : ℝ) (8798 / 1000) := by
  dsimp only
  set P := example3DimParams.toParams
  have hP : P.IsPositive := example3DimParams_isPositive.toParams
  obtain ⟨ha, hb, hc, hd, _, _, _, hs, hy⟩ := example3_toParams_values
  have ha13 : (1 / 3 : ℝ) ≤ P.a := by rw [ha]; norm_num
  have hv3 : 0 < example3DimParams.v₃ - example3DimParams.c₃ * example3DimParams.d₃ := by
    rw [ex3_v₃, ex3_c₃, ex3_d₃]; norm_num
  have hy_pos : 0 < P.ystar := by rw [hy]; norm_num
  have hy_lt : P.ystar < P.a / P.s := by rw [hy, ha, hs]; norm_num
  have hf0 : P.interiorCubic (7158 / 10000) < 0 := by
    rw [Params.interiorCubic_def, ha, hs, hy]; norm_num
  have hf1 : 0 < P.interiorCubic (7159 / 10000) := by
    rw [Params.interiorCubic_def, ha, hs, hy]; norm_num
  have hcont : Continuous P.interiorCubic := by
    rw [show P.interiorCubic = fun x ↦ x ^ 3 - x ^ 2 + P.a * x + (P.s * P.ystar - P.a) from
      funext P.interiorCubic_def]; fun_prop
  obtain ⟨xstar, hx_tight, hcub⟩ :=
    intermediate_value_Ioo (by norm_num : (7158 / 10000 : ℝ) ≤ 7159 / 10000)
      hcont.continuousOn ⟨hf0, hf1⟩
  have hx01 : xstar ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx_tight.1], by linarith [hx_tight.2]⟩
  have hb_lt : P.b < P.c * xstar / (P.a + xstar ^ 2) := by
    rw [ha, hb, hc]
    have hden : 0 < (125 / 162 : ℝ) + xstar ^ 2 := by positivity
    rw [lt_div_iff₀ hden]
    have h1 := hx_tight.1; have h2 := hx_tight.2
    nlinarith [sq_nonneg (xstar - 71585 / 100000)]
  let ustar : Fin 3 → ℝ := ![xstar, P.ystar, P.zstarOf xstar]
  have hu : P.IsInteriorEq ustar :=
    isInteriorEq_of_interiorCubic_eq_zero hP hy_pos hx01 hcub hb_lt
  obtain ⟨hx_b, hy_b, hz_b⟩ := example3_interiorEq_tight_bounds hu
  refine ⟨ha13, hv3, hy_pos, hy_lt, ustar,
    ⟨hu, ⟨by linarith [hx_b.1], by linarith [hx_b.2]⟩, hy_b,
      ⟨by linarith [hz_b.1], by linarith [hz_b.2]⟩⟩,
    fun v ⟨hv, _, _, _⟩ ↦ isInteriorEq_unique_of_one_third_le hP ha13 hv hu⟩

/-- **Dimensional interior equilibrium enclosure in Example 3**:
under `example3DimParams.scaleState`, any dimensionless interior equilibrium $E^*$ maps to
$(X^*, Y^*, Z^*) \in (2576 / 1000, 2578 / 1000) \times \{60 / 47\} \times
(5699 / 1000, 5702 / 1000)$ (matching $(2.5772, 1.2766, 5.7002)$). -/
theorem example3_dimensional_equilibrium_bounds {ustar : Fin 3 → ℝ}
    (hu : example3DimParams.toParams.IsInteriorEq ustar) :
    let Ustar := example3DimParams.scaleState ustar
    Ustar 0 ∈ Ioo (2576 / 1000 : ℝ) (2578 / 1000) ∧
      Ustar 1 = 60 / 47 ∧
      Ustar 2 ∈ Ioo (5699 / 1000 : ℝ) (5702 / 1000) := by
  dsimp only
  obtain ⟨hx, hy, hz⟩ := example3_interiorEq_tight_bounds hu
  have hs0 : example3DimParams.scaleState ustar 0 = (18 / 5) * ustar 0 := by
    rw [DimParams.scaleState_apply_zero, ex3_a₀, ex3_b₀]; norm_num
  have hs1 : example3DimParams.scaleState ustar 1 = (243 / 250) * ustar 1 := by
    rw [DimParams.scaleState_apply_one, ex3_a₀, ex3_b₀, ex3_v₀]; norm_num
  have hs2 : example3DimParams.scaleState ustar 2 = (81 / 125) * ustar 2 := by
    rw [DimParams.scaleState_apply_two, ex3_a₀, ex3_b₀, ex3_v₀, ex3_v₂]; norm_num
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · rw [hs0]; linarith [hx.1]
  · rw [hs0]; linarith [hx.2]
  · rw [hs1, hy]; norm_num
  · rw [hs2]; linarith [hz.1]
  · rw [hs2]; linarith [hz.2]

private lemma mul_Ioo_pos_neg {a b a_lo a_hi b_lo b_hi : ℝ}
    (ha0 : 0 ≤ a_lo) (ha_lo : a_lo < a) (ha_hi : a < a_hi)
    (hb_lo : b_lo < b) (hb_hi : b < b_hi) (hb0 : b_hi ≤ 0) :
    a_hi * b_lo < a * b ∧ a * b < a_lo * b_hi := by
  have h1 : 0 < (a_hi - a) * (-b) + a_hi * (b - b_lo) :=
    add_pos (mul_pos (sub_pos.mpr ha_hi) (by linarith))
      (mul_pos (by linarith) (sub_pos.mpr hb_lo))
  have h2 : 0 < a_lo * (b_hi - b) + (a - a_lo) * (-b) :=
    add_pos_of_nonneg_of_pos (mul_nonneg ha0 (sub_pos.mpr hb_hi).le)
      (mul_pos (sub_pos.mpr ha_lo) (by linarith))
  exact ⟨by linarith, by linarith⟩

private lemma disc_neg_of_example3_box {A₁ A₂ A₃ : ℝ}
    (h1_lo : 400 / 1000 < A₁) (h1_hi : A₁ < 406 / 1000)
    (h2_lo : 67 / 1000 < A₂) (h2_hi : A₂ < 72 / 1000)
    (h3_lo : 21 / 1000 < A₃) (h3_hi : A₃ < 23 / 1000) :
    18 * A₁ * A₂ * A₃ + (A₁ * A₂) ^ 2 - 4 * A₃ * A₁ ^ 3 - 4 * A₂ ^ 3 - 27 * A₃ ^ 2 < 0 := by
  have hA₁_pos : 0 < A₁ := by linarith
  have hA₂_pos : 0 < A₂ := by linarith
  have hA₃_pos : 0 < A₃ := by linarith
  have h12 : A₁ * A₂ < (2925 / 100000 : ℝ) := by nlinarith
  have h12_nn : 0 ≤ A₁ * A₂ := mul_nonneg hA₁_pos.le hA₂_pos.le
  have h1 : 18 * A₁ * A₂ * A₃ < (122 / 10000 : ℝ) := by
    have h1' : 18 * (A₁ * A₂) * A₃ < (122 / 10000 : ℝ) := by nlinarith
    linarith
  have h2 : (A₁ * A₂) ^ 2 < (9 / 10000 : ℝ) := by
    have hprod_lt : A₁ * A₂ < 3 / 100 := by nlinarith
    nlinarith
  have h3 : (53 / 10000 : ℝ) < 4 * A₃ * A₁ ^ 3 := by
    have hcube : (64 / 1000 : ℝ) < A₁ ^ 3 := by nlinarith [sq_nonneg A₁]
    nlinarith
  have h4 : (12 / 10000 : ℝ) < 4 * A₂ ^ 3 := by
    have hcube : (3 / 10000 : ℝ) < A₂ ^ 3 := by nlinarith [sq_nonneg A₂]
    nlinarith
  have h5 : (119 / 10000 : ℝ) < 27 * A₃ ^ 2 := by nlinarith
  linarith

/-- **Characteristic invariant sign bounds in Example 3**:
at the interior equilibrium $E^*$ of `example3DimParams`, $A_1 > 0$, $A_2 > 0$, $A_3 > 0$, and
$D(F) < 0$ (matching $A_1 \approx 0.4033$, $A_2 \approx 0.0689$, $A_3 \approx 0.0221$,
$D(F) \approx -0.0084$). -/
theorem example3_char_invariants_signs {ustar : Fin 3 → ℝ}
    (hu : example3DimParams.toParams.IsInteriorEq ustar) :
    let P := example3DimParams.toParams
    0 < P.charA1 ustar ∧ 0 < P.charA2 ustar ∧ 0 < P.charA3 ustar ∧
      P.charDiscriminant ustar < 0 := by
  dsimp only
  set P := example3DimParams.toParams
  obtain ⟨ha, _, hc, hd, hp, _, hr, _, _⟩ := example3_toParams_values
  obtain ⟨hx, hy, hz⟩ := example3_interiorEq_tight_bounds hu
  set x := ustar 0; set y := ustar 1; set z := ustar 2
  have hx1 := hx.1; have hx2 := hx.2; have hz1 := hz.1; have hz2 := hz.2
  have hax : 0 < (125 / 162 : ℝ) + x ^ 2 := by positivity
  set T₀ : ℝ := 1 - 2 * x - (1 - x) * ((125 / 162) - x ^ 2) / ((125 / 162) + x ^ 2)
  have hT₀_lo : (-490 / 1000 : ℝ) < T₀ := by
    have hmul : (-490 / 1000 : ℝ) * ((125 / 162) + x ^ 2) <
        (1 - 2 * x) * ((125 / 162) + x ^ 2) - (1 - x) * ((125 / 162) - x ^ 2) := by
      nlinarith [sq_nonneg (x - 71585 / 100000)]
    have hdiv := (lt_div_iff₀ hax).mpr hmul
    dsimp only [T₀]; convert hdiv using 1; field_simp
  have hT₀_hi : T₀ < (-488 / 1000 : ℝ) := by
    have hmul : (1 - 2 * x) * ((125 / 162) + x ^ 2) - (1 - x) * ((125 / 162) - x ^ 2) <
        (-488 / 1000 : ℝ) * ((125 / 162) + x ^ 2) := by
      nlinarith [sq_nonneg (x - 71585 / 100000)]
    have hdiv := (div_lt_iff₀ hax).mpr hmul
    dsimp only [T₀]; convert hdiv using 1; field_simp
  set K : ℝ := y * z / (y + 2500 / 243) ^ 2
  have hK_lo : (85 / 1000 : ℝ) < K := by
    dsimp only [K]; rw [hy, lt_div_iff₀ (by norm_num)]; linarith
  have hK_hi : K < (87 / 1000 : ℝ) := by
    dsimp only [K]; rw [hy, div_lt_iff₀ (by norm_num)]; linarith
  have ha1_eq : P.charA1 ustar = -T₀ - K := by
    rw [Params.charA1_def, ha, hd]; dsimp only [T₀, K]; ring
  have ha1_lo : (400 / 1000 : ℝ) < P.charA1 ustar := by rw [ha1_eq]; linarith
  have ha1_hi : P.charA1 ustar < (406 / 1000 : ℝ) := by rw [ha1_eq]; linarith
  set S₂ : ℝ := (500 / 243) * x * (1 - x) * ((125 / 162) - x ^ 2) / ((125 / 162) + x ^ 2) ^ 2
  have hS₂_lo : (65 / 1000 : ℝ) < S₂ := by
    have hden2 : 0 < ((125 / 162 : ℝ) + x ^ 2) ^ 2 := by positivity
    have hnum : (65 / 1000 : ℝ) * ((125 / 162) + x ^ 2) ^ 2 <
        (500 / 243) * x * (1 - x) * ((125 / 162) - x ^ 2) := by
      nlinarith [sq_nonneg (x - 71585 / 100000), sq_nonneg (x ^ 2 - (71585 / 100000) ^ 2)]
    exact (lt_div_iff₀ hden2).mpr hnum
  have hS₂_hi : S₂ < (67 / 1000 : ℝ) := by
    have hden2 : 0 < ((125 / 162 : ℝ) + x ^ 2) ^ 2 := by positivity
    have hnum : (500 / 243) * x * (1 - x) * ((125 / 162) - x ^ 2) <
        (67 / 1000 : ℝ) * ((125 / 162) + x ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (x - 71585 / 100000), sq_nonneg (x ^ 2 - (71585 / 100000) ^ 2)]
    exact (div_lt_iff₀ hden2).mpr hnum
  set S₃ : ℝ := (141 / 1250) * y * z ^ 2 / ((y + 2500 / 243) * (y + 5000 / 243))
  have hz_sq_lo : (7736 / 100 : ℝ) < z ^ 2 := by nlinarith only [hz1]
  have hz_sq_hi : z ^ 2 < (7739 / 100 : ℝ) := by nlinarith only [hz1, hz2]
  have hS₃_lo : (45 / 1000 : ℝ) < S₃ := by
    dsimp only [S₃]; rw [hy, lt_div_iff₀ (by norm_num)]; linarith
  have hS₃_hi : S₃ < (46 / 1000 : ℝ) := by
    dsimp only [S₃]; rw [hy, div_lt_iff₀ (by norm_num)]; linarith
  obtain ⟨hKT_lo', hKT_hi'⟩ :=
    mul_Ioo_pos_neg (by norm_num) hK_lo hK_hi hT₀_lo hT₀_hi (by norm_num)
  have hKT_lo : (-43 / 1000 : ℝ) < K * T₀ := by linarith only [hKT_lo']
  have hKT_hi : K * T₀ < (-41 / 1000 : ℝ) := by linarith only [hKT_hi']
  have ha2_eq : P.charA2 ustar = K * T₀ + S₂ + S₃ := by
    rw [Params.charA2_def, ha, hc, hd, hp, hr]
  have ha2_lo : (67 / 1000 : ℝ) < P.charA2 ustar := by rw [ha2_eq]; linarith
  have ha2_hi : P.charA2 ustar < (72 / 1000 : ℝ) := by rw [ha2_eq]; linarith
  have ha3_eq : P.charA3 ustar = -(S₃ * T₀) := by
    rw [Params.charA3_def, ha, hd, hp, hr]; ring
  obtain ⟨hS₃T₀_lo, hS₃T₀_hi⟩ :=
    mul_Ioo_pos_neg (by norm_num) hS₃_lo hS₃_hi hT₀_lo hT₀_hi (by norm_num)
  have ha3_lo : (21 / 1000 : ℝ) < P.charA3 ustar := by rw [ha3_eq]; linarith only [hS₃T₀_hi]
  have ha3_hi : P.charA3 ustar < (23 / 1000 : ℝ) := by rw [ha3_eq]; linarith only [hS₃T₀_lo]
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  rw [Params.charDiscriminant_def]
  exact disc_neg_of_example3_box ha1_lo ha1_hi ha2_lo ha2_hi ha3_lo ha3_hi

/-- **Local asymptotic stability of $E^*$ in Example 3 for all $0 < m < 2 / 3$** (and in
particular at $m = 65 / 100$ and $m = 60 / 100$, illustrating Theorem 4(ii)). -/
theorem example3_interiorEq_asymptoticallyStable {ustar : Fin 3 → ℝ}
    (hu : example3DimParams.toParams.IsInteriorEq ustar) :
    let P := example3DimParams.toParams
    (∀ {m : ℝ}, 0 < m → m < 2 / 3 →
      ODE.IsCaputoLyapunovStableOn m P.vectorField 0 posOctant ustar ∧
        ODE.IsCaputoAsymptoticallyStable m P.vectorField 0 posOctant ustar) ∧
      (ODE.IsCaputoLyapunovStableOn (65 / 100) P.vectorField 0 posOctant ustar ∧
        ODE.IsCaputoAsymptoticallyStable (65 / 100) P.vectorField 0 posOctant ustar) ∧
      (ODE.IsCaputoLyapunovStableOn (60 / 100) P.vectorField 0 posOctant ustar ∧
        ODE.IsCaputoAsymptoticallyStable (60 / 100) P.vectorField 0 posOctant ustar) := by
  dsimp only
  have hP : example3DimParams.toParams.IsPositive := example3DimParams_isPositive.toParams
  obtain ⟨ha1, ha2, ha3, hdisc⟩ := example3_char_invariants_signs hu
  have hall : ∀ {m : ℝ}, 0 < m → m < 2 / 3 →
      ODE.IsCaputoLyapunovStableOn m example3DimParams.toParams.vectorField 0 posOctant ustar ∧
        ODE.IsCaputoAsymptoticallyStable
          m example3DimParams.toParams.vectorField 0 posOctant ustar :=
    fun hm0 hm23 ↦
      hP.isCaputoAsymptoticallyStable_interiorEq_of_disc_neg_lt_two_thirds
        hu hdisc ha1.le ha2.le ha3 hm0 hm23
  exact ⟨hall, hall (by norm_num) (by norm_num), hall (by norm_num) (by norm_num)⟩

/-! #### Example 4 (`example4DimParams`, Section 4, p. 12) -/

private lemma ex4_a₀ : example4DimParams.a₀ = 15 / 100 := rfl
private lemma ex4_b₀ : example4DimParams.b₀ = 3 / 100 := rfl
private lemma ex4_v₀ : example4DimParams.v₀ = 85 / 100 := rfl
private lemma ex4_v₁ : example4DimParams.v₁ = 25 / 10 := rfl
private lemma ex4_v₂ : example4DimParams.v₂ = 22 / 10 := rfl
private lemma ex4_v₃ : example4DimParams.v₃ = 1 := rfl
private lemma ex4_d₁ : example4DimParams.d₁ = 10 := rfl
private lemma ex4_d₂ : example4DimParams.d₂ = 10 := rfl
private lemma ex4_d₃ : example4DimParams.d₃ = 20 := rfl
private lemma ex4_a₁ : example4DimParams.a₁ = 1 / 1000 := rfl
private lemma ex4_c₃ : example4DimParams.c₃ = 47 / 1000 := rfl

/-- Exact rational values of the dimensionless parameters `example4DimParams.toParams`. -/
theorem example4_toParams_values :
    let P := example4DimParams.toParams
    P.a = 2 / 5 ∧ P.b = 1 / 150 ∧ P.c = 10 / 3 ∧ P.d = 34 / 3 ∧
      P.p = 141 / 7480 ∧ P.q = 5 / 11 ∧ P.r = 68 / 3 ∧ P.s = 1 / 5 ∧
      P.ystar = 68 / 47 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [DimParams.toParams_a, ex4_b₀, ex4_d₁, ex4_a₀]; norm_num
  · rw [DimParams.toParams_b, ex4_a₁, ex4_a₀]; norm_num
  · rw [DimParams.toParams_c, ex4_b₀, ex4_v₁, ex4_a₀]; norm_num
  · rw [DimParams.toParams_d, ex4_d₂, ex4_v₀, ex4_b₀, ex4_a₀]; norm_num
  · rw [DimParams.toParams_p, ex4_c₃, ex4_a₀, ex4_b₀, ex4_v₀, ex4_v₂]; norm_num
  · rw [DimParams.toParams_q, ex4_v₃, ex4_v₂]; norm_num
  · rw [DimParams.toParams_r, ex4_d₃, ex4_v₀, ex4_b₀, ex4_a₀]; norm_num
  · rw [DimParams.toParams_s, ex4_b₀, ex4_a₀]; norm_num
  · rw [Params.ystar_def, DimParams.toParams_q, DimParams.toParams_p, DimParams.toParams_r,
      ex4_v₃, ex4_v₂, ex4_c₃, ex4_a₀, ex4_b₀, ex4_v₀, ex4_d₃]; norm_num

/-- Tight rational enclosure for any interior equilibrium of `example4DimParams.toParams`. -/
private lemma example4_interiorEq_tight_bounds {ustar : Fin 3 → ℝ}
    (hu : example4DimParams.toParams.IsInteriorEq ustar) :
    ustar 0 ∈ Ioo (6459 / 10000 : ℝ) (6460 / 10000) ∧
      ustar 1 = 68 / 47 ∧
      ustar 2 ∈ Ioo (3358 / 100 : ℝ) (3359 / 100) := by
  set P := example4DimParams.toParams
  have hP : P.IsPositive := example4DimParams_isPositive.toParams
  obtain ⟨ha, hb, hc, hd, _, _, _, hs, hy⟩ := example4_toParams_values
  have ha13 : (1 / 3 : ℝ) ≤ P.a := by rw [ha]; norm_num
  obtain ⟨_, hu1, _, _, _, hu2⟩ := (isInteriorEq_iff_coords hP).mp hu
  have hmono := strictMono_interiorCubic_of_one_third_le ha13
  have hf0 : P.interiorCubic (6459 / 10000) < 0 := by
    rw [Params.interiorCubic_def, ha, hs, hy]; norm_num
  have hf1 : 0 < P.interiorCubic (6460 / 10000) := by
    rw [Params.interiorCubic_def, ha, hs, hy]; norm_num
  have hx_lo : (6459 / 10000 : ℝ) < ustar 0 := by
    by_contra hle; push Not at hle
    have := hmono.monotone hle; linarith
  have hx_hi : ustar 0 < (6460 / 10000 : ℝ) := by
    by_contra hle; push Not at hle
    have := hmono.monotone hle; linarith
  have hden : 0 < (2 / 5 : ℝ) + ustar 0 ^ 2 := by positivity
  have hnum_lo : (3358 / 100 : ℝ) * ((2 / 5) + ustar 0 ^ 2) <
      (-(1 / 150) * ((2 / 5) + ustar 0 ^ 2) + (10 / 3) * ustar 0) *
        (68 / 47 + 34 / 3) := by
    nlinarith [sq_nonneg (ustar 0 - 64595 / 100000)]
  have hnum_hi : (-(1 / 150) * ((2 / 5) + ustar 0 ^ 2) + (10 / 3) * ustar 0) *
      (68 / 47 + 34 / 3) <
      (3359 / 100 : ℝ) * ((2 / 5) + ustar 0 ^ 2) := by
    nlinarith [sq_nonneg (ustar 0 - 64595 / 100000)]
  have hz_eq : P.zstarOf (ustar 0) =
      (-(1 / 150) * ((2 / 5) + ustar 0 ^ 2) + (10 / 3) * ustar 0) *
        (68 / 47 + 34 / 3) / ((2 / 5) + ustar 0 ^ 2) := by
    rw [Params.zstarOf_def, ha, hb, hc, hd, hy]; field_simp [hden.ne']
  refine ⟨⟨hx_lo, hx_hi⟩, hu1.trans hy,
    by rw [hu2, hz_eq, lt_div_iff₀ hden]; exact hnum_lo,
    by rw [hu2, hz_eq, div_lt_iff₀ hden]; exact hnum_hi⟩

/-- **Existence, uniqueness, and coordinate enclosure of $E^*$ in Example 4**:
for `example4DimParams`, $a = 2 / 5 \ge 1 / 3$, $v_3 - c_3 d_3 = 3 / 50 > 0$,
$y^* - a / s = -26 / 47 < 0$, and there exists a unique interior coexistence equilibrium
$E^* = (x^*, y^*, z^*)$ with $x^* \in (645 / 1000, 647 / 1000)$, $y^* = 68 / 47$, and
$z^* \in (3358 / 100, 3359 / 100)$. -/
theorem existsUnique_interiorEq_example4 :
    let P := example4DimParams.toParams
    (1 / 3 : ℝ) ≤ P.a ∧
      0 < example4DimParams.v₃ - example4DimParams.c₃ * example4DimParams.d₃ ∧
      0 < P.ystar ∧ P.ystar < P.a / P.s ∧
      ∃! ustar : Fin 3 → ℝ, P.IsInteriorEq ustar ∧
        ustar 0 ∈ Ioo (645 / 1000 : ℝ) (647 / 1000) ∧
        ustar 1 = 68 / 47 ∧
        ustar 2 ∈ Ioo (3358 / 100 : ℝ) (3359 / 100) := by
  dsimp only
  set P := example4DimParams.toParams
  have hP : P.IsPositive := example4DimParams_isPositive.toParams
  obtain ⟨ha, hb, hc, hd, _, _, _, hs, hy⟩ := example4_toParams_values
  have ha13 : (1 / 3 : ℝ) ≤ P.a := by rw [ha]; norm_num
  have hv3 : 0 < example4DimParams.v₃ - example4DimParams.c₃ * example4DimParams.d₃ := by
    rw [ex4_v₃, ex4_c₃, ex4_d₃]; norm_num
  have hy_pos : 0 < P.ystar := by rw [hy]; norm_num
  have hy_lt : P.ystar < P.a / P.s := by rw [hy, ha, hs]; norm_num
  have hf0 : P.interiorCubic (6459 / 10000) < 0 := by
    rw [Params.interiorCubic_def, ha, hs, hy]; norm_num
  have hf1 : 0 < P.interiorCubic (6460 / 10000) := by
    rw [Params.interiorCubic_def, ha, hs, hy]; norm_num
  have hcont : Continuous P.interiorCubic := by
    rw [show P.interiorCubic = fun x ↦ x ^ 3 - x ^ 2 + P.a * x + (P.s * P.ystar - P.a) from
      funext P.interiorCubic_def]; fun_prop
  obtain ⟨xstar, hx_tight, hcub⟩ :=
    intermediate_value_Ioo (by norm_num : (6459 / 10000 : ℝ) ≤ 6460 / 10000)
      hcont.continuousOn ⟨hf0, hf1⟩
  have hx01 : xstar ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx_tight.1], by linarith [hx_tight.2]⟩
  have hb_lt : P.b < P.c * xstar / (P.a + xstar ^ 2) := by
    rw [ha, hb, hc]
    have hden : 0 < (2 / 5 : ℝ) + xstar ^ 2 := by positivity
    rw [lt_div_iff₀ hden]
    have h1 := hx_tight.1; have h2 := hx_tight.2
    nlinarith [sq_nonneg (xstar - 64595 / 100000)]
  let ustar : Fin 3 → ℝ := ![xstar, P.ystar, P.zstarOf xstar]
  have hu : P.IsInteriorEq ustar :=
    isInteriorEq_of_interiorCubic_eq_zero hP hy_pos hx01 hcub hb_lt
  obtain ⟨hx_b, hy_b, hz_b⟩ := example4_interiorEq_tight_bounds hu
  refine ⟨ha13, hv3, hy_pos, hy_lt, ustar,
    ⟨hu, ⟨by linarith [hx_b.1], by linarith [hx_b.2]⟩, hy_b, hz_b⟩,
    fun v ⟨hv, _, _, _⟩ ↦ isInteriorEq_unique_of_one_third_le hP ha13 hv hu⟩

/-- **Dimensional interior equilibrium enclosure in Example 4**:
under `example4DimParams.scaleState`, any dimensionless interior equilibrium $E^*$ maps to
$(X^*, Y^*, Z^*) \in (3229 / 1000, 3230 / 1000) \times \{60 / 47\} \times
(2019 / 1000, 2022 / 1000)$ (matching $(3.2296, 1.2766, 2.0205)$). -/
theorem example4_dimensional_equilibrium_bounds {ustar : Fin 3 → ℝ}
    (hu : example4DimParams.toParams.IsInteriorEq ustar) :
    let Ustar := example4DimParams.scaleState ustar
    Ustar 0 ∈ Ioo (3229 / 1000 : ℝ) (3230 / 1000) ∧
      Ustar 1 = 60 / 47 ∧
      Ustar 2 ∈ Ioo (2019 / 1000 : ℝ) (2022 / 1000) := by
  dsimp only
  obtain ⟨hx, hy, hz⟩ := example4_interiorEq_tight_bounds hu
  have hs0 : example4DimParams.scaleState ustar 0 = 5 * ustar 0 := by
    rw [DimParams.scaleState_apply_zero, ex4_a₀, ex4_b₀]; norm_num
  have hs1 : example4DimParams.scaleState ustar 1 = (15 / 17) * ustar 1 := by
    rw [DimParams.scaleState_apply_one, ex4_a₀, ex4_b₀, ex4_v₀]; norm_num
  have hs2 : example4DimParams.scaleState ustar 2 = (45 / 748) * ustar 2 := by
    rw [DimParams.scaleState_apply_two, ex4_a₀, ex4_b₀, ex4_v₀, ex4_v₂]; norm_num
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · rw [hs0]; linarith [hx.1]
  · rw [hs0]; linarith [hx.2]
  · rw [hs1, hy]; norm_num
  · rw [hs2]; linarith [hz.1]
  · rw [hs2]; linarith [hz.2]

private lemma disc_neg_of_example4_box {A₁ A₂ A₃ : ℝ}
    (h1_lo : -16 / 1000 < A₁) (h1_hi : A₁ < -10 / 1000)
    (h2_lo : -8 / 1000 < A₂) (h2_hi : A₂ < -1 / 1000)
    (h3_lo : 28 / 1000 < A₃) (h3_hi : A₃ < 29 / 1000) :
    18 * A₁ * A₂ * A₃ + (A₁ * A₂) ^ 2 - 4 * A₃ * A₁ ^ 3 - 4 * A₂ ^ 3 - 27 * A₃ ^ 2 < 0 := by
  have h12_lo : (0 : ℝ) ≤ A₁ * A₂ :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith only [h1_hi]) (by linarith only [h2_hi])
  have h12_hi : A₁ * A₂ < (128 / 1000000 : ℝ) := by nlinarith
  have h1 : 18 * A₁ * A₂ * A₃ < (1 / 10000 : ℝ) := by
    have h1' : 18 * (A₁ * A₂) * A₃ < (1 / 10000 : ℝ) := by nlinarith
    linarith
  have h2 : (A₁ * A₂) ^ 2 < (1 / 10000 : ℝ) := by
    have hprod_lo : (-1 / 100 : ℝ) < A₁ * A₂ := by nlinarith
    have hprod_hi : A₁ * A₂ < (1 / 100 : ℝ) := by nlinarith
    nlinarith
  have h3 : (-1 / 10000 : ℝ) < 4 * A₃ * A₁ ^ 3 := by
    have hcube : (-1 / 100000 : ℝ) < A₁ ^ 3 := by nlinarith [sq_nonneg A₁]
    nlinarith
  have h4 : (-1 / 10000 : ℝ) < 4 * A₂ ^ 3 := by
    have hcube : (-1 / 100000 : ℝ) < A₂ ^ 3 := by nlinarith [sq_nonneg A₂]
    nlinarith
  have h5 : (211 / 10000 : ℝ) < 27 * A₃ ^ 2 := by nlinarith
  linarith

/-- **Characteristic invariant sign bounds in Example 4**:
at the interior equilibrium $E^*$ of `example4DimParams`, $A_1 < 0$, $A_2 < 0$, and $D(F) < 0$
(matching $A_1 \approx -0.0131$, $A_2 \approx -0.0044$, $D(F) \approx -0.0217$). -/
theorem example4_char_invariants_signs {ustar : Fin 3 → ℝ}
    (hu : example4DimParams.toParams.IsInteriorEq ustar) :
    let P := example4DimParams.toParams
    P.charA1 ustar < 0 ∧ P.charA2 ustar < 0 ∧ P.charDiscriminant ustar < 0 := by
  dsimp only
  set P := example4DimParams.toParams
  obtain ⟨ha, _, hc, hd, hp, _, hr, _, _⟩ := example4_toParams_values
  obtain ⟨hx, hy, hz⟩ := example4_interiorEq_tight_bounds hu
  set x := ustar 0; set y := ustar 1; set z := ustar 2
  have hx1 := hx.1; have hx2 := hx.2; have hz1 := hz.1; have hz2 := hz.2
  have hax : 0 < (2 / 5 : ℝ) + x ^ 2 := by positivity
  set T₀ : ℝ := 1 - 2 * x - (1 - x) * ((2 / 5) - x ^ 2) / ((2 / 5) + x ^ 2)
  have hT₀_lo : (-286 / 1000 : ℝ) < T₀ := by
    have hmul : (-286 / 1000 : ℝ) * ((2 / 5) + x ^ 2) <
        (1 - 2 * x) * ((2 / 5) + x ^ 2) - (1 - x) * ((2 / 5) - x ^ 2) := by
      nlinarith [sq_nonneg (x - 64595 / 100000)]
    have hdiv := (lt_div_iff₀ hax).mpr hmul
    dsimp only [T₀]; convert hdiv using 1; field_simp
  have hT₀_hi : T₀ < (-283 / 1000 : ℝ) := by
    have hmul : (1 - 2 * x) * ((2 / 5) + x ^ 2) - (1 - x) * ((2 / 5) - x ^ 2) <
        (-283 / 1000 : ℝ) * ((2 / 5) + x ^ 2) := by
      nlinarith [sq_nonneg (x - 64595 / 100000)]
    have hdiv := (div_lt_iff₀ hax).mpr hmul
    dsimp only [T₀]; convert hdiv using 1; field_simp
  set K : ℝ := y * z / (y + 34 / 3) ^ 2
  have hK_lo : (296 / 1000 : ℝ) < K := by
    dsimp only [K]; rw [hy, lt_div_iff₀ (by norm_num)]; linarith
  have hK_hi : K < (299 / 1000 : ℝ) := by
    dsimp only [K]; rw [hy, div_lt_iff₀ (by norm_num)]; linarith
  have ha1_eq : P.charA1 ustar = -T₀ - K := by
    rw [Params.charA1_def, ha, hd]; dsimp only [T₀, K]; ring
  have ha1_lo : (-16 / 1000 : ℝ) < P.charA1 ustar := by rw [ha1_eq]; linarith
  have ha1_hi : P.charA1 ustar < (-10 / 1000 : ℝ) := by rw [ha1_eq]; linarith
  set S₂ : ℝ := (10 / 3) * x * (1 - x) * ((2 / 5) - x ^ 2) / ((2 / 5) + x ^ 2) ^ 2
  have hS₂_lo : (-21 / 1000 : ℝ) < S₂ := by
    have hden2 : 0 < ((2 / 5 : ℝ) + x ^ 2) ^ 2 := by positivity
    have hnum : (-21 / 1000 : ℝ) * ((2 / 5) + x ^ 2) ^ 2 <
        (10 / 3) * x * (1 - x) * ((2 / 5) - x ^ 2) := by
      nlinarith [sq_nonneg (x - 64595 / 100000), sq_nonneg (x ^ 2 - (64595 / 100000) ^ 2)]
    exact (lt_div_iff₀ hden2).mpr hnum
  have hS₂_hi : S₂ < (-19 / 1000 : ℝ) := by
    have hden2 : 0 < ((2 / 5 : ℝ) + x ^ 2) ^ 2 := by positivity
    have hnum : (10 / 3) * x * (1 - x) * ((2 / 5) - x ^ 2) <
        (-19 / 1000 : ℝ) * ((2 / 5) + x ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (x - 64595 / 100000), sq_nonneg (x ^ 2 - (64595 / 100000) ^ 2)]
    exact (div_lt_iff₀ hden2).mpr hnum
  set S₃ : ℝ := (141 / 7480) * y * z ^ 2 / ((y + 34 / 3) * (y + 68 / 3))
  have hz_sq_lo : (1127 / 1 : ℝ) < z ^ 2 := by nlinarith only [hz1]
  have hz_sq_hi : z ^ 2 < (1129 / 1 : ℝ) := by nlinarith only [hz1, hz2]
  have hS₃_lo : (99 / 1000 : ℝ) < S₃ := by
    dsimp only [S₃]; rw [hy, lt_div_iff₀ (by norm_num)]; linarith
  have hS₃_hi : S₃ < (101 / 1000 : ℝ) := by
    dsimp only [S₃]; rw [hy, div_lt_iff₀ (by norm_num)]; linarith
  obtain ⟨hKT_lo', hKT_hi'⟩ :=
    mul_Ioo_pos_neg (by norm_num) hK_lo hK_hi hT₀_lo hT₀_hi (by norm_num)
  have hKT_lo : (-86 / 1000 : ℝ) < K * T₀ := by linarith only [hKT_lo']
  have hKT_hi : K * T₀ < (-83 / 1000 : ℝ) := by linarith only [hKT_hi']
  have ha2_eq : P.charA2 ustar = K * T₀ + S₂ + S₃ := by
    rw [Params.charA2_def, ha, hc, hd, hp, hr]
  have ha2_lo : (-8 / 1000 : ℝ) < P.charA2 ustar := by rw [ha2_eq]; linarith
  have ha2_hi : P.charA2 ustar < (-1 / 1000 : ℝ) := by rw [ha2_eq]; linarith
  have ha3_eq : P.charA3 ustar = -(S₃ * T₀) := by
    rw [Params.charA3_def, ha, hd, hp, hr]; ring
  obtain ⟨hS₃T₀_lo, hS₃T₀_hi⟩ :=
    mul_Ioo_pos_neg (by norm_num) hS₃_lo hS₃_hi hT₀_lo hT₀_hi (by norm_num)
  have ha3_lo : (28 / 1000 : ℝ) < P.charA3 ustar := by rw [ha3_eq]; linarith only [hS₃T₀_hi]
  have ha3_hi : P.charA3 ustar < (29 / 1000 : ℝ) := by rw [ha3_eq]; linarith only [hS₃T₀_lo]
  refine ⟨by linarith, by linarith, ?_⟩
  rw [Params.charDiscriminant_def]
  exact disc_neg_of_example4_box ha1_lo ha1_hi ha2_lo ha2_hi ha3_lo ha3_hi

/-- **Local instability of $E^*$ in Example 4 for all $2 / 3 < m \le 1$** (and in particular at
$m = 95 / 100$ and $m = 85 / 100$, illustrating Theorem 4(iii)). -/
theorem example4_interiorEq_not_lyapunovStable {ustar : Fin 3 → ℝ}
    (hu : example4DimParams.toParams.IsInteriorEq ustar) :
    let P := example4DimParams.toParams
    (∀ {m : ℝ}, 2 / 3 < m → m ≤ 1 →
      ¬ ODE.IsCaputoLyapunovStableOn m P.vectorField 0 posOctant ustar) ∧
      ¬ ODE.IsCaputoLyapunovStableOn (95 / 100) P.vectorField 0 posOctant ustar ∧
      ¬ ODE.IsCaputoLyapunovStableOn (85 / 100) P.vectorField 0 posOctant ustar := by
  dsimp only
  have hP : example4DimParams.toParams.IsPositive := example4DimParams_isPositive.toParams
  obtain ⟨ha1, ha2, hdisc⟩ := example4_char_invariants_signs hu
  have hall : ∀ {m : ℝ}, 2 / 3 < m → m ≤ 1 →
      ¬ ODE.IsCaputoLyapunovStableOn m example4DimParams.toParams.vectorField 0 posOctant ustar :=
    fun hm23 hm1 ↦
      hP.not_isCaputoLyapunovStable_interiorEq_of_disc_neg_gt_two_thirds hu hdisc ha1 ha2 hm23 hm1
  exact ⟨hall, hall (by norm_num) (by norm_num), hall (by norm_num) (by norm_num)⟩

end Papers.arxiv_2401_06734

end
