module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Drory, "Pair Space in Classical
   Mechanics I. The Three-Body Problem", arXiv:2410.14737 (v1),
   https://arxiv.org/abs/2410.14737. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14737.PairSpace
public import Papers.arxiv_2410_14737.ThreeBody
public import Papers.arxiv_2410_14737.CollinearBounds
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Collinear Three-Body Configurations and the Euler Solution

Formalization of Section 6 (first half, L317-440) and the corresponding summary claims in
Section 8 of Alon Drory's *Pair Space in Classical Mechanics I. The Three-Body Problem*
(`arXiv:2410.14737v1`) under standard Lean axioms:

- **Collinear parametrization and angular momentum conservation**: scalar parametrization of
  collinear pair vectors, formula Eq. `coll1` for $\mathbf{q}_{31}$ and $\boldsymbol{\phi}$, and
  individual conservation of all three pair angular momenta $\mathbf{L}_{12}, \mathbf{L}_{23},
  \mathbf{L}_{31}$.
- **Collinear dichotomy**: proof of $\dot{\alpha}(\mathbf{q}_{12} \times \dot{\mathbf{q}}_{12})
  = 0$ and the global dichotomy on open intervals between motion along a fixed ray and constant
  separation ratio $\alpha$.
- **Euler equation $E(\alpha) = 0$ and two-body reduction**: equivalence between constant-ratio
  collinear solutions, $E(\alpha) = 0$, and the effective two-body equation with positive
  effective mass $\kappa$.
- **Roots, quintic, symmetry, $n \to \infty$ limit, and bounds**: modified form Eq. `Exmod`,
  boundary limits at $0^+$ and $+\infty$, unique positive root `eulerAlpha n m`, degree-$(2n+3)$
  polynomial equivalence (with Euler's $n = 1$ quintic), unit threshold and counterexample to the
  strict inequality at `main.tex` L437, inversion symmetry $\alpha(m_3, m_2, m_1) = 1/\alpha$,
  the limit $\alpha \to 1$ as $n \to \infty$, and specializations of `CollinearBounds`.
- **Existence and central-configuration bridge**: local collinear solutions via Picard–Lindelöf,
  global circular Euler orbits, and verification of `Dynamics.IsPowerLawCentralConfigWith`.

## Source correspondence

From `main.tex` (`arXiv:2410.14737v1`):
- Section 6 (L317-357, Eq. `coll1`): `collinear_vec_param`, `threeBodyPhi_collinear`,
  `pairAngMom_const_of_collinear`, `deriv_mul_cross3_eq_zero_of_collinear`,
  `exists_fixed_ray_of_cross3_deriv_eq_zero`, `collinear_linear_or_const_ratio`,
  `collinear_ratio_smooth`, `collinear_dichotomy_of_solution`.
- Section 6 (L358-381, Eqs. `Ex`, `Exmod`): `eulerFunc_eq_zero_of_const_collinear`,
  `mul_collinear_effective_kappa`, `collinear_effective_kappa_pos`,
  `threeBodyPairSolution_collinear_of_twoBody`, `eulerFunc_eq_mod`.
- Section 6 (L382-440, Eqs. `Ezero`, `Einfty`, `bound`) & Section 8 (L564-565):
  `tendsto_eulerFunc_atZero`, `tendsto_eulerFunc_atTop`, `eulerAlpha`, `eulerAlpha_pos`,
  `eulerFunc_eulerAlpha`, `eulerAlpha_unique`, `eulerPoly`, `eulerPoly_natDegree`,
  `eulerFunc_nat_poly_iff`, `eulerFunc_one_quintic_iff`, `eulerAlpha_eq_one_iff`,
  `eulerAlpha_le_one_iff`, `one_le_eulerAlpha_iff`,
  `erratum_collinear_strict_ineq_counterexample`, `eulerFunc_inv_swap`, `eulerAlpha_inv_swap`,
  `tendsto_eulerAlpha_atTop`, and `eulerAlpha` bound specializations.
- Existence and central configuration bridge: `exists_local_collinear_solution`,
  `circularEulerOmega`, `circularEulerQ12`, `circularEulerQ23`, `circularEulerQ31`,
  `circularEuler_isThreeBodyPairSolution`, `circularEuler_isPowerLawCentralConfigWith`.

## Formalization notes

- Section 6 (`main.tex` L437) writes $1 < \alpha \le (m_3 / m_1)^{1/(n+1)}$ when $m_3 \ge m_1$,
  whereas $m_3 = m_1$ yields $\alpha = 1$ (matching Case 3 at L532). Refuted in
  `erratum_collinear_strict_ineq_counterexample` for $m = (1, 1, 1)$.
-/

public section

namespace Papers.arxiv_2410_14737

open Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Private calculus, algebra, and limit helpers -/

private lemma exists_const_of_ordConnected_of_hasDerivAt_zero
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {I : Set ℝ} (hI : I.OrdConnected) (hf : ∀ t ∈ I, HasDerivAt f 0 t) :
    ∃ c : G, ∀ t ∈ I, f t = c := by
  by_cases hne : I.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    refine ⟨f t₀, fun t ht ↦ ?_⟩
    have hconst : ∀ {a b : ℝ}, a < b → Set.Icc a b ⊆ I → f a = f b := by
      intro a b hab hsub
      have hdiff : DifferentiableOn ℝ f (Set.Icc a b) := fun x hx ↦
        (hf x (hsub hx)).differentiableAt.differentiableWithinAt
      have hzero : ∀ x ∈ Set.Icc a b, fderivWithin ℝ f (Set.Icc a b) x = 0 := by
        intro x hx
        have hx' : HasFDerivWithinAt f (0 : ℝ →L[ℝ] G) (Set.Icc a b) x := by
          simpa using (hf x (hsub hx)).hasDerivWithinAt.hasFDerivWithinAt
        exact hx'.fderivWithin (uniqueDiffOn_Icc hab x hx)
      exact (convex_Icc a b).is_const_of_fderivWithin_eq_zero hdiff hzero
        (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le)
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · exact hconst hlt (hI.out ht ht₀)
    · rfl
    · exact (hconst hgt (hI.out ht₀ ht)).symm
  · exact ⟨0, fun t ht ↦ False.elim (hne ⟨t, ht⟩)⟩

private lemma totalMass_fin3 (m : Fin 3 → ℝ) : Dynamics.totalMass m = m 0 + m 1 + m 2 := by
  rw [Dynamics.totalMass_def, Fin.sum_univ_three]

private lemma rpow_add_two_eq {x : ℝ} (hx : 0 < x) (n : ℝ) : x ^ (n + 2) = x * x ^ (n + 1) := by
  rw [show n + 2 = 1 + (n + 1) by ring, Real.rpow_add hx, Real.rpow_one]

private lemma rpow_add_one_eq {x : ℝ} (hx : 0 < x) (n : ℝ) : x ^ (n + 1) = x * x ^ n := by
  rw [show n + 1 = 1 + n by ring, Real.rpow_add hx, Real.rpow_one]

private lemma threeBodyPhi_collinear_coeff (n : ℝ) {q12 : Space3}
    {α : ℝ} (hα : 0 < α) :
    (1 / ‖q12‖ ^ (n + 2)) • q12 + (1 / ‖α • q12‖ ^ (n + 2)) • (α • q12) +
        (1 / ‖-(1 + α) • q12‖ ^ (n + 2)) • (-(1 + α) • q12) =
      ((1 + 1 / α ^ (n + 1) - 1 / (1 + α) ^ (n + 1)) / ‖q12‖ ^ (n + 2)) • q12 := by
  by_cases hq : q12 = 0
  · simp [hq]
  · have hq_pos : 0 < ‖q12‖ := norm_pos_iff.mpr hq
    have h1α : 0 < 1 + α := by linarith
    have hn2 : ‖q12‖ ^ (n + 2) ≠ 0 := (Real.rpow_pos_of_pos hq_pos _).ne'
    have hα_n1 : α ^ (n + 1) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
    have h1α_n1 : (1 + α) ^ (n + 1) ≠ 0 := (Real.rpow_pos_of_pos h1α _).ne'
    have hnorm1 : ‖α • q12‖ ^ (n + 2) = α ^ (n + 2) * ‖q12‖ ^ (n + 2) := by
      rw [norm_smul, Real.norm_of_nonneg hα.le, Real.mul_rpow hα.le hq_pos.le]
    have hnorm2 : ‖-(1 + α) • q12‖ ^ (n + 2) = (1 + α) ^ (n + 2) * ‖q12‖ ^ (n + 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos h1α,
        Real.mul_rpow h1α.le hq_pos.le]
    rw [hnorm1, hnorm2, smul_smul, smul_smul, ← add_smul, ← add_smul]
    congr 1
    rw [rpow_add_two_eq hα n, rpow_add_two_eq h1α n]
    have hα_ne : α ≠ 0 := hα.ne'
    have h1α_ne : 1 + α ≠ 0 := h1α.ne'
    field_simp
    ring

private lemma threeBody_rhs_sum_eq_zero (n : ℝ) {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k)
    (q12 q23 q31 : Space3) :
    (-(n * Dynamics.totalMass m / ‖q12‖ ^ (n + 2)) • q12 +
        (pairReducedMass m 0 1)⁻¹ • threeBodyPhi n m q12 q23 q31) +
      (-(n * Dynamics.totalMass m / ‖q23‖ ^ (n + 2)) • q23 +
        (pairReducedMass m 1 2)⁻¹ • threeBodyPhi n m q12 q23 q31) +
      (-(n * Dynamics.totalMass m / ‖q31‖ ^ (n + 2)) • q31 +
        (pairReducedMass m 2 0)⁻¹ • threeBodyPhi n m q12 q23 q31) = 0 := by
  have hM := (Dynamics.totalMass_pos (by decide) hm).ne'
  have hm0 := (hm 0).ne'; have hm1 := (hm 1).ne'; have hm2 := (hm 2).ne'
  have hinv : (pairReducedMass m 0 1)⁻¹ + (pairReducedMass m 1 2)⁻¹ +
      (pairReducedMass m 2 0)⁻¹ = Dynamics.totalMass m ^ 2 / (m 0 * m 1 * m 2) := by
    rw [pairReducedMass_def, pairReducedMass_def, pairReducedMass_def, totalMass_fin3]
    field_simp [hM, hm0, hm1, hm2]; ring
  have hphi : ((pairReducedMass m 0 1)⁻¹ + (pairReducedMass m 1 2)⁻¹ +
      (pairReducedMass m 2 0)⁻¹) • threeBodyPhi n m q12 q23 q31 = (n * Dynamics.totalMass m) •
        ((1 / ‖q12‖ ^ (n + 2)) • q12 + (1 / ‖q23‖ ^ (n + 2)) • q23 +
          (1 / ‖q31‖ ^ (n + 2)) • q31) := by
    rw [hinv, threeBodyPhi_def, smul_smul]; congr 1; field_simp [hM, hm0, hm1, hm2]
  have hsum1 : (-(n * Dynamics.totalMass m / ‖q12‖ ^ (n + 2)) • q12 +
          (pairReducedMass m 0 1)⁻¹ • threeBodyPhi n m q12 q23 q31) +
        (-(n * Dynamics.totalMass m / ‖q23‖ ^ (n + 2)) • q23 +
          (pairReducedMass m 1 2)⁻¹ • threeBodyPhi n m q12 q23 q31) +
        (-(n * Dynamics.totalMass m / ‖q31‖ ^ (n + 2)) • q31 +
          (pairReducedMass m 2 0)⁻¹ • threeBodyPhi n m q12 q23 q31) =
      -((n * Dynamics.totalMass m) • ((1 / ‖q12‖ ^ (n + 2)) • q12 +
          (1 / ‖q23‖ ^ (n + 2)) • q23 + (1 / ‖q31‖ ^ (n + 2)) • q31)) +
        ((pairReducedMass m 0 1)⁻¹ + (pairReducedMass m 1 2)⁻¹ +
          (pairReducedMass m 2 0)⁻¹) • threeBodyPhi n m q12 q23 q31 := by
    simp only [smul_add, add_smul, smul_smul, mul_one_div, neg_smul]; abel
  rw [hsum1, hphi, neg_add_cancel]

private lemma twoBodyRHS_collinear_sub (n : ℝ) {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k)
    {α : ℝ} (hα : 0 < α) (q12 : Space3) :
    let q23 := α • q12
    let q31 := -(1 + α) • q12
    let φ := threeBodyPhi n m q12 q23 q31
    let rhs1 := -(n * Dynamics.totalMass m / ‖q12‖ ^ (n + 2)) • q12 +
      (pairReducedMass m 0 1)⁻¹ • φ
    let rhs2 := -(n * Dynamics.totalMass m / ‖q23‖ ^ (n + 2)) • q23 +
      (pairReducedMass m 1 2)⁻¹ • φ
    rhs2 - α • rhs1 = (n * eulerFunc n m α / ‖q12‖ ^ (n + 2)) • q12 := by
  intro q23 q31 φ rhs1 rhs2
  by_cases hq : q12 = 0
  · simp [rhs1, rhs2, φ, threeBodyPhi_def, q23, q31, hq]
  · have hq_pos : 0 < ‖q12‖ := norm_pos_iff.mpr hq
    have hM : Dynamics.totalMass m ≠ 0 := (Dynamics.totalMass_pos (by decide) hm).ne'
    have hm0 : m 0 ≠ 0 := (hm 0).ne'
    have hm1 : m 1 ≠ 0 := (hm 1).ne'
    have hm2 : m 2 ≠ 0 := (hm 2).ne'
    have hφ : φ = (n * (m 0 * m 1 * m 2) / Dynamics.totalMass m *
        (1 + 1 / α ^ (n + 1) - 1 / (1 + α) ^ (n + 1)) / ‖q12‖ ^ (n + 2)) • q12 := by
      dsimp only [φ]
      rw [threeBodyPhi_def, show q23 = α • q12 from rfl, show q31 = -(1 + α) • q12 from rfl,
        threeBodyPhi_collinear_coeff n hα, smul_smul]
      congr 1; ring
    have hnorm : ‖q23‖ ^ (n + 2) = α ^ (n + 2) * ‖q12‖ ^ (n + 2) := by
      dsimp only [q23]
      rw [norm_smul, Real.norm_of_nonneg hα.le, Real.mul_rpow hα.le hq_pos.le]
    dsimp only [rhs1, rhs2]
    rw [hφ, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    dsimp only [q23]
    rw [hnorm, smul_smul]
    have hrew : ∀ (a b c d : ℝ),
        (a • q12 + b • q12) - (c • q12 + d • q12) = ((a + b) - (c + d)) • q12 := by
      intro a b c d; rw [← add_smul, ← add_smul, ← sub_smul]
    rw [hrew]
    congr 1
    rw [pairReducedMass_def, pairReducedMass_def, eulerFunc_def, rpow_add_two_eq hα n]
    have hq_pow : ‖q12‖ ^ (n + 2) ≠ 0 := (Real.rpow_pos_of_pos hq_pos _).ne'
    have hα_ne : α ≠ 0 := hα.ne'
    have hαp : α ^ (n + 1) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
    have h1αp : (1 + α) ^ (n + 1) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
    field_simp [hM, hm0, hm1, hm2, hq_pow, hα_ne, hαp, h1αp]
    ring

/-! ### Section 6 (part 1): Collinear parametrization and angular momentum conservation -/

/-- Any vector `v` in $\mathbb{R}^3$ satisfying $u \times v = 0$ with $u \ne 0$ is a scalar
multiple $v = \alpha u$. -/
theorem collinear_vec_param {u v : Space3} (hu : u ≠ 0)
    (hcross : InnerProductGeometry.cross3 u v = 0) :
    ∃ α : ℝ, v = α • u := by
  have htriple : InnerProductGeometry.cross3 u (InnerProductGeometry.cross3 u v) = 0 := by
    rw [hcross, InnerProductGeometry.cross3_zero_right]
  rw [InnerProductGeometry.cross3_cross3_right, sub_eq_zero] at htriple
  have huu : ⟪u, u⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  refine ⟨⟪u, v⟫_ℝ / ⟪u, u⟫_ℝ, ?_⟩
  have hsmul : (⟪u, u⟫_ℝ)⁻¹ • (⟪u, u⟫_ℝ • v) = (⟪u, u⟫_ℝ)⁻¹ • (⟪u, v⟫_ℝ • u) :=
    congrArg ((⟪u, u⟫_ℝ)⁻¹ • ·) htriple.symm
  rw [smul_smul, inv_mul_cancel₀ huu, one_smul, smul_smul, mul_comm, ← div_eq_mul_inv] at hsmul
  exact hsmul

/-- Collinear parametrization (Eq. `coll1`): if $\mathbf{q}_{12} + \mathbf{q}_{23} +
\mathbf{q}_{31} = 0$ and $\mathbf{q}_{23} = \alpha \mathbf{q}_{12}$ with $\alpha > 0$, then
$\mathbf{q}_{31} = -(1 + \alpha)\mathbf{q}_{12}$, `threeBodyPhi` simplifies to Eq. `coll1:c`,
and all three cross products $\mathbf{q}_{ij} \times \boldsymbol{\phi}$ vanish. -/
theorem threeBodyPhi_collinear (n : ℝ) (m : Fin 3 → ℝ) {q12 q23 q31 : Space3} {α : ℝ}
    (hα : 0 < α) (hq23 : q23 = α • q12) (htri : q12 + q23 + q31 = 0) :
    q31 = -(1 + α) • q12 ∧
      threeBodyPhi n m q12 q23 q31 =
        (n * (m 0 * m 1 * m 2) / Dynamics.totalMass m *
          (1 + 1 / α ^ (n + 1) - 1 / (1 + α) ^ (n + 1)) / ‖q12‖ ^ (n + 2)) • q12 ∧
      InnerProductGeometry.cross3 q12 (threeBodyPhi n m q12 q23 q31) = 0 ∧
      InnerProductGeometry.cross3 q23 (threeBodyPhi n m q12 q23 q31) = 0 ∧
      InnerProductGeometry.cross3 q31 (threeBodyPhi n m q12 q23 q31) = 0 := by
  have hq31 : q31 = -(1 + α) • q12 := by
    calc q31 = -(q12 + q23) := by
          rw [show -(q12 + q23) = q31 - (q12 + q23 + q31) by abel, htri, sub_zero]
      _ = -(q12 + α • q12) := by rw [hq23]
      _ = -(1 + α) • q12 := by module
  have hphi : threeBodyPhi n m q12 q23 q31 =
      (n * (m 0 * m 1 * m 2) / Dynamics.totalMass m *
        (1 + 1 / α ^ (n + 1) - 1 / (1 + α) ^ (n + 1)) / ‖q12‖ ^ (n + 2)) • q12 := by
    rw [threeBodyPhi_def, hq23, hq31, threeBodyPhi_collinear_coeff n hα, smul_smul]
    congr 1; ring
  refine ⟨hq31, hphi, ?_, ?_, ?_⟩
  · rw [hphi, InnerProductGeometry.cross3_smul_right, InnerProductGeometry.cross3_self, smul_zero]
  · rw [hphi, hq23, InnerProductGeometry.cross3_smul_left, InnerProductGeometry.cross3_smul_right,
      InnerProductGeometry.cross3_self, smul_zero, smul_zero]
  · rw [hphi, hq31, InnerProductGeometry.cross3_smul_left, InnerProductGeometry.cross3_smul_right,
      InnerProductGeometry.cross3_self, smul_zero, smul_zero]

/-- **Pair angular momentum conservation in collinear motion**: along any collinear
`IsThreeBodyPairSolution` on an open `OrdConnected` interval $I$, all three pair angular momenta
$\mathbf{L}_{12}, \mathbf{L}_{23}, \mathbf{L}_{31}$ are separately constant on $I$. -/
theorem pairAngMom_const_of_collinear {n : ℝ} {m : Fin 3 → ℝ} {q12 q23 q31 : ℝ → Space3}
    {I : Set ℝ} (hIo : IsOpen I) (hIc : I.OrdConnected)
    (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I)
    (hcol : ∀ t ∈ I, InnerProductGeometry.cross3 (q12 t) (q23 t) = 0) :
    (∃ L₁ : Space3, ∀ t ∈ I,
      pairAngMom (pairReducedMass m 0 1) (q12 t) (deriv q12 t) = L₁) ∧
    (∃ L₂ : Space3, ∀ t ∈ I,
      pairAngMom (pairReducedMass m 1 2) (q23 t) (deriv q23 t) = L₂) ∧
    (∃ L₃ : Space3, ∀ t ∈ I,
      pairAngMom (pairReducedMass m 2 0) (q31 t) (deriv q31 t) = L₃) := by
  have htri : ∀ t ∈ I, q12 t + q23 t + q31 t = 0 := fun t ht ↦
    (isThreeBodyPairSolution_iff.mp hsol t ht).2.2.2.1
  refine ⟨(pairAngMom_01_const_iff hIo hIc hsol).mpr fun t ht ↦ ?_,
    (pairAngMom_12_const_iff hIo hIc hsol).mpr fun t ht ↦ ?_,
    (pairAngMom_20_const_iff hIo hIc hsol).mpr fun t ht ↦ ?_⟩
  · rw [cross3_q12_threeBodyPhi n m (htri t ht), hcol t ht, smul_zero]
  · rw [cross3_q23_threeBodyPhi n m (htri t ht), cross3_q23_q31_of_add_eq_zero (htri t ht),
      hcol t ht, smul_zero]
  · rw [cross3_q31_threeBodyPhi n m (htri t ht), cross3_q31_q12_of_add_eq_zero (htri t ht),
      hcol t ht, smul_zero]

/-! ### Collinear dichotomy: fixed ray vs. constant ratio -/

/-- **Collinear dichotomy identity** (`main.tex` L353): along a collinear
`IsThreeBodyPairSolution` with $\mathbf{q}_{23}(s) = \alpha(s)\mathbf{q}_{12}(s)$ on an open set
$I$, if $\alpha$ is differentiable on $I$ and twice differentiable at $t \in I$, then
$\dot{\alpha}(t)(\mathbf{q}_{12}(t) \times \dot{\mathbf{q}}_{12}(t)) = 0$. -/
theorem deriv_mul_cross3_eq_zero_of_collinear {n : ℝ} {m : Fin 3 → ℝ}
    {q12 q23 q31 : ℝ → Space3} {α : ℝ → ℝ} {I : Set ℝ} (hIo : IsOpen I)
    (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I)
    (hq23 : ∀ s ∈ I, q23 s = α s • q12 s) (hα1 : ∀ s ∈ I, DifferentiableAt ℝ α s)
    {t : ℝ} (ht : t ∈ I) (hα2 : DifferentiableAt ℝ (deriv α) t) :
    deriv α t • InnerProductGeometry.cross3 (q12 t) (deriv q12 t) = 0 := by
  have hsol' := isThreeBodyPairSolution_iff.mp hsol
  obtain ⟨_, _, _, htri, hd12, _, _, hode12, hode23, _⟩ := hsol' t ht
  have hev_deriv : deriv q23 =ᶠ[𝓝 t] fun s ↦ deriv α s • q12 s + α s • deriv q12 s := by
    filter_upwards [hIo.mem_nhds ht] with s hs
    have hev_s : q23 =ᶠ[𝓝 s] fun u ↦ α u • q12 u := by
      filter_upwards [hIo.mem_nhds hs] with u hu; exact hq23 u hu
    have hd_prod := (hα1 s hs).hasDerivAt.smul (hsol' s hs).2.2.2.2.1.hasDerivAt
    rw [add_comm]
    exact (hd_prod.congr_of_eventuallyEq hev_s).deriv
  have hdd_23 : HasDerivAt (deriv q23)
      (deriv (deriv α) t • q12 t + (2 * deriv α t) • deriv q12 t +
        α t • deriv (deriv q12) t) t := by
    have h1 := hα2.hasDerivAt.smul hd12.hasDerivAt
    have h2 := (hα1 t ht).hasDerivAt.smul hode12.differentiableAt.hasDerivAt
    convert (h1.add h2).congr_of_eventuallyEq hev_deriv using 1
    rw [hode12.deriv]
    module
  have heq_accel := hdd_23.unique hode23
  have hcross_phi12 :
      InnerProductGeometry.cross3 (q12 t) (threeBodyPhi n m (q12 t) (q23 t) (q31 t)) = 0 := by
    rw [cross3_q12_threeBodyPhi n m htri, hq23 t ht, InnerProductGeometry.cross3_smul_right,
      InnerProductGeometry.cross3_self, smul_zero, smul_zero]
  have hcross_12dd : InnerProductGeometry.cross3 (q12 t) (deriv (deriv q12) t) = 0 := by
    rw [hode12.deriv, InnerProductGeometry.cross3_add_right,
      InnerProductGeometry.cross3_smul_right, InnerProductGeometry.cross3_self, smul_zero,
      zero_add, InnerProductGeometry.cross3_smul_right, hcross_phi12, smul_zero]
  have hcross_rhs : InnerProductGeometry.cross3 (q12 t)
      (-(n * Dynamics.totalMass m / ‖q23 t‖ ^ (n + 2)) • q23 t +
        (pairReducedMass m 1 2)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t)) = 0 := by
    rw [InnerProductGeometry.cross3_add_right, InnerProductGeometry.cross3_smul_right,
      InnerProductGeometry.cross3_smul_right, hcross_phi12, smul_zero, add_zero, hq23 t ht,
      InnerProductGeometry.cross3_smul_right, InnerProductGeometry.cross3_self, smul_zero,
      smul_zero]
  have hcross_lhs : InnerProductGeometry.cross3 (q12 t)
      (deriv (deriv α) t • q12 t + (2 * deriv α t) • deriv q12 t +
        α t • deriv (deriv q12) t) =
      (2 * deriv α t) • InnerProductGeometry.cross3 (q12 t) (deriv q12 t) := by
    rw [InnerProductGeometry.cross3_add_right, InnerProductGeometry.cross3_add_right,
      InnerProductGeometry.cross3_smul_right, InnerProductGeometry.cross3_self, smul_zero,
      zero_add, InnerProductGeometry.cross3_smul_right,
      InnerProductGeometry.cross3_smul_right, hcross_12dd, smul_zero, add_zero]
  have h2 : (2 : ℝ) • (deriv α t • InnerProductGeometry.cross3 (q12 t) (deriv q12 t)) = 0 := by
    rw [smul_smul, ← hcross_lhs, heq_accel, hcross_rhs]
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- If a nonzero differentiable curve $\mathbf{q}_{12}$ on an `OrdConnected` set $I$ satisfies
$\mathbf{q}_{12}(t) \times \dot{\mathbf{q}}_{12}(t) = 0$ on $I$, then $\mathbf{q}_{12}$ stays on a
fixed ray $\rho(t)\mathbf{u}$ ($\|\mathbf{u}\| = 1$, $\rho(t) > 0$). -/
theorem exists_fixed_ray_of_cross3_deriv_eq_zero {q12 : ℝ → Space3} {I : Set ℝ}
    (hIc : I.OrdConnected) (hq_ne : ∀ t ∈ I, q12 t ≠ 0)
    (hq_diff : ∀ t ∈ I, DifferentiableAt ℝ q12 t)
    (hcross : ∀ t ∈ I, InnerProductGeometry.cross3 (q12 t) (deriv q12 t) = 0) :
    ∃ u : Space3, ‖u‖ = 1 ∧ ∀ t ∈ I, ∃ ρ : ℝ, 0 < ρ ∧ q12 t = ρ • u := by
  by_cases hne : I.Nonempty
  · let ufun : ℝ → Space3 := fun t ↦ ‖q12 t‖⁻¹ • q12 t
    have hu_const : ∃ u : Space3, ∀ t ∈ I, ufun t = u := by
      refine exists_const_of_ordConnected_of_hasDerivAt_zero hIc fun t ht ↦ ?_
      have hqt_ne : q12 t ≠ 0 := hq_ne t ht
      have hnorm_pos : 0 < ‖q12 t‖ := norm_pos_iff.mpr hqt_ne
      have hnsq_ne : ‖q12 t‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm_pos.ne'
      have hsq : HasDerivAt (fun s ↦ ‖q12 s‖ ^ 2) (2 * ⟪q12 t, deriv q12 t⟫_ℝ) t :=
        (hq_diff t ht).hasDerivAt.norm_sq
      have hinv :=
        (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hnsq_ne)).comp t hsq
      have hinv_eq : (fun s ↦ ‖q12 s‖⁻¹) = fun s ↦ (‖q12 s‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
        ext s
        rw [← Real.rpow_natCast ‖q12 s‖ 2, ← Real.rpow_mul (norm_nonneg _),
          show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
      have hpow_simp : (‖q12 t‖ ^ 2) ^ (-(1 / 2 : ℝ) - 1) = (‖q12 t‖ ^ 3)⁻¹ := by
        rw [← Real.rpow_natCast ‖q12 t‖ 2, ← Real.rpow_mul (norm_nonneg _),
          show ((2 : ℕ) : ℝ) * (-(1 / 2 : ℝ) - 1) = -((3 : ℕ) : ℝ) by ring,
          Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
      have hinv' : HasDerivAt (fun s ↦ ‖q12 s‖⁻¹)
          (-(⟪q12 t, deriv q12 t⟫_ℝ / ‖q12 t‖ ^ 3)) t := by
        rw [hinv_eq]
        exact hinv.congr_deriv (by rw [hpow_simp]; ring)
      have htriple : ⟪q12 t, deriv q12 t⟫_ℝ • q12 t = ‖q12 t‖ ^ 2 • deriv q12 t := by
        have h := InnerProductGeometry.cross3_cross3_right (q12 t) (q12 t) (deriv q12 t)
        rw [hcross t ht, InnerProductGeometry.cross3_zero_right, real_inner_self_eq_norm_sq] at h
        exact sub_eq_zero.mp h.symm
      have hsmul := hinv'.smul (hq_diff t ht).hasDerivAt
      convert hsmul using 1
      have hzero : -(⟪q12 t, deriv q12 t⟫_ℝ / ‖q12 t‖ ^ 3) • q12 t +
          ‖q12 t‖⁻¹ • deriv q12 t = 0 := by
        rw [neg_smul, div_eq_mul_inv, mul_comm, mul_smul, htriple, smul_smul,
          ← neg_smul, ← add_smul]
        have hsc : -((‖q12 t‖ ^ 3)⁻¹ * ‖q12 t‖ ^ 2) + ‖q12 t‖⁻¹ = 0 := by
          field_simp [hnorm_pos.ne']; ring
        rw [hsc, zero_smul]
      rw [add_comm]
      exact hzero.symm
    obtain ⟨u, hu⟩ := hu_const
    obtain ⟨t₀, ht₀⟩ := hne
    refine ⟨u, ?_, fun t ht ↦ ⟨‖q12 t‖, norm_pos_iff.mpr (hq_ne t ht), ?_⟩⟩
    · rw [← hu t₀ ht₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hq_ne t₀ ht₀))]
    · rw [← hu t ht, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hq_ne t ht)), one_smul]
  · refine ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0,
      InnerProductGeometry.isRightHandedFrame3_basisFun.norm_t,
      fun t ht ↦ False.elim (hne ⟨t, ht⟩)⟩

/-- **Global collinear dichotomy** (`main.tex` L356-357): along any collinear
`IsThreeBodyPairSolution` on an open `OrdConnected` interval $I$ with positive masses and
twice-differentiable ratio $\alpha$, either $\mathbf{q}_{12}$ remains on a fixed ray for all
$t \in I$ or $\alpha$ is constant on $I$. -/
theorem collinear_linear_or_const_ratio {n : ℝ} {m : Fin 3 → ℝ}
    {q12 q23 q31 : ℝ → Space3} {α : ℝ → ℝ} {I : Set ℝ} (hIo : IsOpen I) (hIc : I.OrdConnected)
    (hm : ∀ k, 0 < m k) (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I)
    (hq23 : ∀ t ∈ I, q23 t = α t • q12 t) (hα1 : ∀ t ∈ I, DifferentiableAt ℝ α t)
    (hα2 : ∀ t ∈ I, DifferentiableAt ℝ (deriv α) t) :
    (∃ u : Space3, ‖u‖ = 1 ∧ ∀ t ∈ I, ∃ ρ : ℝ, 0 < ρ ∧ q12 t = ρ • u) ∨
      (∃ α₀ : ℝ, ∀ t ∈ I, α t = α₀) := by
  have hcol : ∀ t ∈ I, InnerProductGeometry.cross3 (q12 t) (q23 t) = 0 := fun t ht ↦ by
    rw [hq23 t ht, InnerProductGeometry.cross3_smul_right, InnerProductGeometry.cross3_self,
      smul_zero]
  obtain ⟨⟨L₁, hL₁⟩, _, _⟩ := pairAngMom_const_of_collinear hIo hIc hsol hcol
  have hM : 0 < Dynamics.totalMass m := Dynamics.totalMass_pos (by decide) hm
  have hμ : 0 < pairReducedMass m 0 1 := pairReducedMass_pos hm hM 0 1
  by_cases hL : L₁ = 0
  · refine Or.inl (exists_fixed_ray_of_cross3_deriv_eq_zero hIc
      (fun t ht ↦ (isThreeBodyPairSolution_iff.mp hsol t ht).1)
      (fun t ht ↦ (isThreeBodyPairSolution_iff.mp hsol t ht).2.2.2.2.1)
      fun t ht ↦ ?_)
    have h0 := hL₁ t ht
    rw [pairAngMom_apply, hL, smul_eq_zero] at h0
    exact h0.resolve_left hμ.ne'
  · refine Or.inr (exists_const_of_ordConnected_of_hasDerivAt_zero hIc fun t ht ↦ ?_)
    have h0 := hL₁ t ht
    rw [pairAngMom_apply] at h0
    have hcross_ne : InnerProductGeometry.cross3 (q12 t) (deriv q12 t) ≠ 0 := fun hc ↦ by
      rw [hc, smul_zero] at h0; exact hL h0.symm
    have hprod := deriv_mul_cross3_eq_zero_of_collinear hIo hsol hq23 hα1 ht (hα2 t ht)
    rw [smul_eq_zero] at hprod
    have hda : deriv α t = 0 := hprod.resolve_right hcross_ne
    simpa [hda] using (hα1 t ht).hasDerivAt

/-- Along collinear `IsThreeBodyPairSolution`s on open $I$, $\alpha = \langle \mathbf{q}_{12},
\mathbf{q}_{23}\rangle / \|\mathbf{q}_{12}\|^2$ gives $\mathbf{q}_{23} = \alpha\mathbf{q}_{12}$,
$\mathbf{q}_{31} = -(1+\alpha)\mathbf{q}_{12}$, $C^2$ smoothness, and
$\dot{\alpha}(\mathbf{q}_{12} \times \dot{\mathbf{q}}_{12}) = 0$. -/
theorem collinear_ratio_smooth {n : ℝ} {m : Fin 3 → ℝ} {q12 q23 q31 : ℝ → Space3} {I : Set ℝ}
    (hIo : IsOpen I) (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I)
    (hcol : ∀ t ∈ I, InnerProductGeometry.cross3 (q12 t) (q23 t) = 0) :
    let α : ℝ → ℝ := fun t ↦ ⟪q12 t, q23 t⟫_ℝ / ‖q12 t‖ ^ 2
    (∀ t ∈ I, q23 t = α t • q12 t ∧ q31 t = -(1 + α t) • q12 t) ∧
      (∀ t ∈ I, DifferentiableAt ℝ α t ∧ DifferentiableAt ℝ (deriv α) t) ∧
      (∀ t ∈ I, deriv α t • InnerProductGeometry.cross3 (q12 t) (deriv q12 t) = 0) := by
  intro α
  have hsol' := isThreeBodyPairSolution_iff.mp hsol
  have hq_rel : ∀ t ∈ I, q23 t = α t • q12 t ∧ q31 t = -(1 + α t) • q12 t := fun t ht ↦ by
    obtain ⟨hq12, _, _, htri, _, _, _, _, _, _⟩ := hsol' t ht
    obtain ⟨c, hc⟩ := collinear_vec_param hq12 (hcol t ht)
    have h23 : q23 t = α t • q12 t := by
      rw [show α t = c by
        simp only [α, hc, inner_smul_right, real_inner_self_eq_norm_sq]
        exact mul_div_cancel_right₀ c (pow_ne_zero 2 (norm_ne_zero_iff.mpr hq12)), hc]
    exact ⟨h23, by rw [show q31 t = -(q12 t + q23 t) by
      rw [show -(q12 t + q23 t) =
        q31 t - (q12 t + q23 t + q31 t) by abel, htri, sub_zero], h23]; module⟩
  have hder : ∀ s ∈ I, HasDerivAt α
      (((⟪q12 s, deriv q23 s⟫_ℝ + ⟪deriv q12 s, q23 s⟫_ℝ) * ‖q12 s‖ ^ 2 -
        ⟪q12 s, q23 s⟫_ℝ * (2 * ⟪q12 s, deriv q12 s⟫_ℝ)) / (‖q12 s‖ ^ 2) ^ 2) s := fun s hs ↦ by
    obtain ⟨hq12, _, _, _, hd12, hd23, _, _, _, _⟩ := hsol' s hs
    exact (hd12.hasDerivAt.inner ℝ hd23.hasDerivAt).div hd12.hasDerivAt.norm_sq
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hq12))
  have hα_diff : ∀ t ∈ I, DifferentiableAt ℝ α t ∧ DifferentiableAt ℝ (deriv α) t := fun t ht ↦ by
    obtain ⟨hq12, _, _, _, hd12, hd23, _, hode12, hode23, _⟩ := hsol' t ht
    have hev : deriv α =ᶠ[𝓝 t] fun s ↦
        (((⟪q12 s, deriv q23 s⟫_ℝ + ⟪deriv q12 s, q23 s⟫_ℝ) * ‖q12 s‖ ^ 2 -
          ⟪q12 s, q23 s⟫_ℝ * (2 * ⟪q12 s, deriv q12 s⟫_ℝ)) / (‖q12 s‖ ^ 2) ^ 2) := by
      filter_upwards [hIo.mem_nhds ht] with s hs; exact (hder s hs).deriv
    exact ⟨(hder t ht).differentiableAt, ((((hd12.inner ℝ hode23.differentiableAt).add
        (hode12.differentiableAt.inner ℝ hd23)).mul hd12.hasDerivAt.norm_sq.differentiableAt).sub
      ((hd12.inner ℝ hd23).mul ((hd12.inner ℝ hode12.differentiableAt).const_mul 2))).div
      (hd12.hasDerivAt.norm_sq.differentiableAt.pow 2)
      (pow_ne_zero 2 (pow_ne_zero 2 (norm_ne_zero_iff.mpr hq12))) |>.congr_of_eventuallyEq hev⟩
  exact ⟨hq_rel, hα_diff, fun t ht ↦ deriv_mul_cross3_eq_zero_of_collinear hIo hsol
    (fun s hs ↦ (hq_rel s hs).1) (fun s hs ↦ (hα_diff s hs).1) ht (hα_diff t ht).2⟩

/-- **Collinear dichotomy for solutions** (`main.tex` L356-357): along any collinear
`IsThreeBodyPairSolution` on an open `OrdConnected` interval $I$ with positive masses, either all
pair vectors stay on a fixed line (with $\mathbf{q}_{12}$ on a fixed ray), or
$\mathbf{q}_{23} = \alpha_0 \mathbf{q}_{12}$ and $\mathbf{q}_{31} = -(1 + \alpha_0)\mathbf{q}_{12}$
for a constant $\alpha_0 \notin \{0, -1\}$ with $\mathbf{q}_{12} \times \dot{\mathbf{q}}_{12} \ne 0$
on $I$. -/
theorem collinear_dichotomy_of_solution {n : ℝ} {m : Fin 3 → ℝ}
    {q12 q23 q31 : ℝ → Space3} {I : Set ℝ} (hIo : IsOpen I) (hIc : I.OrdConnected)
    (hm : ∀ k, 0 < m k) (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I)
    (hcol : ∀ t ∈ I, InnerProductGeometry.cross3 (q12 t) (q23 t) = 0) :
    (∃ u : Space3, ‖u‖ = 1 ∧ ∀ t ∈ I,
      (∃ ρ : ℝ, 0 < ρ ∧ q12 t = ρ • u) ∧ (∃ c₂ : ℝ, q23 t = c₂ • u) ∧
        (∃ c₃ : ℝ, q31 t = c₃ • u)) ∨
    (∃ α₀ : ℝ, α₀ ≠ 0 ∧ α₀ ≠ -1 ∧
      (∀ t ∈ I, q23 t = α₀ • q12 t ∧ q31 t = -(1 + α₀) • q12 t) ∧
      (∀ t ∈ I, InnerProductGeometry.cross3 (q12 t) (deriv q12 t) ≠ 0)) := by
  obtain ⟨hq_rel, hα_diff, _⟩ := collinear_ratio_smooth hIo hsol hcol
  dsimp only at hq_rel hα_diff
  have hline : (∃ u : Space3, ‖u‖ = 1 ∧ ∀ t ∈ I, ∃ ρ : ℝ, 0 < ρ ∧ q12 t = ρ • u) →
      (∃ u : Space3, ‖u‖ = 1 ∧ ∀ t ∈ I,
        (∃ ρ : ℝ, 0 < ρ ∧ q12 t = ρ • u) ∧ (∃ c₂ : ℝ, q23 t = c₂ • u) ∧
          (∃ c₃ : ℝ, q31 t = c₃ • u)) := fun ⟨u, hu, hr⟩ ↦
    ⟨u, hu, fun t ht ↦ by obtain ⟨ρ, hρ, h12⟩ := hr t ht; exact ⟨⟨ρ, hρ, h12⟩,
      ⟨_, by rw [(hq_rel t ht).1, h12, mul_smul]⟩, ⟨_, by rw [(hq_rel t ht).2, h12, mul_smul]⟩⟩⟩
  rcases collinear_linear_or_const_ratio hIo hIc hm hsol (fun t ht ↦ (hq_rel t ht).1)
      (fun t ht ↦ (hα_diff t ht).1) (fun t ht ↦ (hα_diff t ht).2) with h1 | ⟨α₀, hα₀⟩
  · exact Or.inl (hline h1)
  · by_cases hne : I.Nonempty
    · obtain ⟨t₀, ht₀⟩ := hne
      have hsol' := isThreeBodyPairSolution_iff.mp hsol
      by_cases hex : ∃ t₁ ∈ I, InnerProductGeometry.cross3 (q12 t₁) (deriv q12 t₁) = 0
      · obtain ⟨t₁, ht₁, hc₁⟩ := hex
        obtain ⟨⟨L₁, hL₁⟩, _, _⟩ := pairAngMom_const_of_collinear hIo hIc hsol hcol
        have hμ := (pairReducedMass_pos hm (Dynamics.totalMass_pos (by decide) hm) 0 1).ne'
        have hL₁0 : L₁ = 0 := by rw [← hL₁ t₁ ht₁, pairAngMom_apply, hc₁, smul_zero]
        exact Or.inl (hline (exists_fixed_ray_of_cross3_deriv_eq_zero hIc
          (fun t ht ↦ (hsol' t ht).1) (fun t ht ↦ (hsol' t ht).2.2.2.2.1) fun t ht ↦ by
            have h0 := hL₁ t ht; rw [pairAngMom_apply, hL₁0, smul_eq_zero] at h0
            exact h0.resolve_left hμ))
      · exact Or.inr ⟨α₀,
          fun h0 ↦ (hsol' t₀ ht₀).2.1 (by rw [(hq_rel t₀ ht₀).1, hα₀ t₀ ht₀, h0, zero_smul]),
          fun hm1 ↦ (hsol' t₀ ht₀).2.2.1 (by rw [(hq_rel t₀ ht₀).2, hα₀ t₀ ht₀, hm1]; norm_num),
          fun t ht ↦ by have hrel := hq_rel t ht; rwa [hα₀ t ht] at hrel,
          fun t ht hc ↦ hex ⟨t, ht, hc⟩⟩
    · exact Or.inr ⟨1, one_ne_zero, by norm_num,
        fun t ht ↦ False.elim (hne ⟨t, ht⟩), fun t ht ↦ False.elim (hne ⟨t, ht⟩)⟩

/-! ### Constant collinear ratio, $E(\alpha) = 0$, and two-body reduction -/

/-- Any constant-ratio collinear solution $\mathbf{q}_{23} = \alpha \mathbf{q}_{12}$,
$\mathbf{q}_{31} = -(1 + \alpha)\mathbf{q}_{12}$ ($\alpha > 0$) on a nonempty set $I$ with
$n > 0$ and positive masses satisfies $E(\alpha) = 0$. -/
theorem eulerFunc_eq_zero_of_const_collinear {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ}
    (hm : ∀ k, 0 < m k) {q12 : ℝ → Space3} {α : ℝ} (hα : 0 < α) {I : Set ℝ}
    (hne : I.Nonempty)
    (hsol : IsThreeBodyPairSolution n m q12 (fun t ↦ α • q12 t)
      (fun t ↦ -(1 + α) • q12 t) I) :
    eulerFunc n m α = 0 := by
  obtain ⟨t, ht⟩ := hne
  obtain ⟨hq12_ne, _, _, _, _, _, _, hode12, hode23, _⟩ :=
    isThreeBodyPairSolution_iff.mp hsol t ht
  have hd23_eq : deriv (fun s ↦ α • q12 s) = fun s ↦ α • deriv q12 s := by
    funext s; exact deriv_const_smul_field α q12
  have hdd23 : HasDerivAt (deriv (fun s ↦ α • q12 s))
      (α • (-(n * Dynamics.totalMass m / ‖q12 t‖ ^ (n + 2)) • q12 t +
        (pairReducedMass m 0 1)⁻¹ •
          threeBodyPhi n m (q12 t) (α • q12 t) (-(1 + α) • q12 t))) t := by
    rw [hd23_eq]
    exact hode12.const_smul α
  have heq := hode23.unique hdd23
  have hsub : (n * eulerFunc n m α / ‖q12 t‖ ^ (n + 2)) • q12 t = 0 := by
    rw [← twoBodyRHS_collinear_sub n hm hα (q12 t), heq, sub_self]
  have hpow_ne : ‖q12 t‖ ^ (n + 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hq12_ne) _).ne'
  have hsc := (smul_eq_zero.mp hsub).resolve_right hq12_ne
  rw [div_eq_zero_iff, mul_eq_zero] at hsc
  exact (hsc.resolve_right hpow_ne).resolve_left hn.ne'

/-- Exact identity relating the effective two-body mass parameter $\kappa$ and $E(\alpha)$:
$(1 + \alpha)\kappa - E(\alpha) = m_1 + m_1/\alpha^{n+1} + (m_0 + m_2)/(1+\alpha)^{n+1}$
(using 0-indexed masses $m_0, m_1, m_2$). -/
theorem mul_collinear_effective_kappa (n : ℝ) (m : Fin 3 → ℝ) (α : ℝ) :
    (1 + α) * (Dynamics.totalMass m -
        m 2 * (1 + 1 / α ^ (n + 1) - 1 / (1 + α) ^ (n + 1))) -
      eulerFunc n m α =
      m 1 + m 1 / α ^ (n + 1) + (m 0 + m 2) / (1 + α) ^ (n + 1) := by
  rw [eulerFunc_def, totalMass_fin3]
  ring

/-- Positivity of the effective two-body mass constant
$\kappa = M - m_3 \bigl(1 + \alpha^{-(n+1)} - (1 + \alpha)^{-(n+1)}\bigr) > 0$ when
$E(\alpha) = 0$ ($\alpha > 0$, positive masses). -/
theorem collinear_effective_kappa_pos {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k)
    {n α : ℝ} (hα : 0 < α) (hE : eulerFunc n m α = 0) :
    0 < Dynamics.totalMass m - m 2 * (1 + 1 / α ^ (n + 1) - 1 / (1 + α) ^ (n + 1)) := by
  have hid := mul_collinear_effective_kappa n m α
  rw [hE, sub_zero] at hid
  have h1α : 0 < 1 + α := by linarith
  have hrhs : 0 < m 1 + m 1 / α ^ (n + 1) + (m 0 + m 2) / (1 + α) ^ (n + 1) :=
    add_pos (add_pos (hm 1) (div_pos (hm 1) (Real.rpow_pos_of_pos hα _)))
      (div_pos (add_pos (hm 0) (hm 2)) (Real.rpow_pos_of_pos h1α _))
  rw [← hid] at hrhs
  exact (mul_pos_iff_of_pos_left h1α).mp hrhs

/-- **Two-body reduction (converse)**: if $\alpha > 0$ satisfies $E(\alpha) = 0$ and
$\mathbf{q}_{12}$ solves the effective two-body ODE
$\ddot{\mathbf{q}}_{12} = -n\kappa \|\mathbf{q}_{12}\|^{-(n+2)}\mathbf{q}_{12}$ on $I$
with $\mathbf{q}_{12} \ne 0$, then $(\mathbf{q}_{12}, \alpha \mathbf{q}_{12},
-(1 + \alpha)\mathbf{q}_{12})$ is an `IsThreeBodyPairSolution` on $I$. -/
theorem threeBodyPairSolution_collinear_of_twoBody {n : ℝ} {m : Fin 3 → ℝ}
    (hm : ∀ k, 0 < m k) {α : ℝ} (hα : 0 < α) (hE : eulerFunc n m α = 0)
    {q12 : ℝ → Space3} {I : Set ℝ} (hq_ne : ∀ t ∈ I, q12 t ≠ 0)
    (hq_diff : ∀ t ∈ I, DifferentiableAt ℝ q12 t)
    (hq_ode : ∀ t ∈ I, HasDerivAt (deriv q12)
      (-(n * (Dynamics.totalMass m -
        m 2 * (1 + 1 / α ^ (n + 1) - 1 / (1 + α) ^ (n + 1))) / ‖q12 t‖ ^ (n + 2)) •
          q12 t) t) :
    IsThreeBodyPairSolution n m q12 (fun t ↦ α • q12 t) (fun t ↦ -(1 + α) • q12 t) I := by
  rw [isThreeBodyPairSolution_iff]
  intro t ht
  have hqt : q12 t ≠ 0 := hq_ne t ht
  have h1α : 0 < 1 + α := by linarith
  have hM : Dynamics.totalMass m ≠ 0 := (Dynamics.totalMass_pos (by decide) hm).ne'
  have hm0 : m 0 ≠ 0 := (hm 0).ne'
  have hm1 : m 1 ≠ 0 := (hm 1).ne'
  have htri : q12 t + α • q12 t + -(1 + α) • q12 t = 0 := by module
  let φ := threeBodyPhi n m (q12 t) (α • q12 t) (-(1 + α) • q12 t)
  let rhs1 := -(n * Dynamics.totalMass m / ‖q12 t‖ ^ (n + 2)) • q12 t +
    (pairReducedMass m 0 1)⁻¹ • φ
  let rhs2 := -(n * Dynamics.totalMass m / ‖α • q12 t‖ ^ (n + 2)) • (α • q12 t) +
    (pairReducedMass m 1 2)⁻¹ • φ
  let rhs3 := -(n * Dynamics.totalMass m / ‖-(1 + α) • q12 t‖ ^ (n + 2)) •
    (-(1 + α) • q12 t) + (pairReducedMass m 2 0)⁻¹ • φ
  have hφ : φ = (n * (m 0 * m 1 * m 2) / Dynamics.totalMass m *
      (1 + 1 / α ^ (n + 1) - 1 / (1 + α) ^ (n + 1)) / ‖q12 t‖ ^ (n + 2)) • q12 t := by
    dsimp only [φ]
    rw [threeBodyPhi_def, threeBodyPhi_collinear_coeff n hα, smul_smul]
    congr 1; ring
  have hrhs1 : rhs1 = -(n * (Dynamics.totalMass m -
      m 2 * (1 + 1 / α ^ (n + 1) - 1 / (1 + α) ^ (n + 1))) / ‖q12 t‖ ^ (n + 2)) • q12 t := by
    dsimp only [rhs1]
    rw [hφ, smul_smul, ← add_smul]
    congr 1
    rw [pairReducedMass_def]
    field_simp [hM, hm0, hm1]
    ring
  have hrhs2 : rhs2 = α • rhs1 := by
    have hsub := twoBodyRHS_collinear_sub n hm hα (q12 t)
    rw [hE, mul_zero, zero_div, zero_smul] at hsub
    exact sub_eq_zero.mp hsub
  have hrhs3 : rhs3 = -(1 + α) • rhs1 := by
    have hsum := threeBody_rhs_sum_eq_zero n hm (q12 t) (α • q12 t) (-(1 + α) • q12 t)
    change rhs1 + rhs2 + rhs3 = 0 at hsum
    rw [hrhs2] at hsum
    calc rhs3 = -(rhs1 + α • rhs1) := by
          rw [show -(rhs1 + α • rhs1) = rhs3 - (rhs1 + α • rhs1 + rhs3) by abel, hsum, sub_zero]
      _ = -(1 + α) • rhs1 := by module
  have hd_q12 := hq_diff t ht
  have hd23_eq : deriv (fun s ↦ α • q12 s) = fun s ↦ α • deriv q12 s := by
    funext s; exact deriv_const_smul_field α q12
  have hd31_eq : deriv (fun s ↦ -(1 + α) • q12 s) = fun s ↦ -(1 + α) • deriv q12 s := by
    funext s; exact deriv_const_smul_field (-(1 + α)) q12
  refine ⟨hqt, smul_ne_zero hα.ne' hqt, smul_ne_zero (neg_ne_zero.mpr h1α.ne') hqt, htri,
    hd_q12, hd_q12.const_smul α, hd_q12.const_smul (-(1 + α)), ?_, ?_, ?_⟩
  · change HasDerivAt (deriv q12) rhs1 t; rw [hrhs1]; exact hq_ode t ht
  · change HasDerivAt (deriv (fun s ↦ α • q12 s)) rhs2 t
    rw [hd23_eq, hrhs2, hrhs1]; exact (hq_ode t ht).const_smul α
  · change HasDerivAt (deriv (fun s ↦ -(1 + α) • q12 s)) rhs3 t
    rw [hd31_eq, hrhs3, hrhs1]; exact (hq_ode t ht).const_smul (-(1 + α))

/-! ### Modified $E(x)$, limits, unique root `eulerAlpha`, polynomial, and symmetries -/

/-- Modified expression for `eulerFunc` (Eq. `Exmod`) for $x > 0$:
$E(x) = (M - m_3)x + m_1 - \frac{m_3}{x^n} - \frac{M - m_1}{x^{n+1}} -
\frac{m_1 - m_3 x}{(1 + x)^{n+1}}$. -/
theorem eulerFunc_eq_mod (n : ℝ) (m : Fin 3 → ℝ) {x : ℝ} (hx : 0 < x) :
    eulerFunc n m x =
      (Dynamics.totalMass m - m 2) * x + m 0 - m 2 / x ^ n -
        (Dynamics.totalMass m - m 0) / x ^ (n + 1) - (m 0 - m 2 * x) / (1 + x) ^ (n + 1) := by
  rw [eulerFunc_def, rpow_add_one_eq hx n]
  have hx_ne : x ≠ 0 := hx.ne'
  have hxn : x ^ n ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  field_simp
  ring

/-- Boundary limit $E(x) \to -\infty$ as $x \to 0^+$ (Eq. `Ezero`). -/
theorem tendsto_eulerFunc_atZero {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k) :
    Tendsto (eulerFunc n m) (𝓝[>] 0) atBot := by
  refine tendsto_atBot.2 fun b ↦ ?_
  have hM0 : 0 < Dynamics.totalMass m - m 0 := by
    rw [totalMass_fin3]; linarith [hm 1, hm 2]
  have hn1 : 0 < n + 1 := by linarith
  have hxp_zero : Tendsto (fun x : ℝ ↦ x ^ (n + 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ x ^ (n + 1)) 0 :=
      Real.continuousAt_rpow_const 0 (n + 1) (Or.inr hn1.le)
    simpa [Real.zero_rpow hn1.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ^ (n + 1) ∈ Set.Ioi 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Real.rpow_pos_of_pos hx _
  have hinv_top : Tendsto (fun x : ℝ ↦ (x ^ (n + 1))⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxp_zero hpos)
  have hmain : Tendsto (fun x : ℝ ↦ (Dynamics.totalMass m - m 0) / x ^ (n + 1))
      (𝓝[>] 0) atTop := by
    simpa only [← div_eq_mul_inv] using hinv_top.const_mul_atTop hM0
  let C : ℝ := (Dynamics.totalMass m - m 2) + m 0 + (m 0 + m 2)
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds zero_lt_one)
  filter_upwards [hmem, hmain.eventually (eventually_ge_atTop (C - b))] with x hx hmx
  have hx_pos : 0 < x := hx.1
  have hx_lt : x < 1 := hx.2
  rw [eulerFunc_eq_mod n m hx_pos]
  have h1 : (Dynamics.totalMass m - m 2) * x ≤ Dynamics.totalMass m - m 2 := by
    have hM2 : 0 ≤ Dynamics.totalMass m - m 2 := by
      rw [totalMass_fin3]; linarith [hm 0, hm 1]
    nlinarith
  have h2 : 0 ≤ m 2 / x ^ n := div_nonneg (hm 2).le (Real.rpow_pos_of_pos hx_pos _).le
  have h1x : 1 ≤ (1 + x) ^ (n + 1) := Real.one_le_rpow (by linarith) hn1.le
  have hnum' : m 2 * x - m 0 ≤ m 0 + m 2 := by nlinarith [hm 0, hm 2]
  have hdiv1 : (m 2 * x - m 0) / (1 + x) ^ (n + 1) ≤ (m 0 + m 2) / (1 + x) ^ (n + 1) :=
    div_le_div_of_nonneg_right hnum' (by positivity)
  have hdiv2 : (m 0 + m 2) / (1 + x) ^ (n + 1) ≤ m 0 + m 2 :=
    div_le_self (by linarith [hm 0, hm 2]) h1x
  have hneg_eq :
      (m 2 * x - m 0) / (1 + x) ^ (n + 1) = -((m 0 - m 2 * x) / (1 + x) ^ (n + 1)) := by
    ring
  linarith

/-- Asymptotic limit $E(x) \to +\infty$ as $x \to +\infty$ (Eq. `Einfty`). -/
theorem tendsto_eulerFunc_atTop {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k) :
    Tendsto (eulerFunc n m) atTop atTop := by
  have hfun : eulerFunc n m = fun x ↦
      m 0 * boundQ n m 0 x + x * (m 2 * boundR n m 2 x) := by
    ext x
    rw [eulerFunc_eq_boundQ_add_boundR n hm]
    ring
  rw [hfun]
  have hQ : Tendsto (fun x ↦ m 0 * boundQ n m 0 x) atTop (𝓝 (m 0)) := by
    simpa using tendsto_const_nhds.mul (tendsto_boundQ_atTop hn m 0)
  have hR_lim : m 2 * ((Dynamics.totalMass m - m 2) / m 2) = m 0 + m 1 := by
    rw [totalMass_fin3]
    have hm2 : m 2 ≠ 0 := (hm 2).ne'
    field_simp
    ring
  have hR : Tendsto (fun x ↦ m 2 * boundR n m 2 x) atTop (𝓝 (m 0 + m 1)) := by
    rw [← hR_lim]
    exact tendsto_const_nhds.mul (tendsto_boundR_atTop hn m 2)
  have hprod : Tendsto (fun x ↦ x * (m 2 * boundR n m 2 x)) atTop atTop :=
    tendsto_id.atTop_mul_pos (add_pos (hm 0) (hm 1)) hR
  exact hQ.add_atTop hprod

private lemma exists_eulerFunc_root {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ}
    (hm : ∀ k, 0 < m k) :
    ∃ x ∈ Set.Ioi 0, eulerFunc n m x = 0 := by
  have ha_ev : ∀ᶠ x in 𝓝[>] (0 : ℝ), eulerFunc n m x < 0 ∧ x ∈ Set.Ioi 0 :=
    ((tendsto_eulerFunc_atZero hn hm).eventually (eventually_lt_atBot 0)).and
      self_mem_nhdsWithin
  obtain ⟨a, hfa, ha_pos⟩ := ha_ev.exists
  have hb_ev : ∀ᶠ x in atTop, 0 < eulerFunc n m x ∧ a ≤ x :=
    ((tendsto_eulerFunc_atTop hn hm).eventually (eventually_gt_atTop 0)).and
      (eventually_ge_atTop a)
  obtain ⟨b, hfb, hab⟩ := hb_ev.exists
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le ha_pos hx.1
  have hcont : ContinuousOn (eulerFunc n m) (Set.Icc a b) := fun x hx ↦
    (hasDerivAt_eulerFunc n m (hsub hx)).continuousAt.continuousWithinAt
  obtain ⟨x, hx_mem, hfx⟩ := intermediate_value_Icc hab hcont ⟨hfa.le, hfb.le⟩
  exact ⟨x, hsub hx_mem, hfx⟩

/-- Unique positive root $\alpha(n, m) > 0$ of $E(x) = 0$ for $n > 0$ and positive masses
(with $0$-indexed masses $m_0, m_1, m_2$). -/
noncomputable def eulerAlpha (n : ℝ) (m : Fin 3 → ℝ) : ℝ :=
  if h : 0 < n ∧ ∀ i : Fin 3, 0 < m i then
    (exists_eulerFunc_root h.1 h.2).choose
  else 0

/-- Positivity $\alpha(n, m) > 0$. -/
theorem eulerAlpha_pos {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) :
    0 < eulerAlpha n m := by
  rw [eulerAlpha]
  split_ifs with h
  · exact (exists_eulerFunc_root h.1 h.2).choose_spec.1
  · exact absurd ⟨hn, hm⟩ h

/-- Defining root property $E(\alpha(n, m)) = 0$. -/
theorem eulerFunc_eulerAlpha {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) :
    eulerFunc n m (eulerAlpha n m) = 0 := by
  rw [eulerAlpha]
  split_ifs with h
  · exact (exists_eulerFunc_root h.1 h.2).choose_spec.2
  · exact absurd ⟨hn, hm⟩ h

/-- Uniqueness of the positive root `eulerAlpha n m` of `eulerFunc n m`. -/
theorem eulerAlpha_unique {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    {x : ℝ} (hx : 0 < x) (hEx : eulerFunc n m x = 0) :
    x = eulerAlpha n m :=
  (strictMonoOn_eulerFunc hn hm).injOn hx (eulerAlpha_pos hn hm)
    (hEx.trans (eulerFunc_eulerAlpha hn hm).symm)

/-! ### Polynomial equation of degree $2n + 3$ and the $n = 1$ Euler quintic -/

/-- Cleared-denominator polynomial corresponding to $(x(1+x))^{n+1} E(x)$ for $n \in \mathbb{N}$.
-/
noncomputable def eulerPoly (n : ℕ) (m : Fin 3 → ℝ) : Polynomial ℝ :=
  Polynomial.C (Dynamics.totalMass m) * (Polynomial.X ^ (n + 2) - 1) *
      (1 + Polynomial.X) ^ (n + 1) +
    (Polynomial.C (m 0) - Polynomial.C (m 2) * Polynomial.X) *
      (Polynomial.X ^ (n + 1) * (1 + Polynomial.X) ^ (n + 1) +
        (1 + Polynomial.X) ^ (n + 1) - Polynomial.X ^ (n + 1))

lemma eulerPoly_def (n : ℕ) (m : Fin 3 → ℝ) :
    eulerPoly n m =
      Polynomial.C (Dynamics.totalMass m) * (Polynomial.X ^ (n + 2) - 1) *
          (1 + Polynomial.X) ^ (n + 1) +
        (Polynomial.C (m 0) - Polynomial.C (m 2) * Polynomial.X) *
          (Polynomial.X ^ (n + 1) * (1 + Polynomial.X) ^ (n + 1) +
            (1 + Polynomial.X) ^ (n + 1) - Polynomial.X ^ (n + 1)) := by rfl

/-- Evaluation of `eulerPoly n m` equals $(x(1+x))^{n+1} E(x)$ for $x > 0$. -/
theorem eval_eulerPoly (n : ℕ) (m : Fin 3 → ℝ) {x : ℝ} (hx : 0 < x) :
    (eulerPoly n m).eval x = (x * (1 + x)) ^ (n + 1) * eulerFunc n m x := by
  have hxne : x ≠ 0 := hx.ne'
  have h1xne : 1 + x ≠ 0 := by linarith
  have hcast : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [eulerPoly_def]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]
  rw [eulerFunc_def, hcast, Real.rpow_natCast, Real.rpow_natCast, mul_pow]
  field_simp
  ring

private lemma natDegree_one_add_X_pow_le (k : ℕ) :
    ((1 + (Polynomial.X : Polynomial ℝ)) ^ k).natDegree ≤ k := by
  have h1 : (1 + (Polynomial.X : Polynomial ℝ)).natDegree ≤ 1 :=
    Polynomial.natDegree_add_le_of_degree_le (by simp) Polynomial.natDegree_X_le
  calc ((1 + (Polynomial.X : Polynomial ℝ)) ^ k).natDegree
      ≤ k * (1 + (Polynomial.X : Polynomial ℝ)).natDegree := Polynomial.natDegree_pow_le
    _ ≤ k * 1 := Nat.mul_le_mul_left k h1
    _ = k := Nat.mul_one k

private lemma natDegree_one_add_X_pow_sub_X_pow_le : ∀ n : ℕ,
    ((1 + (Polynomial.X : Polynomial ℝ)) ^ (n + 1) - Polynomial.X ^ (n + 1)).natDegree ≤ n
  | 0 => by
    rw [pow_one, pow_one, add_sub_cancel_right, Polynomial.natDegree_one]
  | n + 1 => by
    have hsplit : (1 + (Polynomial.X : Polynomial ℝ)) ^ (n + 2) - Polynomial.X ^ (n + 2) =
        (1 + Polynomial.X) * ((1 + Polynomial.X) ^ (n + 1) - Polynomial.X ^ (n + 1)) +
          Polynomial.X ^ (n + 1) := by ring
    rw [hsplit]
    have h1 : (1 + (Polynomial.X : Polynomial ℝ)).natDegree ≤ 1 :=
      Polynomial.natDegree_add_le_of_degree_le (by simp) Polynomial.natDegree_X_le
    have h2 := natDegree_one_add_X_pow_sub_X_pow_le n
    have hmul : ((1 + (Polynomial.X : Polynomial ℝ)) *
        ((1 + Polynomial.X) ^ (n + 1) - Polynomial.X ^ (n + 1))).natDegree ≤ n + 1 :=
      (Polynomial.natDegree_mul_le).trans (by omega)
    exact Polynomial.natDegree_add_le_of_degree_le hmul
      (Polynomial.natDegree_X_pow_le (n + 1))

private lemma natDegree_C_mul_X_pow_mul_le (a : ℝ) (k : ℕ) (p : Polynomial ℝ) :
    (Polynomial.C a * Polynomial.X ^ k * p).natDegree ≤ k + p.natDegree := by
  calc (Polynomial.C a * Polynomial.X ^ k * p).natDegree
      ≤ (Polynomial.C a * Polynomial.X ^ k).natDegree + p.natDegree := Polynomial.natDegree_mul_le
    _ ≤ k + p.natDegree := Nat.add_le_add (Polynomial.natDegree_C_mul_X_pow_le a k) le_rfl

/-- Degree of `eulerPoly n m` is $2n + 3$ whenever $m_0 + m_1 \ne 0$ (in particular, for all
positive masses). -/
theorem eulerPoly_natDegree (n : ℕ) {m : Fin 3 → ℝ} (hm : m 0 + m 1 ≠ 0) :
    (eulerPoly n m).natDegree = 2 * n + 3 := by
  let X : Polynomial ℝ := Polynomial.X
  let D : Polynomial ℝ := (1 + X) ^ (n + 1) - X ^ (n + 1)
  let Q : Polynomial ℝ :=
    Polynomial.C (Dynamics.totalMass m) * X ^ (n + 2) * D -
      Polynomial.C (Dynamics.totalMass m) * (1 + X) ^ (n + 1) +
      Polynomial.C (m 0) * X ^ (n + 1) * (1 + X) ^ (n + 1) -
      Polynomial.C (m 2) * X ^ (n + 2) * D +
      (Polynomial.C (m 0) - Polynomial.C (m 2) * X) * D
  have hM : Dynamics.totalMass m - m 2 = m 0 + m 1 := by
    rw [totalMass_fin3]; ring
  have hsplit : eulerPoly n m = Polynomial.C (m 0 + m 1) * X ^ (2 * n + 3) + Q := by
    rw [eulerPoly_def]
    have hM' : Polynomial.C (Dynamics.totalMass m) - Polynomial.C (m 2) =
        Polynomial.C (m 0 + m 1) := by
      rw [← map_sub, hM]
    calc
      Polynomial.C (Dynamics.totalMass m) * (X ^ (n + 2) - 1) * (1 + X) ^ (n + 1) +
          (Polynomial.C (m 0) - Polynomial.C (m 2) * X) *
            (X ^ (n + 1) * (1 + X) ^ (n + 1) + (1 + X) ^ (n + 1) - X ^ (n + 1))
        = (Polynomial.C (Dynamics.totalMass m) - Polynomial.C (m 2)) *
              (X ^ (n + 2) * X ^ (n + 1)) + Q := by
            dsimp [Q, D]; ring
      _ = Polynomial.C (m 0 + m 1) * X ^ (2 * n + 3) + Q := by
            rw [hM', ← pow_add, show (n + 2) + (n + 1) = 2 * n + 3 by omega]
  have hD : D.natDegree ≤ n := natDegree_one_add_X_pow_sub_X_pow_le n
  have h1X : ((1 + X) ^ (n + 1)).natDegree ≤ n + 1 := natDegree_one_add_X_pow_le (n + 1)
  have ht1 : (Polynomial.C (Dynamics.totalMass m) * X ^ (n + 2) * D).natDegree ≤ 2 * n + 2 :=
    (natDegree_C_mul_X_pow_mul_le (Dynamics.totalMass m) (n + 2) D).trans (by omega)
  have ht2 : (Polynomial.C (Dynamics.totalMass m) * (1 + X) ^ (n + 1)).natDegree ≤
      2 * n + 2 :=
    (Polynomial.natDegree_mul_le).trans
      (by rw [Polynomial.natDegree_C]; omega)
  have ht3 : (Polynomial.C (m 0) * X ^ (n + 1) * (1 + X) ^ (n + 1)).natDegree ≤ 2 * n + 2 :=
    (natDegree_C_mul_X_pow_mul_le (m 0) (n + 1) ((1 + X) ^ (n + 1))).trans (by omega)
  have ht4 : (Polynomial.C (m 2) * X ^ (n + 2) * D).natDegree ≤ 2 * n + 2 :=
    (natDegree_C_mul_X_pow_mul_le (m 2) (n + 2) D).trans (by omega)
  have ht5 : ((Polynomial.C (m 0) - Polynomial.C (m 2) * X) * D).natDegree ≤ 2 * n + 2 := by
    have hlin : (Polynomial.C (m 0) - Polynomial.C (m 2) * X).natDegree ≤ 1 := by
      rw [sub_eq_add_neg]
      refine Polynomial.natDegree_add_le_of_degree_le (by simp) ?_
      rw [Polynomial.natDegree_neg]
      exact Polynomial.natDegree_C_mul_X_pow_le (m 2) 1 |>.trans_eq' (by simp [X])
    exact (Polynomial.natDegree_mul_le).trans (by omega)
  have hQ_le : Q.natDegree ≤ 2 * n + 2 := by
    dsimp [Q]
    refine Polynomial.natDegree_add_le_of_degree_le ?_ ht5
    rw [sub_eq_add_neg]
    refine Polynomial.natDegree_add_le_of_degree_le ?_ (by rwa [Polynomial.natDegree_neg])
    refine Polynomial.natDegree_add_le_of_degree_le ?_ ht3
    rw [sub_eq_add_neg]
    exact Polynomial.natDegree_add_le_of_degree_le ht1 (by rwa [Polynomial.natDegree_neg])
  have hlead : (Polynomial.C (m 0 + m 1) * X ^ (2 * n + 3)).natDegree = 2 * n + 3 :=
    Polynomial.natDegree_C_mul_X_pow (2 * n + 3) (m 0 + m 1) hm
  rw [hsplit, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hlead]

/-- For $n \in \mathbb{N}$ and $x > 0$, $E(x) = 0$ is equivalent to the polynomial equation
`(eulerPoly n m).eval x = 0` (of degree $2n + 3$ when $m_0 + m_1 \ne 0$). -/
theorem eulerFunc_nat_poly_iff (n : ℕ) (m : Fin 3 → ℝ) {x : ℝ} (hx : 0 < x) :
    eulerFunc n m x = 0 ↔ (eulerPoly n m).eval x = 0 := by
  have hpow : (x * (1 + x)) ^ (n + 1) ≠ 0 := pow_ne_zero _ (mul_pos hx (by linarith)).ne'
  rw [eval_eulerPoly n m hx, mul_eq_zero, or_iff_right hpow]

/-- Newtonian ($n = 1$) Euler quintic equation (`main.tex` L407, L564): for $x > 0$,
$E(x) = 0$ if and only if
$(m_0 + m_1)x^5 + (3m_0 + 2m_1)x^4 + (3m_0 + m_1)x^3 - (m_1 + 3m_2)x^2 - (2m_1 + 3m_2)x -
(m_1 + m_2) = 0$. -/
theorem eulerFunc_one_quintic_iff (m : Fin 3 → ℝ) {x : ℝ} (hx : 0 < x) :
    eulerFunc 1 m x = 0 ↔
      (m 0 + m 1) * x ^ 5 + (3 * m 0 + 2 * m 1) * x ^ 4 + (3 * m 0 + m 1) * x ^ 3 -
        (m 1 + 3 * m 2) * x ^ 2 - (2 * m 1 + 3 * m 2) * x - (m 1 + m 2) = 0 := by
  have h1 : (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
  rw [h1, eulerFunc_nat_poly_iff 1 m hx, eval_eulerPoly 1 m hx, ← h1, eulerFunc_def,
    totalMass_fin3]
  have hx_ne : x ≠ 0 := hx.ne'
  have h1x_ne : 1 + x ≠ 0 := by linarith
  have hpow2 : (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) := by norm_num
  rw [hpow2, Real.rpow_natCast, Real.rpow_natCast]
  have heq : (x * (1 + x)) ^ (1 + 1) *
      ((m 0 + m 1 + m 2) * (x - 1 / x ^ 2) +
        (m 0 - m 2 * x) * (1 + 1 / x ^ 2 - 1 / (1 + x) ^ 2)) =
      (m 0 + m 1) * x ^ 5 + (3 * m 0 + 2 * m 1) * x ^ 4 + (3 * m 0 + m 1) * x ^ 3 -
        (m 1 + 3 * m 2) * x ^ 2 - (2 * m 1 + 3 * m 2) * x - (m 1 + m 2) := by
    rw [mul_pow]
    field_simp
    ring
  rw [heq]

/-! ### Unit threshold, inversion symmetry, $n \to \infty$ limit, and erratum -/

private lemma eulerFunc_one_factor_pos {n : ℝ} (hn : 0 < n) :
    0 < 2 - 1 / (2 : ℝ) ^ (n + 1) := by
  have h : (1 : ℝ) < (2 : ℝ) ^ (n + 1) := by
    simpa using Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < n + 1)
  have h1 : 1 / (2 : ℝ) ^ (n + 1) < 1 := (div_lt_one (by linarith)).mpr h
  linarith

/-- Characterization of $\alpha(n, m) = 1$: $\alpha = 1 \iff m_0 = m_2$. -/
theorem eulerAlpha_eq_one_iff {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) :
    eulerAlpha n m = 1 ↔ m 0 = m 2 := by
  constructor
  · intro h
    have hE := eulerFunc_eulerAlpha hn hm
    rw [h, eulerFunc_one, mul_eq_zero] at hE
    exact sub_eq_zero.mp (hE.resolve_right (eulerFunc_one_factor_pos hn).ne')
  · intro h
    refine (eulerAlpha_unique hn hm one_pos ?_).symm
    rw [eulerFunc_one, h, sub_self, zero_mul]

/-- Characterization of $\alpha(n, m) \le 1$: $\alpha \le 1 \iff m_2 \le m_0$. -/
theorem eulerAlpha_le_one_iff {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) :
    eulerAlpha n m ≤ 1 ↔ m 2 ≤ m 0 := by
  have hiff : eulerAlpha n m ≤ 1 ↔ eulerFunc n m (eulerAlpha n m) ≤ eulerFunc n m 1 :=
    ((strictMonoOn_eulerFunc hn hm).le_iff_le (eulerAlpha_pos hn hm) one_pos).symm
  rw [hiff, eulerFunc_eulerAlpha hn hm, eulerFunc_one,
    mul_nonneg_iff_of_pos_right (eulerFunc_one_factor_pos hn), sub_nonneg]

/-- Characterization of $1 \le \alpha(n, m)$: $1 \le \alpha \iff m_0 \le m_2$. -/
theorem one_le_eulerAlpha_iff {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) :
    1 ≤ eulerAlpha n m ↔ m 0 ≤ m 2 := by
  have hiff : 1 ≤ eulerAlpha n m ↔ eulerFunc n m 1 ≤ eulerFunc n m (eulerAlpha n m) :=
    ((strictMonoOn_eulerFunc hn hm).le_iff_le one_pos (eulerAlpha_pos hn hm)).symm
  have hpos := eulerFunc_one_factor_pos hn
  rw [hiff, eulerFunc_eulerAlpha hn hm, eulerFunc_one]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hpos.le⟩

/-- Strict threshold $\alpha(n, m) < 1 \iff m_2 < m_0$. -/
theorem eulerAlpha_lt_one_iff {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) :
    eulerAlpha n m < 1 ↔ m 2 < m 0 := by
  rw [← not_le, one_le_eulerAlpha_iff hn hm, not_le]

/-- Strict threshold $1 < \alpha(n, m) \iff m_0 < m_2$. -/
theorem one_lt_eulerAlpha_iff {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) :
    1 < eulerAlpha n m ↔ m 0 < m 2 := by
  rw [← not_le, eulerAlpha_le_one_iff hn hm, not_le]

/-- **Erratum counterexample (`main.tex` L437)**: Section 6 claims that $m_3 \ge m_1$ implies
$1 < \alpha \le (m_3 / m_1)^{1/(n+1)}$. For equal masses $m = (1, 1, 1)$ (so $m_0 \le m_2$), we
have $\alpha(n, m) = 1$, refuting strict inequality $1 < \alpha$. -/
theorem erratum_collinear_strict_ineq_counterexample {n : ℝ} (hn : 0 < n) :
    let m : Fin 3 → ℝ := ![1, 1, 1]
    (∀ k, 0 < m k) ∧ m 0 ≤ m 2 ∧ eulerAlpha n m = 1 ∧ ¬ (1 < eulerAlpha n m) := by
  intro m
  have hm : ∀ k : Fin 3, 0 < m k := fun k ↦ by fin_cases k <;> norm_num [m]
  have h1 : eulerAlpha n m = 1 := (eulerAlpha_eq_one_iff hn hm).mpr (by simp [m])
  exact ⟨hm, by simp [m], h1, by rw [h1]; exact lt_irrefl 1⟩

/-- Inversion functional identity for `eulerFunc`:
$E_{m_2, m_1, m_0}(x^{-1}) = -x^n E_{m_0, m_1, m_2}(x)$ for all $x > 0$. -/
theorem eulerFunc_inv_swap (n : ℝ) (m : Fin 3 → ℝ) {x : ℝ} (hx : 0 < x) :
    eulerFunc n ![m 2, m 1, m 0] x⁻¹ = -(x ^ n) * eulerFunc n m x := by
  have h1x : 0 < 1 + x := by linarith
  have h0 : (![m 2, m 1, m 0] : Fin 3 → ℝ) 0 = m 2 := rfl
  have h1 : (![m 2, m 1, m 0] : Fin 3 → ℝ) 1 = m 1 := rfl
  have h2 : (![m 2, m 1, m 0] : Fin 3 → ℝ) 2 = m 0 := rfl
  have hM : Dynamics.totalMass ![m 2, m 1, m 0] = Dynamics.totalMass m := by
    rw [totalMass_fin3, totalMass_fin3, h0, h1, h2]
    ring
  have hinv_pow : (x⁻¹) ^ (n + 1) = 1 / x ^ (n + 1) := by
    rw [Real.inv_rpow hx.le, one_div]
  have h1inv : 1 + x⁻¹ = (1 + x) / x := by
    field_simp [hx.ne']
    ring
  have h1inv_pow : (1 + x⁻¹) ^ (n + 1) = (1 + x) ^ (n + 1) / x ^ (n + 1) := by
    rw [h1inv, Real.div_rpow h1x.le hx.le]
  rw [eulerFunc_def, eulerFunc_def, hM, h0, h2, hinv_pow, h1inv_pow, rpow_add_one_eq hx n]
  have hx_ne : x ≠ 0 := hx.ne'
  have hxn : x ^ n ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have h1xp : (1 + x) ^ (n + 1) ≠ 0 := (Real.rpow_pos_of_pos h1x _).ne'
  field_simp [hx_ne, hxn, h1xp]
  ring

/-- **Labeling inversion symmetry** (`main.tex` L433): reversing the ordering of the three
masses maps $\alpha$ to $1/\alpha$, i.e., $\alpha(n, ![m_2, m_1, m_0]) = \alpha(n, m)^{-1}$. -/
theorem eulerAlpha_inv_swap {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) :
    eulerAlpha n ![m 2, m 1, m 0] = (eulerAlpha n m)⁻¹ := by
  have hm' : ∀ i : Fin 3, 0 < (![m 2, m 1, m 0] : Fin 3 → ℝ) i := fun i ↦ by
    fin_cases i <;> simp [hm 0, hm 1, hm 2]
  have hα := eulerAlpha_pos hn hm
  have hE := eulerFunc_inv_swap n m hα
  rw [eulerFunc_eulerAlpha hn hm, mul_zero] at hE
  exact (eulerAlpha_unique hn hm' (inv_pos.mpr hα) hE).symm

/-- Asymptotic limit as the potential exponent grows (`main.tex` L431):
$\lim_{n \to \infty} \alpha(n, m) = 1$ for any positive masses. -/
theorem tendsto_eulerAlpha_atTop {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) :
    Tendsto (fun n : ℝ ↦ eulerAlpha n m) atTop (𝓝 1) := by
  have hpow_lim : ∀ {c : ℝ}, 0 < c →
      Tendsto (fun n : ℝ ↦ c ^ (1 / (n + 1))) atTop (𝓝 1) := by
    intro c hc
    have hexp : Tendsto (fun n : ℝ ↦ (n + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
    have hc0 : ContinuousAt (fun y : ℝ ↦ c ^ y) 0 :=
      Real.continuousAt_const_rpow hc.ne'
    simp_rw [one_div]
    simpa [Function.comp_def, Real.rpow_zero] using hc0.tendsto.comp hexp
  have h1 := hpow_lim (div_pos (hm 2) (hm 0))
  have h2 := hpow_lim (div_pos (hm 0) (hm 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h1.min h2)
    (by simpa using h1.max h2) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    simpa only [one_div] using min_rpow_le_of_eulerFunc_eq_zero hn hm (eulerAlpha_pos hn hm)
      (eulerFunc_eulerAlpha hn hm)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    simpa only [one_div] using le_max_rpow_of_eulerFunc_eq_zero hn hm (eulerAlpha_pos hn hm)
      (eulerFunc_eulerAlpha hn hm)

/-! ### Specialized bounds on `eulerAlpha n m` from `CollinearBounds` -/

/-- Strict lower bound $\sigma_3 < \alpha(n, m)$. -/
theorem sigmaRoot_lt_eulerAlpha {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) :
    sigmaRoot n m 2 < eulerAlpha n m :=
  sigmaRoot_lt_of_eulerFunc_eq_zero hn hm (eulerAlpha_pos hn hm) (eulerFunc_eulerAlpha hn hm)

/-- Strict upper bound $\alpha(n, m) < \tau_1$. -/
theorem eulerAlpha_lt_tauRoot {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) :
    eulerAlpha n m < tauRoot n m 0 :=
  lt_tauRoot_of_eulerFunc_eq_zero hn hm (eulerAlpha_pos hn hm) (eulerFunc_eulerAlpha hn hm)

/-- Preliminary lower bound $(m_2 / m_0)^{1/(n+1)} \le \alpha(n, m)$ when $m_2 \le m_0$
(Eq. `bound`). -/
theorem rpow_le_eulerAlpha {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (hle : m 2 ≤ m 0) :
    (m 2 / m 0) ^ (1 / (n + 1)) ≤ eulerAlpha n m :=
  rpow_le_of_eulerFunc_eq_zero hn hm (eulerAlpha_pos hn hm) (eulerFunc_eulerAlpha hn hm) hle

/-- Preliminary upper bound $\alpha(n, m) \le (m_2 / m_0)^{1/(n+1)}$ when $m_0 \le m_2$. -/
theorem eulerAlpha_le_rpow {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (hle : m 0 ≤ m 2) :
    eulerAlpha n m ≤ (m 2 / m 0) ^ (1 / (n + 1)) :=
  le_rpow_of_eulerFunc_eq_zero hn hm (eulerAlpha_pos hn hm) (eulerFunc_eulerAlpha hn hm) hle

/-- Four-case bound, Case 1 (open interval) for `eulerAlpha`. -/
theorem eulerAlpha_mem_Ioo_case1' {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (h1 : (2 ^ (n + 1) / (2 ^ (n + 1) - 1)) * (m 2 + m 1) < m 0) :
    eulerAlpha n m ∈ Set.Ioo ((m 2 / m 0) ^ (1 / (n + 1))) (tauRoot n m 0) :=
  eulerAlpha_mem_Ioo_case1 hn hm (eulerAlpha_pos hn hm) (eulerFunc_eulerAlpha hn hm) h1

/-- Four-case bound, Case 2 for `eulerAlpha`. -/
theorem eulerAlpha_mem_Icc_case2' {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (h1 : m 0 ≤ (2 ^ (n + 1) / (2 ^ (n + 1) - 1)) * (m 2 + m 1)) (h2 : m 2 ≤ m 0) :
    eulerAlpha n m ∈ Set.Icc ((m 2 / m 0) ^ (1 / (n + 1))) 1 :=
  eulerAlpha_mem_Icc_case2 hn hm (eulerAlpha_pos hn hm) (eulerFunc_eulerAlpha hn hm) h1 h2

/-- Four-case bound, Case 3 for `eulerAlpha`. -/
theorem eulerAlpha_mem_Icc_case3' {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (h1 : m 2 ≤ (2 ^ (n + 1) / (2 ^ (n + 1) - 1)) * (m 0 + m 1)) (h2 : m 0 ≤ m 2) :
    eulerAlpha n m ∈ Set.Icc 1 ((m 2 / m 0) ^ (1 / (n + 1))) :=
  eulerAlpha_mem_Icc_case3 hn hm (eulerAlpha_pos hn hm) (eulerFunc_eulerAlpha hn hm) h1 h2

/-- Four-case bound, Case 4 (open interval) for `eulerAlpha`. -/
theorem eulerAlpha_mem_Ioo_case4' {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (h1 : (2 ^ (n + 1) / (2 ^ (n + 1) - 1)) * (m 0 + m 1) < m 2) :
    eulerAlpha n m ∈ Set.Ioo (sigmaRoot n m 2) ((m 2 / m 0) ^ (1 / (n + 1))) :=
  eulerAlpha_mem_Ioo_case4 hn hm (eulerAlpha_pos hn hm) (eulerFunc_eulerAlpha hn hm) h1

/-- Global lower bound $\min\bigl((m_2/m_0)^{1/(n+1)}, (m_0/m_2)^{1/(n+1)}\bigr) \le \alpha$.
-/
theorem min_rpow_le_eulerAlpha {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) :
    min ((m 2 / m 0) ^ (1 / (n + 1))) ((m 0 / m 2) ^ (1 / (n + 1))) ≤ eulerAlpha n m :=
  min_rpow_le_of_eulerFunc_eq_zero hn hm (eulerAlpha_pos hn hm) (eulerFunc_eulerAlpha hn hm)

/-- Global upper bound $\alpha \le \max\bigl((m_2/m_0)^{1/(n+1)}, (m_0/m_2)^{1/(n+1)}\bigr)$.
-/
theorem eulerAlpha_le_max_rpow {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) :
    eulerAlpha n m ≤ max ((m 2 / m 0) ^ (1 / (n + 1))) ((m 0 / m 2) ^ (1 / (n + 1))) :=
  le_max_rpow_of_eulerFunc_eq_zero hn hm (eulerAlpha_pos hn hm) (eulerFunc_eulerAlpha hn hm)

/-- Newtonian ($n = 1$) four-case bound, Case 1 for `eulerAlpha`. -/
theorem eulerAlpha_mem_Ioo_newtonian_case1' {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (h1 : (4 / 3 : ℝ) * (m 2 + m 1) < m 0) :
    eulerAlpha 1 m ∈ Set.Ioo (Real.sqrt (m 2 / m 0)) (tauRoot 1 m 0) :=
  eulerAlpha_mem_Ioo_newtonian_case1 hm (eulerAlpha_pos one_pos hm)
    (eulerFunc_eulerAlpha one_pos hm) h1

/-- Newtonian ($n = 1$) four-case bound, Case 2 for `eulerAlpha`. -/
theorem eulerAlpha_mem_Icc_newtonian_case2' {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (h1 : m 0 ≤ (4 / 3 : ℝ) * (m 2 + m 1)) (h2 : m 2 ≤ m 0) :
    eulerAlpha 1 m ∈ Set.Icc (Real.sqrt (m 2 / m 0)) 1 :=
  eulerAlpha_mem_Icc_newtonian_case2 hm (eulerAlpha_pos one_pos hm)
    (eulerFunc_eulerAlpha one_pos hm) h1 h2

/-- Newtonian ($n = 1$) four-case bound, Case 3 for `eulerAlpha`. -/
theorem eulerAlpha_mem_Icc_newtonian_case3' {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (h1 : m 2 ≤ (4 / 3 : ℝ) * (m 0 + m 1)) (h2 : m 0 ≤ m 2) :
    eulerAlpha 1 m ∈ Set.Icc 1 (Real.sqrt (m 2 / m 0)) :=
  eulerAlpha_mem_Icc_newtonian_case3 hm (eulerAlpha_pos one_pos hm)
    (eulerFunc_eulerAlpha one_pos hm) h1 h2

/-- Newtonian ($n = 1$) four-case bound, Case 4 for `eulerAlpha`. -/
theorem eulerAlpha_mem_Ioo_newtonian_case4' {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (h1 : (4 / 3 : ℝ) * (m 0 + m 1) < m 2) :
    eulerAlpha 1 m ∈ Set.Ioo (sigmaRoot 1 m 2) (Real.sqrt (m 2 / m 0)) :=
  eulerAlpha_mem_Ioo_newtonian_case4 hm (eulerAlpha_pos one_pos hm)
    (eulerFunc_eulerAlpha one_pos hm) h1

/-! ### Local Picard–Lindelöf collinear solution, global circular Euler orbit, and CC bridge -/

private lemma contDiffAt_twoBodyField (n κ : ℝ) {q₀ : Space3} (hq₀ : q₀ ≠ 0) (v₀ : Space3) :
    ContDiffAt ℝ 1 (fun z : Space3 × Space3 ↦
      (z.2, -(n * κ / ‖z.1‖ ^ (n + 2)) • z.1)) (q₀, v₀) := by
  have hq0_sq : ‖q₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq₀)
  have h1 : ContDiffAt ℝ 1 (fun z : Space3 × Space3 ↦ z.2) (q₀, v₀) :=
    (ContinuousLinearMap.snd ℝ Space3 Space3).contDiff.contDiffAt
  have hsq : ContDiffAt ℝ 1 (fun z : Space3 × Space3 ↦ ‖z.1‖ ^ 2) (q₀, v₀) :=
    ((ContinuousLinearMap.fst ℝ Space3 Space3).contDiff.norm_sq ℝ).contDiffAt
  have hrpow : ContDiffAt ℝ 1
      (fun z : Space3 × Space3 ↦ (‖z.1‖ ^ 2) ^ (-((n + 2) / 2))) (q₀, v₀) :=
    hsq.rpow_const_of_ne hq0_sq
  have hsc : ContDiffAt ℝ 1 (fun z : Space3 × Space3 ↦
      -(n * κ) * (‖z.1‖ ^ 2) ^ (-((n + 2) / 2))) (q₀, v₀) :=
    contDiffAt_const.mul hrpow
  have h2 : ContDiffAt ℝ 1 (fun z : Space3 × Space3 ↦
      (-(n * κ) * (‖z.1‖ ^ 2) ^ (-((n + 2) / 2))) • z.1) (q₀, v₀) :=
    hsc.smul (ContinuousLinearMap.fst ℝ Space3 Space3).contDiff.contDiffAt
  have hF_eq : (fun z : Space3 × Space3 ↦ (z.2, -(n * κ / ‖z.1‖ ^ (n + 2)) • z.1)) =
      fun z : Space3 × Space3 ↦ (z.2, (-(n * κ) * (‖z.1‖ ^ 2) ^ (-((n + 2) / 2))) • z.1) := by
    funext z
    congr 1
    have hpow : (‖z.1‖ ^ 2) ^ (-((n + 2) / 2)) = (‖z.1‖ ^ (n + 2))⁻¹ := by
      rw [← Real.rpow_natCast ‖z.1‖ 2, ← Real.rpow_mul (norm_nonneg _),
        show ((2 : ℕ) : ℝ) * -((n + 2) / 2) = -(n + 2) by ring,
        Real.rpow_neg (norm_nonneg _)]
    rw [hpow, ← div_eq_mul_inv, neg_div]
  rw [hF_eq]
  exact h1.prodMk h2

/-- **Local existence of collinear solutions via Picard–Lindelöf**: for any $n > 0$, positive
masses, initial time $t_0$, and arbitrary initial relative position $\mathbf{q}_0 \ne 0$ and
velocity $\mathbf{v}_0$, there exists $\varepsilon > 0$ and a collinear `IsThreeBodyPairSolution`
on $(t_0 - \varepsilon, t_0 + \varepsilon)$ with $\mathbf{q}_{12}(t_0) = \mathbf{q}_0$,
$\dot{\mathbf{q}}_{12}(t_0) = \mathbf{v}_0$, and constant separation ratio
$\alpha = \alpha(n, m)$. -/
theorem exists_local_collinear_solution {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ}
    (hm : ∀ k, 0 < m k) (t₀ : ℝ) {q₀ : Space3} (hq₀ : q₀ ≠ 0) (v₀ : Space3) :
    ∃ (ε : ℝ) (q12 : ℝ → Space3), 0 < ε ∧ q12 t₀ = q₀ ∧ deriv q12 t₀ = v₀ ∧
      IsThreeBodyPairSolution n m q12 (fun t ↦ eulerAlpha n m • q12 t)
        (fun t ↦ -(1 + eulerAlpha n m) • q12 t) (Set.Ioo (t₀ - ε) (t₀ + ε)) := by
  let α := eulerAlpha n m
  have hα : 0 < α := eulerAlpha_pos hn hm
  have hE : eulerFunc n m α = 0 := eulerFunc_eulerAlpha hn hm
  let κ : ℝ := Dynamics.totalMass m - m 2 * (1 + 1 / α ^ (n + 1) - 1 / (1 + α) ^ (n + 1))
  let F : Space3 × Space3 → Space3 × Space3 :=
    fun z ↦ (z.2, -(n * κ / ‖z.1‖ ^ (n + 2)) • z.1)
  let x₀ : Space3 × Space3 := (q₀, v₀)
  obtain ⟨ε₀, hε₀, a₀, r₀, L₀, K₀, hr₀, hpl₀⟩ :=
    IsPicardLindelof.of_contDiffAt_one (contDiffAt_twoBodyField n κ hq₀ v₀)
  have hq₀_pos : 0 < ‖q₀‖ := norm_pos_iff.mpr hq₀
  let d : NNReal := ⟨‖q₀‖ / 2, by positivity⟩
  let a : NNReal := min a₀ d
  have ha_pos : (0 : NNReal) < a := by
    have hmax : (0 : ℝ) ≤ max ((t₀ + ε₀) - t₀) (t₀ - (t₀ - ε₀)) :=
      le_max_of_le_left (by linarith)
    have hmul : (0 : ℝ) ≤ (L₀ : ℝ) * max ((t₀ + ε₀) - t₀) (t₀ - (t₀ - ε₀)) :=
      mul_nonneg L₀.coe_nonneg hmax
    have h0 : r₀ ≤ a₀ :=
      NNReal.coe_le_coe.mp (sub_nonneg.mp (hmul.trans (hpl₀ t₀).mul_max_le))
    exact lt_min (lt_of_lt_of_le hr₀ h0) (by change (0 : ℝ) < ‖q₀‖ / 2; positivity)
  obtain ⟨ε, hε, hpl⟩ := IsPicardLindelof.exists_shrink_radius hε₀ (hpl₀ t₀)
    (min_le_left a₀ d) ha_pos
  have hx₀_ball : x₀ ∈ Metric.closedBall x₀ (0 : NNReal) := Metric.mem_closedBall_self le_rfl
  obtain ⟨γ, hγ⟩ := ODE.FunSpace.exists_isFixedPt_next hpl hx₀_ball
  let q12 : ℝ → Space3 := fun t ↦ (γ.compProj t).1
  let v12 : ℝ → Space3 := fun t ↦ (γ.compProj t).2
  have hcont : Continuous γ.compProj := γ.continuous_compProj
  have hball : ∀ t : ℝ, γ.compProj t ∈ Metric.closedBall x₀ a :=
    fun t ↦ γ.compProj_mem_closedBall hpl.mul_max_le
  have hq_ne : ∀ t : ℝ, q12 t ≠ 0 := fun t ↦ by
    have hmem := hball t
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem
    have hfst_le : ‖q12 t - q₀‖ ≤ ‖γ.compProj t - x₀‖ := norm_fst_le (γ.compProj t - x₀)
    have ha_le : (a : ℝ) ≤ ‖q₀‖ / 2 := min_le_right _ _
    have hnorm : ‖q₀‖ / 2 ≤ ‖q12 t‖ := by
      have := norm_sub_norm_le q₀ (q12 t)
      rw [norm_sub_rev] at this
      linarith
    exact norm_ne_zero_iff.mp (ne_of_gt (by linarith))
  have heq_picard : ∀ t ∈ Set.Icc (t₀ - ε) (t₀ + ε),
      γ.compProj t = ODE.picard (fun _ ↦ F) t₀ x₀ γ.compProj t := by
    intro t ht
    rw [ODE.FunSpace.compProj_of_mem ht,
      ((ODE.FunSpace.isFixedPt_next_iff hpl hx₀_ball).mp hγ) ⟨t, ht⟩]
  have hderiv_γ : ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
      HasDerivAt γ.compProj (F (γ.compProj t)) t := by
    intro t ht
    have hsub : Set.Icc (t₀ - ε) (t₀ + ε) ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hwithin : HasDerivWithinAt (ODE.picard (fun _ ↦ F) t₀ x₀ γ.compProj)
        (F (γ.compProj t)) (Set.Icc (t₀ - ε) (t₀ + ε)) t :=
      ODE.hasDerivWithinAt_picard_Icc
        (⟨by linarith, by linarith⟩ : t₀ ∈ Set.Icc (t₀ - ε) (t₀ + ε))
        hpl.continuousOn_uncurry hcont.continuousOn (fun s _ ↦ hball s) x₀
        (Set.Ioo_subset_Icc_self ht)
    have hwithin' : HasDerivWithinAt γ.compProj (F (γ.compProj t))
        (Set.Icc (t₀ - ε) (t₀ + ε)) t :=
      hwithin.congr (fun s hs ↦ heq_picard s hs) (heq_picard t (Set.Ioo_subset_Icc_self ht))
    exact hwithin'.hasDerivAt hsub
  have ht₀_mem : t₀ ∈ Set.Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  have hγ₀ : γ.compProj t₀ = x₀ := by
    rw [heq_picard t₀ (Set.Ioo_subset_Icc_self ht₀_mem), ODE.picard_apply₀]
  have hfst : ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε), HasDerivAt q12 (v12 t) t := fun t ht ↦
    (ContinuousLinearMap.fst ℝ Space3 Space3).hasFDerivAt.comp_hasDerivAt t (hderiv_γ t ht)
  have hsnd : ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
      HasDerivAt v12 (-(n * κ / ‖q12 t‖ ^ (n + 2)) • q12 t) t := fun t ht ↦
    (ContinuousLinearMap.snd ℝ Space3 Space3).hasFDerivAt.comp_hasDerivAt t (hderiv_γ t ht)
  have hq_diff : ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε), DifferentiableAt ℝ q12 t := fun t ht ↦
    (hfst t ht).differentiableAt
  have hderiv_eq : ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε), deriv q12 t = v12 t := fun t ht ↦
    (hfst t ht).deriv
  have hq_ode : ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
      HasDerivAt (deriv q12) (-(n * κ / ‖q12 t‖ ^ (n + 2)) • q12 t) t := by
    intro t ht
    have hev : deriv q12 =ᶠ[𝓝 t] v12 := by
      filter_upwards [(isOpen_Ioo : IsOpen (Set.Ioo (t₀ - ε) (t₀ + ε))).mem_nhds ht] with s hs
      exact hderiv_eq s hs
    exact (hsnd t ht).congr_of_eventuallyEq hev
  refine ⟨ε, q12, hε, congrArg Prod.fst hγ₀,
    (hderiv_eq t₀ ht₀_mem).trans (congrArg Prod.snd hγ₀), ?_⟩
  exact threeBodyPairSolution_collinear_of_twoBody hm hα hE (fun t _ ↦ hq_ne t) hq_diff hq_ode

/-- Angular frequency $\omega = \sqrt{n \kappa / R^{n+2}}$ for circular collinear Euler orbits
of separation radius $R = \|\mathbf{q}_{12}\| > 0$. -/
noncomputable def circularEulerOmega (n : ℝ) (m : Fin 3 → ℝ) (R : ℝ) : ℝ :=
  Real.sqrt (n * (Dynamics.totalMass m - m 2 *
    (1 + 1 / eulerAlpha n m ^ (n + 1) - 1 / (1 + eulerAlpha n m) ^ (n + 1))) / R ^ (n + 2))

/-- Circular collinear relative vector $\mathbf{q}_{12}(t) = R\cos(\omega t)\mathbf{e}_1 +
R\sin(\omega t)\mathbf{e}_2$. -/
noncomputable def circularEulerQ12 (n : ℝ) (m : Fin 3 → ℝ) (R t : ℝ) : Space3 :=
  (R * Real.cos (circularEulerOmega n m R * t)) • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
    (R * Real.sin (circularEulerOmega n m R * t)) • EuclideanSpace.basisFun (Fin 3) ℝ 1

/-- Circular collinear relative vector $\mathbf{q}_{23}(t) = \alpha(n, m)\mathbf{q}_{12}(t)$. -/
noncomputable def circularEulerQ23 (n : ℝ) (m : Fin 3 → ℝ) (R t : ℝ) : Space3 :=
  eulerAlpha n m • circularEulerQ12 n m R t

/-- Circular collinear relative vector
$\mathbf{q}_{31}(t) = -(1 + \alpha(n, m))\mathbf{q}_{12}(t)$. -/
noncomputable def circularEulerQ31 (n : ℝ) (m : Fin 3 → ℝ) (R t : ℝ) : Space3 :=
  -(1 + eulerAlpha n m) • circularEulerQ12 n m R t

lemma circularEulerOmega_def (n : ℝ) (m : Fin 3 → ℝ) (R : ℝ) :
    circularEulerOmega n m R = Real.sqrt (n * (Dynamics.totalMass m - m 2 *
      (1 + 1 / eulerAlpha n m ^ (n + 1) - 1 / (1 + eulerAlpha n m) ^ (n + 1))) /
        R ^ (n + 2)) := by rfl

lemma circularEulerQ12_def (n : ℝ) (m : Fin 3 → ℝ) (R t : ℝ) :
    circularEulerQ12 n m R t =
      (R * Real.cos (circularEulerOmega n m R * t)) • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
        (R * Real.sin (circularEulerOmega n m R * t)) • EuclideanSpace.basisFun (Fin 3) ℝ 1 :=
  by rfl

@[simp]
lemma circularEulerQ23_apply (n : ℝ) (m : Fin 3 → ℝ) (R t : ℝ) :
    circularEulerQ23 n m R t = eulerAlpha n m • circularEulerQ12 n m R t := by rfl

@[simp]
lemma circularEulerQ31_apply (n : ℝ) (m : Fin 3 → ℝ) (R t : ℝ) :
    circularEulerQ31 n m R t = -(1 + eulerAlpha n m) • circularEulerQ12 n m R t := by rfl

/-- Constant radius $\|\mathbf{q}_{12}(t)\| = R$ along the circular Euler orbit ($R > 0$). -/
theorem circularEuler_norm_q12 (n : ℝ) (m : Fin 3 → ℝ) {R : ℝ} (hR : 0 < R) (t : ℝ) :
    ‖circularEulerQ12 n m R t‖ = R := by
  have hf := InnerProductGeometry.isRightHandedFrame3_basisFun
  rw [circularEulerQ12_def]
  refine (sq_eq_sq₀ (norm_nonneg _) hR.le).mp ?_
  rw [norm_add_sq_real, norm_smul, norm_smul, hf.norm_t, hf.norm_n, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
    hf.inner_t_n]
  have hcs := Real.cos_sq_add_sin_sq (circularEulerOmega n m R * t)
  nlinarith

private lemma circularEuler_hasDerivAt_q12 (n : ℝ) (m : Fin 3 → ℝ) (R t : ℝ) :
    HasDerivAt (circularEulerQ12 n m R)
      ((-(R * circularEulerOmega n m R * Real.sin (circularEulerOmega n m R * t))) •
          EuclideanSpace.basisFun (Fin 3) ℝ 0 +
        (R * circularEulerOmega n m R * Real.cos (circularEulerOmega n m R * t)) •
          EuclideanSpace.basisFun (Fin 3) ℝ 1) t := by
  let ω := circularEulerOmega n m R
  have hωt : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hcos : HasDerivAt (fun s : ℝ ↦ R * Real.cos (ω * s))
      (-(R * ω * Real.sin (ω * t))) t :=
    (((Real.hasDerivAt_cos (ω * t)).comp t hωt).const_mul R).congr_deriv (by ring)
  have hsin : HasDerivAt (fun s : ℝ ↦ R * Real.sin (ω * s))
      (R * ω * Real.cos (ω * t)) t :=
    (((Real.hasDerivAt_sin (ω * t)).comp t hωt).const_mul R).congr_deriv (by ring)
  exact (hcos.smul_const _).add (hsin.smul_const _)

private lemma circularEuler_hasDerivAt_deriv_q12 (n : ℝ) (m : Fin 3 → ℝ) (R t : ℝ) :
    HasDerivAt (deriv (circularEulerQ12 n m R))
      (-((circularEulerOmega n m R) ^ 2) • circularEulerQ12 n m R t) t := by
  let ω := circularEulerOmega n m R
  have hev : deriv (circularEulerQ12 n m R) = fun s ↦
      (-(R * ω * Real.sin (ω * s))) • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
        (R * ω * Real.cos (ω * s)) • EuclideanSpace.basisFun (Fin 3) ℝ 1 := by
    funext s; exact (circularEuler_hasDerivAt_q12 n m R s).deriv
  rw [hev]
  have hωt : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hd1 : HasDerivAt (fun s : ℝ ↦ -(R * ω * Real.sin (ω * s)))
      (-(R * ω * (Real.cos (ω * t) * ω))) t :=
    (((Real.hasDerivAt_sin (ω * t)).comp t hωt).const_mul (R * ω)).neg
  have hd2 : HasDerivAt (fun s : ℝ ↦ R * ω * Real.cos (ω * s))
      (R * ω * (-Real.sin (ω * t) * ω)) t :=
    ((Real.hasDerivAt_cos (ω * t)).comp t hωt).const_mul (R * ω)
  have heq :
      (-(R * ω * (Real.cos (ω * t) * ω))) • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
        (R * ω * (-Real.sin (ω * t) * ω)) • EuclideanSpace.basisFun (Fin 3) ℝ 1 =
      -(ω ^ 2) • circularEulerQ12 n m R t := by
    rw [circularEulerQ12_def, smul_add, smul_smul, smul_smul]
    congr 2 <;> ring
  rw [← heq]
  exact (hd1.smul_const _).add (hd2.smul_const _)

private lemma circularEulerOmega_sq {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k)
    {R : ℝ} (hR : 0 < R) :
    (circularEulerOmega n m R) ^ 2 =
      n * (Dynamics.totalMass m - m 2 *
        (1 + 1 / eulerAlpha n m ^ (n + 1) - 1 / (1 + eulerAlpha n m) ^ (n + 1))) /
        R ^ (n + 2) := by
  have hκ := collinear_effective_kappa_pos hm (eulerAlpha_pos hn hm) (eulerFunc_eulerAlpha hn hm)
  have hpos : 0 ≤ n * (Dynamics.totalMass m - m 2 *
      (1 + 1 / eulerAlpha n m ^ (n + 1) - 1 / (1 + eulerAlpha n m) ^ (n + 1))) /
      R ^ (n + 2) :=
    div_nonneg (mul_pos hn hκ).le (Real.rpow_pos_of_pos hR _).le
  rw [circularEulerOmega_def, Real.sq_sqrt hpos]

/-- Non-rectilinearity of the circular Euler orbit: at $t = 0$,
$\mathbf{q}_{12}(0) \times \dot{\mathbf{q}}_{12}(0) \ne 0$, proving the solution lies in the
rotational Euler branch ($\dot{\alpha} = 0$) rather than the fixed-ray branch. -/
theorem circularEuler_noncollinear_vel {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k)
    {R : ℝ} (hR : 0 < R) :
    InnerProductGeometry.cross3 (circularEulerQ12 n m R 0)
      (deriv (circularEulerQ12 n m R) 0) ≠ 0 := by
  have hf := InnerProductGeometry.isRightHandedFrame3_basisFun
  have hq0 : circularEulerQ12 n m R 0 = R • EuclideanSpace.basisFun (Fin 3) ℝ 0 := by
    simp [circularEulerQ12_def]
  have hv0 : deriv (circularEulerQ12 n m R) 0 =
      (R * circularEulerOmega n m R) • EuclideanSpace.basisFun (Fin 3) ℝ 1 := by
    rw [(circularEuler_hasDerivAt_q12 n m R 0).deriv]
    simp
  have hω_sq := circularEulerOmega_sq hn hm hR
  have hκ := collinear_effective_kappa_pos hm (eulerAlpha_pos hn hm) (eulerFunc_eulerAlpha hn hm)
  have hω_ne : circularEulerOmega n m R ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hω_sq
    have hpos : 0 < n * (Dynamics.totalMass m - m 2 *
        (1 + 1 / eulerAlpha n m ^ (n + 1) - 1 / (1 + eulerAlpha n m) ^ (n + 1))) /
        R ^ (n + 2) :=
      div_pos (mul_pos hn hκ) (Real.rpow_pos_of_pos hR _)
    linarith
  have he2_ne : EuclideanSpace.basisFun (Fin 3) ℝ 2 ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hf.norm_b]; exact one_ne_zero)
  rw [hq0, hv0, InnerProductGeometry.cross3_smul_left, InnerProductGeometry.cross3_smul_right,
    hf.cross3_t_n, smul_smul]
  exact smul_ne_zero (mul_ne_zero hR.ne' (mul_ne_zero hR.ne' hω_ne)) he2_ne

/-- **Global circular Euler witness**: for any $n > 0$, positive masses, and radius $R > 0$,
`(circularEulerQ12, circularEulerQ23, circularEulerQ31)` is a global `IsThreeBodyPairSolution`
on all of $\mathbb{R}$ (`Set.univ`). -/
theorem circularEuler_isThreeBodyPairSolution {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ}
    (hm : ∀ k, 0 < m k) {R : ℝ} (hR : 0 < R) :
    IsThreeBodyPairSolution n m (circularEulerQ12 n m R) (circularEulerQ23 n m R)
      (circularEulerQ31 n m R) Set.univ := by
  have heq23 : circularEulerQ23 n m R = fun t ↦ eulerAlpha n m • circularEulerQ12 n m R t := rfl
  have heq31 : circularEulerQ31 n m R =
      fun t ↦ -(1 + eulerAlpha n m) • circularEulerQ12 n m R t := rfl
  rw [heq23, heq31]
  refine threeBodyPairSolution_collinear_of_twoBody hm (eulerAlpha_pos hn hm)
    (eulerFunc_eulerAlpha hn hm) ?_ ?_ ?_
  · intro t _
    exact norm_ne_zero_iff.mp (by rw [circularEuler_norm_q12 n m hR t]; exact hR.ne')
  · intro t _; exact (circularEuler_hasDerivAt_q12 n m R t).differentiableAt
  · intro t _
    rw [circularEuler_norm_q12 n m hR t, ← circularEulerOmega_sq hn hm hR]
    exact circularEuler_hasDerivAt_deriv_q12 n m R t

/-- **Central-configuration bridge**: reconstructing particle positions from the circular Euler
pair coordinates at any time $t$ (with center of mass $0$) yields an unnormalized power-law
central configuration `Dynamics.IsPowerLawCentralConfigWith n m r (n * κ / R ^ (n + 2))`. -/
theorem circularEuler_isPowerLawCentralConfigWith {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ}
    (hm : ∀ k, 0 < m k) {R : ℝ} (hR : 0 < R) (t : ℝ) :
    let q := threeBodyPairCoords (circularEulerQ12 n m R t) (circularEulerQ23 n m R t)
      (circularEulerQ31 n m R t)
    let r := posFromPair m 0 q
    let κ := Dynamics.totalMass m - m 2 *
      (1 + 1 / eulerAlpha n m ^ (n + 1) - 1 / (1 + eulerAlpha n m) ^ (n + 1))
    Dynamics.IsPowerLawCentralConfigWith n m r (n * κ / R ^ (n + 2)) := by
  intro q r κ
  let rc : ℝ → Fin 3 → Space3 := fun s ↦ posFromPair m 0
    (threeBodyPairCoords (circularEulerQ12 n m R s) (circularEulerQ23 n m R s)
      (circularEulerQ31 n m R s))
  have hM : Dynamics.totalMass m ≠ 0 := Dynamics.totalMass_ne_zero (by decide) hm
  have hbridge := powerLawGrad_of_threeBodyPairSolution hm isOpen_univ
    (circularEuler_isThreeBodyPairSolution hn hm hR)
    (fun s _ ↦ differentiableAt_const (0 : Space3)) (Set.mem_univ t)
    (by simpa using hasDerivAt_const t (0 : Space3))
  have hbary : Dynamics.barycenter m r = 0 := barycenter_posFromPair hM 0 q
  refine Dynamics.isPowerLawCentralConfigWith_iff.mpr ⟨hbridge.1, fun k ↦ ?_⟩
  rw [hbary, sub_zero]
  let cFun : Fin 3 → ℝ := fun j ↦ match j with
    | 0 => (m 1 + m 2 * (1 + eulerAlpha n m)) / Dynamics.totalMass m
    | 1 => (-m 0 + m 2 * eulerAlpha n m) / Dynamics.totalMass m
    | 2 => (-(m 0 * (1 + eulerAlpha n m) + m 1 * eulerAlpha n m)) / Dynamics.totalMass m
  have hrc_smul : ∀ s, rc s k = cFun k • circularEulerQ12 n m R s := by
    intro s
    fin_cases k <;> dsimp [rc, cFun]
    · rw [posFromPair_threeBodyPairCoords_zero, circularEulerQ31_apply, zero_add]
      module
    · rw [posFromPair_threeBodyPairCoords_one, circularEulerQ23_apply]
      module
    · rw [posFromPair_threeBodyPairCoords_two, circularEulerQ23_apply, circularEulerQ31_apply,
        zero_add]
      module
  have hrc_fun : (fun s ↦ rc s k) = cFun k • circularEulerQ12 n m R := by
    funext s; exact hrc_smul s
  have hderiv_eq : (fun s ↦ deriv (fun u ↦ rc u k) s) =
      cFun k • deriv (circularEulerQ12 n m R) := by
    funext s; rw [hrc_fun]; exact deriv_const_smul_field (cFun k) (circularEulerQ12 n m R)
  have hdd_c : HasDerivAt (fun s ↦ deriv (fun u ↦ rc u k) s)
      (-((circularEulerOmega n m R) ^ 2) • rc t k) t := by
    rw [hderiv_eq, hrc_smul t]
    have hsm := (circularEuler_hasDerivAt_deriv_q12 n m R t).const_smul (cFun k)
    have heq_sm :
        cFun k • (-((circularEulerOmega n m R) ^ 2) • circularEulerQ12 n m R t) =
          -((circularEulerOmega n m R) ^ 2) • (cFun k • circularEulerQ12 n m R t) := by
      rw [smul_smul, smul_smul, mul_comm]
    rw [← heq_sm]
    exact hsm
  have hgrad := (hbridge.2 k).unique hdd_c
  have hr_eq : rc t = r := rfl
  rw [hr_eq] at hgrad
  dsimp only [κ]
  rw [hgrad, circularEulerOmega_sq hn hm hR, neg_smul, neg_add_cancel]

end Papers.arxiv_2410_14737

end
