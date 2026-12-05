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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Equilateral Three-Body Solutions and Two-Body Decoupling

Formalization of Section 5 (decoupling, planar/linear dichotomy, and $2\pi/3$ rotation
foundations) of Alon Drory's *Pair Space in Classical Mechanics I. The Three-Body Problem*
(`arXiv:2410.14737v1`) under standard Lean axioms (see also `LagrangeSolutions.lean` and
`EquilateralGlobal.lean`):

- **Non-collinear angular momentum conservation implies equilateral triangle**: along an
  `IsThreeBodyPairSolution` on an open `OrdConnected` interval with $n > 0$ and positive masses,
  conservation of all three pair angular momenta together with non-collinearity
  $\mathbf{q}_{12} \times \mathbf{q}_{23} \ne 0$ forces $\|\mathbf{q}_{23}\| = \|\mathbf{q}_{31}\|
  = \|\mathbf{q}_{12}\|$, $\boldsymbol{\phi} = 0$, and the decoupled two-body ODE
  `IsTwoBodyPairCurve`.
- **Two-body planar / linear dichotomy**: along `IsTwoBodyPairCurve` on an `OrdConnected` set,
  $\mathbf{c} = \mathbf{q} \times \dot{\mathbf{q}}$ is constant; either $\mathbf{c} \ne 0$ and
  motion stays in the plane orthogonal to $\mathbf{c}$, or $\mathbf{c} = 0$ and motion stays on a
  fixed ray.
- **$2\pi/3$ rotation linear isometry and matrix identity note**: construction of
  `rot120 : Space3 ≃ₗᵢ[ℝ] Space3` from `rot120Matrix`, proof of $1 + \mathfrak{R} +
  \mathfrak{R}^2 = 0$ on the $xy$-plane (`v.ofLp 2 = 0`), counterexample
  `erratum_rot120_sum_ne_zero` refuting the unqualified $3 \times 3$ matrix claim
  $1 + \mathfrak{R} + \mathfrak{R}^2 = 0$, and classification `xy_equilateral_rot120_or_symm`.

## Source correspondence

From `main.tex` (`arXiv:2410.14737v1`):
- Section 5 (L266-316, Eqs. `equilat`, `kepLag`, rotation $\mathfrak{R}$):
  `cross3_ne_zero_of_triangle`, `equilateral_of_noncollinear_pairAngMom_const`,
  `IsTwoBodyPairCurve`, `twoBody_angMom_const`, `twoBody_planar_or_linear`, `rot120`,
  `rot120_xy_sum_eq_zero`, `xy_equilateral_rot120_or_symm`.

## Formalization notes

- Section 5 (`main.tex` L310) states $1 + \mathfrak{R} + \mathfrak{R}^2 = 0$ for the $3 \times 3$
  matrix `rot120Matrix` whose $(2, 2)$ entry is $1$. In fact $(1 + \mathfrak{R} +
  \mathfrak{R}^2)_{2, 2} = 3 \ne 0$, and $e_3 + \mathfrak{R} e_3 + \mathfrak{R}^2 e_3 = 3 e_3 \ne
  0$ (`erratum_rot120_sum_ne_zero`); the identity holds on the $xy$-plane $v_2 = 0$
  (`rot120_xy_sum_eq_zero`).
-/

public section

namespace Papers.arxiv_2410_14737

open scoped InnerProductSpace Matrix RealInnerProductSpace Topology

/-! ### Private calculus helpers -/

private lemma exists_const_of_ordConnected_of_hasDerivAt_zero
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {I : Set ℝ} (hI : I.OrdConnected) (hf : ∀ t ∈ I, HasDerivAt f 0 t) :
    ∃ c : G, ∀ t ∈ I, f t = c := by
  by_cases hne : I.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    refine ⟨f t₀, fun t ht ↦ ?_⟩
    have hconst_icc : ∀ {a b : ℝ}, a < b → Set.Icc a b ⊆ I → f a = f b := by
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
    · exact hconst_icc hlt (hI.out ht ht₀)
    · rfl
    · exact (hconst_icc hgt (hI.out ht₀ ht)).symm
  · exact ⟨0, fun t ht ↦ False.elim (hne ⟨t, ht⟩)⟩

/-! ### Non-collinear angular momentum conservation and decoupling -/

/-- Under the triangle condition $\mathbf{q}_{12} + \mathbf{q}_{23} + \mathbf{q}_{31} = 0$,
non-collinearity $\mathbf{q}_{12} \times \mathbf{q}_{23} \ne 0$ propagates to the other two pairs
$\mathbf{q}_{12} \times \mathbf{q}_{31} \ne 0$ and $\mathbf{q}_{23} \times \mathbf{q}_{31} \ne 0$.
-/
theorem cross3_ne_zero_of_triangle {q12 q23 q31 : Space3}
    (htri : q12 + q23 + q31 = 0) (h : InnerProductGeometry.cross3 q12 q23 ≠ 0) :
    InnerProductGeometry.cross3 q12 q31 ≠ 0 ∧ InnerProductGeometry.cross3 q23 q31 ≠ 0 := by
  have h31_12 : InnerProductGeometry.cross3 q12 q31 = -InnerProductGeometry.cross3 q12 q23 := by
    rw [InnerProductGeometry.cross3_anticomm, cross3_q31_q12_of_add_eq_zero htri]
  have h23_31 : InnerProductGeometry.cross3 q23 q31 = InnerProductGeometry.cross3 q12 q23 :=
    cross3_q23_q31_of_add_eq_zero htri
  exact ⟨by rw [h31_12]; exact neg_ne_zero.mpr h, by rw [h23_31]; exact h⟩

/-- On any equilateral triangle ($\|\mathbf{q}_{23}\| = \|\mathbf{q}_{31}\| = \|\mathbf{q}_{12}\|$
with $\mathbf{q}_{12} + \mathbf{q}_{23} + \mathbf{q}_{31} = 0$), the multiplier vector
`threeBodyPhi` vanishes identically. -/
theorem threeBodyPhi_eq_zero_of_equilateral (n : ℝ) (m : Fin 3 → ℝ)
    {q12 q23 q31 : Space3} (h23 : ‖q23‖ = ‖q31‖) (h31 : ‖q31‖ = ‖q12‖)
    (htri : q12 + q23 + q31 = 0) :
    threeBodyPhi n m q12 q23 q31 = 0 := by
  rw [threeBodyPhi_def, h23, h31, ← smul_add, ← smul_add, htri, smul_zero, smul_zero]

/-- **Equilateral theorem** (Eq. `equilat` and Eq. `kepLag`): along `IsThreeBodyPairSolution` on
an open `OrdConnected` set `I` with $n > 0$ and positive masses, if all three pair angular momenta
are constant on `I` and the bodies are non-collinear at `t ∈ I`, then at `t` the triangle is
equilateral ($\|\mathbf{q}_{23}(t)\| = \|\mathbf{q}_{31}(t)\| = \|\mathbf{q}_{12}(t)\|$),
$\boldsymbol{\phi}(t) = 0$, and each pair obeys the decoupled two-body equation. -/
theorem equilateral_of_noncollinear_pairAngMom_const {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ}
    (hm : ∀ k, 0 < m k) {q12 q23 q31 : ℝ → Space3} {I : Set ℝ} (hIo : IsOpen I)
    (hIc : I.OrdConnected) (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I)
    (h01 : ∃ L₁, ∀ s ∈ I, pairAngMom (pairReducedMass m 0 1) (q12 s) (deriv q12 s) = L₁)
    (h12 : ∃ L₂, ∀ s ∈ I, pairAngMom (pairReducedMass m 1 2) (q23 s) (deriv q23 s) = L₂)
    (h20 : ∃ L₃, ∀ s ∈ I, pairAngMom (pairReducedMass m 2 0) (q31 s) (deriv q31 s) = L₃)
    {t : ℝ} (ht : t ∈ I) (hnc : InnerProductGeometry.cross3 (q12 t) (q23 t) ≠ 0) :
    (‖q23 t‖ = ‖q31 t‖ ∧ ‖q31 t‖ = ‖q12 t‖) ∧
      threeBodyPhi n m (q12 t) (q23 t) (q31 t) = 0 ∧
      HasDerivAt (deriv q12) (-(n * Dynamics.totalMass m / ‖q12 t‖ ^ (n + 2)) • q12 t) t ∧
      HasDerivAt (deriv q23) (-(n * Dynamics.totalMass m / ‖q23 t‖ ^ (n + 2)) • q23 t) t ∧
      HasDerivAt (deriv q31) (-(n * Dynamics.totalMass m / ‖q31 t‖ ^ (n + 2)) • q31 t) t := by
  have hc1 := (pairAngMom_01_const_iff hIo hIc hsol).mp h01 t ht
  have hc2 := (pairAngMom_12_const_iff hIo hIc hsol).mp h12 t ht
  have hc3 := (pairAngMom_20_const_iff hIo hIc hsol).mp h20 t ht
  rw [isThreeBodyPairSolution_iff] at hsol
  obtain ⟨hq12_ne, hq23_ne, hq31_ne, htri, _, _, _, hode12, hode23, hode31⟩ := hsol t ht
  have hdich := (cross3_threeBodyPhi_all_zero_iff hn hm hq12_ne hq23_ne hq31_ne htri).mp
    ⟨hc1, hc2, hc3⟩
  rcases hdich with ⟨h12_eq, h23_eq⟩ | hcol
  · have h31_eq : ‖q31 t‖ = ‖q12 t‖ := (h12_eq.trans h23_eq).symm
    have hphi : threeBodyPhi n m (q12 t) (q23 t) (q31 t) = 0 :=
      threeBodyPhi_eq_zero_of_equilateral n m h23_eq h31_eq htri
    rw [hphi, smul_zero, add_zero] at hode12 hode23 hode31
    exact ⟨⟨h23_eq, h31_eq⟩, hphi, hode12, hode23, hode31⟩
  · exact False.elim (hnc hcol)

/-- Corollary of `equilateral_of_noncollinear_pairAngMom_const` assuming constancy of only two
pair angular momenta (the third follows by `third_pairAngMom_const_of_two`). -/
theorem equilateral_of_noncollinear_two_pairAngMom_const {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ}
    (hm : ∀ k, 0 < m k) {q12 q23 q31 : ℝ → Space3} {I : Set ℝ} (hIo : IsOpen I)
    (hIc : I.OrdConnected) (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I)
    (htwo :
      ((∃ c₁, ∀ s ∈ I, pairAngMom (pairReducedMass m 0 1) (q12 s) (deriv q12 s) = c₁) ∧
        (∃ c₂, ∀ s ∈ I, pairAngMom (pairReducedMass m 1 2) (q23 s) (deriv q23 s) = c₂)) ∨
      ((∃ c₂, ∀ s ∈ I, pairAngMom (pairReducedMass m 1 2) (q23 s) (deriv q23 s) = c₂) ∧
        (∃ c₃, ∀ s ∈ I, pairAngMom (pairReducedMass m 2 0) (q31 s) (deriv q31 s) = c₃)) ∨
      ((∃ c₃, ∀ s ∈ I, pairAngMom (pairReducedMass m 2 0) (q31 s) (deriv q31 s) = c₃) ∧
        (∃ c₁, ∀ s ∈ I, pairAngMom (pairReducedMass m 0 1) (q12 s) (deriv q12 s) = c₁)))
    {t : ℝ} (ht : t ∈ I) (hnc : InnerProductGeometry.cross3 (q12 t) (q23 t) ≠ 0) :
    (‖q23 t‖ = ‖q31 t‖ ∧ ‖q31 t‖ = ‖q12 t‖) ∧
      threeBodyPhi n m (q12 t) (q23 t) (q31 t) = 0 ∧
      HasDerivAt (deriv q12) (-(n * Dynamics.totalMass m / ‖q12 t‖ ^ (n + 2)) • q12 t) t ∧
      HasDerivAt (deriv q23) (-(n * Dynamics.totalMass m / ‖q23 t‖ ^ (n + 2)) • q23 t) t ∧
      HasDerivAt (deriv q31) (-(n * Dynamics.totalMass m / ‖q31 t‖ ^ (n + 2)) • q31 t) t := by
  obtain ⟨h01, h12, h20⟩ := third_pairAngMom_const_of_two hIc hsol htwo
  exact equilateral_of_noncollinear_pairAngMom_const hn hm hIo hIc hsol h01 h12 h20 ht hnc

/-! ### Planar vs. linear dichotomy for the decoupled two-body equation -/

/-- A curve `q : ℝ → Space3` on `I ⊆ ℝ` satisfies the decoupled two-body equation (Eq. `kepLag`)
with power `n` and total mass `M` when `q` stays nonzero, is differentiable, and satisfies
$\ddot{\mathbf{q}} + \frac{n M \mathbf{q}}{\|\mathbf{q}\|^{n+2}} = 0$ on `I`. -/
def IsTwoBodyPairCurve (n M : ℝ) (q : ℝ → Space3) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, q t ≠ 0 ∧ DifferentiableAt ℝ q t ∧
    HasDerivAt (deriv q) (-(n * M / ‖q t‖ ^ (n + 2)) • q t) t

lemma isTwoBodyPairCurve_def (n M : ℝ) (q : ℝ → Space3) (I : Set ℝ) :
    IsTwoBodyPairCurve n M q I =
      (∀ t ∈ I, q t ≠ 0 ∧ DifferentiableAt ℝ q t ∧
        HasDerivAt (deriv q) (-(n * M / ‖q t‖ ^ (n + 2)) • q t) t) := by rfl

@[simp, grind =]
lemma isTwoBodyPairCurve_iff {n M : ℝ} {q : ℝ → Space3} {I : Set ℝ} :
    IsTwoBodyPairCurve n M q I ↔
      ∀ t ∈ I, q t ≠ 0 ∧ DifferentiableAt ℝ q t ∧
        HasDerivAt (deriv q) (-(n * M / ‖q t‖ ^ (n + 2)) • q t) t := by rfl

/-- Conservation of angular momentum $\mathbf{q}(t) \times \dot{\mathbf{q}}(t) = \mathbf{c}$
along `IsTwoBodyPairCurve` on an `OrdConnected` set `I`. -/
theorem twoBody_angMom_const {n M : ℝ} {q : ℝ → Space3} {I : Set ℝ}
    (hIc : I.OrdConnected) (hq : IsTwoBodyPairCurve n M q I) :
    ∃ c : Space3, ∀ t ∈ I, InnerProductGeometry.cross3 (q t) (deriv q t) = c := by
  rw [isTwoBodyPairCurve_iff] at hq
  refine exists_const_of_ordConnected_of_hasDerivAt_zero hIc fun t ht ↦ ?_
  obtain ⟨_, hdiff, hode⟩ := hq t ht
  have hcross := InnerProductGeometry.hasDerivAt_cross3 hdiff.hasDerivAt hode
  convert hcross using 1
  rw [InnerProductGeometry.cross3_self, zero_add, InnerProductGeometry.cross3_smul_right,
    InnerProductGeometry.cross3_self, smul_zero]

/-- If a differentiable nonzero curve `q` on an `OrdConnected` set `I` satisfies
$\mathbf{q}(t) \times \dot{\mathbf{q}}(t) = 0$ on `I`, then `q` stays on a fixed positive ray
$\mathbf{q}(t) = \rho(t)\mathbf{u}$ ($\rho(t) > 0$, $\|\mathbf{u}\| = 1$). -/
theorem ray_of_cross3_deriv_eq_zero {q : ℝ → Space3} {I : Set ℝ}
    (hIc : I.OrdConnected) (hq_ne : ∀ t ∈ I, q t ≠ 0)
    (hq_diff : ∀ t ∈ I, DifferentiableAt ℝ q t)
    (hcross : ∀ t ∈ I, InnerProductGeometry.cross3 (q t) (deriv q t) = 0) :
    ∃ u : Space3, ‖u‖ = 1 ∧ ∀ t ∈ I, ∃ ρ : ℝ, 0 < ρ ∧ q t = ρ • u := by
  by_cases hne : I.Nonempty
  · let uFun : ℝ → Space3 := fun s ↦ ‖q s‖⁻¹ • q s
    have hconst : ∃ u : Space3, ∀ t ∈ I, uFun t = u := by
      refine exists_const_of_ordConnected_of_hasDerivAt_zero hIc fun t ht ↦ ?_
      have hqt : q t ≠ 0 := hq_ne t ht
      have hnorm_pos : 0 < ‖q t‖ := norm_pos_iff.mpr hqt
      have hnorm_sq_ne : ‖q t‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm_pos.ne'
      have hdiff := hq_diff t ht
      have hsq : HasDerivAt (fun s ↦ ‖q s‖ ^ 2) (2 * ⟪q t, deriv q t⟫_ℝ) t :=
        hdiff.hasDerivAt.norm_sq
      have hnorm_eq : (fun s ↦ ‖q s‖) = fun s ↦ Real.sqrt (‖q s‖ ^ 2) := by
        ext s; exact (Real.sqrt_sq (norm_nonneg (q s))).symm
      have hr : HasDerivAt (fun s ↦ ‖q s‖) (⟪q t, deriv q t⟫_ℝ / ‖q t‖) t := by
        rw [hnorm_eq]
        convert hsq.sqrt hnorm_sq_ne using 1
        rw [Real.sqrt_sq hnorm_pos.le]
        field_simp [hnorm_pos.ne']
      have hinv : HasDerivAt (fun s ↦ ‖q s‖⁻¹) (-(⟪q t, deriv q t⟫_ℝ / ‖q t‖) / ‖q t‖ ^ 2) t :=
        hr.inv hnorm_pos.ne'
      have hu : HasDerivAt uFun
          ((-(⟪q t, deriv q t⟫_ℝ / ‖q t‖) / ‖q t‖ ^ 2) • q t + ‖q t‖⁻¹ • deriv q t) t := by
        convert hinv.smul hdiff.hasDerivAt using 1
        abel
      have hbac : ⟪q t, deriv q t⟫_ℝ • q t = ‖q t‖ ^ 2 • deriv q t := by
        have hz : InnerProductGeometry.cross3 (q t)
            (InnerProductGeometry.cross3 (q t) (deriv q t)) = 0 := by
          rw [hcross t ht, InnerProductGeometry.cross3_zero_right]
        rw [InnerProductGeometry.cross3_cross3_right, real_inner_self_eq_norm_sq,
          sub_eq_zero] at hz
        exact hz
      have hzero :
          (-(⟪q t, deriv q t⟫_ℝ / ‖q t‖) / ‖q t‖ ^ 2) • q t + ‖q t‖⁻¹ • deriv q t = 0 := by
        have hrew :
            -(⟪q t, deriv q t⟫_ℝ / ‖q t‖) / ‖q t‖ ^ 2 = -(‖q t‖ ^ 3)⁻¹ * ⟪q t, deriv q t⟫_ℝ :=
          by field_simp [hnorm_pos.ne']
        rw [hrew, mul_smul, hbac, smul_smul, ← add_smul]
        have hcoef : -(‖q t‖ ^ 3)⁻¹ * ‖q t‖ ^ 2 + ‖q t‖⁻¹ = 0 := by
          field_simp [hnorm_pos.ne']; ring
        rw [hcoef, zero_smul]
      simpa [hzero] using hu
    obtain ⟨u, hu⟩ := hconst
    obtain ⟨t₀, ht₀⟩ := hne
    have hnorm_u : ‖u‖ = 1 := by
      rw [← hu t₀ ht₀]
      simp only [uFun, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hq_ne t₀ ht₀))
    refine ⟨u, hnorm_u, fun t ht ↦ ⟨‖q t‖, norm_pos_iff.mpr (hq_ne t ht), ?_⟩⟩
    rw [← hu t ht]
    exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr (hq_ne t ht)) (q t)).symm
  · refine ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0,
      (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0, fun t ht ↦ False.elim (hne ⟨t, ht⟩)⟩

/-- **Planar / linear dichotomy for two-body motion**: along `IsTwoBodyPairCurve` on an
`OrdConnected` set `I`, $\mathbf{c} = \mathbf{q}(t) \times \dot{\mathbf{q}}(t)$ is constant on
`I`; either $\mathbf{c} \ne 0$ and $\mathbf{q}(t), \dot{\mathbf{q}}(t)$ stay orthogonal to
$\mathbf{c}$ (planar motion), or $\mathbf{c} = 0$ and $\mathbf{q}(t)$ stays on a fixed ray
$\mathbb{R}_{>0}\mathbf{u}$. -/
theorem twoBody_planar_or_linear {n M : ℝ} {q : ℝ → Space3} {I : Set ℝ}
    (hIc : I.OrdConnected) (hq : IsTwoBodyPairCurve n M q I) :
    ∃ c : Space3, (∀ t ∈ I, InnerProductGeometry.cross3 (q t) (deriv q t) = c) ∧
      ((c ≠ 0 ∧ ∀ t ∈ I, ⟪q t, c⟫_ℝ = 0 ∧ ⟪deriv q t, c⟫_ℝ = 0) ∨
        (c = 0 ∧ ∃ u : Space3, ‖u‖ = 1 ∧ ∀ t ∈ I, ∃ ρ : ℝ, 0 < ρ ∧ q t = ρ • u)) := by
  obtain ⟨c, hc⟩ := twoBody_angMom_const hIc hq
  refine ⟨c, hc, ?_⟩
  by_cases hcz : c = 0
  · subst hcz
    rw [isTwoBodyPairCurve_iff] at hq
    exact Or.inr ⟨rfl, ray_of_cross3_deriv_eq_zero hIc (fun t ht ↦ (hq t ht).1)
      (fun t ht ↦ (hq t ht).2.1) hc⟩
  · refine Or.inl ⟨hcz, fun t ht ↦ ?_⟩
    rw [← hc t ht]
    exact ⟨InnerProductGeometry.inner_self_cross3 _ _, InnerProductGeometry.inner_cross3_self _ _⟩

/-! ### The 2π/3 rotation linear isometry and matrix erratum -/

/-- Orthogonality of `rot120Matrix`: $\mathfrak{R}^\top \mathfrak{R} = I$. -/
theorem rot120Matrix_transpose_mul : rot120Matrixᵀ * rot120Matrix = 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;> norm_num [hsq]

/-- Orthogonality of `rot120Matrix`: $\mathfrak{R} \mathfrak{R}^\top = I$. -/
theorem rot120Matrix_mul_transpose : rot120Matrix * rot120Matrixᵀ = 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;> norm_num [hsq]

/-- Periodicity of `rot120Matrix`: $\mathfrak{R}^3 = I$. -/
theorem rot120Matrix_pow_three : rot120Matrix ^ 3 = 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq]
  rw [pow_succ, pow_two]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;> simp only [hsq, hcube] <;> ring

/-- Linear isometry $\mathfrak{R} : \mathbb{R}^3 \simeq_{\ell i} \mathbb{R}^3$ rotating by
$2\pi / 3$ in the $xy$-plane and fixing the $z$-axis, induced by `rot120Matrix`. -/
noncomputable def rot120 : Space3 ≃ₗᵢ[ℝ] Space3 where
  toLinearEquiv :=
    { toFun v := WithLp.toLp 2 (rot120Matrix *ᵥ v.ofLp)
      invFun v := WithLp.toLp 2 (rot120Matrixᵀ *ᵥ v.ofLp)
      map_add' u v := by
        simp only [WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add]
      map_smul' c u := by
        simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul, RingHom.id_apply]
      left_inv v := by
        ext i
        simp only [Matrix.mulVec_mulVec, rot120Matrix_transpose_mul, Matrix.one_mulVec]
      right_inv v := by
        ext i
        simp only [Matrix.mulVec_mulVec, rot120Matrix_mul_transpose, Matrix.one_mulVec] }
  norm_map' v := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three]
    dsimp
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, rot120Matrix_00, rot120Matrix_01,
      rot120Matrix_02, rot120Matrix_10, rot120Matrix_11, rot120Matrix_12, rot120Matrix_20,
      rot120Matrix_21, rot120Matrix_22, sq_abs]
    ring_nf
    simp [hsq]
    ring

lemma rot120_def (v : Space3) : rot120 v = WithLp.toLp 2 (rot120Matrix *ᵥ v.ofLp) := by rfl

@[simp]
lemma rot120_ofLp_zero (v : Space3) :
    (rot120 v).ofLp 0 = -(1 / 2 : ℝ) * v.ofLp 0 - Real.sqrt 3 / 2 * v.ofLp 1 := by
  rw [rot120_def, WithLp.ofLp_toLp]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, rot120Matrix_00, rot120Matrix_01,
    rot120Matrix_02, zero_mul, add_zero]
  ring

@[simp]
lemma rot120_ofLp_one (v : Space3) :
    (rot120 v).ofLp 1 = Real.sqrt 3 / 2 * v.ofLp 0 - (1 / 2 : ℝ) * v.ofLp 1 := by
  rw [rot120_def, WithLp.ofLp_toLp]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, rot120Matrix_10, rot120Matrix_11,
    rot120Matrix_12, zero_mul, add_zero]
  ring

@[simp]
lemma rot120_ofLp_two (v : Space3) : (rot120 v).ofLp 2 = v.ofLp 2 := by
  rw [rot120_def, WithLp.ofLp_toLp]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma rot120_norm (v : Space3) : ‖rot120 v‖ = ‖v‖ := rot120.norm_map v

lemma rot120_pow_three (v : Space3) : rot120 (rot120 (rot120 v)) = v := by
  ext i
  have hm : (rot120Matrix ^ 3 *ᵥ v.ofLp) i = v.ofLp i := by
    rw [rot120Matrix_pow_three, Matrix.one_mulVec]
  simpa only [rot120_def, WithLp.ofLp_toLp, pow_three, ← Matrix.mulVec_mulVec] using hm

lemma hasDerivAt_rot120 {q : ℝ → Space3} {q' : Space3} {t : ℝ} (hq : HasDerivAt q q' t) :
    HasDerivAt (fun s ↦ rot120 (q s)) (rot120 q') t :=
  rot120.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hq

lemma differentiableAt_rot120 {q : ℝ → Space3} {t : ℝ} (hq : DifferentiableAt ℝ q t) :
    DifferentiableAt ℝ (fun s ↦ rot120 (q s)) t :=
  (hasDerivAt_rot120 hq.hasDerivAt).differentiableAt

lemma deriv_comp_rot120 (q : ℝ → Space3) (t : ℝ) :
    deriv (fun s ↦ rot120 (q s)) t = rot120 (deriv q t) := by
  by_cases hq : DifferentiableAt ℝ q t
  · exact (hasDerivAt_rot120 hq.hasDerivAt).deriv
  · have hnot : ¬ DifferentiableAt ℝ (fun s ↦ rot120 (q s)) t := by
      intro hcomp
      have hq' : DifferentiableAt ℝ (fun s ↦ rot120.symm (rot120 (q s))) t :=
        rot120.symm.toLinearIsometry.toContinuousLinearMap.differentiableAt.comp t hcomp
      exact hq (by simpa using hq')
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hq, map_zero]

/-- On the $xy$-plane (`v.ofLp 2 = 0`), $(I + \mathfrak{R} + \mathfrak{R}^2)\mathbf{v} = 0$. -/
theorem rot120_xy_sum_eq_zero {v : Space3} (hv : v.ofLp 2 = 0) :
    v + rot120 v + rot120 (rot120 v) = 0 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i; fin_cases i
  · simp only [PiLp.add_apply, PiLp.zero_apply]; dsimp
    rw [rot120_ofLp_zero, rot120_ofLp_zero, rot120_ofLp_one, rot120_ofLp_zero]
    ring_nf; simp only [hsq]; ring
  · simp only [PiLp.add_apply, PiLp.zero_apply]; dsimp
    rw [rot120_ofLp_one, rot120_ofLp_one, rot120_ofLp_zero, rot120_ofLp_one]
    ring_nf; simp only [hsq]; ring
  · simp [hv]

/-- For any $xy$-planar vector $\mathbf{v}$, $\mathbf{v} \times \mathfrak{R}\mathbf{v} =
\frac{\sqrt{3}}{2}\|\mathbf{v}\|^2 \mathbf{e}_3$. -/
theorem cross3_self_rot120_of_z_eq_zero {v : Space3} (hv : v.ofLp 2 = 0) :
    InnerProductGeometry.cross3 v (rot120 v) =
      (Real.sqrt 3 / 2 * ‖v‖ ^ 2) • EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
  have hnorm : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hv]
    simp [Real.norm_eq_abs, sq_abs]
  ext i
  fin_cases i
  · simp [InnerProductGeometry.cross3_apply_zero, hv, EuclideanSpace.basisFun_apply]
  · simp [InnerProductGeometry.cross3_apply_one, hv, EuclideanSpace.basisFun_apply]
  · dsimp
    rw [InnerProductGeometry.cross3_apply_two, rot120_ofLp_zero, rot120_ofLp_one]
    simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply, ↓reduceIte, mul_one, hnorm]
    ring

/-- Every nonzero $xy$-planar vector $\mathbf{v}$ is non-collinear with $\mathfrak{R}\mathbf{v}$.
-/
theorem cross3_self_rot120_ne_zero {v : Space3} (hv0 : v ≠ 0) (hvz : v.ofLp 2 = 0) :
    InnerProductGeometry.cross3 v (rot120 v) ≠ 0 := by
  rw [cross3_self_rot120_of_z_eq_zero hvz]
  have hcoef : Real.sqrt 3 / 2 * ‖v‖ ^ 2 ≠ 0 :=
    mul_ne_zero (div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) two_ne_zero)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv0))
  exact smul_ne_zero hcoef ((EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.ne_zero 2)

/-- **Erratum counterexample (three-dimensional rotation sum)**: the unqualified $3 \times 3$
matrix identity $1 + \mathfrak{R} + \mathfrak{R}^2 = 0$ is false because
$(1 + \mathfrak{R} + \mathfrak{R}^2)_{2, 2} = 3$, and for $\mathbf{e}_3 = (0, 0, 1)$,
$\mathbf{e}_3 + \mathfrak{R}\mathbf{e}_3 + \mathfrak{R}^2\mathbf{e}_3 \ne 0$. -/
theorem erratum_rot120_sum_ne_zero :
    (1 + rot120Matrix + rot120Matrix ^ 2 : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = 3 ∧
      let e3 := EuclideanSpace.basisFun (Fin 3) ℝ 2
      e3 + rot120 e3 + rot120 (rot120 e3) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · simp only [Matrix.add_apply, Matrix.one_apply_eq, pow_two, Matrix.mul_apply,
      Fin.sum_univ_three, rot120Matrix_20, rot120Matrix_21, rot120Matrix_22]
    norm_num
  · intro e3 h
    have h2 := congrArg (fun v : Space3 ↦ v.ofLp 2) h
    simp only [e3, PiLp.add_apply, PiLp.zero_apply, rot120_ofLp_two,
      EuclideanSpace.basisFun_apply, PiLp.single_apply, ↓reduceIte] at h2
    norm_num at h2

/-- Matrix-level counterexample refuting $1 + \mathfrak{R} + \mathfrak{R}^2 = 0$ (`main.tex` L310):
the $3 \times 3$ matrix `1 + rot120Matrix + rot120Matrix ^ 2` is nonzero because its $(2, 2)$ entry
equals $3$. -/
theorem erratum_rot120_matrix_ne_zero :
    (1 + rot120Matrix + rot120Matrix ^ 2 : Matrix (Fin 3) (Fin 3) ℝ) ≠ 0 := by
  intro h
  have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 2 2) h
  rw [erratum_rot120_sum_ne_zero.1] at h22
  simp at h22

/-- Any equilateral triangle $\mathbf{q}_{12} + \mathbf{q}_{23} + \mathbf{q}_{31} = 0$ in the
$xy$-plane ($z = 0$) is generated by either $\mathfrak{R}$ (`rot120`) or $\mathfrak{R}^{-1}$
(`rot120.symm`). -/
theorem xy_equilateral_rot120_or_symm {q12 q23 q31 : Space3}
    (htri : q12 + q23 + q31 = 0) (h23 : ‖q23‖ = ‖q12‖) (h31 : ‖q31‖ = ‖q12‖)
    (hz12 : q12.ofLp 2 = 0) (hz23 : q23.ofLp 2 = 0) :
    (q23 = rot120 q12 ∧ q31 = rot120 q23) ∨
      (q23 = rot120.symm q12 ∧ q31 = rot120.symm q23) := by
  have hz31 : q31.ofLp 2 = 0 := by
    have h2 := congrArg (fun v : Space3 ↦ v.ofLp 2) htri
    simp only [PiLp.add_apply, PiLp.zero_apply, hz12, hz23, add_zero, zero_add] at h2
    exact h2
  set x0 := q12.ofLp 0
  set x1 := q12.ofLp 1
  set y0 := q23.ofLp 0
  set y1 := q23.ofLp 1
  have hq31_eq : q31 = -(q12 + q23) := eq_neg_of_add_eq_zero_right htri
  have hn12_sq : ‖q12‖ ^ 2 = x0 ^ 2 + x1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hz12]
    simp [x0, x1, Real.norm_eq_abs, sq_abs]
  have hn23_sq : ‖q23‖ ^ 2 = y0 ^ 2 + y1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hz23]
    simp [y0, y1, Real.norm_eq_abs, sq_abs]
  have hn31_sq : ‖q31‖ ^ 2 = (x0 + y0) ^ 2 + (x1 + y1) ^ 2 := by
    rw [hq31_eq, norm_neg, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [x0, x1, y0, y1, hz12, hz23, Real.norm_eq_abs, sq_abs]
  have hy_sq : y0 ^ 2 + y1 ^ 2 = x0 ^ 2 + x1 ^ 2 := by
    rw [← hn23_sq, ← hn12_sq, h23]
  have hxy_sq : (x0 + y0) ^ 2 + (x1 + y1) ^ 2 = x0 ^ 2 + x1 ^ 2 := by
    rw [← hn31_sq, ← hn12_sq, h31]
  have hdot : x0 * y0 + x1 * y1 = -(1 / 2 : ℝ) * (x0 ^ 2 + x1 ^ 2) := by
    linarith
  set u0 := y0 + (1 / 2 : ℝ) * x0
  set u1 := y1 + (1 / 2 : ℝ) * x1
  have hu_sq : u0 ^ 2 + u1 ^ 2 = (3 / 4 : ℝ) * (x0 ^ 2 + x1 ^ 2) := by
    calc
      u0 ^ 2 + u1 ^ 2
        = (y0 ^ 2 + y1 ^ 2) + (x0 * y0 + x1 * y1) + (1 / 4 : ℝ) * (x0 ^ 2 + x1 ^ 2) := by
          dsimp only [u0, u1]; ring
      _ = (3 / 4 : ℝ) * (x0 ^ 2 + x1 ^ 2) := by rw [hy_sq, hdot]; ring
  have hu_dot : u0 * x0 + u1 * x1 = 0 := by
    calc
      u0 * x0 + u1 * x1 = (x0 * y0 + x1 * y1) + (1 / 2 : ℝ) * (x0 ^ 2 + x1 ^ 2) := by
        dsimp only [u0, u1]; ring
      _ = 0 := by rw [hdot]; ring
  have hu0_sq : u0 ^ 2 = (3 / 4 : ℝ) * x1 ^ 2 := by
    have hmul : (u0 ^ 2 + u1 ^ 2) * x1 ^ 2 = (3 / 4 : ℝ) * (x0 ^ 2 + x1 ^ 2) * x1 ^ 2 := by
      rw [hu_sq]
    have hsub : u1 * x1 = -(u0 * x0) := eq_neg_of_add_eq_zero_right hu_dot
    have hid : (u0 ^ 2 + u1 ^ 2) * x1 ^ 2 = u0 ^ 2 * (x0 ^ 2 + x1 ^ 2) := by
      calc
        (u0 ^ 2 + u1 ^ 2) * x1 ^ 2 = u0 ^ 2 * x1 ^ 2 + (u1 * x1) ^ 2 := by ring
        _ = u0 ^ 2 * x1 ^ 2 + (-(u0 * x0)) ^ 2 := by rw [hsub]
        _ = u0 ^ 2 * (x0 ^ 2 + x1 ^ 2) := by ring
    by_cases hx : x0 ^ 2 + x1 ^ 2 = 0
    · have hx0_sq : x0 ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg x0, sq_nonneg x1])
        (sq_nonneg x0)
      have hx1 : x1 = 0 := sq_eq_zero_iff.mp (by linarith [hx0_sq, hx])
      have hu0_sq0 : u0 ^ 2 = 0 := by
        rw [hx, mul_zero] at hu_sq
        exact le_antisymm (by linarith [sq_nonneg u0, sq_nonneg u1]) (sq_nonneg u0)
      rw [hu0_sq0, hx1]; ring
    · have hmul' : (u0 ^ 2 + u1 ^ 2) * x1 ^ 2 = (3 / 4 : ℝ) * x1 ^ 2 * (x0 ^ 2 + x1 ^ 2) := by
        rw [hmul]; ring
      exact mul_right_cancel₀ hx (hid.symm.trans hmul')
  have hu1_sq : u1 ^ 2 = (3 / 4 : ℝ) * x0 ^ 2 := by linarith [hu_sq, hu0_sq]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hu0_cases : u0 = -(Real.sqrt 3 / 2) * x1 ∨ u0 = Real.sqrt 3 / 2 * x1 := by
    have hfac : (u0 - Real.sqrt 3 / 2 * x1) * (u0 + Real.sqrt 3 / 2 * x1) = 0 := by
      calc
        (u0 - Real.sqrt 3 / 2 * x1) * (u0 + Real.sqrt 3 / 2 * x1)
          = u0 ^ 2 - Real.sqrt 3 ^ 2 / 4 * x1 ^ 2 := by ring
        _ = 0 := by rw [hsq3, hu0_sq]; ring
    rcases mul_eq_zero.mp hfac with hm | hp
    · exact Or.inr (sub_eq_zero.mp hm)
    · exact Or.inl (by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left hp)
  have hsymm_eq : ∀ v : Space3, rot120.symm v = WithLp.toLp 2 (rot120Matrixᵀ *ᵥ v.ofLp) :=
    fun _ ↦ rfl
  have hsymm0 : (rot120.symm q12).ofLp 0 = -(1 / 2 : ℝ) * x0 + Real.sqrt 3 / 2 * x1 := by
    rw [hsymm_eq, WithLp.ofLp_toLp]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
      rot120Matrix_00, rot120Matrix_10, rot120Matrix_20, zero_mul, add_zero, x0, x1]
  have hsymm1 : (rot120.symm q12).ofLp 1 = -(Real.sqrt 3 / 2) * x0 - (1 / 2 : ℝ) * x1 := by
    rw [hsymm_eq, WithLp.ofLp_toLp]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
      rot120Matrix_01, rot120Matrix_11, rot120Matrix_21, zero_mul, add_zero, x0, x1]
    ring
  have hsymm2 : (rot120.symm q12).ofLp 2 = 0 := by
    rw [hsymm_eq, WithLp.ofLp_toLp]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
      rot120Matrix_02, rot120Matrix_12, rot120Matrix_22, zero_mul, zero_add, one_mul, hz12]
  have hplus : u0 = -(Real.sqrt 3 / 2) * x1 → u1 = Real.sqrt 3 / 2 * x0 →
      q23 = rot120 q12 ∧ q31 = rot120 q23 := by
    intro hu0v hu1v
    have hq23 : q23 = rot120 q12 := by
      ext i
      fin_cases i <;> dsimp
      · rw [rot120_ofLp_zero]; dsimp only [u0] at hu0v
        change y0 = -(1 / 2 : ℝ) * x0 - Real.sqrt 3 / 2 * x1; linarith
      · rw [rot120_ofLp_one]; dsimp only [u1] at hu1v
        change y1 = Real.sqrt 3 / 2 * x0 - (1 / 2 : ℝ) * x1; linarith
      · rw [rot120_ofLp_two, hz23, hz12]
    refine ⟨hq23, ?_⟩
    have hsum := rot120_xy_sum_eq_zero hz12
    rw [← hq23] at hsum
    have h1 : q12 + q23 + rot120 q23 = q12 + q23 + q31 := hsum.trans htri.symm
    exact (add_left_cancel h1).symm
  have hminus : u0 = Real.sqrt 3 / 2 * x1 → u1 = -(Real.sqrt 3 / 2) * x0 →
      q23 = rot120.symm q12 ∧ q31 = rot120.symm q23 := by
    intro hu0v hu1v
    have hq23 : q23 = rot120.symm q12 := by
      ext i
      fin_cases i <;> dsimp
      · rw [hsymm0]; dsimp only [u0] at hu0v
        change y0 = -(1 / 2 : ℝ) * x0 + Real.sqrt 3 / 2 * x1; linarith
      · rw [hsymm1]; dsimp only [u1] at hu1v
        change y1 = -(Real.sqrt 3 / 2) * x0 - (1 / 2 : ℝ) * x1; linarith
      · rw [hsymm2, hz23]
    refine ⟨hq23, ?_⟩
    have hrot : q12 = rot120 q23 := by rw [hq23, rot120.apply_symm_apply]
    have hsum := rot120_xy_sum_eq_zero hz23
    nth_rw 1 [← hrot] at hsum
    have h1 : q23 + q12 + rot120 (rot120 q23) = q23 + q12 + q31 := by
      calc
        q23 + q12 + rot120 (rot120 q23) = 0 := hsum
        _ = q12 + q23 + q31 := htri.symm
        _ = q23 + q12 + q31 := by abel
    have h31_rot : q31 = rot120 (rot120 q23) := (add_left_cancel h1).symm
    apply rot120.injective
    rw [rot120.apply_symm_apply, h31_rot, rot120_pow_three]
  rcases hu0_cases with hu0v | hu0v
  · by_cases hx1 : x1 = 0
    · have hu0z : u0 = 0 := by rw [hu0v, hx1, mul_zero]
      have hu1_cases : u1 = Real.sqrt 3 / 2 * x0 ∨ u1 = -(Real.sqrt 3 / 2) * x0 := by
        have hfac : (u1 - Real.sqrt 3 / 2 * x0) * (u1 + Real.sqrt 3 / 2 * x0) = 0 := by
          calc
            (u1 - Real.sqrt 3 / 2 * x0) * (u1 + Real.sqrt 3 / 2 * x0)
              = u1 ^ 2 - Real.sqrt 3 ^ 2 / 4 * x0 ^ 2 := by ring
            _ = 0 := by rw [hsq3, hu1_sq]; ring
        rcases mul_eq_zero.mp hfac with hm | hp
        · exact Or.inl (sub_eq_zero.mp hm)
        · exact Or.inr (by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left hp)
      rcases hu1_cases with hu1v | hu1v
      · exact Or.inl (hplus (by rw [hu0z, hx1, mul_zero]) hu1v)
      · exact Or.inr (hminus (by rw [hu0z, hx1, mul_zero]) hu1v)
    · have hu1v : u1 = Real.sqrt 3 / 2 * x0 := by
        have hmul : u1 * x1 = (Real.sqrt 3 / 2 * x0) * x1 := by
          calc
            u1 * x1 = -(u0 * x0) := by linarith
            _ = -((-(Real.sqrt 3 / 2) * x1) * x0) := by rw [hu0v]
            _ = (Real.sqrt 3 / 2 * x0) * x1 := by ring
        exact mul_right_cancel₀ hx1 hmul
      exact Or.inl (hplus hu0v hu1v)
  · by_cases hx1 : x1 = 0
    · have hu0z : u0 = 0 := by rw [hu0v, hx1, mul_zero]
      have hu1_cases : u1 = Real.sqrt 3 / 2 * x0 ∨ u1 = -(Real.sqrt 3 / 2) * x0 := by
        have hfac : (u1 - Real.sqrt 3 / 2 * x0) * (u1 + Real.sqrt 3 / 2 * x0) = 0 := by
          calc
            (u1 - Real.sqrt 3 / 2 * x0) * (u1 + Real.sqrt 3 / 2 * x0)
              = u1 ^ 2 - Real.sqrt 3 ^ 2 / 4 * x0 ^ 2 := by ring
            _ = 0 := by rw [hsq3, hu1_sq]; ring
        rcases mul_eq_zero.mp hfac with hm | hp
        · exact Or.inl (sub_eq_zero.mp hm)
        · exact Or.inr (by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left hp)
      rcases hu1_cases with hu1v | hu1v
      · exact Or.inl (hplus (by rw [hu0z, hx1, mul_zero]) hu1v)
      · exact Or.inr (hminus (by rw [hu0z, hx1, mul_zero]) hu1v)
    · have hu1v : u1 = -(Real.sqrt 3 / 2) * x0 := by
        have hmul : u1 * x1 = (-(Real.sqrt 3 / 2) * x0) * x1 := by
          calc
            u1 * x1 = -(u0 * x0) := by linarith
            _ = -((Real.sqrt 3 / 2 * x1) * x0) := by rw [hu0v]
            _ = (-(Real.sqrt 3 / 2) * x0) * x1 := by ring
        exact mul_right_cancel₀ hx1 hmul
      exact Or.inr (hminus hu0v hu1v)
end Papers.arxiv_2410_14737

end
