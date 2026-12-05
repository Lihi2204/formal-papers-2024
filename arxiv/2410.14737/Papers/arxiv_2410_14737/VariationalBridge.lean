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
public import PaperLib.Dynamics.NBody.Homothetic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Papers.arxiv_2410_14737.LagrangeSolutions
import Papers.arxiv_2410_14737.Collinear
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Variational Bridges, Frame Invariance, Polynomial Degrees, and Appendix B Dependencies

Completion and synthesis bridges for Alon Drory's *Pair Space in Classical Mechanics I. The
Three-Body Problem* (`arXiv:2410.14737v1`), proved under standard Lean axioms:

1. **Section 3 variational `N = 3` bridge** (`main.tex` L192–208): specialization of
   `multiplierSum` to `N = 3`, the three-body power-law pair potential `threeBodyPairPotential`,
   its exact force and `multiplierSumFormula` identification with `threeBodyPhi`, and bidirectional
   equivalences relating `TauCeti.IsActionStationary` and `IsPairEulerLagrangeOn` directly to
   `IsThreeBodyPairSolution`.
2. **Newtonian ($n = 1$) configuration-space equivalence** (`main.tex` L198): bidirectional
   equivalence between `Dynamics.IsNewtonianSolutionOn` and `IsThreeBodyPairSolution 1` coupled
   with vanishing center-of-mass acceleration.
3. **$O(3)$-invariance and arbitrary-plane Lagrange existence** (`main.tex` L288): equivariance
   of `threeBodyPhi` and invariance of `IsThreeBodyPairSolution` under linear isometries
   `Space3 ≃ₗᵢ[ℝ] Space3`, Householder alignment of arbitrary initial pair vectors $(\mathbf{q}_0,
   \mathbf{v}_0)$ into the $xy$-plane, and `exists_local_equilateral_solution_general` without
   any $z = 0$ restriction.
4. **Section 6 polynomial degrees and index-inversion identities** (`main.tex` L474, L536):
   degree-$(2n+2)$ polynomials `boundRPoly` and `boundQPoly` for `boundR` and `boundQ`, together
   with the mass-inversion identity $(\tau_1^{(\mathrm{inv})})^{-1} = \sigma_3$.
5. **Appendix B linear-dependence theorems** (`main.tex` L668–685, L703–708): redundancy of the
   last `J_{ij}` row-sum relation and of non-star triangle equations via the `F_{ijk}` cocycle.

## Source correspondence

From `main.tex` (`arXiv:2410.14737v1`):
- Section 3 (L192–208): `multiplierSum_fin3`, `threeBodyPairPotential`,
  `sum_threeBodyPairPotential_threeBodyPairCoords`,
  `sum_threeBodyPairPotential_eq_neg_powerLawPotential`, `contDiffAt_threeBodyPairPotential`,
  `symPairForce_threeBodyPairPotential`, `tripletForceResidual_threeBodyPairPotential`,
  `multiplierSumFormula_threeBodyPairPotential`,
  `isPairEulerLagrangeOn_threeBodyPairPotential_iff`,
  `isActionStationary_threeBodyPairPotential_iff`,
  `isNewtonianSolutionOn_iff_threeBodyPairSolution_one`.
- Section 4 (L254–256): `pairAngMom_conservation_trichotomy`.
- Section 5 (L288): `threeBodyPhi_comp_linearIsometry`,
  `isThreeBodyPairSolution_comp_linearIsometryEquiv`, `exists_linearIsometryEquiv_xy_plane`,
  `exists_local_equilateral_solution_general`.
- Section 6 (L474, L536): `boundRPoly`, `boundQPoly`, `eval_boundRPoly`, `eval_boundQPoly`,
  `boundR_nat_poly_iff`, `boundQ_nat_poly_iff`, `boundRPoly_natDegree`, `boundQPoly_natDegree`,
  `boundR_swap02`, `boundQ_swap02`, `sigmaRoot_swap02`, `tauRoot_swap02`, `inv_tauRoot_swap02`.
- Appendix B (L668–685, L703–708): `sum_last_eq_zero_of_lt`, `eqmotionphi_of_vertex_triples`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_14737

open scoped InnerProductSpace RealInnerProductSpace Interval ContDiff Topology

/-! ### Section 3 variational `N = 3` bridge -/

/-- For $N = 3$, there is a unique ordered triplet `triplet012` and
$\mathbf{J}_{12} = \mathbf{J}_{23} = \mathbf{J}_{31} = -\mathbf{J}_{13} = \boldsymbol{\phi}_{123}$
(`main.tex` L192). -/
theorem multiplierSum_fin3 {E : Type*} [AddCommGroup E] (phi : OrderedTriplet 3 → E) :
    multiplierSum phi 0 1 = phi triplet012 ∧
      multiplierSum phi 1 2 = phi triplet012 ∧
      multiplierSum phi 2 0 = phi triplet012 ∧
      multiplierSum phi 0 2 = -(phi triplet012) := by
  have h01 : multiplierSum phi 0 1 = phi triplet012 := by
    rw [multiplierSum_def, Fin.sum_univ_three]
    rw [signedMultiplier_self_outer, signedMultiplier_self_right,
      signedMultiplier_of_lt_lt phi (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < 2)]
    simp only [zero_add]
    exact congrArg phi (Subtype.ext triplet012_val.symm)
  have h12 : multiplierSum phi 1 2 = phi triplet012 := by
    rw [multiplierSum_def, Fin.sum_univ_three]
    rw [signedMultiplier_cycle phi 0 1 2, signedMultiplier_of_lt_lt phi (by decide) (by decide),
      signedMultiplier_self_outer, signedMultiplier_self_right]
    simp only [add_zero]
    exact congrArg phi (Subtype.ext triplet012_val.symm)
  have h20 : multiplierSum phi 2 0 = phi triplet012 := by
    rw [multiplierSum_def, Fin.sum_univ_three]
    rw [signedMultiplier_self_right, signedMultiplier_cycle phi 1 2 0,
      signedMultiplier_cycle phi 0 1 2, signedMultiplier_of_lt_lt phi (by decide) (by decide),
      signedMultiplier_self_outer]
    simp only [zero_add, add_zero]
    exact congrArg phi (Subtype.ext triplet012_val.symm)
  have h02 : multiplierSum phi 0 2 = -(phi triplet012) := by
    rw [multiplierSum_swap phi 2 0, h20]
  exact ⟨h01, h12, h20, h02⟩

/-- Three-body power-law pair potential
$v_{ij}(\mathbf{x}) = -\frac{M \mu_{ij}}{\|\mathbf{x}\|^n}$ (`main.tex` L196). -/
noncomputable def threeBodyPairPotential (n : ℝ) (m : Fin 3 → ℝ) (p : OrderedPair 3)
    (x : Space3) : ℝ :=
  -(Dynamics.totalMass m * pairReducedMass m p.1.1 p.1.2) / ‖x‖ ^ n

lemma threeBodyPairPotential_def (n : ℝ) (m : Fin 3 → ℝ) (p : OrderedPair 3) (x : Space3) :
    threeBodyPairPotential n m p x =
      -(Dynamics.totalMass m * pairReducedMass m p.1.1 p.1.2) / ‖x‖ ^ n := by rfl

private lemma sum_orderedPair3 (f : OrderedPair 3 → ℝ) :
    ∑ p : OrderedPair 3, f p = f pair01 + f pair12 + f pair02 := by
  have huniv : (Finset.univ : Finset (OrderedPair 3)) = {pair01, pair12, pair02} := by
    ext ⟨⟨i, j⟩, hij⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Subtype.ext_iff]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have h01_12 : pair01 ≠ pair12 := fun h ↦ by
    have := congrArg (fun p : OrderedPair 3 ↦ p.1) h; simp at this
  have h01_02 : pair01 ≠ pair02 := fun h ↦ by
    have := congrArg (fun p : OrderedPair 3 ↦ p.1) h; simp at this
  have h12_02 : pair12 ≠ pair02 := fun h ↦ by
    have := congrArg (fun p : OrderedPair 3 ↦ p.1) h; simp at this
  rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ring
  · simp [h12_02]
  · simp [h01_12, h01_02]

/-- Summing `threeBodyPairPotential` over `OrderedPair 3` along `threeBodyPairCoords` equals the
total three-body potential `-M μ₁₂/q₁₂ⁿ - M μ₂₃/q₂₃ⁿ - M μ₃₁/q₃₁ⁿ` (`main.tex` L196). -/
theorem sum_threeBodyPairPotential_threeBodyPairCoords (n : ℝ) (m : Fin 3 → ℝ)
    (q12 q23 q31 : Space3) :
    ∑ p : OrderedPair 3, threeBodyPairPotential n m p (threeBodyPairCoords q12 q23 q31 p) =
      -(Dynamics.totalMass m *
        (pairReducedMass m 0 1 / ‖q12‖ ^ n + pairReducedMass m 1 2 / ‖q23‖ ^ n +
          pairReducedMass m 2 0 / ‖q31‖ ^ n)) := by
  rw [sum_orderedPair3]
  simp only [threeBodyPairPotential_def, threeBodyPairCoords_pair01,
    threeBodyPairCoords_pair12, threeBodyPairCoords_pair02, pair01_val, pair12_val, pair02_val,
    norm_neg, pairReducedMass_comm m 0 2]
  ring

/-- On configuration-space positions with nonzero total mass, the sum of `threeBodyPairPotential`
over `pairFromPos r` equals `-Dynamics.powerLawPotential n m r`. -/
theorem sum_threeBodyPairPotential_eq_neg_powerLawPotential (n : ℝ) {m : Fin 3 → ℝ}
    (hm : Dynamics.totalMass m ≠ 0) (r : Fin 3 → Space3) :
    ∑ p : OrderedPair 3, threeBodyPairPotential n m p (pairFromPos r p) =
      -Dynamics.powerLawPotential n m r := by
  rw [sum_orderedPair3]
  simp only [threeBodyPairPotential_def, pairFromPos_apply, pair01_val, pair12_val, pair02_val]
  rw [← threeBodyPotential_eq_neg_powerLawPotential n hm r, pairReducedMass_comm m 0 2,
    norm_sub_rev (r 0) (r 2)]
  ring

private lemma symPairPotential_threeBodyPairPotential_eq {n : ℝ} {m : Fin 3 → ℝ}
    {i j : Fin 3} (hij : i ≠ j) :
    symPairPotential (threeBodyPairPotential n m) i j =
      fun x : Space3 ↦ -(Dynamics.totalMass m * pairReducedMass m i j) * (‖x‖ ^ 2) ^ (-n / 2) := by
  ext x
  have hrpow : (‖x‖ ^ 2) ^ (-n / 2) = (‖x‖ ^ n)⁻¹ := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg _),
      show ((2 : ℕ) : ℝ) * (-n / 2) = -n by ring, Real.rpow_neg (norm_nonneg _)]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [symPairPotential_of_lt _ hlt, threeBodyPairPotential_def, div_eq_mul_inv, hrpow]
  · rw [symPairPotential_of_gt _ hgt, threeBodyPairPotential_def, norm_neg,
      pairReducedMass_comm m j i, div_eq_mul_inv, hrpow]

private lemma toDual_symm_innerSL (x : Space3) :
    (InnerProductSpace.toDual ℝ Space3).symm (innerSL ℝ x) = x := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]

/-- Smoothness of `threeBodyPairPotential n m p` away from zero. -/
theorem contDiffAt_threeBodyPairPotential (n : ℝ) (m : Fin 3 → ℝ) (p : OrderedPair 3)
    {x : Space3} (hx : x ≠ 0) (k : WithTop ℕ∞) :
    ContDiffAt ℝ k (threeBodyPairPotential n m p) x := by
  have heq : threeBodyPairPotential n m p =
      fun y : Space3 ↦ -(Dynamics.totalMass m * pairReducedMass m p.1.1 p.1.2) *
        (‖y‖ ^ 2) ^ (-n / 2) := by
    ext y
    have hrpow : (‖y‖ ^ 2) ^ (-n / 2) = (‖y‖ ^ n)⁻¹ := by
      rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg _),
        show ((2 : ℕ) : ℝ) * (-n / 2) = -n by ring, Real.rpow_neg (norm_nonneg _)]
    rw [threeBodyPairPotential_def, hrpow, div_eq_mul_inv]
  rw [heq]
  have hsq : ContDiffAt ℝ k (fun y : Space3 ↦ ‖y‖ ^ 2) x :=
    (contDiff_norm_sq (𝕜 := ℝ) (E := Space3)).contDiffAt
  have hnz : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  exact contDiffAt_const.mul (hsq.rpow_const_of_ne hnz)

/-- Pairwise force $\nabla v_{ij}(\mathbf{x}) =
\frac{n M \mu_{ij}}{\|\mathbf{x}\|^{n+2}} \mathbf{x}$ for `threeBodyPairPotential` when
$i \ne j$ and $\mathbf{x} \ne 0$. -/
theorem symPairForce_threeBodyPairPotential (n : ℝ) (m : Fin 3 → ℝ) {i j : Fin 3} (hij : i ≠ j)
    {x : Space3} (hx : x ≠ 0) :
    symPairForce (threeBodyPairPotential n m) i j x =
      (n * Dynamics.totalMass m * pairReducedMass m i j / ‖x‖ ^ (n + 2)) • x := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnz : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm_pos.ne'
  have hsq : HasFDerivAt (fun y : Space3 ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hrpow : HasFDerivAt (fun y : Space3 ↦ (‖y‖ ^ 2) ^ (-n / 2))
      (((-n / 2) * (‖x‖ ^ 2) ^ (-n / 2 - 1)) • (2 • innerSL ℝ x)) x :=
    hsq.rpow_const (Or.inl hnz)
  have hpot := hrpow.const_mul (-(Dynamics.totalMass m * pairReducedMass m i j))
  rw [symPairForce_def, symPairPotential_threeBodyPairPotential_eq hij, hpot.fderiv]
  have hpow : (‖x‖ ^ 2) ^ (-n / 2 - 1) = (‖x‖ ^ (n + 2))⁻¹ := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hnorm_pos.le, ← Real.rpow_neg hnorm_pos.le]
    congr 1; ring
  rw [← Nat.cast_smul_eq_nsmul ℝ 2 (innerSL ℝ x), smul_smul, smul_smul, map_smul,
    toDual_symm_innerSL]
  congr 1
  rw [Nat.cast_ofNat, hpow]
  ring

/-- Explicit triplet residual $\mathbf{F}_{123}$ for `threeBodyPairPotential`. -/
theorem tripletForceResidual_threeBodyPairPotential (n : ℝ) {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k)
    {q12 q23 q31 : Space3} (hq12 : q12 ≠ 0) (hq23 : q23 ≠ 0) (hq31 : q31 ≠ 0) :
    tripletForceResidual m (threeBodyPairPotential n m) (threeBodyPairCoords q12 q23 q31)
        0 1 2 =
      (n * Dynamics.totalMass m) •
        ((1 / ‖q12‖ ^ (n + 2)) • q12 + (1 / ‖q23‖ ^ (n + 2)) • q23 +
          (1 / ‖q31‖ ^ (n + 2)) • q31) := by
  have hM : 0 < Dynamics.totalMass m := Dynamics.totalMass_pos (by decide) hm
  have h01 := ne_of_gt (pairReducedMass_pos hm hM 0 1)
  have h12 := ne_of_gt (pairReducedMass_pos hm hM 1 2)
  have h20 := ne_of_gt (pairReducedMass_pos hm hM 2 0)
  rw [tripletForceResidual_def, pairVec_threeBodyPairCoords_01, pairVec_threeBodyPairCoords_12,
    pairVec_threeBodyPairCoords_20,
    symPairForce_threeBodyPairPotential n m (by decide : (0 : Fin 3) ≠ 1) hq12,
    symPairForce_threeBodyPairPotential n m (by decide : (1 : Fin 3) ≠ 2) hq23,
    symPairForce_threeBodyPairPotential n m (by decide : (2 : Fin 3) ≠ 0) hq31]
  simp only [smul_smul, smul_add]
  congr 1
  · congr 1
    · congr 1; field_simp [h01]
    · congr 1; field_simp [h12]
  · congr 1; field_simp [h20]

/-- Identification of `multiplierSumFormula` for `threeBodyPairPotential` with `threeBodyPhi` on
all three cyclic pairs (`main.tex` L206). -/
theorem multiplierSumFormula_threeBodyPairPotential (n : ℝ) {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k)
    {q12 q23 q31 : Space3} (hq12 : q12 ≠ 0) (hq23 : q23 ≠ 0) (hq31 : q31 ≠ 0) :
    let q := threeBodyPairCoords q12 q23 q31
    multiplierSumFormula m (threeBodyPairPotential n m) q 0 1 = threeBodyPhi n m q12 q23 q31 ∧
      multiplierSumFormula m (threeBodyPairPotential n m) q 1 2 = threeBodyPhi n m q12 q23 q31 ∧
      multiplierSumFormula m (threeBodyPairPotential n m) q 2 0 = threeBodyPhi n m q12 q23 q31 ∧
      multiplierSumFormula m (threeBodyPairPotential n m) q 0 2 =
        -(threeBodyPhi n m q12 q23 q31) := by
  intro q
  have hM : Dynamics.totalMass m ≠ 0 := Dynamics.totalMass_ne_zero (by decide) hm
  have hfilt01 : Finset.univ.filter (fun k : Fin 3 ↦ k ≠ 0 ∧ k ≠ 1) = {2} := by
    ext k; fin_cases k <;> simp
  have hfilt12 : Finset.univ.filter (fun k : Fin 3 ↦ k ≠ 1 ∧ k ≠ 2) = {0} := by
    ext k; fin_cases k <;> simp
  have hfilt20 : Finset.univ.filter (fun k : Fin 3 ↦ k ≠ 2 ∧ k ≠ 0) = {1} := by
    ext k; fin_cases k <;> simp
  have h01 : multiplierSumFormula m (threeBodyPairPotential n m) q 0 1 =
      threeBodyPhi n m q12 q23 q31 := by
    rw [multiplierSumFormula_def, hfilt01, Finset.sum_singleton,
      tripletForceResidual_threeBodyPairPotential n hm hq12 hq23 hq31, smul_smul, smul_smul,
      threeBodyPhi_def, pairReducedMass_def]
    congr 1; field_simp [hM]
  have h12 : multiplierSumFormula m (threeBodyPairPotential n m) q 1 2 =
      threeBodyPhi n m q12 q23 q31 := by
    rw [multiplierSumFormula_def, hfilt12, Finset.sum_singleton, tripletForceResidual_cycle,
      tripletForceResidual_threeBodyPairPotential n hm hq12 hq23 hq31, smul_smul, smul_smul,
      threeBodyPhi_def, pairReducedMass_def]
    congr 1; field_simp [hM]
  have h20 : multiplierSumFormula m (threeBodyPairPotential n m) q 2 0 =
      threeBodyPhi n m q12 q23 q31 := by
    rw [multiplierSumFormula_def, hfilt20, Finset.sum_singleton, ← tripletForceResidual_cycle,
      tripletForceResidual_threeBodyPairPotential n hm hq12 hq23 hq31, smul_smul, smul_smul,
      threeBodyPhi_def, pairReducedMass_def]
    congr 1; field_simp [hM]
  have h02 : multiplierSumFormula m (threeBodyPairPotential n m) q 0 2 =
      -(threeBodyPhi n m q12 q23 q31) := by
    rw [multiplierSumFormula_swap, h20]
  exact ⟨h01, h12, h20, h02⟩

private lemma orderedPair3_cases (p : OrderedPair 3) :
    p = pair01 ∨ p = pair02 ∨ p = pair12 := by
  rcases p with ⟨⟨i, j⟩, hij⟩
  have hcases : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
  rcases hcases i with rfl | rfl | rfl <;> rcases hcases j with rfl | rfl | rfl
  · exact absurd hij (by decide)
  · exact Or.inl (Subtype.ext pair01_val.symm)
  · exact Or.inr (Or.inl (Subtype.ext pair02_val.symm))
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact Or.inr (Or.inr (Subtype.ext pair12_val.symm))
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)

private lemma isRealizable_threeBodyPairCoords_iff (q12 q23 q31 : Space3) :
    IsRealizable (threeBodyPairCoords q12 q23 q31) ↔ q12 + q23 + q31 = 0 := by
  rw [isRealizable_iff]
  constructor
  · intro h
    have h0 := h 0 1 2 (by decide) (by decide) (by decide)
    rwa [pairVec_threeBodyPairCoords_01, pairVec_threeBodyPairCoords_12,
      pairVec_threeBodyPairCoords_20] at h0
  · intro htri i j k hij hjk hik
    have hneg : -q12 + -q23 + -q31 = 0 := by rw [← neg_zero, ← htri]; abel
    have hcases : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
    rcases hcases i with rfl | rfl | rfl <;>
      rcases hcases j with rfl | rfl | rfl <;>
      rcases hcases k with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hij
      | exact absurd rfl hjk
      | exact absurd rfl hik
      | (rw [pairVec_threeBodyPairCoords_01, pairVec_threeBodyPairCoords_12,
          pairVec_threeBodyPairCoords_20]; exact htri)
      | (rw [pairVec_threeBodyPairCoords_01, pairVec_threeBodyPairCoords_12,
          pairVec_threeBodyPairCoords_20, ← htri]; abel)
      | (rw [pairVec_threeBodyPairCoords_02, pairVec_threeBodyPairCoords_21,
          pairVec_threeBodyPairCoords_10, ← hneg]; abel)

private lemma deriv_deriv_neg {f : ℝ → Space3} (t : ℝ) :
    deriv (deriv (fun s ↦ -f s)) t = -deriv (deriv f) t := by
  have h1 : deriv (fun s ↦ -f s) = fun s ↦ -deriv f s := by funext s; exact deriv.neg
  rw [h1]
  exact deriv.neg (f := deriv f) (x := t)

private lemma differentiableAt_threeBodyPairCoords {q12 q23 q31 : ℝ → Space3} {t : ℝ}
    (h12 : DifferentiableAt ℝ q12 t) (h23 : DifferentiableAt ℝ q23 t)
    (h31 : DifferentiableAt ℝ q31 t) (p : OrderedPair 3) :
    DifferentiableAt ℝ (fun s ↦ threeBodyPairCoords (q12 s) (q23 s) (q31 s) p) t := by
  rcases orderedPair3_cases p with rfl | rfl | rfl
  · simp_rw [threeBodyPairCoords_pair01]; exact h12
  · simp_rw [threeBodyPairCoords_pair02]; exact h31.neg
  · simp_rw [threeBodyPairCoords_pair12]; exact h23

private lemma differentiableAt_deriv_threeBodyPairCoords {q12 q23 q31 : ℝ → Space3} {t : ℝ}
    (h12 : DifferentiableAt ℝ (deriv q12) t) (h23 : DifferentiableAt ℝ (deriv q23) t)
    (h31 : DifferentiableAt ℝ (deriv q31) t) (p : OrderedPair 3) :
    DifferentiableAt ℝ (deriv (fun s ↦ threeBodyPairCoords (q12 s) (q23 s) (q31 s) p)) t := by
  rcases orderedPair3_cases p with rfl | rfl | rfl
  · simp_rw [threeBodyPairCoords_pair01]; exact h12
  · simp_rw [threeBodyPairCoords_pair02]
    have h1 : deriv (fun s ↦ -q31 s) = fun s ↦ -deriv q31 s := by funext s; exact deriv.neg
    rw [h1]
    exact h31.neg
  · simp_rw [threeBodyPairCoords_pair12]; exact h23

private lemma deriv_deriv_pairVec_threeBodyPairCoords {q12 q23 q31 : ℝ → Space3} (i j : Fin 3)
    (t : ℝ) :
    deriv (deriv (fun s ↦ pairVec (threeBodyPairCoords (q12 s) (q23 s) (q31 s)) i j)) t =
      if i = j then 0
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then
        if i = 0 then deriv (deriv q12) t else if i = 1 then deriv (deriv q23) t
        else deriv (deriv q31) t
      else
        if i = 1 then -deriv (deriv q12) t else if i = 2 then -deriv (deriv q23) t
        else -deriv (deriv q31) t := by
  have hcases : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
  rcases hcases i with rfl | rfl | rfl <;> rcases hcases j with rfl | rfl | rfl
  · simp_rw [pairVec_self]; simp
  · simp_rw [pairVec_threeBodyPairCoords_01]; norm_num
  · simp_rw [pairVec_threeBodyPairCoords_02]; norm_num
  · simp_rw [pairVec_threeBodyPairCoords_10]; norm_num
  · simp_rw [pairVec_self]; simp
  · simp_rw [pairVec_threeBodyPairCoords_12]; norm_num
  · simp_rw [pairVec_threeBodyPairCoords_20]; norm_num
  · simp_rw [pairVec_threeBodyPairCoords_21]; norm_num
  · simp_rw [pairVec_self]; simp

private lemma tripletSum_zero_on_open {q12 q23 q31 : ℝ → Space3} {I : Set ℝ} (hI : IsOpen I)
    (hd12 : ∀ s ∈ I, DifferentiableAt ℝ q12 s) (hd23 : ∀ s ∈ I, DifferentiableAt ℝ q23 s)
    (hd31 : ∀ s ∈ I, DifferentiableAt ℝ q31 s)
    (htri : ∀ s ∈ I, q12 s + q23 s + q31 s = 0) {t : ℝ} (ht : t ∈ I)
    (hdd12 : DifferentiableAt ℝ (deriv q12) t) (hdd23 : DifferentiableAt ℝ (deriv q23) t)
    (hdd31 : DifferentiableAt ℝ (deriv q31) t) :
    deriv (deriv q12) t + deriv (deriv q23) t + deriv (deriv q31) t = 0 := by
  have hev_d : (fun s ↦ deriv q12 s + deriv q23 s + deriv q31 s) =ᶠ[𝓝 t]
      fun _ ↦ (0 : Space3) := by
    filter_upwards [hI.mem_nhds ht] with s hs
    have h0 : (fun u ↦ q12 u + q23 u + q31 u) =ᶠ[𝓝 s] fun _ ↦ (0 : Space3) := by
      filter_upwards [hI.mem_nhds hs] with u hu; exact htri u hu
    have hd : deriv (fun u ↦ q12 u + q23 u + q31 u) s =
        deriv q12 s + deriv q23 s + deriv q31 s :=
      (((hd12 s hs).hasDerivAt.add (hd23 s hs).hasDerivAt).add (hd31 s hs).hasDerivAt).deriv
    rw [← hd, h0.deriv_eq, deriv_const]
  have hd2 : HasDerivAt (fun s ↦ deriv q12 s + deriv q23 s + deriv q31 s)
      (deriv (deriv q12) t + deriv (deriv q23) t + deriv (deriv q31) t) t :=
    (hdd12.hasDerivAt.add hdd23.hasDerivAt).add hdd31.hasDerivAt
  exact hd2.unique ((hasDerivAt_const t (0 : Space3)).congr_of_eventuallyEq hev_d)

private lemma tripletAccel_threeBody_eq_zero {m : Fin 3 → ℝ} {q12 q23 q31 : ℝ → Space3}
    {I : Set ℝ} (hI : IsOpen I)
    (hd12 : ∀ s ∈ I, DifferentiableAt ℝ q12 s) (hd23 : ∀ s ∈ I, DifferentiableAt ℝ q23 s)
    (hd31 : ∀ s ∈ I, DifferentiableAt ℝ q31 s)
    (htri : ∀ s ∈ I, q12 s + q23 s + q31 s = 0) {t : ℝ} (ht : t ∈ I)
    (hdd12 : DifferentiableAt ℝ (deriv q12) t) (hdd23 : DifferentiableAt ℝ (deriv q23) t)
    (hdd31 : DifferentiableAt ℝ (deriv q31) t) (p : OrderedPair 3) :
    ∑ n ∈ Finset.univ.filter (fun n : Fin 3 ↦ n ≠ p.1.1 ∧ n ≠ p.1.2),
      tripletReducedMass m p.1.1 p.1.2 n •
        (deriv (deriv (fun s ↦ pairVec (threeBodyPairCoords (q12 s) (q23 s) (q31 s))
          p.1.1 p.1.2)) t +
         deriv (deriv (fun s ↦ pairVec (threeBodyPairCoords (q12 s) (q23 s) (q31 s))
          p.1.2 n)) t +
         deriv (deriv (fun s ↦ pairVec (threeBodyPairCoords (q12 s) (q23 s) (q31 s))
          n p.1.1)) t) = 0 := by
  have hsum0 := tripletSum_zero_on_open hI hd12 hd23 hd31 htri ht hdd12 hdd23 hdd31
  rcases orderedPair3_cases p with rfl | rfl | rfl
  · rw [pair01_val]
    dsimp only
    have hfilt : Finset.univ.filter (fun n : Fin 3 ↦ n ≠ 0 ∧ n ≠ 1) = {2} := by
      ext k; fin_cases k <;> simp
    rw [hfilt, Finset.sum_singleton]
    simp only [deriv_deriv_pairVec_threeBodyPairCoords, Fin.isValue]
    norm_num
    rw [← smul_add, ← smul_add, hsum0, smul_zero]
  · rw [pair02_val]
    dsimp only
    have hfilt : Finset.univ.filter (fun n : Fin 3 ↦ n ≠ 0 ∧ n ≠ 2) = {1} := by
      ext k; fin_cases k <;> simp
    rw [hfilt, Finset.sum_singleton]
    simp only [deriv_deriv_pairVec_threeBodyPairCoords, Fin.isValue]
    norm_num
    have hneg : -(tripletReducedMass m 0 2 1 • deriv (deriv q31) t) +
        -(tripletReducedMass m 0 2 1 • deriv (deriv q23) t) +
        -(tripletReducedMass m 0 2 1 • deriv (deriv q12) t) =
        -(tripletReducedMass m 0 2 1 •
          (deriv (deriv q12) t + deriv (deriv q23) t + deriv (deriv q31) t)) := by
      rw [smul_add, smul_add]; abel
    rw [hneg, hsum0, smul_zero, neg_zero]
  · rw [pair12_val]
    dsimp only
    have hfilt : Finset.univ.filter (fun n : Fin 3 ↦ n ≠ 1 ∧ n ≠ 2) = {0} := by
      ext k; fin_cases k <;> simp
    rw [hfilt, Finset.sum_singleton]
    simp only [deriv_deriv_pairVec_threeBodyPairCoords, Fin.isValue]
    norm_num
    have hcyc : tripletReducedMass m 1 2 0 • deriv (deriv q23) t +
        tripletReducedMass m 1 2 0 • deriv (deriv q31) t +
        tripletReducedMass m 1 2 0 • deriv (deriv q12) t =
        tripletReducedMass m 1 2 0 •
          (deriv (deriv q12) t + deriv (deriv q23) t + deriv (deriv q31) t) := by
      rw [smul_add, smul_add]; abel
    rw [hcyc, hsum0, smul_zero]

/-- **Section 3 variational-to-ODE bridge (`main.tex` L192–208)**: for positive masses on an open
set `I`, along any `PairState 3 Space3` curve with nonzero separations
`(R, threeBodyPairCoords q12 q23 q31, const φ)`, `IsPairEulerLagrangeOn` for
`threeBodyPairPotential n m` is equivalent to `R'' = 0`, identification `φ = threeBodyPhi`, and
`IsThreeBodyPairSolution n m q12 q23 q31 I`. -/
theorem isPairEulerLagrangeOn_threeBodyPairPotential_iff (n : ℝ) {m : Fin 3 → ℝ}
    (hm : ∀ k, 0 < m k) (R q12 q23 q31 φ : ℝ → Space3) {I : Set ℝ} (hI : IsOpen I)
    (hne : ∀ t ∈ I, q12 t ≠ 0 ∧ q23 t ≠ 0 ∧ q31 t ≠ 0) :
    let z : ℝ → PairState 3 Space3 :=
      fun t ↦ ((R t, threeBodyPairCoords (q12 t) (q23 t) (q31 t)), fun _ ↦ φ t)
    IsPairEulerLagrangeOn m (threeBodyPairPotential n m) z I ↔
      (∀ t ∈ I, DifferentiableAt ℝ R t ∧ HasDerivAt (deriv R) 0 t) ∧
      (∀ t ∈ I, φ t = threeBodyPhi n m (q12 t) (q23 t) (q31 t)) ∧
      IsThreeBodyPairSolution n m q12 q23 q31 I := by
  intro z
  have hM_pos : 0 < Dynamics.totalMass m := Dynamics.totalMass_pos (by decide) hm
  have hM : Dynamics.totalMass m ≠ 0 := hM_pos.ne'
  have hμ01 : pairReducedMass m 0 1 ≠ 0 := (pairReducedMass_pos hm hM_pos 0 1).ne'
  have hμ12 : pairReducedMass m 1 2 ≠ 0 := (pairReducedMass_pos hm hM_pos 1 2).ne'
  have hμ20 : pairReducedMass m 2 0 ≠ 0 := (pairReducedMass_pos hm hM_pos 2 0).ne'
  constructor
  · intro hEL
    rw [isPairEulerLagrangeOn_iff] at hEL
    have hR : ∀ t ∈ I, DifferentiableAt ℝ R t ∧ HasDerivAt (deriv R) 0 t := by
      intro t ht
      obtain ⟨hR1, hR2, hR0, _, _⟩ := hEL t ht
      have hdd0 : deriv (deriv R) t = 0 := (smul_eq_zero.mp hR0).resolve_left hM
      exact ⟨hR1, hdd0 ▸ hR2.hasDerivAt⟩
    have hd12 : ∀ s ∈ I, DifferentiableAt ℝ q12 s := fun s hs ↦ by
      simpa [z] using ((hEL s hs).2.2.2.1 pair01).1
    have hd23 : ∀ s ∈ I, DifferentiableAt ℝ q23 s := fun s hs ↦ by
      simpa [z] using ((hEL s hs).2.2.2.1 pair12).1
    have hd31 : ∀ s ∈ I, DifferentiableAt ℝ q31 s := fun s hs ↦ by
      have hneg := ((hEL s hs).2.2.2.1 pair02).1
      simpa [z] using hneg.neg
    have htri : ∀ s ∈ I, q12 s + q23 s + q31 s = 0 := fun s hs ↦
      (isRealizable_threeBodyPairCoords_iff _ _ _).mp (hEL s hs).2.2.2.2
    have hφ_eq : ∀ t ∈ I, φ t = threeBodyPhi n m (q12 t) (q23 t) (q31 t) := by
      intro t ht
      obtain ⟨_, _, _, hqp, _⟩ := hEL t ht
      obtain ⟨hq12_ne, hq23_ne, hq31_ne⟩ := hne t ht
      have hdd12 : DifferentiableAt ℝ (deriv q12) t := by
        simpa [z] using (hqp pair01).2.1
      have hdd23 : DifferentiableAt ℝ (deriv q23) t := by
        simpa [z] using (hqp pair12).2.1
      have hdd31 : DifferentiableAt ℝ (deriv q31) t := by
        have hneg := (hqp pair02).2.1
        have heq : deriv q31 = fun s ↦ -deriv (fun u ↦
            threeBodyPairCoords (q12 u) (q23 u) (q31 u) pair02) s := by
          funext s
          simp only [threeBodyPairCoords_pair02]
          rw [show deriv (fun u ↦ -q31 u) s = -deriv q31 s from deriv.neg, neg_neg]
        rw [heq]
        exact hneg.neg
      have htri_zero : ∀ p : OrderedPair 3,
          ∑ k ∈ Finset.univ.filter (fun k : Fin 3 ↦ k ≠ p.1.1 ∧ k ≠ p.1.2),
            tripletReducedMass m p.1.1 p.1.2 k •
              (deriv (deriv (fun s ↦ pairVec (z s).1.2 p.1.1 p.1.2)) t +
               deriv (deriv (fun s ↦ pairVec (z s).1.2 p.1.2 k)) t +
               deriv (deriv (fun s ↦ pairVec (z s).1.2 k p.1.1)) t) = 0 :=
        tripletAccel_threeBody_eq_zero hI hd12 hd23 hd31 htri ht hdd12 hdd23 hdd31
      have hode : ∀ p : OrderedPair 3,
          pairReducedMass m p.1.1 p.1.2 • deriv (deriv (fun s ↦ (z s).1.2 p)) t +
            symPairForce (threeBodyPairPotential n m) p.1.1 p.1.2 ((z t).1.2 p) -
            multiplierSum (z t).2 p.1.1 p.1.2 = 0 := fun p ↦ by
        have hp := (hqp p).2.2
        rwa [htri_zero p, sub_zero] at hp
      have hdd_t : ∀ i j k : Fin 3,
          deriv (deriv (fun s ↦ pairVec (z s).1.2 i j)) t +
            deriv (deriv (fun s ↦ pairVec (z s).1.2 j k)) t +
            deriv (deriv (fun s ↦ pairVec (z s).1.2 k i)) t = 0 := by
        intro i j k
        have hsum0 := tripletSum_zero_on_open hI hd12 hd23 hd31 htri ht hdd12 hdd23 hdd31
        have hq12_eq : deriv (deriv q12) t = -deriv (deriv q23) t - deriv (deriv q31) t := by
          rw [← add_zero (-deriv (deriv q23) t - deriv (deriv q31) t), ← hsum0]; abel
        have hcases : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
        simp only [z, deriv_deriv_pairVec_threeBodyPairCoords]
        rcases hcases i with rfl | rfl | rfl <;>
          rcases hcases j with rfl | rfl | rfl <;>
          rcases hcases k with rfl | rfl | rfl <;>
          norm_num <;> rw [hq12_eq] <;> abel
      have hJ : multiplierSum (z t).2 0 1 =
          multiplierSumFormula m (threeBodyPairPotential n m) (z t).1.2 0 1 := by
        refine eq_multiplierSumFormula_of_relations hm (multiplierSum (z t).2)
          (multiplierSum_swap (z t).2) (sum_multiplierSum_eq_zero (z t).2) ?_ 0 1
        intro a b c _ _
        have hiso (x y : Fin 3) : (pairReducedMass m x y)⁻¹ • multiplierSum (z t).2 x y =
            deriv (deriv (fun s ↦ pairVec (z s).1.2 x y)) t +
              (pairReducedMass m x y)⁻¹ •
                symPairForce (threeBodyPairPotential n m) x y (pairVec (z t).1.2 x y) := by
          have hμ := ne_of_gt (pairReducedMass_pos hm hM_pos x y)
          have hpair : pairReducedMass m x y • deriv (deriv (fun s ↦ pairVec (z s).1.2 x y)) t +
              symPairForce (threeBodyPairPotential n m) x y (pairVec (z t).1.2 x y) -
              multiplierSum (z t).2 x y = 0 := by
            rcases lt_trichotomy x y with hxy | rfl | hyx
            · have hp := hode ⟨(x, y), hxy⟩
              simpa [z, pairVec_of_lt _ hxy] using hp
            · rw [pairVec_self, symPairForce_self, multiplierSum_self]
              simp
            · have hp := hode ⟨(y, x), hyx⟩
              dsimp only at hp
              have hderiv_swap :
                  deriv (deriv (fun s ↦ pairVec (z s).1.2 x y)) t =
                    -deriv (deriv (fun s ↦ (z s).1.2 ⟨(y, x), hyx⟩)) t := by
                have heq : (fun s ↦ pairVec (z s).1.2 x y) =
                    fun s ↦ -(z s).1.2 ⟨(y, x), hyx⟩ := by
                  funext s; exact pairVec_of_gt _ hyx
                rw [heq, deriv_deriv_neg]
              rw [pairReducedMass_comm m x y, hderiv_swap, pairVec_of_gt _ hyx,
                symPairForce_swap, multiplierSum_swap (z t).2 y x, smul_neg]
              have hneg :
                  -(pairReducedMass m y x •
                      deriv (deriv fun s ↦ (z s).1.2 ⟨(y, x), hyx⟩) t) +
                      -symPairForce (threeBodyPairPotential n m) y x
                        ((z t).1.2 ⟨(y, x), hyx⟩) -
                      -multiplierSum (z t).2 y x =
                    -(pairReducedMass m y x •
                        deriv (deriv fun s ↦ (z s).1.2 ⟨(y, x), hyx⟩) t +
                      symPairForce (threeBodyPairPotential n m) y x
                        ((z t).1.2 ⟨(y, x), hyx⟩) -
                      multiplierSum (z t).2 y x) := by abel
              rw [hneg, hp, neg_zero]
          have hs := congrArg (fun w : Space3 ↦ (pairReducedMass m x y)⁻¹ • w) hpair
          rw [smul_zero, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hμ, one_smul] at hs
          exact (sub_eq_zero.mp hs).symm
        rw [← sub_eq_zero, hiso a b, hiso b c, hiso c a, tripletForceResidual_def]
        conv_rhs => rw [← hdd_t a b c]
        abel
      have hL := (multiplierSum_fin3 (z t).2).1
      have hR := (multiplierSumFormula_threeBodyPairPotential n hm hq12_ne hq23_ne hq31_ne).1
      dsimp only [z] at hL hR hJ
      rw [hL, hR] at hJ
      exact hJ
    refine ⟨hR, hφ_eq, ?_⟩
    rw [isThreeBodyPairSolution_iff]
    intro t ht
    obtain ⟨hq12_ne, hq23_ne, hq31_ne⟩ := hne t ht
    obtain ⟨_, _, _, hqp, _⟩ := hEL t ht
    have hdd12 : DifferentiableAt ℝ (deriv q12) t := by simpa [z] using (hqp pair01).2.1
    have hdd23 : DifferentiableAt ℝ (deriv q23) t := by simpa [z] using (hqp pair12).2.1
    have hdd31 : DifferentiableAt ℝ (deriv q31) t := by
      have hneg := (hqp pair02).2.1
      have heq : deriv q31 = fun s ↦ -deriv (fun u ↦
          threeBodyPairCoords (q12 u) (q23 u) (q31 u) pair02) s := by
        funext s; simp only [threeBodyPairCoords_pair02]
        rw [show deriv (fun u ↦ -q31 u) s = -deriv q31 s from deriv.neg, neg_neg]
      rw [heq]
      exact hneg.neg
    have htri0 := tripletAccel_threeBody_eq_zero (m := m) hI hd12 hd23 hd31 htri ht
      hdd12 hdd23 hdd31
    have hmf := multiplierSum_fin3 (z t).2
    have hφ := hφ_eq t ht
    have hode_of : ∀ p : OrderedPair 3,
        pairReducedMass m p.1.1 p.1.2 • deriv (deriv (fun s ↦ (z s).1.2 p)) t +
          symPairForce (threeBodyPairPotential n m) p.1.1 p.1.2 ((z t).1.2 p) -
          multiplierSum (z t).2 p.1.1 p.1.2 = 0 := fun p ↦ by
      have hp := (hqp p).2.2; rwa [htri0 p, sub_zero] at hp
    have heq12 : HasDerivAt (deriv q12)
        (-(n * Dynamics.totalMass m / ‖q12 t‖ ^ (n + 2)) • q12 t +
          (pairReducedMass m 0 1)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t)) t := by
      have hp := hode_of pair01
      simp only [z, threeBodyPairCoords_pair01, pair01_val] at hp
      rw [symPairForce_threeBodyPairPotential n m (by decide : (0 : Fin 3) ≠ 1) hq12_ne,
        hmf.1] at hp
      dsimp only [z] at hp
      rw [hφ] at hp
      have hsc := congrArg (fun w : Space3 ↦ (pairReducedMass m 0 1)⁻¹ • w) hp
      rw [smul_zero, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hμ01, one_smul,
        smul_smul] at hsc
      have hc : (pairReducedMass m 0 1)⁻¹ *
          (n * Dynamics.totalMass m * pairReducedMass m 0 1 / ‖q12 t‖ ^ (n + 2)) =
          n * Dynamics.totalMass m / ‖q12 t‖ ^ (n + 2) := by
        field_simp [hμ01]
      rw [hc] at hsc
      have hdd : deriv (deriv q12) t =
          -(n * Dynamics.totalMass m / ‖q12 t‖ ^ (n + 2)) • q12 t +
            (pairReducedMass m 0 1)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t) := by
        rw [← sub_eq_zero, ← hsc]; module
      exact hdd ▸ hdd12.hasDerivAt
    have heq23 : HasDerivAt (deriv q23)
        (-(n * Dynamics.totalMass m / ‖q23 t‖ ^ (n + 2)) • q23 t +
          (pairReducedMass m 1 2)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t)) t := by
      have hp := hode_of pair12
      simp only [z, threeBodyPairCoords_pair12, pair12_val] at hp
      rw [symPairForce_threeBodyPairPotential n m (by decide : (1 : Fin 3) ≠ 2) hq23_ne,
        hmf.2.1] at hp
      dsimp only [z] at hp
      rw [hφ] at hp
      have hsc := congrArg (fun w : Space3 ↦ (pairReducedMass m 1 2)⁻¹ • w) hp
      rw [smul_zero, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hμ12, one_smul,
        smul_smul] at hsc
      have hc : (pairReducedMass m 1 2)⁻¹ *
          (n * Dynamics.totalMass m * pairReducedMass m 1 2 / ‖q23 t‖ ^ (n + 2)) =
          n * Dynamics.totalMass m / ‖q23 t‖ ^ (n + 2) := by
        field_simp [hμ12]
      rw [hc] at hsc
      have hdd : deriv (deriv q23) t =
          -(n * Dynamics.totalMass m / ‖q23 t‖ ^ (n + 2)) • q23 t +
            (pairReducedMass m 1 2)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t) := by
        rw [← sub_eq_zero, ← hsc]; module
      exact hdd ▸ hdd23.hasDerivAt
    have heq31 : HasDerivAt (deriv q31)
        (-(n * Dynamics.totalMass m / ‖q31 t‖ ^ (n + 2)) • q31 t +
          (pairReducedMass m 2 0)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t)) t := by
      have hp := hode_of pair02
      simp only [z, threeBodyPairCoords_pair02, pair02_val] at hp
      rw [deriv_deriv_neg, symPairForce_threeBodyPairPotential n m (by decide : (0 : Fin 3) ≠ 2)
        (neg_ne_zero.mpr hq31_ne), norm_neg, pairReducedMass_comm m 0 2, hmf.2.2.2] at hp
      dsimp only [z] at hp
      rw [hφ] at hp
      have hsc := congrArg (fun w : Space3 ↦ (pairReducedMass m 2 0)⁻¹ • w) hp
      simp only [smul_zero, smul_sub, smul_add, smul_neg, smul_smul,
        inv_mul_cancel₀ hμ20, one_smul] at hsc
      have hc : (pairReducedMass m 2 0)⁻¹ *
          (n * Dynamics.totalMass m * pairReducedMass m 2 0 / ‖q31 t‖ ^ (n + 2)) =
          n * Dynamics.totalMass m / ‖q31 t‖ ^ (n + 2) := by
        field_simp [hμ20]
      rw [hc] at hsc
      have hdd : deriv (deriv q31) t =
          -(n * Dynamics.totalMass m / ‖q31 t‖ ^ (n + 2)) • q31 t +
            (pairReducedMass m 2 0)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t) := by
        rw [← sub_eq_zero, ← neg_eq_zero.mpr hsc]; module
      exact hdd ▸ hdd31.hasDerivAt
    exact ⟨hq12_ne, hq23_ne, hq31_ne, htri t ht, hd12 t ht, hd23 t ht, hd31 t ht,
      heq12, heq23, heq31⟩
  · rintro ⟨hR, hφ_eq, hsol⟩
    rw [isThreeBodyPairSolution_iff] at hsol
    rw [isPairEulerLagrangeOn_iff]
    intro t ht
    obtain ⟨hq12_ne, hq23_ne, hq31_ne, htri, hd12, hd23, hd31, hode12, hode23, hode31⟩ :=
      hsol t ht
    have hd12' : ∀ s ∈ I, DifferentiableAt ℝ q12 s := fun s hs ↦ (hsol s hs).2.2.2.2.1
    have hd23' : ∀ s ∈ I, DifferentiableAt ℝ q23 s := fun s hs ↦ (hsol s hs).2.2.2.2.2.1
    have hd31' : ∀ s ∈ I, DifferentiableAt ℝ q31 s := fun s hs ↦ (hsol s hs).2.2.2.2.2.2.1
    have htri' : ∀ s ∈ I, q12 s + q23 s + q31 s = 0 := fun s hs ↦ (hsol s hs).2.2.2.1
    have htri0 := tripletAccel_threeBody_eq_zero (m := m) hI hd12' hd23' hd31' htri' ht
      hode12.differentiableAt hode23.differentiableAt hode31.differentiableAt
    obtain ⟨hR1, hR2⟩ := hR t ht
    refine ⟨hR1, hR2.differentiableAt, ?_, fun p ↦ ?_,
      (isRealizable_threeBodyPairCoords_iff _ _ _).mpr htri⟩
    · rw [hR2.deriv, smul_zero]
    · refine ⟨differentiableAt_threeBodyPairCoords hd12 hd23 hd31 p,
        differentiableAt_deriv_threeBodyPairCoords hode12.differentiableAt
          hode23.differentiableAt hode31.differentiableAt p, ?_⟩
      change pairReducedMass m p.1.1 p.1.2 •
          deriv (deriv (fun s ↦ threeBodyPairCoords (q12 s) (q23 s) (q31 s) p)) t -
          ∑ k ∈ Finset.univ.filter (fun k : Fin 3 ↦ k ≠ p.1.1 ∧ k ≠ p.1.2),
            tripletReducedMass m p.1.1 p.1.2 k •
              (deriv (deriv (fun s ↦ pairVec (threeBodyPairCoords (q12 s) (q23 s) (q31 s))
                p.1.1 p.1.2)) t +
               deriv (deriv (fun s ↦ pairVec (threeBodyPairCoords (q12 s) (q23 s) (q31 s))
                p.1.2 k)) t +
               deriv (deriv (fun s ↦ pairVec (threeBodyPairCoords (q12 s) (q23 s) (q31 s))
                k p.1.1)) t) +
          symPairForce (threeBodyPairPotential n m) p.1.1 p.1.2
            (threeBodyPairCoords (q12 t) (q23 t) (q31 t) p) -
          multiplierSum (z t).2 p.1.1 p.1.2 = 0
      rw [htri0 p, sub_zero]
      have hmf := multiplierSum_fin3 (z t).2
      have hφ := hφ_eq t ht
      rcases orderedPair3_cases p with rfl | rfl | rfl
      · simp_rw [threeBodyPairCoords_pair01]
        rw [pair01_val]
        dsimp only
        rw [show deriv (deriv q12) t = _ from hode12.deriv,
          symPairForce_threeBodyPairPotential n m (by decide : (0 : Fin 3) ≠ 1) hq12_ne,
          hmf.1]
        dsimp only [z]
        rw [hφ, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hμ01, one_smul]
        have hc : pairReducedMass m 0 1 * -(n * Dynamics.totalMass m / ‖q12 t‖ ^ (n + 2)) =
            -(n * Dynamics.totalMass m * pairReducedMass m 0 1 / ‖q12 t‖ ^ (n + 2)) := by
          ring
        rw [hc]
        module
      · simp_rw [threeBodyPairCoords_pair02]
        rw [pair02_val]
        dsimp only
        rw [deriv_deriv_neg, show deriv (deriv q31) t = _ from hode31.deriv,
          symPairForce_threeBodyPairPotential n m (by decide : (0 : Fin 3) ≠ 2)
            (neg_ne_zero.mpr hq31_ne),
          norm_neg, pairReducedMass_comm m 0 2, hmf.2.2.2]
        dsimp only [z]
        rw [hφ, smul_neg, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hμ20, one_smul]
        have hc : pairReducedMass m 2 0 * -(n * Dynamics.totalMass m / ‖q31 t‖ ^ (n + 2)) =
            -(n * Dynamics.totalMass m * pairReducedMass m 2 0 / ‖q31 t‖ ^ (n + 2)) := by
          ring
        rw [hc]
        module
      · simp_rw [threeBodyPairCoords_pair12]
        rw [pair12_val]
        dsimp only
        rw [show deriv (deriv q23) t = _ from hode23.deriv,
          symPairForce_threeBodyPairPotential n m (by decide : (1 : Fin 3) ≠ 2) hq23_ne,
          hmf.2.1]
        dsimp only [z]
        rw [hφ, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hμ12, one_smul]
        have hc : pairReducedMass m 1 2 * -(n * Dynamics.totalMass m / ‖q23 t‖ ^ (n + 2)) =
            -(n * Dynamics.totalMass m * pairReducedMass m 1 2 / ‖q23 t‖ ^ (n + 2)) := by
          ring
        rw [hc]
        module

/-- **Hamilton's principle to three-body pair ODE bridge (`main.tex` L192–208)**: for `2 ≤ k ≤ ∞`
and a $C^k$ pair-space curve `((R t, threeBodyPairCoords q12 t q23 t q31 t), const φ)` on
`[[a, b]]` with nonzero separations, stationarity of the pair-space action `pairLagrangian` for
`threeBodyPairPotential n m` is equivalent to `R'' = 0`, `φ = threeBodyPhi`, and
`IsThreeBodyPairSolution n m q12 q23 q31 (uIoo a b)`. -/
theorem isActionStationary_threeBodyPairPotential_iff {k : WithTop ℕ∞} (hk : 2 ≤ k) (hk' : k ≤ ∞)
    (n : ℝ) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) (R q12 q23 q31 φ : ℝ → Space3) {a b : ℝ}
    (hz : ∀ t ∈ [[a, b]], ContDiffAt ℝ k
      (fun s : ℝ ↦
        ((R s, threeBodyPairCoords (q12 s) (q23 s) (q31 s)), fun _ : OrderedTriplet 3 ↦ φ s)) t)
    (hne : ∀ t ∈ [[a, b]], q12 t ≠ 0 ∧ q23 t ≠ 0 ∧ q31 t ≠ 0) :
    let z : ℝ → PairState 3 Space3 :=
      fun s ↦
        ((R s, threeBodyPairCoords (q12 s) (q23 s) (q31 s)), fun _ : OrderedTriplet 3 ↦ φ s)
    TauCeti.IsActionStationary k
        (fun t (p : PairState 3 Space3 × PairState 3 Space3) ↦
          pairLagrangian m (threeBodyPairPotential n m) t p.1 p.2) z a b ↔
      (∀ t ∈ Set.uIoo a b, DifferentiableAt ℝ R t ∧ HasDerivAt (deriv R) 0 t) ∧
      (∀ t ∈ Set.uIoo a b, φ t = threeBodyPhi n m (q12 t) (q23 t) (q31 t)) ∧
      IsThreeBodyPairSolution n m q12 q23 q31 (Set.uIoo a b) := by
  intro z
  have hv : ∀ t ∈ [[a, b]], ∀ p : OrderedPair 3,
      ContDiffAt ℝ 2 (threeBodyPairPotential n m p) ((z t).1.2 p) := by
    intro t ht p
    obtain ⟨h12, h23, h31⟩ := hne t ht
    refine contDiffAt_threeBodyPairPotential n m p ?_ 2
    rcases orderedPair3_cases p with rfl | rfl | rfl
    · dsimp only [z]; rwa [threeBodyPairCoords_pair01]
    · dsimp only [z]; rw [threeBodyPairCoords_pair02]; exact neg_ne_zero.mpr h31
    · dsimp only [z]; rwa [threeBodyPairCoords_pair12]
  rw [isActionStationary_pairLagrangian_iff hk hk' m (threeBodyPairPotential n m) hz hv]
  exact isPairEulerLagrangeOn_threeBodyPairPotential_iff n hm R q12 q23 q31 φ isOpen_Ioo
    fun t ht ↦ hne t (Set.uIoo_subset_uIcc_self ht)

/-! ### Newtonian ($n = 1$) configuration-space equivalence -/

/-- **Newtonian ($n = 1$) equivalence (`main.tex` L198)**: on an open set `I`, for positive masses,
a trajectory `r : ℝ → Fin 3 → Space3` is a Newtonian solution `Dynamics.IsNewtonianSolutionOn`
if and only if its center of mass has zero acceleration and its cyclic pair separations satisfy
`IsThreeBodyPairSolution 1 m`. -/
theorem isNewtonianSolutionOn_iff_threeBodyPairSolution_one {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k)
    {r : ℝ → Fin 3 → Space3} {I : Set ℝ} (hI : IsOpen I) :
    Dynamics.IsNewtonianSolutionOn m r I ↔
      (∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ Dynamics.barycenter m (r s)) t ∧
        HasDerivAt (deriv (fun s ↦ Dynamics.barycenter m (r s))) 0 t) ∧
      IsThreeBodyPairSolution 1 m
        (fun s ↦ r s 0 - r s 1) (fun s ↦ r s 1 - r s 2) (fun s ↦ r s 2 - r s 0) I := by
  have hM : Dynamics.totalMass m ≠ 0 := Dynamics.totalMass_ne_zero (by decide) hm
  constructor
  · intro hnewt
    rw [Dynamics.isNewtonianSolutionOn_iff] at hnewt
    have hcf : ∀ t ∈ I, Dynamics.IsCollisionFree (r t) := fun t ht ↦ (hnewt t ht).1
    have hrdiff : ∀ t ∈ I, ∀ k : Fin 3, DifferentiableAt ℝ (fun u ↦ r u k) t :=
      fun t ht k ↦ ((hnewt t ht).2 k).1
    have hrode : ∀ t ∈ I, ∀ k : Fin 3,
        HasDerivAt (fun s ↦ deriv (fun u ↦ r u k) s) (Dynamics.powerLawGrad 1 m (r t) k) t :=
      fun t ht k ↦ by rw [Dynamics.powerLawGrad_one]; exact ((hnewt t ht).2 k).2
    refine ⟨fun t ht ↦ ?_, threeBodyPairSolution_of_powerLawGrad hm hI hcf hrdiff hrode⟩
    have hReq : (fun s ↦ Dynamics.barycenter m (r s)) =
        fun s ↦ (Dynamics.totalMass m)⁻¹ •
          (m 0 • r s 0 + m 1 • r s 1 + m 2 • r s 2) := by
      funext s; rw [Dynamics.barycenter_def, Fin.sum_univ_three]
    have hR1 : ∀ s ∈ I, HasDerivAt (fun u ↦ Dynamics.barycenter m (r u))
        ((Dynamics.totalMass m)⁻¹ •
          (m 0 • deriv (fun u ↦ r u 0) s + m 1 • deriv (fun u ↦ r u 1) s +
            m 2 • deriv (fun u ↦ r u 2) s)) s := by
      intro s hs
      rw [hReq]
      exact ((((hrdiff s hs 0).hasDerivAt.const_smul (m 0)).add
        ((hrdiff s hs 1).hasDerivAt.const_smul (m 1))).add
        ((hrdiff s hs 2).hasDerivAt.const_smul (m 2))).const_smul (Dynamics.totalMass m)⁻¹
    have hev : deriv (fun s ↦ Dynamics.barycenter m (r s)) =ᶠ[𝓝 t]
        fun s ↦ (Dynamics.totalMass m)⁻¹ •
          (m 0 • deriv (fun u ↦ r u 0) s + m 1 • deriv (fun u ↦ r u 1) s +
            m 2 • deriv (fun u ↦ r u 2) s) := by
      filter_upwards [hI.mem_nhds ht] with s hs; exact (hR1 s hs).deriv
    have hR2 := (((((hrode t ht 0).const_smul (m 0)).add
      ((hrode t ht 1).const_smul (m 1))).add
      ((hrode t ht 2).const_smul (m 2))).const_smul (Dynamics.totalMass m)⁻¹).congr_of_eventuallyEq
      hev
    have hsum0 : m 0 • Dynamics.powerLawGrad 1 m (r t) 0 +
        m 1 • Dynamics.powerLawGrad 1 m (r t) 1 +
        m 2 • Dynamics.powerLawGrad 1 m (r t) 2 = 0 := by
      rw [← Fin.sum_univ_three (fun k ↦ m k • Dynamics.powerLawGrad 1 m (r t) k)]
      exact Dynamics.sum_smul_powerLawGrad 1 m (r t)
    rw [hsum0, smul_zero] at hR2
    exact ⟨(hR1 t ht).differentiableAt, hR2⟩
  · rintro ⟨hR, hsol⟩
    rw [Dynamics.isNewtonianSolutionOn_iff]
    intro t ht
    have hr_pos : ∀ s, r s = posFromPair m (Dynamics.barycenter m (r s))
        (threeBodyPairCoords (r s 0 - r s 1) (r s 1 - r s 2) (r s 2 - r s 0)) := by
      intro s
      have hpc : pairFromPos (r s) =
          threeBodyPairCoords (r s 0 - r s 1) (r s 1 - r s 2) (r s 2 - r s 0) := by
        ext p
        rcases orderedPair3_cases p with rfl | rfl | rfl
        · rw [pairFromPos_apply, threeBodyPairCoords_pair01, pair01_val]
        · rw [pairFromPos_apply, threeBodyPairCoords_pair02, pair02_val]; dsimp only; abel
        · rw [pairFromPos_apply, threeBodyPairCoords_pair12, pair12_val]
      rw [← hpc, posFromPair_pairFromPos hM (r s)]
    have hbridge := powerLawGrad_of_threeBodyPairSolution hm hI hsol
      (fun s hs ↦ (hR s hs).1) ht (hR t ht).2
    have hrc_eq : (fun s ↦ posFromPair m (Dynamics.barycenter m (r s))
        (threeBodyPairCoords (r s 0 - r s 1) (r s 1 - r s 2) (r s 2 - r s 0))) = r := by
      funext s; exact (hr_pos s).symm
    rw [hrc_eq] at hbridge
    refine ⟨hbridge.1, fun k ↦ ⟨?_, ?_⟩⟩
    · rw [isThreeBodyPairSolution_iff] at hsol
      obtain ⟨_, _, _, _, hd12, hd23, hd31, _⟩ := hsol t ht
      have hRd := (hR t ht).1
      have hr_eq_k : (fun s ↦ r s k) = fun s ↦
          posFromPair m (Dynamics.barycenter m (r s))
            (threeBodyPairCoords (r s 0 - r s 1) (r s 1 - r s 2) (r s 2 - r s 0)) k :=
        funext fun s ↦ congrFun (hr_pos s) k
      rw [hr_eq_k]
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl
      · have heq : (fun s ↦ posFromPair m (Dynamics.barycenter m (r s))
            (threeBodyPairCoords (r s 0 - r s 1) (r s 1 - r s 2) (r s 2 - r s 0)) 0) =
            fun s ↦ Dynamics.barycenter m (r s) +
              (m 1 / Dynamics.totalMass m) • (r s 0 - r s 1) -
              (m 2 / Dynamics.totalMass m) • (r s 2 - r s 0) :=
          funext fun s ↦ posFromPair_threeBodyPairCoords_zero _ _ _ _ _
        rw [heq]
        exact ((hRd.hasDerivAt.add
          (hd12.hasDerivAt.const_smul (m 1 / Dynamics.totalMass m))).sub
          (hd31.hasDerivAt.const_smul (m 2 / Dynamics.totalMass m))).differentiableAt
      · have heq : (fun s ↦ posFromPair m (Dynamics.barycenter m (r s))
            (threeBodyPairCoords (r s 0 - r s 1) (r s 1 - r s 2) (r s 2 - r s 0)) 1) =
            fun s ↦ Dynamics.barycenter m (r s) -
              (m 0 / Dynamics.totalMass m) • (r s 0 - r s 1) +
              (m 2 / Dynamics.totalMass m) • (r s 1 - r s 2) :=
          funext fun s ↦ posFromPair_threeBodyPairCoords_one _ _ _ _ _
        rw [heq]
        exact ((hRd.hasDerivAt.sub
          (hd12.hasDerivAt.const_smul (m 0 / Dynamics.totalMass m))).add
          (hd23.hasDerivAt.const_smul (m 2 / Dynamics.totalMass m))).differentiableAt
      · have heq : (fun s ↦ posFromPair m (Dynamics.barycenter m (r s))
            (threeBodyPairCoords (r s 0 - r s 1) (r s 1 - r s 2) (r s 2 - r s 0)) 2) =
            fun s ↦ Dynamics.barycenter m (r s) +
              (m 0 / Dynamics.totalMass m) • (r s 2 - r s 0) -
              (m 1 / Dynamics.totalMass m) • (r s 1 - r s 2) :=
          funext fun s ↦ posFromPair_threeBodyPairCoords_two _ _ _ _ _
        rw [heq]
        exact ((hRd.hasDerivAt.add
          (hd31.hasDerivAt.const_smul (m 0 / Dynamics.totalMass m))).sub
          (hd23.hasDerivAt.const_smul (m 1 / Dynamics.totalMass m))).differentiableAt
    · have h := hbridge.2 k; rwa [Dynamics.powerLawGrad_one] at h

/-- **Section 4 conservation trichotomy (`main.tex` L254–256)**: along any
`IsThreeBodyPairSolution` on an `OrdConnected` set `I`, either all three pair angular momenta
$\mathbf{L}_{12}, \mathbf{L}_{23}, \mathbf{L}_{31}$ are constant on `I`, or exactly one of the
three is constant on `I`, or none of the three is constant on `I`. -/
theorem pairAngMom_conservation_trichotomy {n : ℝ} {m : Fin 3 → ℝ}
    {q12 q23 q31 : ℝ → Space3} {I : Set ℝ} (hI : I.OrdConnected)
    (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I) :
    let c12 : Prop :=
      ∃ c₁, ∀ t ∈ I, pairAngMom (pairReducedMass m 0 1) (q12 t) (deriv q12 t) = c₁
    let c23 : Prop :=
      ∃ c₂, ∀ t ∈ I, pairAngMom (pairReducedMass m 1 2) (q23 t) (deriv q23 t) = c₂
    let c31 : Prop :=
      ∃ c₃, ∀ t ∈ I, pairAngMom (pairReducedMass m 2 0) (q31 t) (deriv q31 t) = c₃
    (c12 ∧ c23 ∧ c31) ∨
      ((c12 ∧ ¬c23 ∧ ¬c31) ∨ (¬c12 ∧ c23 ∧ ¬c31) ∨ (¬c12 ∧ ¬c23 ∧ c31)) ∨
      (¬c12 ∧ ¬c23 ∧ ¬c31) := by
  intro c12 c23 c31
  by_cases h12 : c12
  · by_cases h23 : c23
    · exact Or.inl (third_pairAngMom_const_of_two hI hsol (Or.inl ⟨h12, h23⟩))
    · by_cases h31 : c31
      · exact Or.inl (third_pairAngMom_const_of_two hI hsol (Or.inr (Or.inr ⟨h31, h12⟩)))
      · exact Or.inr (Or.inl (Or.inl ⟨h12, h23, h31⟩))
  · by_cases h23 : c23
    · by_cases h31 : c31
      · exact Or.inl (third_pairAngMom_const_of_two hI hsol (Or.inr (Or.inl ⟨h23, h31⟩)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨h12, h23, h31⟩)))
    · by_cases h31 : c31
      · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨h12, h23, h31⟩)))
      · exact Or.inr (Or.inr ⟨h12, h23, h31⟩)

/-! ### Section 5 $O(3)$-invariance and arbitrary-plane Lagrange existence -/

/-- Equivariance of `threeBodyPhi` under any linear isometry `U : Space3 →ₗᵢ[ℝ] Space3`. -/
theorem threeBodyPhi_comp_linearIsometry (U : Space3 →ₗᵢ[ℝ] Space3) (n : ℝ) (m : Fin 3 → ℝ)
    (q12 q23 q31 : Space3) :
    threeBodyPhi n m (U q12) (U q23) (U q31) = U (threeBodyPhi n m q12 q23 q31) := by
  simp only [threeBodyPhi_def, U.norm_map, map_smul, map_add]

/-- Invariance of `IsThreeBodyPairSolution` under any linear isometry equivalence
`U : Space3 ≃ₗᵢ[ℝ] Space3`. -/
theorem isThreeBodyPairSolution_comp_linearIsometryEquiv (U : Space3 ≃ₗᵢ[ℝ] Space3)
    {n : ℝ} {m : Fin 3 → ℝ} {q12 q23 q31 : ℝ → Space3} {I : Set ℝ} (hI : IsOpen I) :
    IsThreeBodyPairSolution n m (fun t ↦ U (q12 t)) (fun t ↦ U (q23 t)) (fun t ↦ U (q31 t)) I ↔
      IsThreeBodyPairSolution n m q12 q23 q31 I := by
  have hsingle : ∀ (V : Space3 ≃ₗᵢ[ℝ] Space3) (q : ℝ → Space3),
      (∀ t ∈ I, q t ≠ 0 ∧ DifferentiableAt ℝ q t) →
      ∀ t ∈ I, ∀ rhs : Space3,
        HasDerivAt (deriv q) rhs t →
        HasDerivAt (deriv (fun s ↦ V (q s))) (V rhs) t := by
    intro V q hq t ht rhs hode
    have hev : deriv (fun s ↦ V (q s)) =ᶠ[𝓝 t] fun s ↦ V (deriv q s) := by
      filter_upwards [hI.mem_nhds ht] with s hs
      exact (V.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        (hq s hs).2.hasDerivAt).deriv
    exact (V.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      hode).congr_of_eventuallyEq hev
  constructor
  · intro hU
    rw [isThreeBodyPairSolution_iff] at hU ⊢
    intro t ht
    obtain ⟨hq12_ne, hq23_ne, hq31_ne, htri, hd12, hd23, hd31, hode12, hode23, hode31⟩ := hU t ht
    have hq12 : q12 t ≠ 0 := fun h ↦ hq12_ne (by simp [h])
    have hq23 : q23 t ≠ 0 := fun h ↦ hq23_ne (by simp [h])
    have hq31 : q31 t ≠ 0 := fun h ↦ hq31_ne (by simp [h])
    have htri' : q12 t + q23 t + q31 t = 0 := by
      apply U.injective; simpa [map_add, map_zero] using htri
    have hsym_id : ∀ q : ℝ → Space3, (fun s ↦ U.symm (U (q s))) = q := by
      intro q; funext s; exact U.symm_apply_apply (q s)
    have hd12' : DifferentiableAt ℝ q12 t := by
      rw [← hsym_id q12]
      exact U.symm.toLinearIsometry.toContinuousLinearMap.differentiableAt.comp t hd12
    have hd23' : DifferentiableAt ℝ q23 t := by
      rw [← hsym_id q23]
      exact U.symm.toLinearIsometry.toContinuousLinearMap.differentiableAt.comp t hd23
    have hd31' : DifferentiableAt ℝ q31 t := by
      rw [← hsym_id q31]
      exact U.symm.toLinearIsometry.toContinuousLinearMap.differentiableAt.comp t hd31
    have hode12' := hsingle U.symm (fun s ↦ U (q12 s))
      (fun s hs ↦ ⟨(hU s hs).1, (hU s hs).2.2.2.2.1⟩) t ht _ hode12
    have hode23' := hsingle U.symm (fun s ↦ U (q23 s))
      (fun s hs ↦ ⟨(hU s hs).2.1, (hU s hs).2.2.2.2.2.1⟩) t ht _ hode23
    have hode31' := hsingle U.symm (fun s ↦ U (q31 s))
      (fun s hs ↦ ⟨(hU s hs).2.2.1, (hU s hs).2.2.2.2.2.2.1⟩) t ht _ hode31
    rw [hsym_id q12] at hode12'
    rw [hsym_id q23] at hode23'
    rw [hsym_id q31] at hode31'
    have hphi := threeBodyPhi_comp_linearIsometry U.toLinearIsometry n m (q12 t) (q23 t) (q31 t)
    simp only [LinearIsometryEquiv.coe_toLinearIsometry] at hphi
    rw [hphi, U.norm_map, map_add, map_smul, map_smul, U.symm_apply_apply,
      U.symm_apply_apply] at hode12'
    rw [hphi, U.norm_map, map_add, map_smul, map_smul, U.symm_apply_apply,
      U.symm_apply_apply] at hode23'
    rw [hphi, U.norm_map, map_add, map_smul, map_smul, U.symm_apply_apply,
      U.symm_apply_apply] at hode31'
    exact ⟨hq12, hq23, hq31, htri', hd12', hd23', hd31', hode12', hode23', hode31'⟩
  · intro hq
    rw [isThreeBodyPairSolution_iff] at hq ⊢
    intro t ht
    obtain ⟨hq12_ne, hq23_ne, hq31_ne, htri, hd12, hd23, hd31, hode12, hode23, hode31⟩ := hq t ht
    have hphi := threeBodyPhi_comp_linearIsometry U.toLinearIsometry n m (q12 t) (q23 t) (q31 t)
    simp only [LinearIsometryEquiv.coe_toLinearIsometry] at hphi
    have hode12' := hsingle U q12 (fun s hs ↦ ⟨(hq s hs).1, (hq s hs).2.2.2.2.1⟩) t ht _ hode12
    have hode23' := hsingle U q23 (fun s hs ↦ ⟨(hq s hs).2.1, (hq s hs).2.2.2.2.2.1⟩) t ht _ hode23
    have hode31' :=
      hsingle U q31 (fun s hs ↦ ⟨(hq s hs).2.2.1, (hq s hs).2.2.2.2.2.2.1⟩) t ht _ hode31
    rw [map_add, map_smul, map_smul, ← U.norm_map (q12 t), ← hphi] at hode12'
    rw [map_add, map_smul, map_smul, ← U.norm_map (q23 t), ← hphi] at hode23'
    rw [map_add, map_smul, map_smul, ← U.norm_map (q31 t), ← hphi] at hode31'
    refine ⟨fun h ↦ hq12_ne (U.injective (by simpa using h)),
      fun h ↦ hq23_ne (U.injective (by simpa using h)),
      fun h ↦ hq31_ne (U.injective (by simpa using h)),
      by rw [← map_add, ← map_add, htri, map_zero],
      U.toLinearIsometry.toContinuousLinearMap.differentiableAt.comp t hd12,
      U.toLinearIsometry.toContinuousLinearMap.differentiableAt.comp t hd23,
      U.toLinearIsometry.toContinuousLinearMap.differentiableAt.comp t hd31,
      hode12', hode23', hode31'⟩

private lemma exists_unit_ortho_pair (q₀ v₀ : Space3) :
    ∃ a : Space3, ‖a‖ = 1 ∧ ⟪a, q₀⟫_ℝ = 0 ∧ ⟪a, v₀⟫_ℝ = 0 := by
  have hunit_of_ne : ∀ c : Space3, c ≠ 0 → ⟪c, q₀⟫_ℝ = 0 → ⟪c, v₀⟫_ℝ = 0 →
      ∃ a : Space3, ‖a‖ = 1 ∧ ⟪a, q₀⟫_ℝ = 0 ∧ ⟪a, v₀⟫_ℝ = 0 := by
    intro c hc h1 h2
    refine ⟨‖c‖⁻¹ • c, ?_, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)]
    · rw [real_inner_smul_left, h1, mul_zero]
    · rw [real_inner_smul_left, h2, mul_zero]
  have exists_perp_single : ∀ x : Space3, x ≠ 0 →
      ∃ c : Space3, c ≠ 0 ∧ ⟪c, x⟫_ℝ = 0 := by
    intro x hx
    let e0 := EuclideanSpace.basisFun (Fin 3) ℝ 0
    let e1 := EuclideanSpace.basisFun (Fin 3) ℝ 1
    by_cases h0 : InnerProductGeometry.cross3 x e0 ≠ 0
    · refine ⟨InnerProductGeometry.cross3 x e0, h0, ?_⟩
      rw [real_inner_comm]
      exact InnerProductGeometry.inner_self_cross3 x e0
    · push Not at h0
      have h1 : InnerProductGeometry.cross3 x e1 ≠ 0 := by
        intro hc
        have hx1 : x.ofLp 1 = 0 := by
          have := congrArg (fun u : Space3 ↦ u.ofLp 2) h0
          simpa [e0, InnerProductGeometry.cross3_apply_two,
            EuclideanSpace.basisFun_apply] using this
        have hx2 : x.ofLp 2 = 0 := by
          have := congrArg (fun u : Space3 ↦ u.ofLp 1) h0
          simpa [e0, InnerProductGeometry.cross3_apply_one,
            EuclideanSpace.basisFun_apply] using this
        have hx0 : x.ofLp 0 = 0 := by
          have := congrArg (fun u : Space3 ↦ u.ofLp 2) hc
          simpa [e1, InnerProductGeometry.cross3_apply_two,
            EuclideanSpace.basisFun_apply] using this
        apply hx
        ext i; fin_cases i <;> [exact hx0; exact hx1; exact hx2]
      refine ⟨InnerProductGeometry.cross3 x e1, h1, ?_⟩
      rw [real_inner_comm]
      exact InnerProductGeometry.inner_self_cross3 x e1
  by_cases hc : InnerProductGeometry.cross3 q₀ v₀ ≠ 0
  · refine hunit_of_ne (InnerProductGeometry.cross3 q₀ v₀) hc ?_ ?_
    · rw [real_inner_comm]; exact InnerProductGeometry.inner_self_cross3 q₀ v₀
    · rw [real_inner_comm]; exact InnerProductGeometry.inner_cross3_self q₀ v₀
  · push Not at hc
    by_cases hq : q₀ = 0
    · subst hq
      by_cases hv : v₀ = 0
      · subst hv
        exact ⟨EuclideanSpace.basisFun (Fin 3) ℝ 2,
          (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 2, by simp, by simp⟩
      · obtain ⟨c, hc0, hcv⟩ := exists_perp_single v₀ hv
        exact hunit_of_ne c hc0 (by simp) hcv
    · obtain ⟨α, hα⟩ := collinear_vec_param hq hc
      obtain ⟨c, hc0, hcq⟩ := exists_perp_single q₀ hq
      refine hunit_of_ne c hc0 hcq ?_
      rw [hα, real_inner_smul_right, hcq, mul_zero]

private noncomputable def householderEquiv {w : Space3} (hw : w ≠ 0) : Space3 ≃ₗᵢ[ℝ] Space3 where
  toLinearEquiv :=
    { toFun x := x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w
      invFun x := x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w
      map_add' x y := by
        simp only [inner_add_right, mul_add, add_div, add_smul]
        abel
      map_smul' c x := by
        simp only [real_inner_smul_right, smul_sub, smul_smul, RingHom.id_apply]
        congr 2; ring
      left_inv x := by
        have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
        have hin : ⟪w, x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w⟫_ℝ = -⟪w, x⟫_ℝ := by
          rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
            div_mul_cancel₀ _ hw2]
          ring
        dsimp only
        rw [hin, mul_neg, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]
      right_inv x := by
        have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
        have hin : ⟪w, x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w⟫_ℝ = -⟪w, x⟫_ℝ := by
          rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
            div_mul_cancel₀ _ hw2]
          ring
        dsimp only
        rw [hin, mul_neg, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel] }
  norm_map' x := by
    have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    dsimp
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
      real_inner_comm x w]
    field_simp [hw2]
    ring

private lemma inner_e2_eq_ofLp_two (x : Space3) :
    ⟪EuclideanSpace.basisFun (Fin 3) ℝ 2, x⟫_ℝ = x.ofLp 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [EuclideanSpace.basisFun_apply]

/-- For arbitrary $(\mathbf{q}_0, \mathbf{v}_0) \in \mathbb{R}^3 \times \mathbb{R}^3$, there exists
a linear isometry equivalence $U : \mathbb{R}^3 \simeq_{\ell i} \mathbb{R}^3$ rotating both
vectors into the $xy$-plane (`main.tex` L288). -/
theorem exists_linearIsometryEquiv_xy_plane (q₀ v₀ : Space3) :
    ∃ U : Space3 ≃ₗᵢ[ℝ] Space3, (U q₀).ofLp 2 = 0 ∧ (U v₀).ofLp 2 = 0 := by
  obtain ⟨a, ha_norm, haq, hav⟩ := exists_unit_ortho_pair q₀ v₀
  let e2 := EuclideanSpace.basisFun (Fin 3) ℝ 2
  have he2_norm : ‖e2‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 2
  by_cases hae : a = e2
  · refine ⟨LinearIsometryEquiv.refl ℝ Space3, ?_, ?_⟩
    · change q₀.ofLp 2 = 0
      rw [← inner_e2_eq_ofLp_two]
      change ⟪e2, q₀⟫_ℝ = 0
      rw [← hae, haq]
    · change v₀.ofLp 2 = 0
      rw [← inner_e2_eq_ofLp_two]
      change ⟪e2, v₀⟫_ℝ = 0
      rw [← hae, hav]
  · let w := a - e2
    have hw : w ≠ 0 := sub_ne_zero.mpr hae
    let U := householderEquiv hw
    have hw2_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    have hw_sq : ‖w‖ ^ 2 = 2 * (1 - ⟪a, e2⟫_ℝ) := by
      dsimp only [w]
      rw [norm_sub_sq_real, ha_norm, he2_norm]
      ring
    have hw_sq' : ‖a - e2‖ ^ 2 = 2 * (1 - ⟪a, e2⟫_ℝ) := hw_sq
    have hwe2 : ⟪e2, w⟫_ℝ = -(‖w‖ ^ 2 / 2) := by
      change ⟪e2, a - e2⟫_ℝ = -(‖a - e2‖ ^ 2 / 2)
      rw [inner_sub_right, real_inner_self_eq_norm_sq, he2_norm, hw_sq', real_inner_comm]
      ring
    have hinner : ∀ x : Space3, (U x).ofLp 2 = ⟪a, x⟫_ℝ := by
      intro x
      rw [← inner_e2_eq_ofLp_two]
      change ⟪e2, x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w⟫_ℝ = ⟪a, x⟫_ℝ
      rw [inner_sub_right, real_inner_smul_right, hwe2]
      have hid : ⟪e2, x⟫_ℝ - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) * -(‖w‖ ^ 2 / 2) = ⟪e2, x⟫_ℝ + ⟪w, x⟫_ℝ := by
        field_simp [hw2_ne]
        ring
      rw [hid]
      dsimp only [w]
      rw [inner_sub_left]
      ring
    exact ⟨U, by rw [hinner, haq], by rw [hinner, hav]⟩

/-- **Arbitrary-plane local existence of equilateral Lagrange solutions (`main.tex` L288)**:
for any $n \in \mathbb{R}$, positive masses, and **arbitrary** initial data $\mathbf{q}_0 \ne 0$,
$\mathbf{v}_0 \in \mathbb{R}^3$ (without restricting to the $xy$-plane), there exist $\delta > 0$,
a $2\pi/3$-rotation isometry $P$ in a plane containing $\mathbf{q}_0$ and $\mathbf{v}_0$, and a
non-collinear equilateral `IsThreeBodyPairSolution` on $(-\delta, \delta)$ with
$\mathbf{q}_{12}(0) = \mathbf{q}_0$ and $\dot{\mathbf{q}}_{12}(0) = \mathbf{v}_0$. -/
theorem exists_local_equilateral_solution_general (n : ℝ) {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k)
    {q₀ : Space3} (hq₀ : q₀ ≠ 0) (v₀ : Space3) :
    ∃ (δ : ℝ) (P : Space3 ≃ₗᵢ[ℝ] Space3) (q12 q23 q31 : ℝ → Space3),
      0 < δ ∧ (∀ x : Space3, P (P (P x)) = x) ∧
      (∀ t ∈ Set.Ioo (-δ) δ, q23 t = P (q12 t) ∧ q31 t = P (q23 t) ∧
        ‖q23 t‖ = ‖q12 t‖ ∧ ‖q31 t‖ = ‖q12 t‖ ∧
        InnerProductGeometry.cross3 (q12 t) (q23 t) ≠ 0 ∧
        Dynamics.IsCollisionFree
          (posFromPair m 0 (threeBodyPairCoords (q12 t) (q23 t) (q31 t)))) ∧
      q12 0 = q₀ ∧ deriv q12 0 = v₀ ∧
      IsThreeBodyPairSolution n m q12 q23 q31 (Set.Ioo (-δ) δ) := by
  obtain ⟨U, hUq, hUv⟩ := exists_linearIsometryEquiv_xy_plane q₀ v₀
  have hUq_ne : U q₀ ≠ 0 := fun h ↦ hq₀ (U.injective (by simpa using h))
  obtain ⟨δ, hδ, q12', q23', q31', hprop, hq0', hv0', hsol'⟩ :=
    exists_local_equilateral_solution n hm hUq_ne hUq hUv
  let P : Space3 ≃ₗᵢ[ℝ] Space3 := U.trans (rot120.trans U.symm)
  let q12 : ℝ → Space3 := fun t ↦ U.symm (q12' t)
  let q23 : ℝ → Space3 := fun t ↦ U.symm (q23' t)
  let q31 : ℝ → Space3 := fun t ↦ U.symm (q31' t)
  have hM : Dynamics.totalMass m ≠ 0 := Dynamics.totalMass_ne_zero (by decide) hm
  have hsol : IsThreeBodyPairSolution n m q12 q23 q31 (Set.Ioo (-δ) δ) :=
    (isThreeBodyPairSolution_comp_linearIsometryEquiv U.symm isOpen_Ioo).mpr hsol'
  have hP3 : ∀ x : Space3, P (P (P x)) = x := by
    intro x
    simp only [P, LinearIsometryEquiv.trans_apply, U.apply_symm_apply]
    rw [rot120_pow_three, U.symm_apply_apply]
  have hderiv0 : deriv q12 0 = v₀ := by
    have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
    have hd' : DifferentiableAt ℝ q12' 0 :=
      (isThreeBodyPairSolution_iff.mp hsol' 0 h0).2.2.2.2.1
    have hcom := (U.symm.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      hd'.hasDerivAt).deriv
    change deriv q12 0 = U.symm (deriv q12' 0) at hcom
    rw [hcom, hv0', U.symm_apply_apply]
  refine ⟨δ, P, q12, q23, q31, hδ, hP3, fun t ht ↦ ?_, by simp [q12, hq0'], hderiv0, hsol⟩
  obtain ⟨hq23', hq31', hn23', hn31', _⟩ := hprop t ht
  obtain ⟨hq12_ne, hq23_ne, hq31_ne, htri, _⟩ := isThreeBodyPairSolution_iff.mp hsol t ht
  have hq12'_ne : q12' t ≠ 0 := (isThreeBodyPairSolution_iff.mp hsol' t ht).1
  have hxy' : (q12' t).ofLp 2 = 0 := by
    have hsum' := (isThreeBodyPairSolution_iff.mp hsol' t ht).2.2.2.1
    rw [hq23', hq31'] at hsum'
    have h2 := congrArg (fun w : Space3 ↦ w.ofLp 2) hsum'
    simp only [PiLp.add_apply, PiLp.zero_apply, rot120_ofLp_two, hq23'] at h2
    linarith
  have hcross' : InnerProductGeometry.cross3 (q12' t) (q23' t) ≠ 0 := by
    rw [hq23']
    exact cross3_self_rot120_ne_zero hq12'_ne hxy'
  have hcross : InnerProductGeometry.cross3 (q12 t) (q23 t) ≠ 0 := by
    intro hc0
    have hnorm_sq : ‖InnerProductGeometry.cross3 (q12 t) (q23 t)‖ ^ 2 =
        ‖InnerProductGeometry.cross3 (q12' t) (q23' t)‖ ^ 2 := by
      rw [InnerProductGeometry.norm_cross3_sq, InnerProductGeometry.norm_cross3_sq]
      dsimp only [q12, q23]
      rw [U.symm.norm_map, U.symm.norm_map, U.symm.inner_map_map]
    rw [hc0, norm_zero, zero_pow two_ne_zero, eq_comm, sq_eq_zero_iff, norm_eq_zero] at hnorm_sq
    exact hcross' hnorm_sq
  refine ⟨?_, ?_, ?_, ?_, hcross,
    isCollisionFree_posFromPair_threeBodyPairCoords hM 0 hq12_ne hq23_ne hq31_ne htri⟩
  · dsimp only [P, q23, q12]
    simp [hq23']
  · dsimp only [P, q31, q23]
    simp [hq31']
  · dsimp only [q23, q12]; rw [U.symm.norm_map, U.symm.norm_map, hn23']
  · dsimp only [q31, q12]; rw [U.symm.norm_map, U.symm.norm_map, hn31']

/-! ### Section 6 polynomial degrees and index-inversion swap -/

/-- Cleared-denominator polynomial corresponding to $(x(1+x))^{n+1} R_k(x)$ for $n \in \mathbb{N}$
(`main.tex` L474). -/
noncomputable def boundRPoly (n : ℕ) (m : Fin 3 → ℝ) (k : Fin 3) : Polynomial ℝ :=
  Polynomial.C ((Dynamics.totalMass m - m k) / m k) *
      (Polynomial.X * (1 + Polynomial.X)) ^ (n + 1) +
    Polynomial.X ^ (n + 1) - (1 + Polynomial.X) ^ (n + 1)

lemma boundRPoly_def (n : ℕ) (m : Fin 3 → ℝ) (k : Fin 3) :
    boundRPoly n m k =
      Polynomial.C ((Dynamics.totalMass m - m k) / m k) *
        (Polynomial.X * (1 + Polynomial.X)) ^ (n + 1) +
      Polynomial.X ^ (n + 1) - (1 + Polynomial.X) ^ (n + 1) := by rfl

/-- Cleared-denominator polynomial corresponding to $(x(1+x))^{n+1} Q_k(x)$ for $n \in \mathbb{N}$
(`main.tex` L474). -/
noncomputable def boundQPoly (n : ℕ) (m : Fin 3 → ℝ) (k : Fin 3) : Polynomial ℝ :=
  (Polynomial.X * (1 + Polynomial.X)) ^ (n + 1) - Polynomial.X ^ (n + 1) -
    Polynomial.C ((Dynamics.totalMass m - m k) / m k) * (1 + Polynomial.X) ^ (n + 1)

lemma boundQPoly_def (n : ℕ) (m : Fin 3 → ℝ) (k : Fin 3) :
    boundQPoly n m k =
      (Polynomial.X * (1 + Polynomial.X)) ^ (n + 1) - Polynomial.X ^ (n + 1) -
        Polynomial.C ((Dynamics.totalMass m - m k) / m k) * (1 + Polynomial.X) ^ (n + 1) := by rfl

/-- Evaluation of `boundRPoly n m k` at $x > 0$ equals $(x(1+x))^{n+1} R_k(x)$. -/
theorem eval_boundRPoly (n : ℕ) (m : Fin 3 → ℝ) (k : Fin 3) {x : ℝ} (hx : 0 < x) :
    (boundRPoly n m k).eval x = (x * (1 + x)) ^ (n + 1) * boundR n m k x := by
  rw [boundRPoly_def, mul_boundR_nat n m k hx]
  simp [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]

/-- Evaluation of `boundQPoly n m k` at $x > 0$ equals $(x(1+x))^{n+1} Q_k(x)$. -/
theorem eval_boundQPoly (n : ℕ) (m : Fin 3 → ℝ) (k : Fin 3) {x : ℝ} (hx : 0 < x) :
    (boundQPoly n m k).eval x = (x * (1 + x)) ^ (n + 1) * boundQ n m k x := by
  rw [boundQPoly_def, mul_boundQ_nat n m k hx]
  simp [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]

/-- Equivalence `boundR n m k x = 0 ↔ (boundRPoly n m k).eval x = 0` for $n \in \mathbb{N}$ and
$x > 0$. -/
theorem boundR_nat_poly_iff (n : ℕ) (m : Fin 3 → ℝ) (k : Fin 3) {x : ℝ} (hx : 0 < x) :
    boundR n m k x = 0 ↔ (boundRPoly n m k).eval x = 0 := by
  have hpow : (x * (1 + x)) ^ (n + 1) ≠ 0 := pow_ne_zero _ (mul_pos hx (by linarith)).ne'
  rw [eval_boundRPoly n m k hx, mul_eq_zero, or_iff_right hpow]

/-- Equivalence `boundQ n m k x = 0 ↔ (boundQPoly n m k).eval x = 0` for $n \in \mathbb{N}$ and
$x > 0$. -/
theorem boundQ_nat_poly_iff (n : ℕ) (m : Fin 3 → ℝ) (k : Fin 3) {x : ℝ} (hx : 0 < x) :
    boundQ n m k x = 0 ↔ (boundQPoly n m k).eval x = 0 := by
  have hpow : (x * (1 + x)) ^ (n + 1) ≠ 0 := pow_ne_zero _ (mul_pos hx (by linarith)).ne'
  rw [eval_boundQPoly n m k hx, mul_eq_zero, or_iff_right hpow]

private lemma monic_X_mul_one_add_X :
    ((Polynomial.X : Polynomial ℝ) * (1 + Polynomial.X)).Monic := by
  have h : (Polynomial.X : Polynomial ℝ) * (1 + Polynomial.X) =
      Polynomial.X ^ 2 + Polynomial.X := by
    ring
  rw [h]
  exact (Polynomial.monic_X_pow 2).add_of_left
    (by rw [Polynomial.degree_X, Polynomial.degree_X_pow]; decide)

private lemma natDegree_X_mul_one_add_X_pow (n : ℕ) :
    (((Polynomial.X : Polynomial ℝ) * (1 + Polynomial.X)) ^ (n + 1)).natDegree = 2 * n + 2 := by
  have h1 : ((1 : Polynomial ℝ) + Polynomial.X).natDegree = 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_X_add_C 1
  have hdeg : ((Polynomial.X : Polynomial ℝ) * (1 + Polynomial.X)).natDegree = 2 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (by
      intro h0; have := congrArg Polynomial.natDegree h0; simp [h1] at this),
      Polynomial.natDegree_X, h1]
  rw [monic_X_mul_one_add_X.natDegree_pow, hdeg]
  omega

private lemma natDegree_one_add_X_pow_le_vb (n : ℕ) :
    ((1 + (Polynomial.X : Polynomial ℝ)) ^ (n + 1)).natDegree ≤ n + 1 := by
  have h1 : ((1 : Polynomial ℝ) + Polynomial.X).natDegree ≤ 1 :=
    Polynomial.natDegree_add_le_of_degree_le (by simp) Polynomial.natDegree_X_le
  exact (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left (n + 1) h1 |>.trans_eq (mul_one _))

/-- Degree of `boundRPoly n m k` is $2n + 2$ whenever `(totalMass m - m k) / m k ≠ 0` (`main.tex`
L474). -/
theorem boundRPoly_natDegree (n : ℕ) {m : Fin 3 → ℝ} {k : Fin 3}
    (hc : (Dynamics.totalMass m - m k) / m k ≠ 0) :
    (boundRPoly n m k).natDegree = 2 * n + 2 := by
  let P := (Polynomial.X * (1 + Polynomial.X) : Polynomial ℝ) ^ (n + 1)
  let Q := (Polynomial.X : Polynomial ℝ) ^ (n + 1) - (1 + Polynomial.X) ^ (n + 1)
  have hP : (Polynomial.C ((Dynamics.totalMass m - m k) / m k) * P).natDegree = 2 * n + 2 := by
    rw [Polynomial.natDegree_C_mul hc, natDegree_X_mul_one_add_X_pow]
  have hQ : Q.natDegree ≤ n + 1 := by
    rw [show Q = Polynomial.X ^ (n + 1) + -(1 + Polynomial.X) ^ (n + 1) from sub_eq_add_neg _ _]
    exact Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_X_pow_le _)
      (by rw [Polynomial.natDegree_neg]; exact natDegree_one_add_X_pow_le_vb n)
  have hsplit : boundRPoly n m k =
      Polynomial.C ((Dynamics.totalMass m - m k) / m k) * P + Q := by
    rw [boundRPoly_def]; dsimp only [P, Q]; abel
  rw [hsplit]
  exact (Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)).trans hP

/-- Degree of `boundQPoly n m k` is $2n + 2$ (`main.tex` L474). -/
theorem boundQPoly_natDegree (n : ℕ) (m : Fin 3 → ℝ) (k : Fin 3) :
    (boundQPoly n m k).natDegree = 2 * n + 2 := by
  let P := (Polynomial.X * (1 + Polynomial.X) : Polynomial ℝ) ^ (n + 1)
  let Q := -((Polynomial.X : Polynomial ℝ) ^ (n + 1)) -
    Polynomial.C ((Dynamics.totalMass m - m k) / m k) * (1 + Polynomial.X) ^ (n + 1)
  have hP : P.natDegree = 2 * n + 2 := natDegree_X_mul_one_add_X_pow n
  have hQ : Q.natDegree ≤ n + 1 := by
    dsimp only [Q]
    rw [sub_eq_add_neg]
    refine Polynomial.natDegree_add_le_of_degree_le
      (by rw [Polynomial.natDegree_neg]; exact Polynomial.natDegree_X_pow_le _) ?_
    rw [Polynomial.natDegree_neg]
    exact (Polynomial.natDegree_mul_le).trans
      (by rw [Polynomial.natDegree_C, zero_add]; exact natDegree_one_add_X_pow_le_vb n)
  have hsplit : boundQPoly n m k = P + Q := by rw [boundQPoly_def]; dsimp only [P, Q]; abel
  rw [hsplit]
  exact (Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)).trans hP

/-- Endpoint-swap identity for `boundR` under $1 \leftrightarrow 3$ (`![m 2, m 1, m 0]`). -/
theorem boundR_swap02 (n : ℝ) (m : Fin 3 → ℝ) (x : ℝ) :
    boundR n ![m 2, m 1, m 0] 0 x = boundR n m 2 x := by
  have hM : Dynamics.totalMass ![m 2, m 1, m 0] = Dynamics.totalMass m := by
    rw [Dynamics.totalMass_def, Dynamics.totalMass_def, Fin.sum_univ_three, Fin.sum_univ_three]
    dsimp; ring
  rw [boundR_def, boundR_def, hM]
  rfl

/-- Endpoint-swap identity for `boundQ` under $1 \leftrightarrow 3$ (`![m 2, m 1, m 0]`). -/
theorem boundQ_swap02 (n : ℝ) (m : Fin 3 → ℝ) (x : ℝ) :
    boundQ n ![m 2, m 1, m 0] 0 x = boundQ n m 2 x := by
  have hM : Dynamics.totalMass ![m 2, m 1, m 0] = Dynamics.totalMass m := by
    rw [Dynamics.totalMass_def, Dynamics.totalMass_def, Fin.sum_univ_three, Fin.sum_univ_three]
    dsimp; ring
  rw [boundQ_def, boundQ_def, hM]
  rfl

/-- Endpoint-swap identity for `sigmaRoot`: $\sigma_1^{(\mathrm{inv})} = \sigma_3$. -/
theorem sigmaRoot_swap02 {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) :
    sigmaRoot n ![m 2, m 1, m 0] 0 = sigmaRoot n m 2 := by
  have hm' : ∀ i : Fin 3, 0 < (![m 2, m 1, m 0] : Fin 3 → ℝ) i := fun i ↦ by
    fin_cases i <;> simp [hm 0, hm 1, hm 2]
  have hR : boundR n ![m 2, m 1, m 0] 0 (sigmaRoot n m 2) = 0 := by
    rw [boundR_swap02, boundR_sigmaRoot hn hm 2]
  exact (sigmaRoot_unique hn hm' 0 (sigmaRoot_pos hn hm 2) hR).symm

/-- Endpoint-swap identity for `tauRoot`: $\tau_1^{(\mathrm{inv})} = \tau_3$. -/
theorem tauRoot_swap02 {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) :
    tauRoot n ![m 2, m 1, m 0] 0 = tauRoot n m 2 := by
  have hm' : ∀ i : Fin 3, 0 < (![m 2, m 1, m 0] : Fin 3 → ℝ) i := fun i ↦ by
    fin_cases i <;> simp [hm 0, hm 1, hm 2]
  have hQ : boundQ n ![m 2, m 1, m 0] 0 (tauRoot n m 2) = 0 := by
    rw [boundQ_swap02, boundQ_tauRoot hn hm 2]
  exact (tauRoot_unique hn hm' 0 (tauRoot_pos hn hm 2) hQ).symm

/-- Reciprocity under endpoint swap (`main.tex` L536):
$(\tau_1^{(\mathrm{inv})})^{-1} = 1 / \tau_3 = \sigma_3$. -/
theorem inv_tauRoot_swap02 {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) :
    (tauRoot n ![m 2, m 1, m 0] 0)⁻¹ = sigmaRoot n m 2 := by
  rw [tauRoot_swap02 hn hm, ← sigmaRoot_eq_inv_tauRoot hn hm 2]

/-! ### Appendix B linear-dependence theorems -/

/-- **Redundancy of the $N$-th row-sum relation (`main.tex` L668–685)**: if $J : \mathrm{Fin}\, N
\to \mathrm{Fin}\, N \to E$ is antisymmetric and the first $N - 1$ row sums
$\sum_{j \ne i} J_{ij} = 0$ ($i < N - 1$) vanish, then the $N$-th row sum
$\sum_{j \ne N - 1} J_{N - 1, j} = 0$ vanishes automatically. -/
theorem sum_last_eq_zero_of_lt {N : ℕ} (hN : 0 < N) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (J : Fin N → Fin N → E) (hswap : ∀ i j, J j i = -J i j)
    (hprev : ∀ i : Fin N, i.1 < N - 1 → ∑ j ∈ Finset.univ.erase i, J i j = 0) :
    let last : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
    ∑ j ∈ Finset.univ.erase last, J last j = 0 := by
  intro last
  have hdiag (a : Fin N) : J a a = 0 := by
    have h2 : (2 : ℝ) • J a a = 0 := by
      rw [two_smul]; nth_rw 2 [hswap a a]; exact add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ i.1 < N - 1)
  have hS_row : ∑ i ∈ S, ∑ j : Fin N, J i j = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' : i.1 < N - 1 := (Finset.mem_filter.mp hi).2
    rw [← Finset.add_sum_erase Finset.univ (J i) (Finset.mem_univ i), hdiag i, zero_add]
    exact hprev i hi'
  have hsplit (i : Fin N) : ∑ j : Fin N, J i j =
      ∑ j ∈ S, J i j + J i last := by
    have hnot : Finset.univ.filter (fun j : Fin N ↦ ¬ j.1 < N - 1) = {last} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        not_lt, last]
      exact ⟨fun h ↦ le_antisymm (Nat.le_pred_of_lt j.isLt) h, fun h ↦ le_of_eq h.symm⟩
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j.1 < N - 1), hnot,
      Finset.sum_singleton]
  simp_rw [hsplit, Finset.sum_add_distrib] at hS_row
  have hSS : ∑ i ∈ S, ∑ j ∈ S, J i j = 0 := by
    rw [← Finset.sum_product']
    refine Finset.sum_involution (fun p _ ↦ (p.2, p.1))
      (fun p _ ↦ by rw [hswap p.1 p.2, add_neg_cancel]) ?_
      (fun _ hp ↦ Finset.mem_product.mpr ⟨(Finset.mem_product.mp hp).2,
        (Finset.mem_product.mp hp).1⟩) (fun _ _ ↦ rfl)
    rintro ⟨a, b⟩ _ hp hsame
    obtain rfl : b = a := (Prod.ext_iff.mp hsame).1
    rw [hdiag] at hp; exact hp rfl
  rw [hSS, zero_add] at hS_row
  have hS_erase : S = Finset.univ.erase last := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      Fin.ext_iff, and_true, last]
    exact ⟨Nat.ne_of_lt, fun h ↦ lt_of_le_of_ne (Nat.le_pred_of_lt i.isLt) h⟩
  have hneg : ∑ j ∈ Finset.univ.erase last, J last j = -∑ i ∈ S, J i last := by
    rw [hS_erase, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hswap j last
  rw [hneg, hS_row, neg_zero]

/-- **Redundancy of non-star triangle equations (`main.tex` L703–708)**: if an antisymmetric
family `J` satisfies Eq. `eqmotionphi:a` for every triangle sharing a fixed vertex `l`, then the
`F_{ijk}` cocycle implies Eq. `eqmotionphi:a` for all triangles `(i, j, k)`. -/
theorem eqmotionphi_of_vertex_triples {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (m : Fin N → ℝ) (v : OrderedPair N → E → ℝ)
    (q : OrderedPair N → E) (J : Fin N → Fin N → E) (hswap : ∀ a b, J b a = -J a b)
    (l : Fin N)
    (hl : ∀ a b : Fin N,
      (pairReducedMass m a b)⁻¹ • J a b + (pairReducedMass m b l)⁻¹ • J b l +
        (pairReducedMass m l a)⁻¹ • J l a = tripletForceResidual m v q a b l)
    (i j k : Fin N) :
    (pairReducedMass m i j)⁻¹ • J i j + (pairReducedMass m j k)⁻¹ • J j k +
      (pairReducedMass m k i)⁻¹ • J k i = tripletForceResidual m v q i j k := by
  rw [tripletForceResidual_cocycle m v q i j k l, ← hl i j, ← hl j k, ← hl k i]
  have hrev (a b : Fin N) : (pairReducedMass m b a)⁻¹ • J b a =
      -((pairReducedMass m a b)⁻¹ • J a b) := by
    rw [pairReducedMass_comm m b a, hswap a b, smul_neg]
  rw [hrev l i, hrev l j, hrev l k]
  abel

end Papers.arxiv_2410_14737

end
