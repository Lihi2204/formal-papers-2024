module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niclas Göring, Florian Hess, Manuel
   Brenner, Zahra Monfared, Daniel Durstewitz, "Out-of-Domain Generalization in Dynamical
   Systems Reconstruction", arXiv:2402.18377 (v2), https://arxiv.org/abs/2402.18377v2. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18377.Basics
public import Papers.arxiv_2402_18377.ErrataHelpers
public import Papers.arxiv_2402_18377.StrongPrior

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexample 4: Failure of Corollary E.7 Under Sublibrary Misspecification

This module formalizes Counterexample 4 for Appendix E.2 (,
`main.tex:1155-1169`) of `arXiv:2402.18377v2` under standard Lean axioms.

Corollary E.7 asserts that whenever an observed trajectory $\Gamma_{\bm{x}_0}$ solves an
algebraic equation in the predefined library $\mathcal{B}_L$, pruning basis functions to obtain a
sublibrary $\mathcal{B}_L' \subset \mathcal{B}_L$ yields a strictly learnable OODG problem.
Here we construct an explicit planar counterexample (`circleHopfLibrary` and its pruned sublibrary
`prunedRotationLibrary`) where `hopfFlow ∉ libraryFlowClass prunedRotationLibrary`: on the unit
circle $S^1$ (which as a 1D curve has 2D Lebesgue measure zero), the ground-truth Hopf-type flow
`hopfFlow` solves the algebraic constraints $x(x^2+y^2-1) = y(x^2+y^2-1) = 0$ and agrees
identically with the pruned rotation flow `rotFlow` (giving identical trajectories and occupation
measures at every $p \in S^1$ for all $T > 0$), `rotFlow` is the unique pruned-library flow
matching the trajectory from $(1, 0)$, yet off $S^1$ on the positive-measure test disk
$M_{\mathrm{test}} = \overline{B}((2, 0), 1/8)$ we have
$\mathcal{E}_{\mathrm{stat}}^{M_{\mathrm{test}}}(\mathrm{rotFlow}) > 0$. Thus
$f_{GT} \in \mathcal{B}_L'$ is necessary in Corollary E.7.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2402_18377

section Counterexample4

/-- Smoothly truncated 4-element 2D library spanning $\{-y, x, x(x^2+y^2-1), y(x^2+y^2-1)\}$. -/
def circleHopfLibrary (i : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⇑bump916 ((p 0) ^ 2 + (p 1) ^ 2) *
    match i with
    | ⟨0, _⟩ => -p 1
    | ⟨1, _⟩ => p 0
    | ⟨2, _⟩ => p 0 * ((p 0) ^ 2 + (p 1) ^ 2 - 1)
    | ⟨3, _⟩ => p 1 * ((p 0) ^ 2 + (p 1) ^ 2 - 1)

/-- Definitional equality for `circleHopfLibrary`. -/
lemma circleHopfLibrary_def :
    circleHopfLibrary = fun (i : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) ↦
      ⇑bump916 ((p 0) ^ 2 + (p 1) ^ 2) *
        match i with
        | ⟨0, _⟩ => -p 1
        | ⟨1, _⟩ => p 0
        | ⟨2, _⟩ => p 0 * ((p 0) ^ 2 + (p 1) ^ 2 - 1)
        | ⟨3, _⟩ => p 1 * ((p 0) ^ 2 + (p 1) ^ 2 - 1) := by
  funext i p; rw [circleHopfLibrary.eq_def]; fin_cases i <;> rfl

/-- Pointwise evaluation of `circleHopfLibrary`. -/
@[simp, grind =]
lemma circleHopfLibrary_apply (i : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) :
    circleHopfLibrary i p =
      ⇑bump916 ((p 0) ^ 2 + (p 1) ^ 2) *
        match i with
        | ⟨0, _⟩ => -p 1
        | ⟨1, _⟩ => p 0
        | ⟨2, _⟩ => p 0 * ((p 0) ^ 2 + (p 1) ^ 2 - 1)
        | ⟨3, _⟩ => p 1 * ((p 0) ^ 2 + (p 1) ^ 2 - 1) := by
  rw [circleHopfLibrary_def]

/-- Pruned 2-element sublibrary spanning $\{-y, x\}$. -/
def prunedRotationLibrary (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  circleHopfLibrary (Fin.castAdd 2 i) p

/-- Definitional equality for `prunedRotationLibrary`. -/
lemma prunedRotationLibrary_def :
    prunedRotationLibrary = fun (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) ↦
      circleHopfLibrary (Fin.castAdd 2 i) p := by
  funext i p; rw [prunedRotationLibrary]

/-- Pointwise evaluation of `prunedRotationLibrary`. -/
@[simp, grind =]
lemma prunedRotationLibrary_apply (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    prunedRotationLibrary i p = circleHopfLibrary (Fin.castAdd 2 i) p := by
  rw [prunedRotationLibrary_def]

/-- Every basis function in `circleHopfLibrary` is $C^1$. -/
lemma contDiff_circleHopfLibrary (i : Fin 4) : ContDiff ℝ 1 (circleHopfLibrary i) := by
  have hc0 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) := by
    rw [show (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) = ⇑coord2_0 from
      funext fun p ↦ (coord2_0_apply p).symm]
    exact coord2_0.contDiff
  have hc1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) := by
    rw [show (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) = ⇑coord2_1 from
      funext fun p ↦ (coord2_1_apply p).symm]
    exact coord2_1.contDiff
  have hr2 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0) ^ 2 + (p 1) ^ 2) :=
    (hc0.pow 2).add (hc1.pow 2)
  have hbump :
      ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦ ⇑bump916 ((p 0) ^ 2 + (p 1) ^ 2)) :=
    (bump916.contDiff : ContDiff ℝ (1 : ℕ∞) ⇑bump916).comp hr2
  fin_cases i
  · rw [show circleHopfLibrary ⟨0, by decide⟩ = _ from funext fun p ↦ circleHopfLibrary_apply _ p]
    exact hbump.mul hc1.neg
  · rw [show circleHopfLibrary ⟨1, by decide⟩ = _ from funext fun p ↦ circleHopfLibrary_apply _ p]
    exact hbump.mul hc0
  · rw [show circleHopfLibrary ⟨2, by decide⟩ = _ from funext fun p ↦ circleHopfLibrary_apply _ p]
    exact hbump.mul (hc0.mul (hr2.sub contDiff_const))
  · rw [show circleHopfLibrary ⟨3, by decide⟩ = _ from funext fun p ↦ circleHopfLibrary_apply _ p]
    exact hbump.mul (hc1.mul (hr2.sub contDiff_const))

/-- Every basis function in `prunedRotationLibrary` is $C^1$. -/
lemma contDiff_prunedRotationLibrary (i : Fin 2) : ContDiff ℝ 1 (prunedRotationLibrary i) := by
  simpa only [prunedRotationLibrary_def] using contDiff_circleHopfLibrary (Fin.castAdd 2 i)

private def hopfVF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  linearLibraryVF circleHopfLibrary !![1, 0; 0, 1; 1, 0; 0, 1]

private def rotVF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  linearLibraryVF prunedRotationLibrary !![1, 0; 0, 1]

private lemma rotVF_def : rotVF = linearLibraryVF prunedRotationLibrary !![1, 0; 0, 1] := rfl

private lemma contDiff_hopfVF : ContDiff ℝ 1 hopfVF := by
  have heq : hopfVF =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm ∘
        (fun p j ↦ ∑ i : Fin 4, (!![1, 0; 0, 1; 1, 0; 0, 1] : Matrix (Fin 4) (Fin 2) ℝ) i j *
          circleHopfLibrary i p) := by ext p j; simp [hopfVF, linearLibraryVF_apply]
  rw [heq]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun j ↦
      ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_circleHopfLibrary i))

private lemma contDiff_rotVF : ContDiff ℝ 1 rotVF := by
  have heq : rotVF =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm ∘
        (fun p j ↦ ∑ i : Fin 2, (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) i j *
          prunedRotationLibrary i p) := by ext p j; simp [rotVF, linearLibraryVF_apply]
  rw [heq]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun j ↦ ContDiff.sum fun i _ ↦
      contDiff_const.mul (contDiff_circleHopfLibrary (Fin.castAdd 2 i)))

private lemma bdd_hopfVF : ∃ M : ℝ, 0 ≤ M ∧ ∀ p : EuclideanSpace ℝ (Fin 2), ‖hopfVF p‖ ≤ M := by
  have h0 : ∀ p : EuclideanSpace ℝ (Fin 2), 16 ≤ (p 0) ^ 2 + (p 1) ^ 2 → ‖hopfVF p‖ = 0 := by
    intro p hp
    have hb : ⇑bump916 ((p 0) ^ 2 + (p 1) ^ 2) = 0 :=
      bump_zero_of_abs_ge bump916 (by
        rw [bump916_rOut, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]; exact hp)
    have hp0 : hopfVF p = 0 := by
      ext j; fin_cases j <;>
        simp [hopfVF, linearLibraryVF_apply, circleHopfLibrary_apply, hb]
    rw [hp0, norm_zero]
  simpa only [abs_norm] using bdd_of_support_closedBall4 contDiff_hopfVF.continuous.norm h0

private lemma bdd_rotVF : ∃ M : ℝ, 0 ≤ M ∧ ∀ p : EuclideanSpace ℝ (Fin 2), ‖rotVF p‖ ≤ M := by
  have h0 : ∀ p : EuclideanSpace ℝ (Fin 2), 16 ≤ (p 0) ^ 2 + (p 1) ^ 2 → ‖rotVF p‖ = 0 := by
    intro p hp
    have hb : ⇑bump916 ((p 0) ^ 2 + (p 1) ^ 2) = 0 :=
      bump_zero_of_abs_ge bump916 (by
        rw [bump916_rOut, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]; exact hp)
    have hp0 : rotVF p = 0 := by
      ext j; fin_cases j <;>
        simp [rotVF, linearLibraryVF_apply, prunedRotationLibrary_apply,
          circleHopfLibrary_apply, hb]
    rw [hp0, norm_zero]
  simpa only [abs_norm] using bdd_of_support_closedBall4 contDiff_rotVF.continuous.norm h0

/-- Ground-truth Hopf-type planar flow generated inside `circleHopfLibrary`. -/
def hopfFlow : Flow ℝ (EuclideanSpace ℝ (Fin 2)) :=
  twoDimFlow hopfVF contDiff_hopfVF bdd_hopfVF

private lemma hopfFlow_def : hopfFlow = twoDimFlow hopfVF contDiff_hopfVF bdd_hopfVF := rfl

/-- Reconstructed planar rotation flow generated inside `prunedRotationLibrary`. -/
def rotFlow : Flow ℝ (EuclideanSpace ℝ (Fin 2)) :=
  twoDimFlow rotVF contDiff_rotVF bdd_rotVF

private lemma rotFlow_def : rotFlow = twoDimFlow rotVF contDiff_rotVF bdd_rotVF := rfl

private lemma hopfVF_eq_of_sq_le9
    {p : EuclideanSpace ℝ (Fin 2)} (hp : (p 0) ^ 2 + (p 1) ^ 2 ≤ 9) :
    hopfVF p = mkVec2 (-p 1 + p 0 * ((p 0) ^ 2 + (p 1) ^ 2 - 1))
      (p 0 + p 1 * ((p 0) ^ 2 + (p 1) ^ 2 - 1)) := by
  have hb : ⇑bump916 ((p 0) ^ 2 + (p 1) ^ 2) = 1 :=
    bump_one_of_abs_le bump916 (by
      rw [bump916_rIn, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]; exact hp)
  ext j; fin_cases j <;>
    simp [hopfVF, linearLibraryVF_apply, Fin.sum_univ_four, circleHopfLibrary_apply, hb,
      mkVec2_zero, mkVec2_one]

private lemma rotVF_eq_of_sq_le9
    {p : EuclideanSpace ℝ (Fin 2)} (hp : (p 0) ^ 2 + (p 1) ^ 2 ≤ 9) :
    rotVF p = mkVec2 (-p 1) (p 0) := by
  have hb : ⇑bump916 ((p 0) ^ 2 + (p 1) ^ 2) = 1 :=
    bump_one_of_abs_le bump916 (by
      rw [bump916_rIn, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]; exact hp)
  ext j; fin_cases j <;>
    simp [rotVF, linearLibraryVF_apply, Fin.sum_univ_two, prunedRotationLibrary_apply,
      circleHopfLibrary_apply, hb, mkVec2_zero, mkVec2_one]

private lemma hopfFlow_eq_rotFlow_on_circle {p : EuclideanSpace ℝ (Fin 2)}
    (hp : (p 0) ^ 2 + (p 1) ^ 2 = 1) (t : ℝ) :
    hopfFlow t p = planarRotationFlow t p ∧ rotFlow t p = planarRotationFlow t p := by
  have hsq : ∀ s : ℝ, (planarRotationFlow s p 0) ^ 2 + (planarRotationFlow s p 1) ^ 2 ≤ 9 := by
    intro s; rw [planarRotation_sq_sum, hp]; norm_num
  have hhopf_deriv : ∀ s : ℝ,
      HasDerivAt (fun r ↦ planarRotationFlow r p) (hopfVF (planarRotationFlow s p)) s := by
    intro s
    rw [hopfVF_eq_of_sq_le9 (hsq s), planarRotation_sq_sum, hp]
    convert planarRotation_hasDerivAt p s using 1
    refine PiLp.ext fun j ↦ ?_; fin_cases j <;> simp [mkVec2_zero, mkVec2_one]
  have hrot_deriv : ∀ s : ℝ,
      HasDerivAt (fun r ↦ planarRotationFlow r p) (rotVF (planarRotationFlow s p)) s := by
    intro s; rw [rotVF_eq_of_sq_le9 (hsq s)]; exact planarRotation_hasDerivAt p s
  have h1 := twoDimFlow_eq_of_hasDerivAt hopfVF contDiff_hopfVF bdd_hopfVF hhopf_deriv t
  have h2 := twoDimFlow_eq_of_hasDerivAt rotVF contDiff_rotVF bdd_rotVF hrot_deriv t
  rw [planarRotationFlow.map_zero] at h1 h2
  rw [hopfFlow_def, rotFlow_def]; exact ⟨h1, h2⟩

private lemma hopfFlow_dist_positive_at_two :
    0 < slicedWassersteinOne (occupationMeasure hopfFlow (mkVec2 2 0) (1 / 32))
      (occupationMeasure rotFlow (mkVec2 2 0) (1 / 32)) := by
  let p₀ := mkVec2 2 0
  let T : ℝ := 1 / 32
  have hT : 0 < T := by norm_num
  refine lt_of_le_of_ne (slicedWassersteinOne_nonneg _ _) (fun hzero ↦ ?_)
  have heq_meas : occupationMeasure hopfFlow p₀ T = occupationMeasure rotFlow p₀ T :=
    (slicedWassersteinOne_occupationMeasure_eq_zero_iff hopfFlow rotFlow p₀ p₀ hT).mp hzero.symm
  let rSq : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ (q 0) ^ 2 + (q 1) ^ 2
  have hrSq_cont : Continuous rSq := by
    have h0 : Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 := by
      rw [show (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) = ⇑coord2_0 from
        funext fun q ↦ (coord2_0_apply q).symm]
      exact coord2_0.continuous
    have h1 : Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1 := by
      rw [show (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) = ⇑coord2_1 from
        funext fun q ↦ (coord2_1_apply q).symm]
      exact coord2_1.continuous
    exact (h0.pow 2).add (h1.pow 2)
  have hint_eq :
      ∫ s in (0 : ℝ)..T, rSq (hopfFlow s p₀) = ∫ s in (0 : ℝ)..T, rSq (rotFlow s p₀) := by
    have h1 := integral_occupationMeasure_eq hopfFlow p₀ hT hrSq_cont
    have h2 := integral_occupationMeasure_eq rotFlow p₀ hT hrSq_cont
    rw [heq_meas] at h1
    have h3 : T⁻¹ * ∫ s in (0 : ℝ)..T, rSq (hopfFlow s p₀) =
        T⁻¹ * ∫ s in (0 : ℝ)..T, rSq (rotFlow s p₀) := by
      simpa [smul_eq_mul] using h1.symm.trans h2
    exact mul_left_cancel₀ (inv_ne_zero hT.ne') h3
  have hrot_eq : ∀ s : ℝ, rotFlow s p₀ = planarRotationFlow s p₀ := by
    have hrot_deriv : ∀ s : ℝ,
        HasDerivAt (fun r ↦ planarRotationFlow r p₀) (rotVF (planarRotationFlow s p₀)) s := by
      intro s
      have hsq0 : (planarRotationFlow s p₀ 0) ^ 2 + (planarRotationFlow s p₀ 1) ^ 2 ≤ 9 := by
        have h1 := planarRotation_sq_sum p₀ s
        simp only [p₀, mkVec2_zero, mkVec2_one] at h1; linarith
      rw [rotVF_eq_of_sq_le9 hsq0]; exact planarRotation_hasDerivAt p₀ s
    intro s
    have h := twoDimFlow_eq_of_hasDerivAt rotVF contDiff_rotVF bdd_rotVF hrot_deriv s
    rw [planarRotationFlow.map_zero] at h; rw [rotFlow_def]; exact h
  have hrot_rSq : ∀ s : ℝ, rSq (rotFlow s p₀) = 4 := by
    intro s; rw [hrot_eq]; dsimp [rSq]
    have h1 := planarRotation_sq_sum p₀ s
    simp only [p₀, mkVec2_zero, mkVec2_one] at h1; exact h1.trans (by norm_num)
  let u : ℝ → ℝ := fun s ↦ rSq (hopfFlow s p₀)
  have hu_cont : Continuous u :=
    hrSq_cont.comp (hopfFlow.continuous continuous_id continuous_const)
  have hu0 : u 0 = 4 := by dsimp [u, rSq]; rw [hopfFlow.map_zero]; simp [p₀]; norm_num
  have hu_deriv_of_le9 : ∀ s : ℝ, u s ≤ 9 → HasDerivAt u (2 * u s * (u s - 1)) s := by
    intro s hs9
    have hd_flow : HasDerivAt (fun r ↦ hopfFlow r p₀) (hopfVF (hopfFlow s p₀)) s := by
      rw [hopfFlow_def]
      exact twoDimFlow_hasDerivAt hopfVF contDiff_hopfVF bdd_hopfVF p₀ s
    rw [hopfVF_eq_of_sq_le9 hs9] at hd_flow
    have hd0 : HasDerivAt (fun r ↦ hopfFlow r p₀ 0)
        (-hopfFlow s p₀ 1 + hopfFlow s p₀ 0 * ((hopfFlow s p₀ 0) ^ 2 + (hopfFlow s p₀ 1) ^ 2 - 1))
        s := by
      simpa only [Function.comp_def, coord2_0_apply, mkVec2_zero] using
        coord2_0.hasFDerivAt.comp_hasDerivAt s hd_flow
    have hd1 : HasDerivAt (fun r ↦ hopfFlow r p₀ 1)
        (hopfFlow s p₀ 0 + hopfFlow s p₀ 1 * ((hopfFlow s p₀ 0) ^ 2 + (hopfFlow s p₀ 1) ^ 2 - 1))
        s := by
      simpa only [Function.comp_def, coord2_1_apply, mkVec2_one] using
        coord2_1.hasFDerivAt.comp_hasDerivAt s hd_flow
    refine ((hd0.pow 2).add (hd1.pow 2)).congr_deriv ?_
    dsimp only [u, rSq, Nat.cast_ofNat]; ring
  have hu_le9 : ∀ s ∈ Icc (0 : ℝ) T, u s ≤ 9 := by
    intro s hs; by_contra hgt9; push Not at hgt9
    let S : Set ℝ := {r ∈ Icc 0 s | 9 ≤ u r}
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hu_cont)
    have hS_bdd : BddBelow S := ⟨0, fun _ hr ↦ hr.1.1⟩
    let s₁ := sInf S
    have hs₁_mem : s₁ ∈ S := hS_closed.csInf_mem ⟨s, ⟨hs.1, le_rfl⟩, hgt9.le⟩ hS_bdd
    have hs₁_pos : 0 < s₁ := lt_of_le_of_ne hs₁_mem.1.1 fun h0 ↦ by
      have h9 := hs₁_mem.2; rw [← h0, hu0] at h9; linarith
    have hu_le9_before : ∀ r ∈ Icc 0 s₁, u r ≤ 9 := by
      intro r hr; by_contra hgt; push Not at hgt
      have hr_eq : r = s₁ :=
        le_antisymm hr.2 (csInf_le hS_bdd ⟨⟨hr.1, hr.2.trans hs₁_mem.1.2⟩, hgt.le⟩)
      have hev : ∀ᶠ w in 𝓝 s₁, 9 < u w :=
        hu_cont.continuousAt.eventually (isOpen_Ioi.mem_nhds (hr_eq ▸ hgt))
      obtain ⟨w, hw_lt, hw_gt⟩ :=
        ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hs₁_pos)).exists
      have hw_le : s₁ ≤ w := csInf_le hS_bdd
        ⟨⟨hw_gt.1.le, hw_gt.2.le.trans hs₁_mem.1.2⟩, hw_lt.le⟩
      linarith [hw_gt.2]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u (fun r ↦ 2 * u r * (u r - 1)) hs₁_pos
      hu_cont.continuousOn (fun r hr ↦ hu_deriv_of_le9 r (hu_le9_before r ⟨hr.1.le, hr.2.le⟩))
    rw [sub_zero] at hslope
    have hc_le9 : u c ≤ 9 := hu_le9_before c ⟨hc.1.le, hc.2.le⟩
    have hc_ge0 : 0 ≤ u c := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hslope_le : 2 * u c * (u c - 1) ≤ 144 := by nlinarith
    have hdiff_eq : u s₁ - u 0 = (2 * u c * (u c - 1)) * s₁ :=
      (div_eq_iff hs₁_pos.ne').mp hslope.symm
    have hs₁_le_T : s₁ ≤ T := hs₁_mem.1.2.trans hs.2
    have h9_le : 9 ≤ u s₁ := hs₁_mem.2
    dsimp [T] at hs₁_le_T; nlinarith
  have hu_ge4 : ∀ s ∈ Icc (0 : ℝ) T, 4 ≤ u s := by
    intro s hs; by_contra hlt4; push Not at hlt4
    let S : Set ℝ := {r ∈ Icc 0 s | 4 ≤ u r}
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hu_cont)
    have hS_bdd : BddAbove S := ⟨s, fun _ hr ↦ hr.1.2⟩
    let s₁ := sSup S
    have hs₁_mem : s₁ ∈ S := hS_closed.csSup_mem ⟨0, ⟨le_rfl, hs.1⟩, hu0.ge⟩ hS_bdd
    have hs₁_lt_s : s₁ < s := lt_of_le_of_ne hs₁_mem.1.2 fun h ↦ by
      have h4 := hs₁_mem.2; rw [h] at h4; linarith
    have hu_lt4_after : ∀ r ∈ Ioc s₁ s, u r < 4 := by
      intro r hr; by_contra hge4; push Not at hge4
      exact not_lt.mpr (le_csSup hS_bdd ⟨⟨hs₁_mem.1.1.trans hr.1.le, hr.2⟩, hge4⟩) hr.1
    have hu_s₁_le : u s₁ ≤ 4 := by
      have htend_r : Tendsto u (𝓝[>] s₁) (𝓝 (u s₁)) := hu_cont.continuousWithinAt
      refine le_of_tendsto htend_r ?_
      filter_upwards [Ioo_mem_nhdsGT hs₁_lt_s] with r hr
      exact (hu_lt4_after r ⟨hr.1, hr.2.le⟩).le
    have hu_s₁_eq : u s₁ = 4 := le_antisymm hu_s₁_le hs₁_mem.2
    have hd_s₁ : HasDerivAt u 24 s₁ := by
      convert hu_deriv_of_le9 s₁ (by linarith [hu_s₁_eq]) using 1; rw [hu_s₁_eq]; norm_num
    have hslope : Tendsto (slope u s₁) (𝓝[>] s₁) (𝓝 24) :=
      (hasDerivAt_iff_tendsto_slope.mp hd_s₁).mono_left
        (nhdsWithin_mono s₁ fun _ (hr : s₁ < _) ↦ hr.ne')
    obtain ⟨r, hr_pos, hr_mem⟩ :=
      ((hslope.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 24))).and
        (Ioo_mem_nhdsGT hs₁_lt_s)).exists
    rw [slope_def_field] at hr_pos
    have hsub : 0 < r - s₁ := sub_pos.mpr hr_mem.1
    have hur_gt : 4 < u r := by
      have hnum := ((div_pos_iff.mp hr_pos).resolve_right (fun h ↦ by linarith [h.2])).1; linarith
    linarith [hu_lt4_after r ⟨hr_mem.1, hr_mem.2.le⟩]
  have hu_gt4_end : 4 < u T := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u (fun r ↦ 2 * u r * (u r - 1)) hT
      hu_cont.continuousOn (fun r hr ↦ hu_deriv_of_le9 r (hu_le9 r ⟨hr.1.le, hr.2.le⟩))
    rw [sub_zero] at hslope
    have hc4 : 4 ≤ u c := hu_ge4 c ⟨hc.1.le, hc.2.le⟩
    have hderiv_pos : 0 < 2 * u c * (u c - 1) := by nlinarith
    have hdiff_eq : u T - u 0 = (2 * u c * (u c - 1)) * T := (div_eq_iff hT.ne').mp hslope.symm
    nlinarith
  have hdiff_int_pos : 0 < ∫ s in (0 : ℝ)..T, (u s - 4) := by
    rw [intervalIntegral.integral_of_le hT.le]
    refine (integral_pos_iff_support_of_nonneg_ae ?_
      ((hu_cont.sub continuous_const).integrableOn_Ioc)).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact sub_nonneg.mpr (hu_ge4 s (Ioc_subset_Icc_self hs))
    · have hev : ∀ᶠ s in 𝓝[Ioc 0 T] T, 0 < u s - 4 :=
        (hu_cont.sub continuous_const).continuousWithinAt
          (isOpen_Ioi.mem_nhds (sub_pos.mpr hu_gt4_end))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      have hsub : Ioo (max 0 (T - δ)) T ⊆ Function.support (fun s ↦ u s - 4) ∩ Ioc 0 T := by
        intro s hs
        have hs_mem : s ∈ Ioc 0 T := ⟨lt_of_le_of_lt (le_max_left _ _) hs.1, hs.2.le⟩
        have hs_dist : dist s T < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2), neg_sub]
          linarith [le_max_right (0 : ℝ) (T - δ), hs.1]
        exact ⟨ne_of_gt (hball hs_dist hs_mem), hs_mem⟩
      rw [Measure.restrict_apply' measurableSet_Ioc]
      exact lt_of_lt_of_le (by rw [Real.volume_Ioo, ENNReal.ofReal_pos]; simp [hT, hδ])
        (measure_mono hsub)
  have hrot_int : ∫ s in (0 : ℝ)..T, rSq (rotFlow s p₀) = ∫ s in (0 : ℝ)..T, (4 : ℝ) := by
    simp_rw [hrot_rSq]
  have hcalc : ∫ s in (0 : ℝ)..T, (u s - 4) = 0 := by
    rw [intervalIntegral.integral_sub (hu_cont.intervalIntegrable 0 T)
      (continuous_const.intervalIntegrable 0 T)]
    have h1 : (∫ s in (0 : ℝ)..T, u s) = ∫ s in (0 : ℝ)..T, (4 : ℝ) := hint_eq.trans hrot_int
    linarith
  linarith

/-- **Counterexample 4 (Appendix E.2, Corollary E.7)**: In the 4-element $C^1$ library
`circleHopfLibrary`, `hopfFlow` lies outside `libraryFlowClass prunedRotationLibrary` yet
restricts on the unit circle $S^1$ to `rotFlow` (identical trajectories and occupation measures for
all $t \in \mathbb{R}$ and $T > 0$), every trajectory on $S^1$ solves the algebraic constraints of
`circleHopfLibrary`, `rotFlow` is the unique flow in `libraryFlowClass prunedRotationLibrary`
matching `hopfFlow` along $(1, 0)$, and on the positive-measure off-circle test disk
$M_{\mathrm{test}} = \overline{B}((2, 0), 1/8)$ every such pruned-library flow has
$\mathcal{E}_{\mathrm{stat}}^{M_{\mathrm{test}}}(\varphi_R) > 0$. Thus Corollary E.7 requires
$f_{GT} \in \mathcal{B}_L'$. -/
theorem sublibrary_misspecification_counterexample :
    let unitCircleSet : Set (EuclideanSpace ℝ (Fin 2)) := {p | (p 0) ^ 2 + (p 1) ^ 2 = 1}
    let M_test : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall (mkVec2 2 0) (1 / 8)
    (∀ i : Fin 4, ContDiff ℝ 1 (circleHopfLibrary i)) ∧
      (∀ i : Fin 2, ContDiff ℝ 1 (prunedRotationLibrary i)) ∧
      hopfFlow ∈ libraryFlowClass circleHopfLibrary ∧
      hopfFlow ∉ libraryFlowClass prunedRotationLibrary ∧
      rotFlow ∈ libraryFlowClass prunedRotationLibrary ∧
      (∀ p ∈ unitCircleSet, ∀ t : ℝ, hopfFlow t p = rotFlow t p) ∧
      (∀ p ∈ unitCircleSet, ∀ T > 0,
        occupationMeasure hopfFlow p T = occupationMeasure rotFlow p T ∧
          slicedWassersteinOne (occupationMeasure hopfFlow p T)
            (occupationMeasure rotFlow p T) = 0) ∧
      (∀ p ∈ unitCircleSet,
        SolvesAlgebraicEqOn circleHopfLibrary (fun t ↦ hopfFlow t p) (Icc 0 1)) ∧
      (∃ p₀ ∈ unitCircleSet,
        ¬ SolvesAlgebraicEqOn prunedRotationLibrary (fun t ↦ hopfFlow t p₀) (Icc 0 1)) ∧
      0 < statisticalError hopfFlow rotFlow (1 / 32) M_test ∧
      (∀ φR ∈ libraryFlowClass prunedRotationLibrary,
        (∀ T > 0, slicedWassersteinOne (occupationMeasure hopfFlow (mkVec2 1 0) T)
          (occupationMeasure φR (mkVec2 1 0) T) = 0) →
        φR = rotFlow ∧ 0 < statisticalError hopfFlow φR (1 / 32) M_test) := by
  intro unitCircleSet M_test
  have hhopf_in : hopfFlow ∈ libraryFlowClass circleHopfLibrary := by
    rw [mem_libraryFlowClass_iff]
    refine ⟨!![1, 0; 0, 1; 1, 0; 0, 1], fun p t ↦ ?_⟩
    rw [hopfFlow_def]
    exact twoDimFlow_hasDerivAt hopfVF contDiff_hopfVF bdd_hopfVF p t
  have hrot_in : rotFlow ∈ libraryFlowClass prunedRotationLibrary := by
    rw [mem_libraryFlowClass_iff]
    refine ⟨!![1, 0; 0, 1], fun p t ↦ ?_⟩
    rw [rotFlow_def]
    exact twoDimFlow_hasDerivAt rotVF contDiff_rotVF bdd_rotVF p t
  have htraj_eq : ∀ p ∈ unitCircleSet, ∀ t : ℝ, hopfFlow t p = rotFlow t p := fun p hp t ↦
    (hopfFlow_eq_rotFlow_on_circle hp t).1.trans (hopfFlow_eq_rotFlow_on_circle hp t).2.symm
  have htraj_occ : ∀ p ∈ unitCircleSet, ∀ T > 0,
      occupationMeasure hopfFlow p T = occupationMeasure rotFlow p T ∧
        slicedWassersteinOne (occupationMeasure hopfFlow p T)
          (occupationMeasure rotFlow p T) = 0 := by
    intro p hp T _
    have heq : occupationMeasure hopfFlow p T = occupationMeasure rotFlow p T :=
      occupationMeasure_congr_of_eqOn fun s _ ↦ htraj_eq p hp s
    exact ⟨heq, by rw [heq, slicedWassersteinOne_self]⟩
  have hcircle_alg : ∀ p ∈ unitCircleSet,
      SolvesAlgebraicEqOn circleHopfLibrary (fun t ↦ hopfFlow t p) (Icc 0 1) := by
    intro p hp; rw [solvesAlgebraicEqOn_def]
    refine ⟨![0, 0, 1, 0], ?_, fun t _ ↦ ?_⟩
    · intro h0; have h2 := congrFun h0 2; norm_num at h2
    · rw [(hopfFlow_eq_rotFlow_on_circle hp t).1]
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, zero_mul, zero_add, add_zero,
        circleHopfLibrary_apply]
      rw [planarRotation_sq_sum, hp]; ring
  have hcircle_nondeg : ∃ p₀ ∈ unitCircleSet,
      ¬ SolvesAlgebraicEqOn prunedRotationLibrary (fun t ↦ hopfFlow t p₀) (Icc 0 1) := by
    refine ⟨mkVec2 1 0, by simp [unitCircleSet, mkVec2_zero, mkVec2_one], ?_⟩
    rw [solvesAlgebraicEqOn_def]
    rintro ⟨θ, hθ_ne, hθ_eq⟩
    have hc0 : Fin.castAdd 2 (0 : Fin 2) = ⟨0, by decide⟩ := rfl
    have hc1 : Fin.castAdd 2 (1 : Fin 2) = ⟨1, by decide⟩ := rfl
    have heval : ∀ t ∈ Icc (0 : ℝ) 1, θ 0 * (-Real.sin t) + θ 1 * Real.cos t = 0 := by
      intro t ht
      have heq := hθ_eq t ht
      have hcirc0 : mkVec2 1 0 ∈ unitCircleSet := by simp [unitCircleSet]
      rw [(hopfFlow_eq_rotFlow_on_circle hcirc0 t).1] at heq
      simp only [Fin.sum_univ_two, prunedRotationLibrary_apply, hc0, hc1,
        circleHopfLibrary_apply] at heq
      rw [planarRotation_sq_sum] at heq
      have h1 : (mkVec2 1 0 0) ^ 2 + (mkVec2 1 0 1) ^ 2 = 1 := by
        simp [mkVec2_zero, mkVec2_one]
      rw [h1, bump_one_of_abs_le bump916 (by rw [bump916_rIn]; norm_num)] at heq
      simpa [planarRotationFlow_apply, planarRotationCLM_apply_zero,
        planarRotationCLM_apply_one, mkVec2_zero, mkVec2_one] using heq
    have e0 := heval 0 ⟨le_rfl, zero_le_one⟩
    have e1 := heval 1 ⟨zero_le_one, le_rfl⟩
    simp only [Real.sin_zero, neg_zero, mul_zero, Real.cos_zero, mul_one, zero_add] at e0
    rw [e0, zero_mul, add_zero] at e1
    have hsin1 : Real.sin 1 ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne'
    have hθ0 : θ 0 = 0 := by
      rcases mul_eq_zero.mp e1 with h | h
      · exact h
      · exact False.elim (hsin1 (neg_eq_zero.mp h))
    apply hθ_ne; ext i; fin_cases i <;> assumption
  have herr_test : 0 < statisticalError hopfFlow rotFlow (1 / 32) M_test := by
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
      slicedWassersteinOne (occupationMeasure hopfFlow p (1 / 32))
        (occupationMeasure rotFlow p (1 / 32))
    have hg_cont : Continuous g :=
      continuous_slicedWassersteinOne_occupationMeasure hopfFlow rotFlow (by norm_num)
    rw [statisticalError_def]
    refine (integral_pos_iff_support_of_nonneg_ae
      (.of_forall fun p ↦ slicedWassersteinOne_nonneg _ _)
      (hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall _ _))).mpr ?_
    let U : Set (EuclideanSpace ℝ (Fin 2)) :=
      {p | 0 < g p} ∩ Metric.ball (mkVec2 2 0) (1 / 8)
    have hU_open : IsOpen U := (isOpen_lt continuous_const hg_cont).inter Metric.isOpen_ball
    have hU_ne : U.Nonempty :=
      ⟨mkVec2 2 0, hopfFlow_dist_positive_at_two, Metric.mem_ball_self (by norm_num)⟩
    have hU_sub : U ⊆ Function.support g ∩ M_test := fun p hp ↦
      ⟨ne_of_gt hp.1, Metric.ball_subset_closedBall hp.2⟩
    rw [Measure.restrict_apply' measurableSet_closedBall]
    exact lt_of_lt_of_le (hU_open.measure_pos volume hU_ne) (measure_mono hU_sub)
  have huniq : ∀ φR ∈ libraryFlowClass prunedRotationLibrary,
      (∀ T > 0, slicedWassersteinOne (occupationMeasure hopfFlow (mkVec2 1 0) T)
        (occupationMeasure φR (mkVec2 1 0) T) = 0) →
      φR = rotFlow ∧ 0 < statisticalError hopfFlow φR (1 / 32) M_test := by
    intro φR hφR hmatch
    obtain ⟨θ, hθ_deriv⟩ := (mem_libraryFlowClass_iff _ _).mp hφR
    have hcirc0 : mkVec2 1 0 ∈ unitCircleSet := by
      simp [unitCircleSet, mkVec2_zero, mkVec2_one]
    have hocc : ∀ T > 0,
        occupationMeasure hopfFlow (mkVec2 1 0) T = occupationMeasure φR (mkVec2 1 0) T :=
      fun T hT ↦ (slicedWassersteinOne_occupationMeasure_eq_zero_iff hopfFlow φR _ _ hT).mp
        (hmatch T hT)
    have htraj : ∀ t ≥ 0, hopfFlow t (mkVec2 1 0) = φR t (mkVec2 1 0) :=
      fun t ht ↦ eqOn_Ici_of_occupationMeasure_eq hocc t ht
    have hv_eq : ∀ t > 0,
        linearLibraryVF prunedRotationLibrary θ (planarRotationFlow t (mkVec2 1 0)) =
          rotVF (planarRotationFlow t (mkVec2 1 0)) := by
      intro t ht
      have hev : (fun s ↦ φR s (mkVec2 1 0)) =ᶠ[𝓝 t]
          (fun s ↦ planarRotationFlow s (mkVec2 1 0)) := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
        exact (htraj s hs.le).symm.trans (hopfFlow_eq_rotFlow_on_circle hcirc0 s).1
      have h1 : HasDerivAt (fun s ↦ planarRotationFlow s (mkVec2 1 0))
          (linearLibraryVF prunedRotationLibrary θ (planarRotationFlow t (mkVec2 1 0))) t := by
        have hd := (hθ_deriv (mkVec2 1 0) t).congr_of_eventuallyEq hev.symm
        simpa only [(htraj t ht.le).symm.trans
          (hopfFlow_eq_rotFlow_on_circle hcirc0 t).1] using hd
      have h2 : HasDerivAt (fun s ↦ planarRotationFlow s (mkVec2 1 0))
          (rotVF (planarRotationFlow t (mkVec2 1 0))) t := by
        have hsq : (planarRotationFlow t (mkVec2 1 0) 0) ^ 2 +
            (planarRotationFlow t (mkVec2 1 0) 1) ^ 2 ≤ 9 := by
          rw [planarRotation_sq_sum]; simp [mkVec2_zero, mkVec2_one]
        rw [rotVF_eq_of_sq_le9 hsq]; exact planarRotation_hasDerivAt _ t
      exact h1.unique h2
    have hrot_pi2 : planarRotationFlow (Real.pi / 2) (mkVec2 1 0) = mkVec2 0 1 := by
      ext i; fin_cases i <;>
        simp [planarRotationFlow_apply, planarRotationCLM_apply_zero,
          planarRotationCLM_apply_one, mkVec2_zero, mkVec2_one,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hrot_pi : planarRotationFlow Real.pi (mkVec2 1 0) = mkVec2 (-1) 0 := by
      ext i; fin_cases i <;>
        simp [planarRotationFlow_apply, planarRotationCLM_apply_zero,
          planarRotationCLM_apply_one, mkVec2_zero, mkVec2_one, Real.cos_pi, Real.sin_pi]
    have hsq01 : (mkVec2 0 1 0) ^ 2 + (mkVec2 0 1 1) ^ 2 ≤ 9 := by
      simp [mkVec2_zero, mkVec2_one]
    have hsq10 : (mkVec2 (-1) 0 0) ^ 2 + (mkVec2 (-1) 0 1) ^ 2 ≤ 9 := by
      simp [mkVec2_zero, mkVec2_one]
    have hb01 : ⇑bump916 ((0 : ℝ) ^ 2 + 1 ^ 2) = 1 :=
      bump_one_of_abs_le bump916 (by rw [bump916_rIn]; norm_num)
    have hb10 : ⇑bump916 ((-1 : ℝ) ^ 2 + 0 ^ 2) = 1 :=
      bump_one_of_abs_le bump916 (by rw [bump916_rIn]; norm_num)
    have hc0 : Fin.castAdd 2 (0 : Fin 2) = ⟨0, by decide⟩ := rfl
    have hc1 : Fin.castAdd 2 (1 : Fin 2) = ⟨1, by decide⟩ := rfl
    have heq_pi2 := hv_eq (Real.pi / 2) (half_pos Real.pi_pos)
    rw [hrot_pi2, rotVF_eq_of_sq_le9 hsq01] at heq_pi2
    have h00 : θ 0 0 = 1 := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq_pi2
      simp only [linearLibraryVF_apply, Fin.sum_univ_two, prunedRotationLibrary_apply,
        hc0, hc1, circleHopfLibrary_apply, mkVec2_zero, mkVec2_one] at h0
      rw [hb01] at h0; linarith
    have h01 : θ 0 1 = 0 := by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq_pi2
      simp only [linearLibraryVF_apply, Fin.sum_univ_two, prunedRotationLibrary_apply,
        hc0, hc1, circleHopfLibrary_apply, mkVec2_zero, mkVec2_one] at h1
      rw [hb01] at h1; linarith
    have heq_pi := hv_eq Real.pi Real.pi_pos
    rw [hrot_pi, rotVF_eq_of_sq_le9 hsq10] at heq_pi
    have h10 : θ 1 0 = 0 := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq_pi
      simp only [linearLibraryVF_apply, Fin.sum_univ_two, prunedRotationLibrary_apply,
        hc0, hc1, circleHopfLibrary_apply, mkVec2_zero, mkVec2_one] at h0
      rw [hb10] at h0; linarith
    have h11 : θ 1 1 = 1 := by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq_pi
      simp only [linearLibraryVF_apply, Fin.sum_univ_two, prunedRotationLibrary_apply,
        hc0, hc1, circleHopfLibrary_apply, mkVec2_zero, mkVec2_one] at h1
      rw [hb10] at h1; linarith
    have hθ_eq : θ = !![1, 0; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
    have hrot_deriv : ∀ x t, HasDerivAt (fun s ↦ φR s x) (rotVF (φR t x)) t := by
      intro x t
      rw [rotVF_def, ← hθ_eq]; exact hθ_deriv x t
    have hφR_eq : φR = rotFlow := by
      refine Flow.ext fun t x ↦ ?_
      have h := twoDimFlow_eq_of_hasDerivAt rotVF contDiff_rotVF bdd_rotVF (hrot_deriv x) t
      rw [φR.map_zero, ← rotFlow_def] at h
      exact h.symm
    exact ⟨hφR_eq, hφR_eq ▸ herr_test⟩
  have hhopf_notin : hopfFlow ∉ libraryFlowClass prunedRotationLibrary := by
    intro hmem
    have hself : ∀ T > 0, slicedWassersteinOne (occupationMeasure hopfFlow (mkVec2 1 0) T)
        (occupationMeasure hopfFlow (mkVec2 1 0) T) = 0 :=
      fun _ _ ↦ slicedWassersteinOne_self _
    have hpos := (huniq hopfFlow hmem hself).2
    rw [statisticalError_self] at hpos
    exact lt_irrefl _ hpos
  exact ⟨contDiff_circleHopfLibrary, contDiff_prunedRotationLibrary, hhopf_in, hhopf_notin,
    hrot_in, htraj_eq, htraj_occ, hcircle_alg, hcircle_nondeg, herr_test, huniq⟩

end Counterexample4

end Papers.arxiv_2402_18377
