module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iryna Yehorchenko, "Eikonal 2.0: General
   Solutions for Modified Eikonal Equations", arXiv:2412.09636 (v1),
   https://arxiv.org/abs/2412.09636v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09636.Symmetries

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Invariant Solutions and Zero-Rank Affine Characterization

Formalizes symmetry characteristics `Q_X[u]`, the invariant-solution predicate
`IsInvariantSolutionOn`, and the Section 2 result that every zero-rank affine solution of
`u_a u_a = F(u_t)` is a joint invariant solution of the commuting translation-shift generators
`∂_t + c₀ ∂_u` and `∂_{x_a} + c_a ∂_u` (and conversely), verified under standard Lean axioms.

## Main declarations

- `symmetryCharacteristic`, `IsInvariantSolutionOn`, `timeShiftSymm`, `spaceShiftSymm`.
- `isFirstOrderPdeSymmetryOn_timeShiftSymm`, `isFirstOrderPdeSymmetryOn_spaceShiftSymm`,
  `lieBracket_timeShiftSymm_spaceShiftSymm`.
- `isInvariantSolutionOn_affine_timeShift`, `isInvariantSolutionOn_affine_spaceShift`,
  `eq_affine_of_jointInvariantSolution`, `isModifiedEikonalSolOn_affine_and_invariant`.

## Source correspondence

- `main.tex` (`arXiv:2412.09636v1`): Section 2 (line 165).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_09636

open Filter Function Manifold Set Topology

/-! ### 1. Symmetry characteristics and zero-rank affine invariant solutions -/

section InvariantSolutions

variable {p n : ℕ}

/-- Characteristic `Q_X[u](z) = η(z, u(z)) - ∑_μ ξ^μ(z, u(z)) ∂_{z^μ} u(z)` of `X` on `u`. -/
def symmetryCharacteristic (X : ScalarPdeVectorField p) (u : (Fin p → ℝ) → ℝ)
    (z : Fin p → ℝ) : ℝ :=
  X.eta z (u z) - ∑ μ : Fin p, X.xi z (u z) μ * spatialPartial μ u z

/-- Unfolding of `symmetryCharacteristic X u z`. -/
theorem symmetryCharacteristic_def (X : ScalarPdeVectorField p) (u : (Fin p → ℝ) → ℝ)
    (z : Fin p → ℝ) :
    symmetryCharacteristic X u z =
      X.eta z (u z) - ∑ μ : Fin p, X.xi z (u z) μ * spatialPartial μ u z := by rfl

/-- Invariant solution predicate on `S ⊆ ℝᵖ`: `Q_X[u](z) = 0` for all `z ∈ S`. -/
def IsInvariantSolutionOn (S : Set (Fin p → ℝ)) (X : ScalarPdeVectorField p)
    (u : (Fin p → ℝ) → ℝ) : Prop :=
  ∀ z ∈ S, symmetryCharacteristic X u z = 0

/-- Equivalence unfolding `IsInvariantSolutionOn`. -/
@[simp] theorem isInvariantSolutionOn_iff (S : Set (Fin p → ℝ)) (X : ScalarPdeVectorField p)
    (u : (Fin p → ℝ) → ℝ) :
    IsInvariantSolutionOn S X u ↔ ∀ z ∈ S, symmetryCharacteristic X u z = 0 := by rfl

/-- Scalar multiple closure of invariant solutions in the symmetry generator. -/
theorem IsInvariantSolutionOn.smul {S : Set (Fin p → ℝ)} {X : ScalarPdeVectorField p}
    {u : (Fin p → ℝ) → ℝ} (hX : IsInvariantSolutionOn S X u) (k : ℝ) :
    IsInvariantSolutionOn S (k • X) u := fun z hz ↦ by
  have h := hX z hz; rw [symmetryCharacteristic_def] at h ⊢
  simp [mul_assoc, ← Finset.mul_sum, ← mul_sub, h]

/-- Additive closure of invariant solutions in the symmetry generator. -/
theorem IsInvariantSolutionOn.add {S : Set (Fin p → ℝ)} {X Y : ScalarPdeVectorField p}
    {u : (Fin p → ℝ) → ℝ} (hX : IsInvariantSolutionOn S X u) (hY : IsInvariantSolutionOn S Y u) :
    IsInvariantSolutionOn S (X + Y) u := fun z hz ↦ by
  have hx := hX z hz; have hy := hY z hz; rw [symmetryCharacteristic_def] at hx hy ⊢
  simp only [ScalarPdeVectorField.add_eta, ScalarPdeVectorField.add_xi, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]; linarith

/-- Time translation-shift generator `∂_t + c₀ ∂_u` in the Case 4 symmetry algebra. -/
def timeShiftSymm (n : ℕ) (c₀ : ℝ) : ScalarPdeVectorField (n + 1) :=
  timeTransSymm n + c₀ • fieldTransSymm n

/-- Unfolding of `timeShiftSymm`. -/
theorem timeShiftSymm_def (n : ℕ) (c₀ : ℝ) :
    timeShiftSymm n c₀ = timeTransSymm n + c₀ • fieldTransSymm n := by rfl

/-- Spatial translation-shift generator `∂_{x_a} + c_a ∂_u` in the Case 4 symmetry algebra. -/
def spaceShiftSymm {n : ℕ} (a : Fin n) (ca : ℝ) : ScalarPdeVectorField (n + 1) :=
  spaceTransSymm a + ca • fieldTransSymm n

/-- Unfolding of `spaceShiftSymm`. -/
theorem spaceShiftSymm_def {n : ℕ} (a : Fin n) (ca : ℝ) :
    spaceShiftSymm a ca = spaceTransSymm a + ca • fieldTransSymm n := by rfl

private lemma isFirstOrderPdeSymmetryOn_coordShift (S : Set (ScalarJet1 (n + 1)))
    (μ : Fin (n + 1)) (c : ℝ) {F : ℝ → ℝ} (hF : ∀ q ∈ S, DifferentiableAt ℝ F (q.2.2 0)) :
    IsFirstOrderPdeSymmetryOn S
      (ScalarPdeVectorField.coordTrans μ + c • fieldTransSymm n) (modifiedEikonalJet1 F) := by
  have hμ : IsFirstOrderPdeSymmetryOn S (ScalarPdeVectorField.coordTrans μ)
      (modifiedEikonalJet1 F) := (isFirstOrderPdeSymmetryOn_iff_jet1 ..).mpr fun q hq _ ↦ by
    rw [prolong1Action_modifiedEikonalJet1_of_hasDerivAt _ (hF q hq).hasDerivAt]; simp
  have hfs : (c • fieldTransSymm n).IsSmooth := by
    rw [fieldTransSymm_def]; exact ScalarPdeVectorField.isSmooth_fieldTrans.smul c
  exact hμ.add ((isFirstOrderPdeSymmetryOn_fieldTrans_modifiedEikonalJet1 S hF).smul c)
    (ScalarPdeVectorField.isSmooth_coordTrans μ) hfs

/-- `timeShiftSymm n c₀` is an on-shell symmetry of `u_a u_a = F(u_t)` on `S` when `F` is
differentiable at `q.2.2 0` for all `q ∈ S`. -/
theorem isFirstOrderPdeSymmetryOn_timeShiftSymm {n : ℕ} (S : Set (ScalarJet1 (n + 1)))
    (c₀ : ℝ) {F : ℝ → ℝ} (hF : ∀ q ∈ S, DifferentiableAt ℝ F (q.2.2 0)) :
    IsFirstOrderPdeSymmetryOn S (timeShiftSymm n c₀) (modifiedEikonalJet1 F) := by
  rw [timeShiftSymm_def, timeTransSymm_def]
  exact isFirstOrderPdeSymmetryOn_coordShift S 0 c₀ hF

/-- `spaceShiftSymm a ca` is an on-shell symmetry of `u_a u_a = F(u_t)` on `S` when `F` is
differentiable at `q.2.2 0` for all `q ∈ S`. -/
theorem isFirstOrderPdeSymmetryOn_spaceShiftSymm {n : ℕ} (S : Set (ScalarJet1 (n + 1)))
    (a : Fin n) (ca : ℝ) {F : ℝ → ℝ} (hF : ∀ q ∈ S, DifferentiableAt ℝ F (q.2.2 0)) :
    IsFirstOrderPdeSymmetryOn S (spaceShiftSymm a ca) (modifiedEikonalJet1 F) := by
  rw [spaceShiftSymm_def, spaceTransSymm_def]
  exact isFirstOrderPdeSymmetryOn_coordShift S a.succ ca hF

/-- The translation-shift generators `timeShiftSymm n c₀` and `spaceShiftSymm a ca` commute. -/
theorem lieBracket_timeShiftSymm_spaceShiftSymm (n : ℕ) (c₀ : ℝ) (a : Fin n) (ca : ℝ) :
    (timeShiftSymm n c₀).lieBracket (spaceShiftSymm a ca) = 0 := by
  ext z u i <;> simp [timeShiftSymm_def, spaceShiftSymm_def, timeTransSymm_def, spaceTransSymm_def,
    fieldTransSymm_def, ScalarPdeVectorField.actionBase_const]

private noncomputable def affineCLM (c₀ : ℝ) (cVec : Fin n → ℝ) : (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
  c₀ • ContinuousLinearMap.proj 0 + ∑ a : Fin n, cVec a • ContinuousLinearMap.proj a.succ

private lemma symmChar_coordShift (μ : Fin (n + 1)) (c : ℝ) (u : (Fin (n + 1) → ℝ) → ℝ)
    (z : Fin (n + 1) → ℝ) :
    symmetryCharacteristic (ScalarPdeVectorField.coordTrans μ + c • fieldTransSymm n) u z =
      c - spatialPartial μ u z := by
  rw [symmetryCharacteristic_def]
  simp only [fieldTransSymm_def, ScalarPdeVectorField.add_eta, ScalarPdeVectorField.smul_eta,
    ScalarPdeVectorField.coordTrans_eta, ScalarPdeVectorField.fieldTrans_eta,
    ScalarPdeVectorField.add_xi, ScalarPdeVectorField.smul_xi, ScalarPdeVectorField.coordTrans_xi,
    ScalarPdeVectorField.fieldTrans_xi, mul_one, zero_add, Pi.add_apply, Pi.zero_apply,
    smul_zero, add_zero]
  rw [Finset.sum_eq_single μ (fun ν _ hν ↦ by simp [hν]) (by simp)]; simp

private lemma isInvariantSolutionOn_affine_coordShift (μ : Fin (n + 1)) (c₀ : ℝ)
    (cVec : Fin n → ℝ) (c : ℝ) :
    IsInvariantSolutionOn Set.univ
      (ScalarPdeVectorField.coordTrans μ +
        (Fin.cases (motive := fun _ ↦ ℝ) c₀ cVec μ) • fieldTransSymm n)
      (fun z : Fin (n + 1) → ℝ ↦ c₀ * z 0 + (∑ a : Fin n, cVec a * z a.succ) + c) := by
  intro z _
  have hL : HasFDerivAt
      (fun w : Fin (n + 1) → ℝ ↦ c₀ * w 0 + (∑ a : Fin n, cVec a * w a.succ) + c)
      (affineCLM c₀ cVec) z := by
    simpa [affineCLM, smul_eq_mul] using (affineCLM c₀ cVec).hasFDerivAt.add_const c
  rw [symmChar_coordShift, spatialPartial_of_hasFDerivAt μ hL]
  rcases Fin.eq_zero_or_eq_succ μ with rfl | ⟨a, rfl⟩
  · simp [affineCLM]
  · simp [affineCLM, Pi.single_apply, Fin.succ_ne_zero]

/-- An affine function `u(z) = c₀ z₀ + ∑_a c_a z_{a+1} + c` is invariant under `∂_t + c₀ ∂_u`. -/
theorem isInvariantSolutionOn_affine_timeShift (c₀ : ℝ) (cVec : Fin n → ℝ) (c : ℝ) :
    IsInvariantSolutionOn Set.univ (timeShiftSymm n c₀)
      (fun z : Fin (n + 1) → ℝ ↦ c₀ * z 0 + (∑ a : Fin n, cVec a * z a.succ) + c) := by
  rw [timeShiftSymm_def, timeTransSymm_def]
  exact isInvariantSolutionOn_affine_coordShift 0 c₀ cVec c

/-- An affine function `u(z) = c₀ z₀ + ∑_a c_a z_{a+1} + c` is invariant under
`∂_{x_a} + c_a ∂_u` for every `a`. -/
theorem isInvariantSolutionOn_affine_spaceShift (c₀ : ℝ) (cVec : Fin n → ℝ) (c : ℝ)
    (a : Fin n) :
    IsInvariantSolutionOn Set.univ (spaceShiftSymm a (cVec a))
      (fun z : Fin (n + 1) → ℝ ↦ c₀ * z 0 + (∑ b : Fin n, cVec b * z b.succ) + c) := by
  rw [spaceShiftSymm_def, spaceTransSymm_def]
  exact isInvariantSolutionOn_affine_coordShift a.succ c₀ cVec c

/-- Any differentiable joint invariant solution of `timeShiftSymm n c₀` and
`spaceShiftSymm a (cVec a)` for all `a` is an affine function `c₀ z₀ + ∑_a c_a z_{a+1} + c`. -/
theorem eq_affine_of_jointInvariantSolution {u : (Fin (n + 1) → ℝ) → ℝ}
    (hu : Differentiable ℝ u) {c₀ : ℝ} {cVec : Fin n → ℝ}
    (h₀ : IsInvariantSolutionOn Set.univ (timeShiftSymm n c₀) u)
    (ha : ∀ a : Fin n, IsInvariantSolutionOn Set.univ (spaceShiftSymm a (cVec a)) u) :
    ∃ c : ℝ, ∀ z : Fin (n + 1) → ℝ, u z = c₀ * z 0 + (∑ a : Fin n, cVec a * z a.succ) + c := by
  let L := affineCLM c₀ cVec
  have hzero : ∀ z : Fin (n + 1) → ℝ, fderiv ℝ (fun w ↦ u w - L w) z = 0 := fun z ↦ by
    rw [fderiv_fun_sub (hu z) L.differentiableAt, L.hasFDerivAt.fderiv]
    refine ContinuousLinearMap.ext fun δz ↦ ?_
    have hp0 : spatialPartial 0 u z = c₀ := by
      have hz := h₀ z (Set.mem_univ z)
      rw [timeShiftSymm_def, timeTransSymm_def, symmChar_coordShift] at hz; linarith
    have hpa : ∀ a : Fin n, spatialPartial a.succ u z = cVec a := fun a ↦ by
      have hz := ha a z (Set.mem_univ z)
      rw [spaceShiftSymm_def, spaceTransSymm_def, symmChar_coordShift] at hz; linarith
    simp only [sub_apply, zero_apply, sub_eq_zero,
      fderiv_eq_spatialPartial_sum (hu z) δz, Fin.sum_univ_succ, hp0, hpa]
    simp [L, affineCLM, smul_eq_mul]
  have hconst := is_const_of_fderiv_eq_zero (hu.sub L.differentiable) hzero
  refine ⟨u 0, fun z ↦ ?_⟩
  have hz' : u z - L z = u 0 := by simpa [map_zero L] using hconst z 0
  have hLz : L z = c₀ * z 0 + ∑ a : Fin n, cVec a * z a.succ := by
    simp [L, affineCLM, smul_eq_mul]
  linarith

/-- Every affine zero-rank solution of `u_a u_a = F(u_t)` is a symmetry solution invariant under
the commuting Case 4 translation-shift algebra `{∂_t + c₀ ∂_u, ∂_{x_a} + c_a ∂_u}` on any jet
domain `S` where `F` is differentiable (Section 2, line 165). -/
theorem isModifiedEikonalSolOn_affine_and_invariant {S : Set (ScalarJet1 (n + 1))} {F : ℝ → ℝ}
    (hF : ∀ q ∈ S, DifferentiableAt ℝ F (q.2.2 0)) (c₀ : ℝ) (cVec : Fin n → ℝ) (c : ℝ)
    (hsol : ∑ a : Fin n, cVec a ^ 2 = F c₀) :
    let u : (Fin (n + 1) → ℝ) → ℝ := fun z ↦ c₀ * z 0 + (∑ a : Fin n, cVec a * z a.succ) + c
    IsModifiedEikonalSolOn F Set.univ (u ∘ spacetimeEquivPi n) ∧
      IsFirstOrderPdeSymmetryOn S (timeShiftSymm n c₀) (modifiedEikonalJet1 F) ∧
      (∀ a : Fin n, IsFirstOrderPdeSymmetryOn S (spaceShiftSymm a (cVec a))
        (modifiedEikonalJet1 F)) ∧
      IsInvariantSolutionOn Set.univ (timeShiftSymm n c₀) u ∧
      (∀ a : Fin n, IsInvariantSolutionOn Set.univ (spaceShiftSymm a (cVec a)) u) := by
  intro u
  let L : Spacetime n →L[ℝ] ℝ :=
    (affineCLM c₀ cVec).comp (spacetimeEquivPi n).toContinuousLinearMap
  have heq : (u ∘ spacetimeEquivPi n) = fun q : Spacetime n ↦ L q + c := funext fun q ↦ by
    simp [u, L, affineCLM, smul_eq_mul]
  have hLd : ∀ p : Spacetime n, HasFDerivAt (u ∘ spacetimeEquivPi n) L p := fun p ↦ by
    rw [heq]; exact L.hasFDerivAt.add_const c
  refine ⟨(isModifiedEikonalSolOn_iff F Set.univ _).mpr
      ⟨by rw [heq]; exact (L.contDiff.add contDiff_const).contDiffOn, fun p _ ↦ ?_⟩,
    isFirstOrderPdeSymmetryOn_timeShiftSymm S c₀ hF,
    fun a ↦ isFirstOrderPdeSymmetryOn_spaceShiftSymm S a (cVec a) hF,
    isInvariantSolutionOn_affine_timeShift c₀ cVec c,
    fun a ↦ isInvariantSolutionOn_affine_spaceShift c₀ cVec c a⟩
  rw [spaceGradNormSq_def, timeDeriv_eq_fderiv (hLd p).differentiableAt, (hLd p).fderiv]
  have hsp : ∀ a : Fin n, spaceDeriv a (u ∘ spacetimeEquivPi n) p = cVec a := fun a ↦ by
    rw [spaceDeriv_eq_fderiv (hLd p).differentiableAt a, (hLd p).fderiv]
    simp [L, affineCLM, spaceBasis_apply]
  have ht : L (1, 0) = c₀ := by simp [L, affineCLM]
  simp only [hsp, ht, hsol]

end InvariantSolutions

end Papers.arxiv_2412_09636
