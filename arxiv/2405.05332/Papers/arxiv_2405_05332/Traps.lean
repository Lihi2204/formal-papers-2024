module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita A. Nemkov, Evgeniy O. Kiktenko,
   Aleksey K. Fedorov, "Barren plateaus are swamped with traps", arXiv:2405.05332,
   https://arxiv.org/abs/2405.05332, DOI: https://doi.org/10.1103/PhysRevA.111.012441. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05332.CliffordVQA
public import Papers.arxiv_2405_05332.Concentration
public import Papers.arxiv_2405_05332.PauliClifford
public import Papers.arxiv_2405_05332.TrigPoly
public import Papers.arxiv_2405_05332.VariationalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Barren Plateau Traps: Theorem 2

This module formalizes approximate critical points, approximate local minima, and **Theorem 2**
(`\label{thm minima}`, Section 3.2) from *Barren plateaus are swamped with traps*
(`arXiv:2405.05332`), establishing sharp non-asymptotic and asymptotic probability lower bounds for
both uniform free parameters (`thm_minima_uniform`) and Clifford free parameters
(`thm_minima_clifford`).

## Main definitions

* `IsApproxCriticalPoint`: `ε`-approximate critical point (`∀ k, |∂_k L(φ)| ≤ ε`, Section 3.2).
* `IsApproxLocalMin`: `ε`-approximate local minimum (`∀ k, |∂_k L(φ)| ≤ ε` and
  `∇² L(φ) + √ε · I ≽ 0`, equivalent to `λ_min(∇² L(φ)) ≥ -√ε`).
* `ShiftedWithinTwo`: fixed-coordinate configurations `θ'` differing from `θ` by `±π/2` in at most
  two fixed coordinates.
* `CliffordShiftedWithinTwo`: discrete Clifford-grid analogue on `Fin 4`.

## Main results

* `isApproxLocalMin_iff_eigenvalues`, `isApproxLocalMin_zero_iff`: spectral characterizations of
  `IsApproxLocalMin`.
* `thm_minima_uniform`: sharp **Theorem 2(i)** bound showing that uniform random free parameters
  yield an `ε`-approximate local minimum except with probability `≤ (m / ε² + m² / ε) v`.
* `thm_minima_clifford`: sharp **Theorem 2(ii)** bound showing that random Clifford free parameters
  yield a `0`-approximate local minimum with probability `≥ 1 - (2 m + 4 m²) v`.
* `thm_minima_asymptotic`: asymptotic corollary matching `1 - O(ε^{-2} (b')^{-n})` and
  `1 - O((b')^{-n})` for polynomially sized circuits.
-/

public section

namespace Papers.arxiv_2405_05332

open Matrix MeasureTheory ProbabilityTheory Finset
open Cslib.BitString Cslib.Quantum
open scoped ENNReal

/-! ### Approximate critical points and approximate local minima (Section 3.2) -/

/-- A point `φ` is an `ε`-approximate critical point of `L` if `‖∇ L(φ)‖_∞ ≤ ε`
(Section 3.2, line 197). -/
def IsApproxCriticalPoint {m : ℕ} (L : (Fin m → ℝ) → ℝ) (ε : ℝ) (φ : Fin m → ℝ) : Prop :=
  ∀ k : Fin m, |partialDeriv k L φ| ≤ ε

/-- A point `φ` is an `ε`-approximate local minimum of `L` if `‖∇ L(φ)‖_∞ ≤ ε` and
`∇² L(φ) + √ε · I` is positive semidefinite (equivalently `λ_min(∇² L(φ)) ≥ -√ε`,
Section 3.2, line 198). -/
def IsApproxLocalMin {m : ℕ} (L : (Fin m → ℝ) → ℝ) (ε : ℝ) (φ : Fin m → ℝ) : Prop :=
  IsApproxCriticalPoint L ε φ ∧
    (hessianMatrix L φ + Real.sqrt ε • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef

/-- Unfolding characterization of `IsApproxCriticalPoint`. -/
theorem isApproxCriticalPoint_iff {m : ℕ} (L : (Fin m → ℝ) → ℝ) (ε : ℝ) (φ : Fin m → ℝ) :
    IsApproxCriticalPoint L ε φ ↔ ∀ k : Fin m, |partialDeriv k L φ| ≤ ε :=
  Iff.rfl

/-- Unfolding characterization of `IsApproxLocalMin`. -/
theorem isApproxLocalMin_iff {m : ℕ} (L : (Fin m → ℝ) → ℝ) (ε : ℝ) (φ : Fin m → ℝ) :
    IsApproxLocalMin L ε φ ↔
      (∀ k : Fin m, |partialDeriv k L φ| ≤ ε) ∧
        (hessianMatrix L φ + Real.sqrt ε • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef :=
  Iff.rfl

/-- Spectral characterization of `IsApproxLocalMin`: for symmetric Hessian `H = ∇² L(φ)`,
`IsApproxLocalMin L ε φ` holds iff `∀ k, |∂_k L(φ)| ≤ ε` and every eigenvalue of `H` is at least
`-√ε` (Section 3.2, line 198). -/
theorem isApproxLocalMin_iff_eigenvalues {m : ℕ} {L : (Fin m → ℝ) → ℝ} {ε : ℝ} {φ : Fin m → ℝ}
    (hH : (hessianMatrix L φ).IsHermitian) :
    IsApproxLocalMin L ε φ ↔
      (∀ k : Fin m, |partialDeriv k L φ| ≤ ε) ∧
        ∀ j : Fin m, -Real.sqrt ε ≤ hH.eigenvalues j := by
  constructor
  · rintro ⟨hcrit, hpsd⟩
    refine ⟨hcrit, fun j ↦ ?_⟩
    let v : Fin m → ℝ := ⇑(hH.eigenvectorBasis j)
    have hv_norm : v ⬝ᵥ v = 1 := by
      have h1 : ‖hH.eigenvectorBasis j‖ ^ 2 = 1 := by
        rw [hH.eigenvectorBasis.orthonormal.1 j, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [v, dotProduct, Real.norm_eq_abs, sq_abs, sq] using h1
    have hv_eig : v ⬝ᵥ (hessianMatrix L φ *ᵥ v) = hH.eigenvalues j := by
      simpa [v, RCLike.re_to_real, star_trivial] using (hH.eigenvalues_eq j).symm
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
    simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul] at hq
    change 0 ≤ v ⬝ᵥ (hessianMatrix L φ *ᵥ v) + Real.sqrt ε * (v ⬝ᵥ v) at hq
    rw [hv_eig, hv_norm, mul_one] at hq
    linarith
  · rintro ⟨hcrit, heig⟩
    refine ⟨hcrit, ?_⟩
    have hHerm : (hessianMatrix L φ + Real.sqrt ε • (1 : Matrix (Fin m) (Fin m) ℝ)).IsHermitian :=
      hH.add (by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one])
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun v ↦ ?_⟩
    let U : Matrix (Fin m) (Fin m) ℝ := hH.eigenvectorUnitary.1
    let w : Fin m → ℝ := Uᴴ *ᵥ v
    have hspec : hessianMatrix L φ = U * Matrix.diagonal hH.eigenvalues * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id,
        star_eq_conjTranspose] using hH.spectral_theorem
    have hU : U * Uᴴ = 1 := by
      simpa [U, star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    have hvU : v ᵥ* U = w := by
      simp only [w, Matrix.conjTranspose_eq_transpose_of_trivial]
      simpa [Matrix.transpose_transpose] using (Matrix.vecMul_transpose Uᵀ v)
    have hvv : v ⬝ᵥ v = w ⬝ᵥ w := by
      calc
        v ⬝ᵥ v = v ⬝ᵥ ((U * Uᴴ) *ᵥ v) := by rw [hU, Matrix.one_mulVec]
        _ = v ⬝ᵥ (U *ᵥ w) := by simp only [w, Matrix.mulVec_mulVec]
        _ = (v ᵥ* U) ⬝ᵥ w := Matrix.dotProduct_mulVec v U w
        _ = w ⬝ᵥ w := by rw [hvU]
    have hHv : v ⬝ᵥ (hessianMatrix L φ *ᵥ v) = ∑ j : Fin m, hH.eigenvalues j * w j ^ 2 := by
      have hstep : v ⬝ᵥ (hessianMatrix L φ *ᵥ v) =
          v ⬝ᵥ ((U * Matrix.diagonal hH.eigenvalues * Uᴴ) *ᵥ v) := by
        conv_lhs => rw [hspec]
      calc
        v ⬝ᵥ (hessianMatrix L φ *ᵥ v)
          = v ⬝ᵥ ((U * Matrix.diagonal hH.eigenvalues * Uᴴ) *ᵥ v) := hstep
        _ = v ⬝ᵥ (U *ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ w)) := by
            simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (v ᵥ* U) ⬝ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ w) := Matrix.dotProduct_mulVec v U _
        _ = w ⬝ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ w) := by rw [hvU]
        _ = ∑ j : Fin m, hH.eigenvalues j * w j ^ 2 := by
            simp only [dotProduct, Matrix.mulVec_diagonal]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    change 0 ≤ v ⬝ᵥ (hessianMatrix L φ *ᵥ v) + Real.sqrt ε * (v ⬝ᵥ v)
    rw [hHv, hvv, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hj := heig j
    nlinarith [sq_nonneg (w j)]

/-- At `ε = 0`, `IsApproxLocalMin L 0 φ` means vanishing gradient and positive semidefinite Hessian
(Section 3.2, Theorem 2(ii)). -/
theorem isApproxLocalMin_zero_iff {m : ℕ} (L : (Fin m → ℝ) → ℝ) (φ : Fin m → ℝ) :
    IsApproxLocalMin L 0 φ ↔
      (∀ k : Fin m, partialDeriv k L φ = 0) ∧ (hessianMatrix L φ).PosSemidef := by
  simp only [IsApproxLocalMin, IsApproxCriticalPoint, Real.sqrt_zero, zero_smul, add_zero,
    abs_nonpos_iff]

/-! ### Shifts of fixed coordinates within at most two `±π/2` steps -/

/-- Fixed-coordinate vector `θ'` obtained from `θ` by shifting at most two fixed coordinates by
`±π/2` (Theorem 2, Assumption 3). -/
def ShiftedWithinTwo {m : ℕ} (free : Finset (Fin m))
    (θ θ' : {k : Fin m // k ∉ free} → ℝ) : Prop :=
  θ' = θ ∨
    (∃ (k : {k : Fin m // k ∉ free}) (s : Bool),
      θ' = θ + Pi.single k (signVal s * (Real.pi / 2))) ∨
    (∃ (k l : {k : Fin m // k ∉ free}) (s₁ s₂ : Bool),
      θ' = θ + Pi.single k (signVal s₁ * (Real.pi / 2)) +
        Pi.single l (signVal s₂ * (Real.pi / 2)))

/-- Unfolding characterization of `ShiftedWithinTwo`. -/
theorem shiftedWithinTwo_iff {m : ℕ} (free : Finset (Fin m))
    (θ θ' : {k : Fin m // k ∉ free} → ℝ) :
    ShiftedWithinTwo free θ θ' ↔
      θ' = θ ∨
        (∃ (k : {k : Fin m // k ∉ free}) (s : Bool),
          θ' = θ + Pi.single k (signVal s * (Real.pi / 2))) ∨
        (∃ (k l : {k : Fin m // k ∉ free}) (s₁ s₂ : Bool),
          θ' = θ + Pi.single k (signVal s₁ * (Real.pi / 2)) +
            Pi.single l (signVal s₂ * (Real.pi / 2))) :=
  Iff.rfl

/-- Discrete Clifford-grid analogue of `ShiftedWithinTwo`: fixed Clifford index `a'` obtained from
`a` by shifting at most two fixed coordinates by `±1` in `Fin 4`. -/
def CliffordShiftedWithinTwo {m : ℕ} (free : Finset (Fin m))
    (a a' : {k : Fin m // k ∉ free} → Fin 4) : Prop :=
  a' = a ∨
    (∃ (k : {k : Fin m // k ∉ free}) (s : Bool),
      a' = Function.update a k (a k + if s then -1 else 1)) ∨
    (∃ (k l : {k : Fin m // k ∉ free}) (s₁ s₂ : Bool),
      let a₁ := Function.update a k (a k + if s₁ then -1 else 1)
      a' = Function.update a₁ l (a₁ l + if s₂ then -1 else 1))

/-- Unfolding characterization of `CliffordShiftedWithinTwo`. -/
theorem cliffordShiftedWithinTwo_iff {m : ℕ} (free : Finset (Fin m))
    (a a' : {k : Fin m // k ∉ free} → Fin 4) :
    CliffordShiftedWithinTwo free a a' ↔
      a' = a ∨
        (∃ (k : {k : Fin m // k ∉ free}) (s : Bool),
          a' = Function.update a k (a k + if s then -1 else 1)) ∨
        (∃ (k l : {k : Fin m // k ∉ free}) (s₁ s₂ : Bool),
          let a₁ := Function.update a k (a k + if s₁ then -1 else 1)
          a' = Function.update a₁ l (a₁ l + if s₂ then -1 else 1)) :=
  Iff.rfl

private theorem mergeSplit_add_single_split {m : ℕ} (free : Finset (Fin m))
    (θ : {k : Fin m // k ∉ free} → ℝ) (k : Fin m) (s : Bool) :
    ∃ (θ' : {j : Fin m // j ∉ free} → ℝ) (δ : {j : Fin m // j ∈ free} → ℝ),
      (θ' = θ ∨ ∃ (k' : {j : Fin m // j ∉ free}),
        θ' = θ + Pi.single k' (signVal s * (Real.pi / 2))) ∧
      ∀ φ : {j : Fin m // j ∈ free} → ℝ,
        mergeSplit free θ φ + Pi.single k (signVal s * (Real.pi / 2)) =
          mergeSplit free θ' (φ + δ) := by
  by_cases hk : k ∈ free
  · refine ⟨θ, Pi.single ⟨k, hk⟩ (signVal s * (Real.pi / 2)), Or.inl rfl, fun φ ↦ ?_⟩
    ext j
    by_cases hjk : j = k
    · subst hjk; simp [hk]
    · by_cases hj : j ∈ free
      · have hne : (⟨j, hj⟩ : {x : Fin m // x ∈ free}) ≠ ⟨k, hk⟩ :=
          fun h ↦ hjk (congrArg Subtype.val h)
        simp [hj, hjk, hne]
      · simp [hj, hjk]
  · refine ⟨θ + Pi.single ⟨k, hk⟩ (signVal s * (Real.pi / 2)), 0,
      Or.inr ⟨⟨k, hk⟩, rfl⟩, fun φ ↦ ?_⟩
    ext j
    by_cases hjk : j = k
    · subst hjk; simp [hk]
    · by_cases hj : j ∈ free
      · simp [hj, hjk]
      · have hne : (⟨j, hj⟩ : {x : Fin m // x ∉ free}) ≠ ⟨k, hk⟩ :=
          fun h ↦ hjk (congrArg Subtype.val h)
        simp [hj, hjk, hne]

private theorem mergeSplit_add_two_singles_split {m : ℕ} (free : Finset (Fin m))
    (θ : {k : Fin m // k ∉ free} → ℝ) (k l : Fin m) (s₁ s₂ : Bool) :
    ∃ (θ' : {j : Fin m // j ∉ free} → ℝ) (δ : {j : Fin m // j ∈ free} → ℝ),
      ShiftedWithinTwo free θ θ' ∧
      ∀ φ : {j : Fin m // j ∈ free} → ℝ,
        mergeSplit free θ φ + Pi.single k (signVal s₁ * (Real.pi / 2)) +
            Pi.single l (signVal s₂ * (Real.pi / 2)) =
          mergeSplit free θ' (φ + δ) := by
  rcases mergeSplit_add_single_split free θ k s₁ with ⟨θ₁, δ₁, hθ₁, hEq₁⟩
  rcases mergeSplit_add_single_split free θ₁ l s₂ with ⟨θ₂, δ₂, hθ₂, hEq₂⟩
  refine ⟨θ₂, δ₁ + δ₂, ?_, fun φ ↦ ?_⟩
  · rcases hθ₁ with rfl | ⟨k', rfl⟩
    · rcases hθ₂ with rfl | ⟨l', rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨l', s₂, rfl⟩)
    · rcases hθ₂ with rfl | ⟨l', rfl⟩
      · exact Or.inr (Or.inl ⟨k', s₁, rfl⟩)
      · exact Or.inr (Or.inr ⟨k', l', s₁, s₂, rfl⟩)
  · rw [hEq₁ φ, hEq₂ (φ + δ₁), add_assoc]

/-! ### Second-moment derivative bounds on restricted slices -/

/-- Second moment of a partial derivative `∂_k F(θ, φ)` over free variables `φ` is bounded by `v`
whenever `E_φ[F(θ', φ)^2] ≤ v` for all `θ'` shifted in at most one fixed coordinate. -/
theorem integral_sq_partialDeriv_restrictFree_le {m : ℕ}
    {F : (Fin m → ℝ) → ℝ} (hF : IsTrigPolyDegOne F)
    (free : Finset (Fin m)) (θ : {k : Fin m // k ∉ free} → ℝ) {v : ℝ}
    (hv : ∀ θ' : {k : Fin m // k ∉ free} → ℝ, ShiftedWithinTwo free θ θ' →
      ∫ φ, F (mergeSplit free θ' φ) ^ 2
        ∂uniformAnglePiMeasure {k : Fin m // k ∈ free} ≤ v)
    (k : Fin m) :
    ∫ φ, partialDeriv k F (mergeSplit free θ φ) ^ 2
      ∂uniformAnglePiMeasure {k : Fin m // k ∈ free} ≤ v := by
  rcases mergeSplit_add_single_split free θ k false with ⟨θ₁, δ₁, hθ₁, hEq₁⟩
  rcases mergeSplit_add_single_split free θ k true with ⟨θ₂, δ₂, hθ₂, hEq₂⟩
  have hs₁ : ShiftedWithinTwo free θ θ₁ := by
    rcases hθ₁ with rfl | ⟨k', rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨k', false, rfl⟩)
  have hs₂ : ShiftedWithinTwo free θ θ₂ := by
    rcases hθ₂ with rfl | ⟨k', rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨k', true, rfl⟩)
  have hplus : ∀ φ, mergeSplit free θ φ + Pi.single k (Real.pi / 2) =
      mergeSplit free θ₁ (φ + δ₁) := fun φ ↦ by
    simpa [signVal_false] using hEq₁ φ
  have hminus : ∀ φ, mergeSplit free θ φ - Pi.single k (Real.pi / 2) =
      mergeSplit free θ₂ (φ + δ₂) := fun φ ↦ by
    have h := hEq₂ φ
    simpa [signVal_true, neg_one_mul, Pi.single_neg, sub_eq_add_neg] using h
  let G₁ : ({j : Fin m // j ∈ free} → ℝ) → ℝ := fun φ ↦ F (mergeSplit free θ₁ (φ + δ₁))
  let G₂ : ({j : Fin m // j ∈ free} → ℝ) → ℝ := fun φ ↦ F (mergeSplit free θ₂ (φ + δ₂))
  have hG₁ : IsTrigPolyDegOne G₁ := (hF.restrictFree free θ₁).shift δ₁
  have hG₂ : IsTrigPolyDegOne G₂ := (hF.restrictFree free θ₂).shift δ₂
  have hpt : ∀ φ : {j : Fin m // j ∈ free} → ℝ,
      partialDeriv k F (mergeSplit free θ φ) ^ 2 ≤
        (1 / 2 : ℝ) * (G₁ φ ^ 2 + G₂ φ ^ 2) := fun φ ↦ by
    rw [partialDeriv_eq_paramShift hF, hplus φ, hminus φ]
    change ((1 / 2 : ℝ) * (G₁ φ - G₂ φ)) ^ 2 ≤ (1 / 2 : ℝ) * (G₁ φ ^ 2 + G₂ φ ^ 2)
    nlinarith [sq_nonneg (G₁ φ + G₂ φ)]
  have hint_lhs : Integrable (fun φ ↦ partialDeriv k F (mergeSplit free θ φ) ^ 2)
      (uniformAnglePiMeasure {j : Fin m // j ∈ free}) :=
    (((hF.isTrigPolyDegOne_partialDeriv k).restrictFree free θ).sq).integrable _
  have hint_rhs : Integrable (fun φ ↦ (1 / 2 : ℝ) * (G₁ φ ^ 2 + G₂ φ ^ 2))
      (uniformAnglePiMeasure {j : Fin m // j ∈ free}) :=
    ((hG₁.sq).integrable _ |>.add ((hG₂.sq).integrable _)).const_mul _
  have hI₁ : ∫ φ, G₁ φ ^ 2 ∂uniformAnglePiMeasure {j : Fin m // j ∈ free} ≤ v := by
    have hsh := integral_uniformAnglePiMeasure_shift (hF.restrictFree free θ₁).sq δ₁
    simpa [G₁] using hsh.trans_le (hv θ₁ hs₁)
  have hI₂ : ∫ φ, G₂ φ ^ 2 ∂uniformAnglePiMeasure {j : Fin m // j ∈ free} ≤ v := by
    have hsh := integral_uniformAnglePiMeasure_shift (hF.restrictFree free θ₂).sq δ₂
    simpa [G₂] using hsh.trans_le (hv θ₂ hs₂)
  calc
    ∫ φ, partialDeriv k F (mergeSplit free θ φ) ^ 2
        ∂uniformAnglePiMeasure {j : Fin m // j ∈ free}
      ≤ ∫ φ, (1 / 2 : ℝ) * (G₁ φ ^ 2 + G₂ φ ^ 2)
          ∂uniformAnglePiMeasure {j : Fin m // j ∈ free} :=
        integral_mono hint_lhs hint_rhs hpt
    _ = (1 / 2 : ℝ) * ((∫ φ, G₁ φ ^ 2 ∂uniformAnglePiMeasure {j : Fin m // j ∈ free}) +
          ∫ φ, G₂ φ ^ 2 ∂uniformAnglePiMeasure {j : Fin m // j ∈ free}) := by
        rw [integral_const_mul, integral_add (hG₁.sq.integrable _) (hG₂.sq.integrable _)]
    _ ≤ (1 / 2 : ℝ) * (v + v) := by linarith
    _ = v := by ring

/-- Second moment of a Hessian entry `∂_k ∂_l F(θ, φ)` over free variables `φ` is bounded by `v`
whenever `E_φ[F(θ', φ)^2] ≤ v` for all `θ'` shifted in at most two fixed coordinates. -/
theorem integral_sq_hessianEntry_restrictFree_le {m : ℕ}
    {F : (Fin m → ℝ) → ℝ} (hF : IsTrigPolyDegOne F)
    (free : Finset (Fin m)) (θ : {k : Fin m // k ∉ free} → ℝ) {v : ℝ}
    (hv : ∀ θ' : {k : Fin m // k ∉ free} → ℝ, ShiftedWithinTwo free θ θ' →
      ∫ φ, F (mergeSplit free θ' φ) ^ 2
        ∂uniformAnglePiMeasure {k : Fin m // k ∈ free} ≤ v)
    (k l : Fin m) :
    ∫ φ, hessianMatrix F (mergeSplit free θ φ) k l ^ 2
      ∂uniformAnglePiMeasure {k : Fin m // k ∈ free} ≤ v := by
  let μ := uniformAnglePiMeasure {j : Fin m // j ∈ free}
  rcases mergeSplit_add_two_singles_split free θ k l false false with ⟨θ₁, δ₁, hs₁, hEq₁⟩
  rcases mergeSplit_add_two_singles_split free θ k l false true with ⟨θ₂, δ₂, hs₂, hEq₂⟩
  rcases mergeSplit_add_two_singles_split free θ k l true false with ⟨θ₃, δ₃, hs₃, hEq₃⟩
  rcases mergeSplit_add_two_singles_split free θ k l true true with ⟨θ₄, δ₄, hs₄, hEq₄⟩
  have hpp : ∀ φ, mergeSplit free θ φ + Pi.single k (Real.pi / 2) + Pi.single l (Real.pi / 2) =
      mergeSplit free θ₁ (φ + δ₁) := fun φ ↦ by
    simpa [signVal_false] using hEq₁ φ
  have hpm : ∀ φ, mergeSplit free θ φ + Pi.single k (Real.pi / 2) - Pi.single l (Real.pi / 2) =
      mergeSplit free θ₂ (φ + δ₂) := fun φ ↦ by
    simpa [signVal_false, signVal_true, neg_one_mul, Pi.single_neg, sub_eq_add_neg] using hEq₂ φ
  have hmp : ∀ φ, mergeSplit free θ φ - Pi.single k (Real.pi / 2) + Pi.single l (Real.pi / 2) =
      mergeSplit free θ₃ (φ + δ₃) := fun φ ↦ by
    simpa [signVal_false, signVal_true, neg_one_mul, Pi.single_neg, sub_eq_add_neg] using hEq₃ φ
  have hmm : ∀ φ, mergeSplit free θ φ - Pi.single k (Real.pi / 2) - Pi.single l (Real.pi / 2) =
      mergeSplit free θ₄ (φ + δ₄) := fun φ ↦ by
    simpa [signVal_true, neg_one_mul, Pi.single_neg, sub_eq_add_neg] using hEq₄ φ
  let G₁ : ({j : Fin m // j ∈ free} → ℝ) → ℝ := fun φ ↦ F (mergeSplit free θ₁ (φ + δ₁))
  let G₂ : ({j : Fin m // j ∈ free} → ℝ) → ℝ := fun φ ↦ F (mergeSplit free θ₂ (φ + δ₂))
  let G₃ : ({j : Fin m // j ∈ free} → ℝ) → ℝ := fun φ ↦ F (mergeSplit free θ₃ (φ + δ₃))
  let G₄ : ({j : Fin m // j ∈ free} → ℝ) → ℝ := fun φ ↦ F (mergeSplit free θ₄ (φ + δ₄))
  have hG₁ : IsTrigPolyDegOne G₁ := (hF.restrictFree free θ₁).shift δ₁
  have hG₂ : IsTrigPolyDegOne G₂ := (hF.restrictFree free θ₂).shift δ₂
  have hG₃ : IsTrigPolyDegOne G₃ := (hF.restrictFree free θ₃).shift δ₃
  have hG₄ : IsTrigPolyDegOne G₄ := (hF.restrictFree free θ₄).shift δ₄
  have hpt : ∀ φ : {j : Fin m // j ∈ free} → ℝ,
      hessianMatrix F (mergeSplit free θ φ) k l ^ 2 ≤
        (1 / 4 : ℝ) * (((G₁ φ ^ 2 + G₂ φ ^ 2) + G₃ φ ^ 2) + G₄ φ ^ 2) := fun φ ↦ by
    rw [hessianMatrix_eq_paramShift hF, hpp φ, hpm φ, hmp φ, hmm φ]
    change ((1 / 4 : ℝ) * (G₁ φ - G₂ φ - G₃ φ + G₄ φ)) ^ 2 ≤
      (1 / 4 : ℝ) * (((G₁ φ ^ 2 + G₂ φ ^ 2) + G₃ φ ^ 2) + G₄ φ ^ 2)
    nlinarith [sq_nonneg (G₁ φ + G₂ φ), sq_nonneg (G₁ φ + G₃ φ), sq_nonneg (G₁ φ - G₄ φ),
      sq_nonneg (G₂ φ - G₃ φ), sq_nonneg (G₂ φ + G₄ φ), sq_nonneg (G₃ φ + G₄ φ)]
  have hint_lhs : Integrable (fun φ ↦ hessianMatrix F (mergeSplit free θ φ) k l ^ 2) μ := by
    have hdeg : IsTrigPolyDegOne (fun ψ ↦ hessianMatrix F ψ k l) := by
      have heq : (fun ψ ↦ hessianMatrix F ψ k l) = partialDeriv k (partialDeriv l F) :=
        funext fun ψ ↦ hessianMatrix_apply F ψ k l
      rw [heq]
      exact (hF.isTrigPolyDegOne_partialDeriv l).isTrigPolyDegOne_partialDeriv k
    exact ((hdeg.restrictFree free θ).sq).integrable _
  have h12 : Integrable (fun φ ↦ G₁ φ ^ 2 + G₂ φ ^ 2) μ :=
    (hG₁.sq.integrable μ).add (hG₂.sq.integrable μ)
  have h123 : Integrable (fun φ ↦ (G₁ φ ^ 2 + G₂ φ ^ 2) + G₃ φ ^ 2) μ :=
    h12.add (hG₃.sq.integrable μ)
  have hint_rhs : Integrable (fun φ ↦ (1 / 4 : ℝ) * (((G₁ φ ^ 2 + G₂ φ ^ 2) + G₃ φ ^ 2) +
      G₄ φ ^ 2)) μ :=
    (h123.add (hG₄.sq.integrable μ)).const_mul _
  have hI₁ : ∫ φ, G₁ φ ^ 2 ∂μ ≤ v := by
    simpa [G₁, μ] using (integral_uniformAnglePiMeasure_shift
      (hF.restrictFree free θ₁).sq δ₁).trans_le (hv θ₁ hs₁)
  have hI₂ : ∫ φ, G₂ φ ^ 2 ∂μ ≤ v := by
    simpa [G₂, μ] using (integral_uniformAnglePiMeasure_shift
      (hF.restrictFree free θ₂).sq δ₂).trans_le (hv θ₂ hs₂)
  have hI₃ : ∫ φ, G₃ φ ^ 2 ∂μ ≤ v := by
    simpa [G₃, μ] using (integral_uniformAnglePiMeasure_shift
      (hF.restrictFree free θ₃).sq δ₃).trans_le (hv θ₃ hs₃)
  have hI₄ : ∫ φ, G₄ φ ^ 2 ∂μ ≤ v := by
    simpa [G₄, μ] using (integral_uniformAnglePiMeasure_shift
      (hF.restrictFree free θ₄).sq δ₄).trans_le (hv θ₄ hs₄)
  calc
    ∫ φ, hessianMatrix F (mergeSplit free θ φ) k l ^ 2 ∂μ
      ≤ ∫ φ, (1 / 4 : ℝ) * (((G₁ φ ^ 2 + G₂ φ ^ 2) + G₃ φ ^ 2) + G₄ φ ^ 2) ∂μ :=
        integral_mono hint_lhs hint_rhs hpt
    _ = (1 / 4 : ℝ) *
          ((((∫ φ, G₁ φ ^ 2 ∂μ) + ∫ φ, G₂ φ ^ 2 ∂μ) + ∫ φ, G₃ φ ^ 2 ∂μ) +
            ∫ φ, G₄ φ ^ 2 ∂μ) := by
        rw [integral_const_mul, integral_add h123 (hG₄.sq.integrable μ),
          integral_add h12 (hG₃.sq.integrable μ),
          integral_add (hG₁.sq.integrable μ) (hG₂.sq.integrable μ)]
    _ ≤ (1 / 4 : ℝ) * (((v + v) + v) + v) := by linarith
    _ = v := by ring

/-! ### Theorem 2(i) (`\label{thm minima}`, uniform free parameters) -/

/-- **Theorem 2(i) (Sharp Repair):** suppose `θ_i` globally minimizes the
`i`-th term `L_i(θ_i, φ) = -|c_i|` for all free parameters `φ`, and the remainder `R_i(θ', φ)` has
second moment `E_φ[R_i(θ', φ)^2] ≤ v` for `θ' = θ_i` and all fixed-coordinate `±π/2` shifts within
two coordinates (`ShiftedWithinTwo`). Then for every `ε > 0`, the uniform probability over free
parameters `φ` that `(θ_i, φ)` fails to be an `ε`-approximate local minimum of the total loss `L`
is at most `(m / ε^2 + m^2 / ε) * v`. -/
theorem thm_minima_uniform {n m M : ℕ} (vqa : CliffordVQA n m M) (i : Fin M)
    (free : Finset (Fin m)) (θ_i : {k : Fin m // k ∉ free} → ℝ) {v ε : ℝ}
    (hv_nn : 0 ≤ v) (hε : 0 < ε)
    (hmin : ∀ φ : {k : Fin m // k ∈ free} → ℝ,
      vqa.termLoss i (mergeSplit free θ_i φ) = -|vqa.observable.coeff i|)
    (hrem : ∀ θ' : {k : Fin m // k ∉ free} → ℝ, ShiftedWithinTwo free θ_i θ' →
      ∫ φ, vqa.remainderLoss i (mergeSplit free θ' φ) ^ 2
        ∂uniformAnglePiMeasure {k : Fin m // k ∈ free} ≤ v) :
    uniformAnglePiMeasure {k : Fin m // k ∈ free}
        {φ | ¬ IsApproxLocalMin vqa.loss ε (mergeSplit free θ_i φ)} ≤
      ENNReal.ofReal ((m / ε ^ 2 + (m : ℝ) ^ 2 / ε) * v) := by
  let μ : Measure ({k : Fin m // k ∈ free} → ℝ) := uniformAnglePiMeasure {k : Fin m // k ∈ free}
  have hloss_split : vqa.loss = fun ψ ↦ vqa.termLoss i ψ + vqa.remainderLoss i ψ :=
    funext fun ψ ↦ vqa.loss_eq_termLoss_add_remainderLoss i ψ
  have hgrad_eq : ∀ (φ : {k : Fin m // k ∈ free} → ℝ) (k : Fin m),
      partialDeriv k vqa.loss (mergeSplit free θ_i φ) =
        partialDeriv k (vqa.remainderLoss i) (mergeSplit free θ_i φ) := fun φ k ↦ by
    rw [hloss_split, partialDeriv_add (vqa.termLoss_isTrigPolyDegOne i)
      (vqa.remainderLoss_isTrigPolyDegOne i),
      partialDeriv_eq_zero_of_isLocalMin (vqa.isLocalMin_termLoss_of_eq_neg_abs i (hmin φ)) k,
      zero_add]
  have hhess_eq : ∀ φ : {k : Fin m // k ∈ free} → ℝ,
      hessianMatrix vqa.loss (mergeSplit free θ_i φ) =
        hessianMatrix (vqa.termLoss i) (mergeSplit free θ_i φ) +
          hessianMatrix (vqa.remainderLoss i) (mergeSplit free θ_i φ) := fun φ ↦ by
    rw [hloss_split, hessianMatrix_add (vqa.termLoss_isTrigPolyDegOne i)
      (vqa.remainderLoss_isTrigPolyDegOne i)]
  have hsub :
      {φ : {k : Fin m // k ∈ free} → ℝ |
          ¬ IsApproxLocalMin vqa.loss ε (mergeSplit free θ_i φ)} ⊆
        (⋃ k : Fin m, {φ | ε < |partialDeriv k (vqa.remainderLoss i) (mergeSplit free θ_i φ)|}) ∪
          {φ | ε < ∑ k : Fin m, ∑ l : Fin m,
            hessianMatrix (vqa.remainderLoss i) (mergeSplit free θ_i φ) k l ^ 2} := by
    intro φ hfail
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_lt] at hnot
    apply hfail
    rw [isApproxLocalMin_iff_eigenvalues (vqa.loss_isTrigPolyDegOne.hessianMatrix_isHermitian _)]
    refine ⟨fun k ↦ by rw [hgrad_eq]; exact hnot.1 k, fun j ↦ ?_⟩
    have hpsd_i : (hessianMatrix (vqa.termLoss i) (mergeSplit free θ_i φ)).PosSemidef :=
      (vqa.termLoss_isTrigPolyDegOne i).hessianMatrix_posSemidef_of_isLocalMin
        (vqa.isLocalMin_termLoss_of_eq_neg_abs i (hmin φ))
    have hHR : (hessianMatrix (vqa.remainderLoss i) (mergeSplit free θ_i φ)).IsHermitian :=
      (vqa.remainderLoss_isTrigPolyDegOne i).hessianMatrix_isHermitian _
    have heigR : ∀ r : Fin m, -Real.sqrt ε ≤ hHR.eigenvalues r := fun r ↦ by
      have hsq : hHR.eigenvalues r ^ 2 ≤ ε :=
        (IsHermitian.eigenvalues_sq_le_frobenius_sq hHR r).trans hnot.2
      have habs : |hHR.eigenvalues r| ≤ Real.sqrt ε := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsq
      linarith [(abs_le.mp habs).1]
    have hadd := eigenvalues_add_ge_of_posSemidef hpsd_i hHR heigR j
    have heig_congr :
        (vqa.loss_isTrigPolyDegOne.hessianMatrix_isHermitian
            (mergeSplit free θ_i φ)).eigenvalues j =
          (hpsd_i.isHermitian.add hHR).eigenvalues j := by
      congr 1
      exact hhess_eq φ
    rw [heig_congr]
    exact hadd
  have hgrad_meas : ∀ k : Fin m,
      μ {φ | ε < |partialDeriv k (vqa.remainderLoss i) (mergeSplit free θ_i φ)|} ≤
        ENNReal.ofReal (v / ε ^ 2) := fun k ↦ by
    have hdeg : IsTrigPolyDegOne
        (fun φ : {j : Fin m // j ∈ free} → ℝ ↦
          partialDeriv k (vqa.remainderLoss i) (mergeSplit free θ_i φ)) :=
      ((vqa.remainderLoss_isTrigPolyDegOne i).isTrigPolyDegOne_partialDeriv k).restrictFree
        free θ_i
    refine (markov_sq_uniformAnglePiMeasure hdeg hε).trans ?_
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (sq_nonneg ε))
    exact integral_sq_partialDeriv_restrictFree_le (vqa.remainderLoss_isTrigPolyDegOne i)
      free θ_i hrem k
  let frob : ({j : Fin m // j ∈ free} → ℝ) → ℝ := fun φ ↦
    ∑ k : Fin m, ∑ l : Fin m, hessianMatrix (vqa.remainderLoss i) (mergeSplit free θ_i φ) k l ^ 2
  have hkl_int : ∀ k l : Fin m,
      Integrable (fun φ : {j : Fin m // j ∈ free} → ℝ ↦
        hessianMatrix (vqa.remainderLoss i) (mergeSplit free θ_i φ) k l ^ 2) μ := fun k l ↦ by
    have hdeg : IsTrigPolyDegOne (fun ψ ↦ hessianMatrix (vqa.remainderLoss i) ψ k l) := by
      have heq : (fun ψ ↦ hessianMatrix (vqa.remainderLoss i) ψ k l) =
          partialDeriv k (partialDeriv l (vqa.remainderLoss i)) :=
        funext fun ψ ↦ hessianMatrix_apply _ ψ k l
      rw [heq]
      exact ((vqa.remainderLoss_isTrigPolyDegOne i).isTrigPolyDegOne_partialDeriv
        l).isTrigPolyDegOne_partialDeriv k
    exact ((hdeg.restrictFree free θ_i).sq).integrable _
  have hfrob_int : Integrable frob μ :=
    integrable_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hkl_int k l
  have hfrob_le : ∫ φ, frob φ ∂μ ≤ (m : ℝ) ^ 2 * v := by
    have h1 : ∫ φ, frob φ ∂μ =
        ∑ k : Fin m, ∑ l : Fin m,
          ∫ φ, hessianMatrix (vqa.remainderLoss i) (mergeSplit free θ_i φ) k l ^ 2 ∂μ := by
      simp only [frob]
      rw [integral_finsetSum Finset.univ]
      · refine Finset.sum_congr rfl fun k _ ↦ integral_finsetSum Finset.univ fun l _ ↦ hkl_int k l
      · intro k _
        exact integrable_finsetSum Finset.univ fun l _ ↦ hkl_int k l
    rw [h1]
    calc
      ∑ k : Fin m, ∑ l : Fin m,
          ∫ φ, hessianMatrix (vqa.remainderLoss i) (mergeSplit free θ_i φ) k l ^ 2 ∂μ
        ≤ ∑ _k : Fin m, ∑ _l : Fin m, v :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦
            integral_sq_hessianEntry_restrictFree_le (vqa.remainderLoss_isTrigPolyDegOne i)
              free θ_i hrem k l
      _ = (m : ℝ) ^ 2 * v := by simp [sq, mul_assoc]
  have hfrob_meas : μ {φ | ε < frob φ} ≤ ENNReal.ofReal ((m : ℝ) ^ 2 * v / ε) := by
    have hle : {φ | ε < frob φ} ⊆ {φ | ε ≤ frob φ} := fun _ hφ ↦
      le_of_lt (Set.mem_ofPred.mp hφ)
    refine (measure_mono hle).trans ?_
    have hnn : ∀ φ, 0 ≤ frob φ := fun φ ↦
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg _
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hnn)
      hfrob_int ε
    have hreal : μ.real {φ | ε ≤ frob φ} ≤ (m : ℝ) ^ 2 * v / ε := by
      rw [le_div_iff₀' hε]
      exact hmarkov.trans hfrob_le
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hreal
  calc
    μ {φ | ¬ IsApproxLocalMin vqa.loss ε (mergeSplit free θ_i φ)}
      ≤ μ ((⋃ k : Fin m, {φ | ε < |partialDeriv k (vqa.remainderLoss i) (mergeSplit free θ_i φ)|}) ∪
          {φ | ε < frob φ}) := measure_mono hsub
    _ ≤ μ (⋃ k : Fin m, {φ | ε < |partialDeriv k (vqa.remainderLoss i) (mergeSplit free θ_i φ)|}) +
        μ {φ | ε < frob φ} := measure_union_le _ _
    _ ≤ (∑ k : Fin m,
          μ {φ | ε < |partialDeriv k (vqa.remainderLoss i) (mergeSplit free θ_i φ)|}) +
        ENNReal.ofReal ((m : ℝ) ^ 2 * v / ε) :=
        add_le_add (measure_iUnion_fintype_le _ _) hfrob_meas
    _ ≤ (∑ _k : Fin m, ENNReal.ofReal (v / ε ^ 2)) +
        ENNReal.ofReal ((m : ℝ) ^ 2 * v / ε) :=
        add_le_add (Finset.sum_le_sum fun k _ ↦ hgrad_meas k) le_rfl
    _ = ENNReal.ofReal ((m / ε ^ 2 + (m : ℝ) ^ 2 / ε) * v) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-! ### Theorem 2(ii) (`\label{thm minima}`, Clifford free parameters, `ε = 0`) -/

private theorem clifford_shift_split {m : ℕ} (free : Finset (Fin m))
    (a : {k : Fin m // k ∉ free} → Fin 4) (k : Fin m) (s : Bool) :
    ∃ (a' : {j : Fin m // j ∉ free} → Fin 4)
      (e : ({j : Fin m // j ∈ free} → Fin 4) ≃ ({j : Fin m // j ∈ free} → Fin 4)),
      (a' = a ∨ ∃ (k' : {j : Fin m // j ∉ free}),
        a' = Function.update a k' (a k' + if s then -1 else 1)) ∧
      ∀ {F : (Fin m → ℝ) → ℝ}, IsTrigPolyDegOne F →
        ∀ b : {j : Fin m // j ∈ free} → Fin 4,
          F (mergeSplit free (cliffordPoint a) (cliffordPoint b) +
              Pi.single k (signVal s * (Real.pi / 2))) =
            F (mergeSplit free (cliffordPoint a') (cliffordPoint (e b))) := by
  by_cases hk : k ∈ free
  · let d : Fin 4 := if s then -1 else 1
    let e : ({j : Fin m // j ∈ free} → Fin 4) ≃ ({j : Fin m // j ∈ free} → Fin 4) :=
      { toFun b := Function.update b ⟨k, hk⟩ (b ⟨k, hk⟩ + d)
        invFun b := Function.update b ⟨k, hk⟩ (b ⟨k, hk⟩ - d)
        left_inv b := by
          ext j; by_cases hj : j = ⟨k, hk⟩
          · subst hj; simp
          · simp [hj]
        right_inv b := by
          ext j; by_cases hj : j = ⟨k, hk⟩
          · subst hj; simp
          · simp [hj] }
    refine ⟨a, e, Or.inl rfl, fun {F} hF b ↦ ?_⟩
    rw [mergeSplit_cliffordPoint, mergeSplit_cliffordPoint]
    cases s
    · simp only [signVal_false, one_mul]
      rw [hF.cliffordPoint_add_single_pi_div_two]
      congr 2; ext j
      by_cases hjk : j = k
      · subst hjk; simp [e, d, hk]
      · by_cases hj : j ∈ free
        · have hne : (⟨j, hj⟩ : {x : Fin m // x ∈ free}) ≠ ⟨k, hk⟩ :=
            fun h ↦ hjk (congrArg Subtype.val h)
          simp [e, hj, hjk, hne]
        · simp [hj, hjk]
    · simp only [signVal_true, neg_one_mul, Pi.single_neg, ← sub_eq_add_neg]
      rw [hF.cliffordPoint_sub_single_pi_div_two]
      congr 2; ext j
      by_cases hjk : j = k
      · subst hjk; simp [e, d, hk, sub_eq_add_neg]
      · by_cases hj : j ∈ free
        · have hne : (⟨j, hj⟩ : {x : Fin m // x ∈ free}) ≠ ⟨k, hk⟩ :=
            fun h ↦ hjk (congrArg Subtype.val h)
          simp [e, hj, hjk, hne]
        · simp [hj, hjk]
  · let a' : {j : Fin m // j ∉ free} → Fin 4 :=
      Function.update a ⟨k, hk⟩ (a ⟨k, hk⟩ + if s then -1 else 1)
    refine ⟨a', Equiv.refl _, Or.inr ⟨⟨k, hk⟩, rfl⟩, fun {F} hF b ↦ ?_⟩
    rw [mergeSplit_cliffordPoint, mergeSplit_cliffordPoint]
    cases s
    · simp only [signVal_false, one_mul]
      rw [hF.cliffordPoint_add_single_pi_div_two]
      congr 2; ext j
      by_cases hjk : j = k
      · subst hjk; simp [a', hk]
      · by_cases hj : j ∈ free
        · simp [hj, hjk]
        · have hne : (⟨j, hj⟩ : {x : Fin m // x ∉ free}) ≠ ⟨k, hk⟩ :=
            fun h ↦ hjk (congrArg Subtype.val h)
          simp [a', hj, hjk, hne]
    · simp only [signVal_true, neg_one_mul, Pi.single_neg, ← sub_eq_add_neg]
      rw [hF.cliffordPoint_sub_single_pi_div_two]
      congr 2; ext j
      by_cases hjk : j = k
      · subst hjk; simp [a', hk, sub_eq_add_neg]
      · by_cases hj : j ∈ free
        · simp [hj, hjk]
        · have hne : (⟨j, hj⟩ : {x : Fin m // x ∉ free}) ≠ ⟨k, hk⟩ :=
            fun h ↦ hjk (congrArg Subtype.val h)
          simp [a', hj, hjk, hne]

private theorem clifford_two_shifts_split {m : ℕ} (free : Finset (Fin m))
    (a : {k : Fin m // k ∉ free} → Fin 4) (k l : Fin m) (s₁ s₂ : Bool) :
    ∃ (a' : {j : Fin m // j ∉ free} → Fin 4)
      (e : ({j : Fin m // j ∈ free} → Fin 4) ≃ ({j : Fin m // j ∈ free} → Fin 4)),
      CliffordShiftedWithinTwo free a a' ∧
      ∀ {F : (Fin m → ℝ) → ℝ}, IsTrigPolyDegOne F →
        ∀ b : {j : Fin m // j ∈ free} → Fin 4,
          F (mergeSplit free (cliffordPoint a) (cliffordPoint b) +
              Pi.single k (signVal s₁ * (Real.pi / 2)) +
              Pi.single l (signVal s₂ * (Real.pi / 2))) =
            F (mergeSplit free (cliffordPoint a') (cliffordPoint (e b))) := by
  rcases clifford_shift_split free a k s₁ with ⟨a₁, e₁, ha₁, hEq₁⟩
  rcases clifford_shift_split free a₁ l s₂ with ⟨a₂, e₂, ha₂, hEq₂⟩
  refine ⟨a₂, e₁.trans e₂, ?_, fun {F} hF b ↦ ?_⟩
  · rcases ha₁ with rfl | ⟨k', rfl⟩
    · rcases ha₂ with rfl | ⟨l', rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨l', s₂, rfl⟩)
    · rcases ha₂ with rfl | ⟨l', rfl⟩
      · exact Or.inr (Or.inl ⟨k', s₁, rfl⟩)
      · exact Or.inr (Or.inr ⟨k', l', s₁, s₂, rfl⟩)
  · have hshift : IsTrigPolyDegOne (fun ψ ↦ F (ψ + Pi.single l (signVal s₂ * (Real.pi / 2)))) :=
      hF.shift _
    rw [hEq₁ hshift b, hEq₂ hF (e₁ b)]
    rfl

/-- **Theorem 2(ii) (Sharp Repair):** suppose `a_θ` is a fixed Clifford
assignment minimizing `L_i(θ_i, φ) = -|c_i|` for all `φ`, and for every fixed Clifford shift `a'`
within two coordinates (`CliffordShiftedWithinTwo`), the sum of unweighted remainder Pauli second
moments `∑_{j ≠ i} E_φ[L_{P_j}(cliffordPoint a', φ)^2]` is at most `v`. Then a uniformly random
Clifford assignment `φ_c` to the free parameters yields a `0`-approximate local minimum
(`∇ L = 0` and `∇² L ≽ 0`) with probability at least `1 - (2 m + 4 m^2) * v`. -/
theorem thm_minima_clifford {n m M : ℕ} (vqa : CliffordVQA n m M) (i : Fin M)
    (free : Finset (Fin m)) (a_θ : {k : Fin m // k ∉ free} → Fin 4) {v : ℝ}
    (hmin : ∀ φ : {k : Fin m // k ∈ free} → ℝ,
      vqa.termLoss i (mergeSplit free (cliffordPoint a_θ) φ) = -|vqa.observable.coeff i|)
    (hrem : ∀ a' : {k : Fin m // k ∉ free} → Fin 4, CliffordShiftedWithinTwo free a_θ a' →
      ∑ j ∈ Finset.univ.erase i,
        ∫ φ, vqa.unweightedTermLoss j (mergeSplit free (cliffordPoint a') φ) ^ 2
          ∂uniformAnglePiMeasure {k : Fin m // k ∈ free} ≤ v) :
    1 - (2 * (m : ℝ) + 4 * (m : ℝ) ^ 2) * v ≤
      cliffordProb (fun b : {k : Fin m // k ∈ free} → Fin 4 ↦
        IsApproxLocalMin vqa.loss 0 (mergeSplit free (cliffordPoint a_θ) (cliffordPoint b))) := by
  have hval_prob : ∀ a' : {k : Fin m // k ∉ free} → Fin 4, CliffordShiftedWithinTwo free a_θ a' →
      cliffordProb (fun b : {k : Fin m // k ∈ free} → Fin 4 ↦
        0 < |vqa.remainderLoss i (mergeSplit free (cliffordPoint a') (cliffordPoint b))|) ≤ v := by
    intro a' ha'
    have himp : ∀ b : {k : Fin m // k ∈ free} → Fin 4,
        0 < |vqa.remainderLoss i (mergeSplit free (cliffordPoint a') (cliffordPoint b))| →
          ∃ j ∈ Finset.univ.erase i,
            0 < |vqa.unweightedTermLoss j
              (mergeSplit free (cliffordPoint a') (cliffordPoint b))| := by
      intro b hb
      by_contra h
      push Not at h
      have hzero : vqa.remainderLoss i (mergeSplit free (cliffordPoint a') (cliffordPoint b)) =
          0 := by
        rw [vqa.remainderLoss_eq_sum]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have h0 : vqa.unweightedTermLoss j
            (mergeSplit free (cliffordPoint a') (cliffordPoint b)) = 0 :=
          abs_nonpos_iff.mp (h j hj)
        rw [vqa.termLoss_eq_mul, h0, mul_zero]
      rw [hzero, abs_zero] at hb
      exact lt_irrefl 0 hb
    have hterm_eq : ∀ j : Fin M,
        cliffordProb (fun b : {k : Fin m // k ∈ free} → Fin 4 ↦
          0 < |vqa.unweightedTermLoss j
            (mergeSplit free (cliffordPoint a') (cliffordPoint b))|) =
        ∫ φ, vqa.unweightedTermLoss j (mergeSplit free (cliffordPoint a') φ) ^ 2
          ∂uniformAnglePiMeasure {k : Fin m // k ∈ free} := fun j ↦ by
      have hdeg := ((vqa.unweightedTermLoss_isTrigPolyDegOne j).restrictFree free
        (cliffordPoint a')).sq
      rw [lemma_avg_clifford hdeg, cliffordProb_eq_sum_ite]
      congr 1
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [mergeSplit_cliffordPoint]
      rcases vqa.unweightedTermLoss_clifford_values j _ with h0 | h1 | hm1
      · rw [h0]; norm_num
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    calc
      cliffordProb (fun b ↦
          0 < |vqa.remainderLoss i (mergeSplit free (cliffordPoint a') (cliffordPoint b))|)
        ≤ cliffordProb (fun b ↦ ∃ j ∈ Finset.univ.erase i,
            0 < |vqa.unweightedTermLoss j
              (mergeSplit free (cliffordPoint a') (cliffordPoint b))|) :=
          cliffordProb_mono himp
      _ ≤ ∑ j ∈ Finset.univ.erase i, cliffordProb (fun b ↦
            0 < |vqa.unweightedTermLoss j
              (mergeSplit free (cliffordPoint a') (cliffordPoint b))|) :=
          cliffordProb_exists_le_sum _ _
      _ = ∑ j ∈ Finset.univ.erase i,
            ∫ φ, vqa.unweightedTermLoss j (mergeSplit free (cliffordPoint a') φ) ^ 2
              ∂uniformAnglePiMeasure {k : Fin m // k ∈ free} :=
          Finset.sum_congr rfl fun j _ ↦ hterm_eq j
      _ ≤ v := hrem a' ha'
  have hgrad_prob : ∀ k : Fin m,
      cliffordProb (fun b : {j : Fin m // j ∈ free} → Fin 4 ↦
        0 < |partialDeriv k (vqa.remainderLoss i)
          (mergeSplit free (cliffordPoint a_θ) (cliffordPoint b))|) ≤ 2 * v := fun k ↦ by
    rcases clifford_shift_split free a_θ k false with ⟨a₁, e₁, ha₁, hEq₁⟩
    rcases clifford_shift_split free a_θ k true with ⟨a₂, e₂, ha₂, hEq₂⟩
    have hs₁ : CliffordShiftedWithinTwo free a_θ a₁ := by
      rcases ha₁ with rfl | ⟨k', rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨k', false, rfl⟩)
    have hs₂ : CliffordShiftedWithinTwo free a_θ a₂ := by
      rcases ha₂ with rfl | ⟨k', rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨k', true, rfl⟩)
    let P₁ : ({j : Fin m // j ∈ free} → Fin 4) → Prop := fun b ↦
      0 < |vqa.remainderLoss i (mergeSplit free (cliffordPoint a₁) (cliffordPoint b))|
    let P₂ : ({j : Fin m // j ∈ free} → Fin 4) → Prop := fun b ↦
      0 < |vqa.remainderLoss i (mergeSplit free (cliffordPoint a₂) (cliffordPoint b))|
    have himp : ∀ b : {j : Fin m // j ∈ free} → Fin 4,
        0 < |partialDeriv k (vqa.remainderLoss i)
          (mergeSplit free (cliffordPoint a_θ) (cliffordPoint b))| →
          P₁ (e₁ b) ∨ P₂ (e₂ b) := fun b hb ↦ by
      rw [partialDeriv_eq_paramShift (vqa.remainderLoss_isTrigPolyDegOne i)] at hb
      have h1 := hEq₁ (vqa.remainderLoss_isTrigPolyDegOne i) b
      have h2 := hEq₂ (vqa.remainderLoss_isTrigPolyDegOne i) b
      simp only [signVal_false, one_mul] at h1
      simp only [signVal_true, neg_one_mul, Pi.single_neg, ← sub_eq_add_neg] at h2
      rw [h1, h2] at hb
      by_contra h
      dsimp only [P₁, P₂] at h
      push Not at h
      rw [abs_nonpos_iff.mp h.1, abs_nonpos_iff.mp h.2, sub_self, mul_zero, abs_zero] at hb
      exact lt_irrefl 0 hb
    calc
      cliffordProb (fun b ↦ 0 < |partialDeriv k (vqa.remainderLoss i)
          (mergeSplit free (cliffordPoint a_θ) (cliffordPoint b))|)
        ≤ cliffordProb (fun b ↦ P₁ (e₁ b) ∨ P₂ (e₂ b)) := cliffordProb_mono himp
      _ ≤ cliffordProb (fun b ↦ P₁ (e₁ b)) + cliffordProb (fun b ↦ P₂ (e₂ b)) :=
          cliffordProb_or_le _ _
      _ = cliffordProb P₁ + cliffordProb P₂ := by
          rw [cliffordProb_equiv e₁ P₁, cliffordProb_equiv e₂ P₂]
      _ ≤ v + v := add_le_add (hval_prob a₁ hs₁) (hval_prob a₂ hs₂)
      _ = 2 * v := by ring
  have hhess_prob : ∀ k l : Fin m,
      cliffordProb (fun b : {j : Fin m // j ∈ free} → Fin 4 ↦
        0 < |hessianMatrix (vqa.remainderLoss i)
          (mergeSplit free (cliffordPoint a_θ) (cliffordPoint b)) k l|) ≤ 4 * v := fun k l ↦ by
    rcases clifford_two_shifts_split free a_θ k l false false with ⟨a₁, e₁, hs₁, hEq₁⟩
    rcases clifford_two_shifts_split free a_θ k l false true with ⟨a₂, e₂, hs₂, hEq₂⟩
    rcases clifford_two_shifts_split free a_θ k l true false with ⟨a₃, e₃, hs₃, hEq₃⟩
    rcases clifford_two_shifts_split free a_θ k l true true with ⟨a₄, e₄, hs₄, hEq₄⟩
    let P₁ : ({j : Fin m // j ∈ free} → Fin 4) → Prop := fun b ↦
      0 < |vqa.remainderLoss i (mergeSplit free (cliffordPoint a₁) (cliffordPoint b))|
    let P₂ : ({j : Fin m // j ∈ free} → Fin 4) → Prop := fun b ↦
      0 < |vqa.remainderLoss i (mergeSplit free (cliffordPoint a₂) (cliffordPoint b))|
    let P₃ : ({j : Fin m // j ∈ free} → Fin 4) → Prop := fun b ↦
      0 < |vqa.remainderLoss i (mergeSplit free (cliffordPoint a₃) (cliffordPoint b))|
    let P₄ : ({j : Fin m // j ∈ free} → Fin 4) → Prop := fun b ↦
      0 < |vqa.remainderLoss i (mergeSplit free (cliffordPoint a₄) (cliffordPoint b))|
    have himp : ∀ b : {j : Fin m // j ∈ free} → Fin 4,
        0 < |hessianMatrix (vqa.remainderLoss i)
          (mergeSplit free (cliffordPoint a_θ) (cliffordPoint b)) k l| →
          (P₁ (e₁ b) ∨ P₂ (e₂ b)) ∨ (P₃ (e₃ b) ∨ P₄ (e₄ b)) := fun b hb ↦ by
      rw [hessianMatrix_eq_paramShift (vqa.remainderLoss_isTrigPolyDegOne i)] at hb
      have h1 := hEq₁ (vqa.remainderLoss_isTrigPolyDegOne i) b
      have h2 := hEq₂ (vqa.remainderLoss_isTrigPolyDegOne i) b
      have h3 := hEq₃ (vqa.remainderLoss_isTrigPolyDegOne i) b
      have h4 := hEq₄ (vqa.remainderLoss_isTrigPolyDegOne i) b
      simp only [signVal_false, one_mul] at h1
      simp only [signVal_false, signVal_true, one_mul, neg_one_mul, Pi.single_neg,
        ← sub_eq_add_neg] at h2 h3 h4
      rw [h1, h2, h3, h4] at hb
      by_contra h
      dsimp only [P₁, P₂, P₃, P₄] at h
      push Not at h
      rw [abs_nonpos_iff.mp h.1.1, abs_nonpos_iff.mp h.1.2,
        abs_nonpos_iff.mp h.2.1, abs_nonpos_iff.mp h.2.2] at hb
      norm_num at hb
    calc
      cliffordProb (fun b ↦ 0 < |hessianMatrix (vqa.remainderLoss i)
          (mergeSplit free (cliffordPoint a_θ) (cliffordPoint b)) k l|)
        ≤ cliffordProb (fun b ↦ (P₁ (e₁ b) ∨ P₂ (e₂ b)) ∨ (P₃ (e₃ b) ∨ P₄ (e₄ b))) :=
          cliffordProb_mono himp
      _ ≤ cliffordProb (fun b ↦ P₁ (e₁ b) ∨ P₂ (e₂ b)) +
          cliffordProb (fun b ↦ P₃ (e₃ b) ∨ P₄ (e₄ b)) := cliffordProb_or_le _ _
      _ ≤ (cliffordProb (fun b ↦ P₁ (e₁ b)) + cliffordProb (fun b ↦ P₂ (e₂ b))) +
          (cliffordProb (fun b ↦ P₃ (e₃ b)) + cliffordProb (fun b ↦ P₄ (e₄ b))) :=
          add_le_add (cliffordProb_or_le _ _) (cliffordProb_or_le _ _)
      _ = (cliffordProb P₁ + cliffordProb P₂) + (cliffordProb P₃ + cliffordProb P₄) := by
          rw [cliffordProb_equiv e₁ P₁, cliffordProb_equiv e₂ P₂,
            cliffordProb_equiv e₃ P₃, cliffordProb_equiv e₄ P₄]
      _ ≤ (v + v) + (v + v) :=
          add_le_add (add_le_add (hval_prob a₁ hs₁) (hval_prob a₂ hs₂))
            (add_le_add (hval_prob a₃ hs₃) (hval_prob a₄ hs₄))
      _ = 4 * v := by ring
  have hloss_split : vqa.loss = fun ψ ↦ vqa.termLoss i ψ + vqa.remainderLoss i ψ :=
    funext fun ψ ↦ vqa.loss_eq_termLoss_add_remainderLoss i ψ
  have hfail_imp : ∀ b : {j : Fin m // j ∈ free} → Fin 4,
      ¬ IsApproxLocalMin vqa.loss 0 (mergeSplit free (cliffordPoint a_θ) (cliffordPoint b)) →
        (∃ k ∈ (Finset.univ : Finset (Fin m)),
          0 < |partialDeriv k (vqa.remainderLoss i)
            (mergeSplit free (cliffordPoint a_θ) (cliffordPoint b))|) ∨
        (∃ p ∈ (Finset.univ : Finset (Fin m × Fin m)),
          0 < |hessianMatrix (vqa.remainderLoss i)
            (mergeSplit free (cliffordPoint a_θ) (cliffordPoint b)) p.1 p.2|) := fun b hfail ↦ by
    by_contra h
    push Not at h
    apply hfail
    rw [isApproxLocalMin_zero_iff]
    refine ⟨fun k ↦ ?_, ?_⟩
    · rw [hloss_split, partialDeriv_add (vqa.termLoss_isTrigPolyDegOne i)
        (vqa.remainderLoss_isTrigPolyDegOne i),
        partialDeriv_eq_zero_of_isLocalMin
          (vqa.isLocalMin_termLoss_of_eq_neg_abs i (hmin (cliffordPoint b))) k,
        abs_nonpos_iff.mp (h.1 k (Finset.mem_univ k)), add_zero]
    · have hHR0 : hessianMatrix (vqa.remainderLoss i)
          (mergeSplit free (cliffordPoint a_θ) (cliffordPoint b)) = 0 := by
        ext k l
        exact abs_nonpos_iff.mp (h.2 (k, l) (Finset.mem_univ (k, l)))
      rw [hloss_split, hessianMatrix_add (vqa.termLoss_isTrigPolyDegOne i)
        (vqa.remainderLoss_isTrigPolyDegOne i), hHR0, add_zero]
      exact (vqa.termLoss_isTrigPolyDegOne i).hessianMatrix_posSemidef_of_isLocalMin
        (vqa.isLocalMin_termLoss_of_eq_neg_abs i (hmin (cliffordPoint b)))
  have hfail_le :
      cliffordProb (fun b : {j : Fin m // j ∈ free} → Fin 4 ↦
        ¬ IsApproxLocalMin vqa.loss 0 (mergeSplit free (cliffordPoint a_θ) (cliffordPoint b))) ≤
        (2 * (m : ℝ) + 4 * (m : ℝ) ^ 2) * v := by
    calc
      cliffordProb (fun b ↦ ¬ IsApproxLocalMin vqa.loss 0
          (mergeSplit free (cliffordPoint a_θ) (cliffordPoint b)))
        ≤ cliffordProb (fun b ↦
            (∃ k ∈ (Finset.univ : Finset (Fin m)),
              0 < |partialDeriv k (vqa.remainderLoss i)
                (mergeSplit free (cliffordPoint a_θ) (cliffordPoint b))|) ∨
            (∃ p ∈ (Finset.univ : Finset (Fin m × Fin m)),
              0 < |hessianMatrix (vqa.remainderLoss i)
                (mergeSplit free (cliffordPoint a_θ) (cliffordPoint b)) p.1 p.2|)) :=
          cliffordProb_mono hfail_imp
      _ ≤ cliffordProb (fun b ↦ ∃ k ∈ (Finset.univ : Finset (Fin m)),
            0 < |partialDeriv k (vqa.remainderLoss i)
              (mergeSplit free (cliffordPoint a_θ) (cliffordPoint b))|) +
          cliffordProb (fun b ↦ ∃ p ∈ (Finset.univ : Finset (Fin m × Fin m)),
            0 < |hessianMatrix (vqa.remainderLoss i)
              (mergeSplit free (cliffordPoint a_θ) (cliffordPoint b)) p.1 p.2|) :=
          cliffordProb_or_le _ _
      _ ≤ (∑ k : Fin m, cliffordProb (fun b ↦ 0 < |partialDeriv k (vqa.remainderLoss i)
              (mergeSplit free (cliffordPoint a_θ) (cliffordPoint b))|)) +
          (∑ p : Fin m × Fin m, cliffordProb (fun b ↦ 0 < |hessianMatrix (vqa.remainderLoss i)
              (mergeSplit free (cliffordPoint a_θ) (cliffordPoint b)) p.1 p.2|)) :=
          add_le_add (cliffordProb_exists_le_sum Finset.univ _)
            (cliffordProb_exists_le_sum Finset.univ _)
      _ ≤ (∑ _k : Fin m, 2 * v) + (∑ _p : Fin m × Fin m, 4 * v) :=
          add_le_add (Finset.sum_le_sum fun k _ ↦ hgrad_prob k)
            (Finset.sum_le_sum fun p _ ↦ hhess_prob p.1 p.2)
      _ = (2 * (m : ℝ) + 4 * (m : ℝ) ^ 2) * v := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod,
            nsmul_eq_mul, Nat.cast_mul]
          ring
  have hnot := cliffordProb_not (fun b : {j : Fin m // j ∈ free} → Fin 4 ↦
    IsApproxLocalMin vqa.loss 0 (mergeSplit free (cliffordPoint a_θ) (cliffordPoint b)))
  linarith

/-- **Theorem 2 (Asymptotic Corollary):** for a family of `CliffordVQA`
instances with polynomially many parameters `m(n) ≤ C_m (n + 1)^d` and uniformly exponentially
decaying remainder second-moment bounds `≤ C_v b^{-n}` (`b > 1`), for every `1 < b' < b` there
exists `C > 0` such that:
1. For all `0 < ε ≤ 1`, uniform failure probability of `IsApproxLocalMin ... ε` is
   `≤ C * ε⁻¹ ^ 2 * (b')⁻¹ ^ n`;
2. Clifford success probability of `IsApproxLocalMin ... 0` is `≥ 1 - C * (b')⁻¹ ^ n`. -/
theorem thm_minima_asymptotic
    {m M : ℕ → ℕ} (vqa : ∀ n : ℕ, CliffordVQA n (m n) (M n))
    (i : ∀ n : ℕ, Fin (M n))
    (free : ∀ n : ℕ, Finset (Fin (m n)))
    (a_θ : ∀ n : ℕ, {k : Fin (m n) // k ∉ free n} → Fin 4)
    {C_m C_v b b' : ℝ} {d : ℕ} (hCm : 0 ≤ C_m) (hCv : 0 ≤ C_v)
    (hb' : 1 < b') (hbb' : b' < b)
    (hm : ∀ n : ℕ, (m n : ℝ) ≤ C_m * (n + 1 : ℝ) ^ d)
    (hmin : ∀ n (φ : {k : Fin (m n) // k ∈ free n} → ℝ),
      (vqa n).termLoss (i n) (mergeSplit (free n) (cliffordPoint (a_θ n)) φ) =
        -|(vqa n).observable.coeff (i n)|)
    (hrem_unif : ∀ n (θ' : {k : Fin (m n) // k ∉ free n} → ℝ),
      ShiftedWithinTwo (free n) (cliffordPoint (a_θ n)) θ' →
        ∫ φ, (vqa n).remainderLoss (i n) (mergeSplit (free n) θ' φ) ^ 2
          ∂uniformAnglePiMeasure {k : Fin (m n) // k ∈ free n} ≤ C_v * (b⁻¹ ^ n))
    (hrem_clif : ∀ n (a' : {k : Fin (m n) // k ∉ free n} → Fin 4),
      CliffordShiftedWithinTwo (free n) (a_θ n) a' →
        ∑ j ∈ Finset.univ.erase (i n),
          ∫ φ, (vqa n).unweightedTermLoss j (mergeSplit (free n) (cliffordPoint a') φ) ^ 2
            ∂uniformAnglePiMeasure {k : Fin (m n) // k ∈ free n} ≤ C_v * (b⁻¹ ^ n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        uniformAnglePiMeasure {k : Fin (m n) // k ∈ free n}
            {φ | ¬ IsApproxLocalMin (vqa n).loss ε
              (mergeSplit (free n) (cliffordPoint (a_θ n)) φ)} ≤
          ENNReal.ofReal (C * ε⁻¹ ^ 2 * (b'⁻¹ ^ n))) ∧
      1 - C * (b'⁻¹ ^ n) ≤
        cliffordProb (fun b_f : {k : Fin (m n) // k ∈ free n} → Fin 4 ↦
          IsApproxLocalMin (vqa n).loss 0
            (mergeSplit (free n) (cliffordPoint (a_θ n)) (cliffordPoint b_f))) := by
  rcases exists_const_poly_mul_inv_pow_le (d := 2 * d) hb' hbb' with ⟨C₀, hC₀, hpoly⟩
  let K : ℝ := (2 * C_m + 4 * C_m ^ 2) * C_v * C₀ + 1
  have hK_pos : 0 < K := by positivity
  have hb_pos : 0 < b := lt_trans (lt_trans zero_lt_one hb') hbb'
  have hb'_pos : 0 < b' := lt_trans zero_lt_one hb'
  have hpoly_le : ∀ n : ℕ,
      (2 * (m n : ℝ) + 4 * (m n : ℝ) ^ 2) * (C_v * (b⁻¹ ^ n)) ≤ K * (b'⁻¹ ^ n) := fun n ↦ by
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith
    have hpow_le : (n + 1 : ℝ) ^ d ≤ (n + 1 : ℝ) ^ (2 * d) :=
      pow_le_pow_right₀ hn1 (by omega)
    have hmn : (m n : ℝ) ≤ C_m * (n + 1 : ℝ) ^ (2 * d) :=
      (hm n).trans (mul_le_mul_of_nonneg_left hpow_le hCm)
    have hmn_nn : (0 : ℝ) ≤ (m n : ℝ) := Nat.cast_nonneg (m n)
    have hmn2 : (m n : ℝ) ^ 2 ≤ C_m ^ 2 * (n + 1 : ℝ) ^ (2 * d) := by
      calc
        (m n : ℝ) ^ 2 ≤ (C_m * (n + 1 : ℝ) ^ d) ^ 2 :=
          pow_le_pow_left₀ hmn_nn (hm n) 2
        _ = C_m ^ 2 * ((n + 1 : ℝ) ^ d) ^ 2 := mul_pow _ _ 2
        _ = C_m ^ 2 * (n + 1 : ℝ) ^ (2 * d) := by rw [← pow_mul, mul_comm d 2]
    have hsum_m : 2 * (m n : ℝ) + 4 * (m n : ℝ) ^ 2 ≤
        (2 * C_m + 4 * C_m ^ 2) * (n + 1 : ℝ) ^ (2 * d) := by linarith
    calc
      (2 * (m n : ℝ) + 4 * (m n : ℝ) ^ 2) * (C_v * (b⁻¹ ^ n))
        ≤ ((2 * C_m + 4 * C_m ^ 2) * (n + 1 : ℝ) ^ (2 * d)) * (C_v * (b⁻¹ ^ n)) :=
          mul_le_mul_of_nonneg_right hsum_m (by positivity)
      _ = ((2 * C_m + 4 * C_m ^ 2) * C_v) * (((n + 1 : ℝ) ^ (2 * d)) * (b⁻¹ ^ n)) := by ring
      _ ≤ ((2 * C_m + 4 * C_m ^ 2) * C_v) * (C₀ * (b'⁻¹ ^ n)) :=
          mul_le_mul_of_nonneg_left (hpoly n) (by positivity)
      _ ≤ K * (b'⁻¹ ^ n) := by
          have : 0 ≤ b'⁻¹ ^ n := by positivity
          dsimp only [K]
          nlinarith
  refine ⟨K, hK_pos, fun n ↦ ⟨fun ε hε hε1 ↦ ?_, ?_⟩⟩
  · have hunif := thm_minima_uniform (vqa n) (i n) (free n) (cliffordPoint (a_θ n))
      (by positivity) hε (hmin n) (hrem_unif n)
    refine hunif.trans (ENNReal.ofReal_le_ofReal ?_)
    have hinv : ε⁻¹ ≤ ε⁻¹ ^ 2 := by
      have h1 : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
      nlinarith [inv_pos.mpr hε]
    have hle_m : ((m n : ℝ) / ε ^ 2 + (m n : ℝ) ^ 2 / ε) * (C_v * (b⁻¹ ^ n)) ≤
        (2 * (m n : ℝ) + 4 * (m n : ℝ) ^ 2) * (C_v * (b⁻¹ ^ n)) * ε⁻¹ ^ 2 := by
      have hdiv1 : (m n : ℝ) / ε ^ 2 = (m n : ℝ) * ε⁻¹ ^ 2 := by rw [div_eq_mul_inv, inv_pow]
      have hdiv2 : (m n : ℝ) ^ 2 / ε = (m n : ℝ) ^ 2 * ε⁻¹ := by rw [div_eq_mul_inv]
      rw [hdiv1, hdiv2]
      have hmn_nn : (0 : ℝ) ≤ (m n : ℝ) := Nat.cast_nonneg (m n)
      have h1 : (m n : ℝ) * ε⁻¹ ^ 2 + (m n : ℝ) ^ 2 * ε⁻¹ ≤
          (2 * (m n : ℝ) + 4 * (m n : ℝ) ^ 2) * ε⁻¹ ^ 2 := by
        nlinarith [sq_nonneg (m n : ℝ), sq_nonneg (ε⁻¹)]
      calc
        ((m n : ℝ) * ε⁻¹ ^ 2 + (m n : ℝ) ^ 2 * ε⁻¹) * (C_v * (b⁻¹ ^ n))
          ≤ ((2 * (m n : ℝ) + 4 * (m n : ℝ) ^ 2) * ε⁻¹ ^ 2) * (C_v * (b⁻¹ ^ n)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (2 * (m n : ℝ) + 4 * (m n : ℝ) ^ 2) * (C_v * (b⁻¹ ^ n)) * ε⁻¹ ^ 2 := by ring
    calc
      ((m n : ℝ) / ε ^ 2 + (m n : ℝ) ^ 2 / ε) * (C_v * (b⁻¹ ^ n))
        ≤ (2 * (m n : ℝ) + 4 * (m n : ℝ) ^ 2) * (C_v * (b⁻¹ ^ n)) * ε⁻¹ ^ 2 := hle_m
      _ ≤ (K * (b'⁻¹ ^ n)) * ε⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right (hpoly_le n) (sq_nonneg _)
      _ = K * ε⁻¹ ^ 2 * (b'⁻¹ ^ n) := by ring
  · have hclif := thm_minima_clifford (vqa n) (i n) (free n) (a_θ n) (hmin n) (hrem_clif n)
    linarith [hpoly_le n]

end Papers.arxiv_2405_05332
