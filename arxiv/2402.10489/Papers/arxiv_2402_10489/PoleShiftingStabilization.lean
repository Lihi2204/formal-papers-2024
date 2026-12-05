module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut Munteanu, "A simple pole-shifting
   gain matrix $K$ which avoids solving Lyapunov equations", arXiv:2402.10489,
   https://arxiv.org/abs/2402.10489. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2402_10489.ComplexLyapunov
public import Papers.arxiv_2402_10489.ControllabilityEquivalence
public import Papers.arxiv_2402_10489.ResolventGramian

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Explicit Pole-Shifting Gain Matrix and Exponential Stabilization

This module formalizes the main stabilization theorem and spectral characterization of Ionut
Munteanu, *A simple pole-shifting gain matrix $K$ which avoids solving Lyapunov equations*
(`arXiv:2402.10489`):

1. **Pole-shifting feedback gain and closed-loop factorization**: `poleShiftingGain`,
   conjugate-transpose correspondence `conjTranspose_eq_transpose_map_conj`, and the closed-loop
   algebraic factorization `add_mul_poleShiftingGain_eq` (`A + B * K = -(∑ γ_k B_k) * C⁻¹`).
2. **Lyapunov dissipation and Main Theorem**: exact energy-derivative identity
   `poleShifting_lyapunov_quadForm_eq`, dissipation inequality `poleShifting_dissipation`,
   arbitrary-horizon stabilization `poleShiftingGain_stabilizes_of_card_le`, paper-exact
   Theorem `\label{t}` (`theorem_poleShiftingGain_stabilizes`), and existence of stabilizing gains
   with prescribed decay rate (`exists_poleShiftingGain_stabilizes_with_rate`).
3. **Repaired spectral bound and concrete non-vacuous witness**: proof that every eigenvalue of
   `A + B * poleShiftingGain A B γ` is real and satisfies `z.re ≤ -γ 0`
   (`poleShiftingGain_eigenvalue_real_and_le`, `isHurwitzComplex_add_mul_poleShiftingGain`), plus a
   concrete `2 × 2` controllable complex witness satisfying all joint theorem hypotheses.

## Main declarations

- `Papers.arxiv_2402_10489.poleShiftingGain`,
  `Papers.arxiv_2402_10489.poleShiftingGain_def`,
  `Papers.arxiv_2402_10489.add_mul_poleShiftingGain_eq`,
  `Papers.arxiv_2402_10489.add_mul_poleShiftingGain_mul_gramResolventSum`.
- `Papers.arxiv_2402_10489.poleShifting_lyapunov_quadForm_eq`,
  `Papers.arxiv_2402_10489.poleShifting_dissipation`,
  `Papers.arxiv_2402_10489.poleShiftingGain_stabilizes_of_card_le`,
  `Papers.arxiv_2402_10489.theorem_poleShiftingGain_stabilizes`,
  `Papers.arxiv_2402_10489.exists_poleShiftingGain_stabilizes_with_rate`.
- `Papers.arxiv_2402_10489.poleShiftingGain_eigenvalue_real_and_le`,
  `Papers.arxiv_2402_10489.isHurwitzComplex_add_mul_poleShiftingGain`.
- `Papers.arxiv_2402_10489.witnessA₂`, `Papers.arxiv_2402_10489.witnessB₂`,
  `Papers.arxiv_2402_10489.witnessγ₂`,
  `Papers.arxiv_2402_10489.theorem_poleShiftingGain_stabilizes_witness`.

## Source correspondence

Corresponds to `main.tex`, Section 2, Theorem `\label{t}` (lines
181–184), equation `\eqref{e2}` (lines 192–195), Lyapunov energy decay proof (lines 197–204), and
the Abstract spectral claim (line 147).

## Formalization Notes

The Abstract (line 147) states that all eigenvalues of `A + B * K` have real part strictly less than
`-γ₁`; in fact all eigenvalues are real and satisfy `z.re ≤ -γ₁` (the boundary value `-γ₁` can
occur whenever `M < N`, as shown in `Papers/arxiv_2402_10489/Errata.lean`).
-/

public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2402_10489

section PoleShiftingGainDef

/-- Identification of Mathlib's conjugate transpose `Mᴴ` with `\overline{M}ᵀ`. -/
theorem conjTranspose_eq_transpose_map_conj {n m : Type*} (M : Matrix n m ℂ) :
    Mᴴ = (M.map (starRingEnd ℂ))ᵀ := by rfl

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Explicit pole-shifting feedback gain matrix
`K = -Bᴴ * (∑ k, (Aᴴ + γ k • 1)⁻¹) * (gramResolventSum A B γ)⁻¹`. -/
noncomputable def poleShiftingGain (A : Matrix n n ℂ) (B : Matrix n m ℂ) {K : ℕ}
    (γ : Fin K → ℝ) : Matrix m n ℂ :=
  -(Bᴴ * (∑ k : Fin K, (Aᴴ + (γ k : ℂ) • (1 : Matrix n n ℂ))⁻¹) *
    (gramResolventSum A B (fun k ↦ (γ k : ℂ)))⁻¹)

/-- Defining formula for `poleShiftingGain`. -/
theorem poleShiftingGain_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) {K : ℕ} (γ : Fin K → ℝ) :
    poleShiftingGain A B γ =
      -(Bᴴ * (∑ k : Fin K, (Aᴴ + (γ k : ℂ) • (1 : Matrix n n ℂ))⁻¹) *
        (gramResolventSum A B (fun k ↦ (γ k : ℂ)))⁻¹) := by rfl

end PoleShiftingGainDef

/-! ### 1. Closed-Loop Factorization and Lyapunov Dissipation -/

section ClosedLoopFactorization

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

private lemma add_smul_mul_gramResolventBlock (A : Matrix n n ℂ) (B : Matrix n m ℂ) (γ : ℝ)
    (hunit : IsUnit (A + (γ : ℂ) • (1 : Matrix n n ℂ))) :
    (A + (γ : ℂ) • (1 : Matrix n n ℂ)) * gramResolventBlock A B (γ : ℂ) =
      B * Bᴴ * (Aᴴ + (γ : ℂ) • (1 : Matrix n n ℂ))⁻¹ := by
  let _ : Invertible (A + (γ : ℂ) • (1 : Matrix n n ℂ)) := hunit.invertible
  have hstar : star (γ : ℂ) = (γ : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [gramResolventBlock_def, hstar]
  calc (A + (γ : ℂ) • 1) *
        ((A + (γ : ℂ) • 1)⁻¹ * B * Bᴴ * (Aᴴ + (γ : ℂ) • 1)⁻¹)
      = ((A + (γ : ℂ) • 1) * (A + (γ : ℂ) • 1)⁻¹ * B) * Bᴴ * (Aᴴ + (γ : ℂ) • 1)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = B * Bᴴ * (Aᴴ + (γ : ℂ) • 1)⁻¹ := by
        rw [Matrix.mul_inv_of_invertible, Matrix.one_mul]

private lemma mul_sum_inv_conjTranspose_eq (A : Matrix n n ℂ) (B : Matrix n m ℂ) {K : ℕ}
    (γ : Fin K → ℝ) (hunit : ∀ k : Fin K, IsUnit (A + (γ k : ℂ) • (1 : Matrix n n ℂ))) :
    B * Bᴴ * (∑ k : Fin K, (Aᴴ + (γ k : ℂ) • (1 : Matrix n n ℂ))⁻¹) =
      A * gramResolventSum A B (fun k ↦ (γ k : ℂ)) +
        ∑ k : Fin K, (γ k : ℂ) • gramResolventBlock A B (γ k) := by
  rw [Matrix.mul_sum, gramResolventSum_def, Matrix.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← add_smul_mul_gramResolventBlock A B (γ k) (hunit k), Matrix.add_mul, Matrix.smul_mul,
    Matrix.one_mul]

/-- Closed-loop matrix factorization:
`A + B * poleShiftingGain A B γ = -(∑ k, γ k • gramResolventBlock A B (γ k)) * C⁻¹`, where
`C = gramResolventSum A B (fun k ↦ (γ k : ℂ))`. -/
theorem add_mul_poleShiftingGain_eq (A : Matrix n n ℂ) (B : Matrix n m ℂ) {K : ℕ}
    (γ : Fin K → ℝ) (hC : IsUnit (gramResolventSum A B (fun k ↦ (γ k : ℂ))))
    (hunit : ∀ k : Fin K, IsUnit (A + (γ k : ℂ) • (1 : Matrix n n ℂ))) :
    A + B * poleShiftingGain A B γ =
      -(∑ k : Fin K, (γ k : ℂ) • gramResolventBlock A B (γ k)) *
        (gramResolventSum A B (fun k ↦ (γ k : ℂ)))⁻¹ := by
  let C := gramResolventSum A B (fun k ↦ (γ k : ℂ))
  let _ : Invertible C := hC.invertible
  have hmul := mul_sum_inv_conjTranspose_eq A B γ hunit
  calc A + B * poleShiftingGain A B γ
      = A - (B * Bᴴ * (∑ k : Fin K, (Aᴴ + (γ k : ℂ) • 1)⁻¹)) * C⁻¹ := by
        rw [poleShiftingGain_def, Matrix.mul_neg, ← sub_eq_add_neg]
        simp only [C, Matrix.mul_assoc]
    _ = A - (A * C + ∑ k : Fin K, (γ k : ℂ) • gramResolventBlock A B (γ k)) * C⁻¹ := by
        rw [hmul]
    _ = A - (A * (C * C⁻¹) + (∑ k : Fin K, (γ k : ℂ) • gramResolventBlock A B (γ k)) * C⁻¹) := by
        rw [Matrix.add_mul, Matrix.mul_assoc A C C⁻¹]
    _ = -(∑ k : Fin K, (γ k : ℂ) • gramResolventBlock A B (γ k)) * C⁻¹ := by
        rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, sub_add_eq_sub_sub, sub_self, zero_sub,
          Matrix.neg_mul]

/-- Right-multiplication of the closed-loop matrix by `C = gramResolventSum A B (fun k ↦ γ k)`:
`(A + B * poleShiftingGain A B γ) * C = - ∑ k, (γ k : ℂ) • gramResolventBlock A B (γ k)`. -/
theorem add_mul_poleShiftingGain_mul_gramResolventSum (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    {K : ℕ} (γ : Fin K → ℝ) (hC : IsUnit (gramResolventSum A B (fun k ↦ (γ k : ℂ))))
    (hunit : ∀ k : Fin K, IsUnit (A + (γ k : ℂ) • (1 : Matrix n n ℂ))) :
    (A + B * poleShiftingGain A B γ) * gramResolventSum A B (fun k ↦ (γ k : ℂ)) =
      -∑ k : Fin K, (γ k : ℂ) • gramResolventBlock A B (γ k) := by
  let C := gramResolventSum A B (fun k ↦ (γ k : ℂ))
  let _ : Invertible C := hC.invertible
  rw [add_mul_poleShiftingGain_eq A B γ hC hunit, Matrix.mul_assoc,
    Matrix.inv_mul_of_invertible, Matrix.mul_one]

/-- Exact Lyapunov quadratic-form identity for the pole-shifting closed-loop matrix: for any
baseline shift `γ₀ : ℝ` and any `z : n → ℂ`, with `w = C⁻¹ *ᵥ z`,
`star ((A + B * K) *ᵥ z) ⬝ᵥ w = -γ₀ * (star z ⬝ᵥ w) + ∑ k, (γ₀ - γ k) * (star w ⬝ᵥ (B_k *ᵥ w))`. -/
theorem poleShifting_lyapunov_quadForm_eq (A : Matrix n n ℂ) (B : Matrix n m ℂ) {K : ℕ}
    (γ : Fin K → ℝ) (γ₀ : ℝ)
    (hC : (gramResolventSum A B (fun k ↦ (γ k : ℂ))).PosDef)
    (hunit : ∀ k : Fin K, IsUnit (A + (γ k : ℂ) • (1 : Matrix n n ℂ))) (z : n → ℂ) :
    let C := gramResolventSum A B (fun k ↦ (γ k : ℂ))
    let w := C⁻¹ *ᵥ z
    star ((A + B * poleShiftingGain A B γ) *ᵥ z) ⬝ᵥ w =
      -(γ₀ : ℂ) * (star z ⬝ᵥ w) +
        ∑ k : Fin K, ((γ₀ - γ k : ℝ) : ℂ) * (star w ⬝ᵥ (gramResolventBlock A B (γ k) *ᵥ w)) := by
  let C := gramResolventSum A B (fun k ↦ (γ k : ℂ))
  let w := C⁻¹ *ᵥ z
  let _ : Invertible C := hC.isUnit.invertible
  have hcl := add_mul_poleShiftingGain_eq A B γ hC.isUnit hunit
  have hMz : (A + B * poleShiftingGain A B γ) *ᵥ z =
      -(∑ k : Fin K, (γ k : ℂ) • (gramResolventBlock A B (γ k) *ᵥ w)) := by
    rw [hcl, Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
    congr 1
    change (∑ k : Fin K, (γ k : ℂ) • gramResolventBlock A B (γ k)) *ᵥ w = _
    rw [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_mulVec]
  have hCw : star w ⬝ᵥ (C *ᵥ w) = star z ⬝ᵥ w := by
    have hCw_eq : C *ᵥ w = z := by
      dsimp [w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
    have hstar : star w = star z ᵥ* C⁻¹ := by
      dsimp [w]
      rw [Matrix.star_mulVec, hC.inv.isHermitian.eq]
    rw [hCw_eq, hstar, Matrix.dotProduct_mulVec]
  have hCsum : star z ⬝ᵥ w = ∑ k : Fin K, star w ⬝ᵥ (gramResolventBlock A B (γ k) *ᵥ w) := by
    rw [← hCw]
    change star w ⬝ᵥ (gramResolventSum A B (fun k ↦ (γ k : ℂ)) *ᵥ w) = _
    rw [gramResolventSum_def, Matrix.sum_mulVec, dotProduct_sum]
  have hterm : ∀ k : Fin K,
      star ((γ k : ℂ) • (gramResolventBlock A B (γ k) *ᵥ w)) ⬝ᵥ w =
        (γ k : ℂ) * (star w ⬝ᵥ (gramResolventBlock A B (γ k) *ᵥ w)) := by
    intro k
    have hBkH : (gramResolventBlock A B (γ k))ᴴ = gramResolventBlock A B (γ k) :=
      (posSemidef_gramResolventBlock A B (γ k)).isHermitian.eq
    have hstar_g : star (γ k : ℂ) = (γ k : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [star_smul, hstar_g, smul_dotProduct, smul_eq_mul]
    congr 1
    calc star (gramResolventBlock A B (γ k) *ᵥ w) ⬝ᵥ w
        = (star w ᵥ* (gramResolventBlock A B (γ k))ᴴ) ⬝ᵥ w := by rw [Matrix.star_mulVec]
      _ = (star w ᵥ* gramResolventBlock A B (γ k)) ⬝ᵥ w := by rw [hBkH]
      _ = star w ⬝ᵥ (gramResolventBlock A B (γ k) *ᵥ w) := (Matrix.dotProduct_mulVec _ _ _).symm
  calc star ((A + B * poleShiftingGain A B γ) *ᵥ z) ⬝ᵥ w
      = -(∑ k : Fin K, star ((γ k : ℂ) • (gramResolventBlock A B (γ k) *ᵥ w)) ⬝ᵥ w) := by
        rw [hMz, star_neg, neg_dotProduct, star_sum, sum_dotProduct]
    _ = -∑ k : Fin K, (γ k : ℂ) * (star w ⬝ᵥ (gramResolventBlock A B (γ k) *ᵥ w)) := by
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ hterm k
    _ = -(γ₀ : ℂ) * (star z ⬝ᵥ w) +
          ∑ k : Fin K, ((γ₀ - γ k : ℝ) : ℂ) *
            (star w ⬝ᵥ (gramResolventBlock A B (γ k) *ᵥ w)) := by
        rw [hCsum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast
        ring

/-- Dissipation inequality for the pole-shifting closed-loop matrix with rate `γ₀` whenever
`∀ k, γ₀ ≤ γ k`. -/
theorem poleShifting_dissipation (A : Matrix n n ℂ) (B : Matrix n m ℂ) {K : ℕ}
    (γ : Fin K → ℝ) {γ₀ : ℝ} (hγ_le : ∀ k : Fin K, γ₀ ≤ γ k)
    (hC : (gramResolventSum A B (fun k ↦ (γ k : ℂ))).PosDef)
    (hunit : ∀ k : Fin K, IsUnit (A + (γ k : ℂ) • (1 : Matrix n n ℂ))) (z : n → ℂ) :
    (star ((A + B * poleShiftingGain A B γ) *ᵥ z) ⬝ᵥ
        ((gramResolventSum A B (fun k ↦ (γ k : ℂ)))⁻¹ *ᵥ z)).re ≤
      -γ₀ * (star z ⬝ᵥ ((gramResolventSum A B (fun k ↦ (γ k : ℂ)))⁻¹ *ᵥ z)).re := by
  let C := gramResolventSum A B (fun k ↦ (γ k : ℂ))
  let w := C⁻¹ *ᵥ z
  have hquad := poleShifting_lyapunov_quadForm_eq A B γ γ₀ hC hunit z
  rw [← Complex.ofReal_neg] at hquad
  change star ((A + B * poleShiftingGain A B γ) *ᵥ z) ⬝ᵥ w =
    (((-γ₀ : ℝ) : ℂ) * (star z ⬝ᵥ w)) +
      ∑ k : Fin K, ((γ₀ - γ k : ℝ) : ℂ) *
        (star w ⬝ᵥ (gramResolventBlock A B (γ k) *ᵥ w)) at hquad
  have hre := congrArg Complex.re hquad
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum] at hre
  have hsum_nonpos :
      ∑ k : Fin K, (γ₀ - γ k) * (star w ⬝ᵥ (gramResolventBlock A B (γ k) *ᵥ w)).re ≤ 0 := by
    refine Finset.sum_nonpos fun k _ ↦ ?_
    have hcoeff : γ₀ - γ k ≤ 0 := sub_nonpos.mpr (hγ_le k)
    have hpsd := (posSemidef_gramResolventBlock A B (γ k)).re_dotProduct_nonneg w
    exact mul_nonpos_of_nonpos_of_nonneg hcoeff hpsd
  change (star ((A + B * poleShiftingGain A B γ) *ᵥ z) ⬝ᵥ w).re ≤ -γ₀ * (star z ⬝ᵥ w).re
  linarith

end ClosedLoopFactorization

/-! ### 2. Main Stabilization Theorem and Spectral Characterization -/

section MainTheorem

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- General pole-shifting stabilization theorem: for any controllable pair `(A, B)`, any `K ≥ |n|`
with `0 < K`, and any injective shift family `γ : Fin K → ℝ` with `0 < γ 0 ≤ γ k` making every
`A + γ k • 1` invertible, `poleShiftingGain A B γ` asymptotically exponentially stabilizes `(A, B)`
with decay rate `γ 0`. -/
theorem poleShiftingGain_stabilizes_of_card_le {A : Matrix n n ℂ} {B : Matrix n m ℂ} {K : ℕ}
    [NeZero K] (hNK : Fintype.card n ≤ K) (hctrl : A.IsControllable B) {γ : Fin K → ℝ}
    (hγ₀ : 0 < γ 0) (hinj : Function.Injective γ) (hγ_le : ∀ k : Fin K, γ 0 ≤ γ k)
    (hunit : ∀ k : Fin K, IsUnit (A + (γ k : ℂ) • (1 : Matrix n n ℂ))) :
    AsymptoticallyExponentiallyStabilizesWithRate A B (poleShiftingGain A B γ) (γ 0) := by
  have hC_pd : (gramResolventSum A B (fun k ↦ (γ k : ℂ))).PosDef :=
    posDef_gramResolventSum hctrl hNK (Complex.ofReal_injective.comp hinj) hunit
  exact asymptoticallyExponentiallyStabilizesWithRate_of_lyapunov hγ₀ hC_pd.inv
    (poleShifting_dissipation A B γ hγ_le hC_pd hunit)

/-- If `(A, B)` is controllable in some time `T > 0` on a nonempty state space, and
`0 < γ 0 < ... < γ (|n| - 1)` make every `A + γ k • 1` invertible, then `poleShiftingGain A B γ`
asymptotically exponentially stabilizes `(A, B)` with decay rate `γ 0`. -/
theorem theorem_poleShiftingGain_stabilizes [Nonempty n] {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {T : ℝ} (hctrl : IsControllableInTime A B T) {γ : Fin (Fintype.card n) → ℝ}
    (hγ₀ : 0 < γ ⟨0, Fintype.card_pos⟩) (hγ_mono : StrictMono γ)
    (hunit : ∀ k : Fin (Fintype.card n), IsUnit (A + (γ k : ℂ) • (1 : Matrix n n ℂ))) :
    AsymptoticallyExponentiallyStabilizesWithRate A B (poleShiftingGain A B γ)
      (γ ⟨0, Fintype.card_pos⟩) := by
  have : NeZero (Fintype.card n) := ⟨Fintype.card_pos.ne'⟩
  have hK : A.IsControllable B :=
    (isControllableInTime_iff_isControllable A B ((isControllableInTime_def A B T).mp hctrl).1).mp
      hctrl
  have hγ_le : ∀ k : Fin (Fintype.card n), γ ⟨0, Fintype.card_pos⟩ ≤ γ k :=
    fun k ↦ hγ_mono.monotone (Fin.zero_le k)
  exact poleShiftingGain_stabilizes_of_card_le le_rfl hK hγ₀ hγ_mono.injective hγ_le hunit

/-- For any finite-time controllable system `(A, B)` on a nonempty state space and any target decay
rate `μ > 0`, there exists a pole-shifting parameter vector `γ` whose explicit feedback gain
`poleShiftingGain A B γ` stabilizes `(A, B)` with rate at least `μ`. -/
theorem exists_poleShiftingGain_stabilizes_with_rate [Nonempty n] {A : Matrix n n ℂ}
    {B : Matrix n m ℂ} {T μ : ℝ} (hctrl : IsControllableInTime A B T) (hμ : 0 < μ) :
    ∃ γ : Fin (Fintype.card n) → ℝ,
      μ ≤ γ ⟨0, Fintype.card_pos⟩ ∧ StrictMono γ ∧
        (∀ k : Fin (Fintype.card n), IsUnit (A + (γ k : ℂ) • (1 : Matrix n n ℂ))) ∧
        AsymptoticallyExponentiallyStabilizesWithRate A B (poleShiftingGain A B γ)
          (γ ⟨0, Fintype.card_pos⟩) := by
  let M : ℂ := (μ : ℂ)
  obtain ⟨γ₀, hγ₀_pos, hγ₀_mono, hγ₀_unit⟩ :=
    exists_strictMono_pos_isUnit_add_smul (A + M • (1 : Matrix n n ℂ)) (Fintype.card n)
  let γ : Fin (Fintype.card n) → ℝ := fun k ↦ μ + γ₀ k
  have hγ_mono : StrictMono γ := fun i j hij ↦ by
    dsimp [γ]
    linarith [hγ₀_mono hij]
  have hγ_unit : ∀ k, IsUnit (A + (γ k : ℂ) • (1 : Matrix n n ℂ)) := by
    intro k
    have heq : A + (γ k : ℂ) • (1 : Matrix n n ℂ) =
        (A + M • (1 : Matrix n n ℂ)) + (γ₀ k : ℂ) • (1 : Matrix n n ℂ) := by
      dsimp [γ, M]
      rw [add_smul, add_assoc]
    rw [heq]
    exact hγ₀_unit k
  have hγ_ge : μ ≤ γ ⟨0, Fintype.card_pos⟩ :=
    le_add_of_nonneg_right (hγ₀_pos ⟨0, Fintype.card_pos⟩).le
  have hγ_pos : 0 < γ ⟨0, Fintype.card_pos⟩ := lt_of_lt_of_le hμ hγ_ge
  exact ⟨γ, hγ_ge, hγ_mono, hγ_unit,
    theorem_poleShiftingGain_stabilizes hctrl hγ_pos hγ_mono hγ_unit⟩

/-- Spectral bound for the closed-loop pole-shifting matrix: every eigenvalue (root of `charpoly`)
of `A + B * poleShiftingGain A B γ` is real and satisfies `z.re ≤ -γ 0`. -/
theorem poleShiftingGain_eigenvalue_real_and_le {A : Matrix n n ℂ} {B : Matrix n m ℂ} {K : ℕ}
    [NeZero K] (hNK : Fintype.card n ≤ K) (hctrl : A.IsControllable B) {γ : Fin K → ℝ}
    (hinj : Function.Injective γ) (hγ_le : ∀ k : Fin K, γ 0 ≤ γ k)
    (hunit : ∀ k : Fin K, IsUnit (A + (γ k : ℂ) • (1 : Matrix n n ℂ)))
    {z : ℂ} (hz : (A + B * poleShiftingGain A B γ).charpoly.eval z = 0) :
    z.im = 0 ∧ z.re ≤ -(γ 0) := by
  let C := gramResolventSum A B (fun k ↦ (γ k : ℂ))
  let Mcl := A + B * poleShiftingGain A B γ
  have hC_pd : C.PosDef :=
    posDef_gramResolventSum hctrl hNK (Complex.ofReal_injective.comp hinj) hunit
  have hdet : (z • (1 : Matrix n n ℂ) - Mcl).det = 0 := by
    rw [Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at hz
    exact hz
  have hnot_unit : ¬IsUnit (z • (1 : Matrix n n ℂ) - Mcl) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    exact hdet
  have hnot_inj : ¬Function.Injective (z • (1 : Matrix n n ℂ) - Mcl).mulVec :=
    mt Matrix.mulVec_injective_iff_isUnit.mp hnot_unit
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨v₁, v₂, hv_eq, hv_ne⟩ := hnot_inj
  let v : n → ℂ := v₁ - v₂
  have hv0 : v ≠ 0 := sub_ne_zero.mpr hv_ne
  have heig : Mcl *ᵥ v = z • v := by
    have h0 : (z • (1 : Matrix n n ℂ) - Mcl) *ᵥ v = 0 := by
      dsimp [v]
      rw [Matrix.mulVec_sub, hv_eq, sub_self]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
    exact h0.symm
  let w : n → ℂ := C⁻¹ *ᵥ v
  have hquad := poleShifting_lyapunov_quadForm_eq A B γ (γ 0) hC_pd hunit v
  rw [← Complex.ofReal_neg] at hquad
  change star (Mcl *ᵥ v) ⬝ᵥ w =
    (((-γ 0 : ℝ) : ℂ) * (star v ⬝ᵥ w)) +
      ∑ k : Fin K, ((γ 0 - γ k : ℝ) : ℂ) *
        (star w ⬝ᵥ (gramResolventBlock A B (γ k) *ᵥ w)) at hquad
  have hlhs : star (Mcl *ᵥ v) ⬝ᵥ w = star z * (star v ⬝ᵥ w) := by
    rw [heig, star_smul, smul_dotProduct, smul_eq_mul]
  have hd_pos : 0 < (star v ⬝ᵥ w).re := hC_pd.inv.re_dotProduct_pos hv0
  have hd_im : (star v ⬝ᵥ w).im = 0 := hC_pd.inv.isHermitian.im_star_dotProduct_mulVec_self v
  have hBk_im : ∀ k : Fin K, (star w ⬝ᵥ (gramResolventBlock A B (γ k) *ᵥ w)).im = 0 := fun k ↦
    (posSemidef_gramResolventBlock A B (γ k)).isHermitian.im_star_dotProduct_mulVec_self w
  have hBk_re : ∀ k : Fin K, 0 ≤ (star w ⬝ᵥ (gramResolventBlock A B (γ k) *ᵥ w)).re := fun k ↦
    (posSemidef_gramResolventBlock A B (γ k)).re_dotProduct_nonneg w
  have him := congrArg Complex.im hquad
  rw [hlhs, Complex.mul_im, hd_im, mul_zero, zero_add, Complex.add_im, Complex.im_ofReal_mul,
    hd_im, mul_zero, Complex.im_sum] at him
  have hsum_im : ∑ k : Fin K,
      (((γ 0 - γ k : ℝ) : ℂ) * (star w ⬝ᵥ (gramResolventBlock A B (γ k) *ᵥ w))).im = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Complex.im_ofReal_mul, hBk_im k, mul_zero]
  rw [hsum_im, zero_add, Complex.star_def, Complex.conj_im] at him
  have hzim : z.im = 0 := by
    have : (-z.im) * (star v ⬝ᵥ w).re = 0 := him
    rcases mul_eq_zero.mp this with hz_im | hd0
    · linarith
    · linarith
  have hre := congrArg Complex.re hquad
  rw [hlhs, Complex.mul_re, hd_im, mul_zero, sub_zero, Complex.star_def, Complex.conj_re,
    Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum] at hre
  have hsum_re : ∑ k : Fin K,
      (((γ 0 - γ k : ℝ) : ℂ) * (star w ⬝ᵥ (gramResolventBlock A B (γ k) *ᵥ w))).re ≤ 0 := by
    refine Finset.sum_nonpos fun k _ ↦ ?_
    rw [Complex.re_ofReal_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hγ_le k)) (hBk_re k)
  have hle_mul : z.re * (star v ⬝ᵥ w).re ≤ -(γ 0) * (star v ⬝ᵥ w).re := by linarith
  have hzre : z.re ≤ -(γ 0) := le_of_mul_le_mul_right hle_mul hd_pos
  exact ⟨hzim, hzre⟩

/-- Under positive shifts, `A + B * poleShiftingGain A B γ` is complex Hurwitz stable. -/
theorem isHurwitzComplex_add_mul_poleShiftingGain {A : Matrix n n ℂ} {B : Matrix n m ℂ} {K : ℕ}
    [NeZero K] (hNK : Fintype.card n ≤ K) (hctrl : A.IsControllable B) {γ : Fin K → ℝ}
    (hγ₀ : 0 < γ 0) (hinj : Function.Injective γ) (hγ_le : ∀ k : Fin K, γ 0 ≤ γ k)
    (hunit : ∀ k : Fin K, IsUnit (A + (γ k : ℂ) • (1 : Matrix n n ℂ))) :
    IsHurwitzComplex (A + B * poleShiftingGain A B γ) := by
  rw [isHurwitzComplex_def]
  intro z hz
  have hspec := poleShiftingGain_eigenvalue_real_and_le hNK hctrl hinj hγ_le hunit hz
  linarith

end MainTheorem

/-! ### 3. Concrete Non-Degenerate Complex Controllable Witness -/

section ConcreteWitness

/-- Non-diagonal `2 × 2` complex state matrix with imaginary eigenvalue `I`. -/
def witnessA₂ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![Complex.I, 1], ![0, Complex.I]]

/-- Single-column `2 × 1` input matrix `[0; 1]`. -/
def witnessB₂ : Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of ![![0], ![1]]

/-- Distinct positive shift parameters `γ = ![1, 2]`. -/
def witnessγ₂ : Fin 2 → ℝ := ![1, 2]

/-- Joint verification of all hypotheses and conclusions of the main stabilization and spectral
theorems on `(witnessA₂, witnessB₂, witnessγ₂)`. -/
theorem theorem_poleShiftingGain_stabilizes_witness :
    IsControllableInTime witnessA₂ witnessB₂ 1 ∧
      (0 < witnessγ₂ 0 ∧ StrictMono witnessγ₂) ∧
      (∀ k : Fin 2, IsUnit (witnessA₂ + (witnessγ₂ k : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) ∧
      (gramResolventSum witnessA₂ witnessB₂ (fun k ↦ (witnessγ₂ k : ℂ))).PosDef ∧
      AsymptoticallyExponentiallyStabilizesWithRate witnessA₂ witnessB₂
        (poleShiftingGain witnessA₂ witnessB₂ witnessγ₂) (witnessγ₂ 0) ∧
      (∀ z : ℂ,
        (witnessA₂ + witnessB₂ * poleShiftingGain witnessA₂ witnessB₂ witnessγ₂).charpoly.eval z =
          0 →
        z.im = 0 ∧ z.re ≤ -(witnessγ₂ 0)) := by
  have hctrl : witnessA₂.IsControllable witnessB₂ := by
    rw [← Matrix.controllabilityRank_eq_card_iff_isControllable,
      Matrix.controllabilityRank_eq_rank]
    have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
    refine le_antisymm (Matrix.rank_le_card_height _) ?_
    let e : Fin 2 ↪ Fin (Fintype.card (Fin 2)) × Fin 1 :=
      ⟨fun j ↦ (j, 0), fun a b hab ↦ congrArg Prod.fst hab⟩
    have he : ∀ j : Fin 2, ((e j).1 : ℕ) = j.1 ∧ (e j).2 = 0 := fun _ ↦ ⟨rfl, rfl⟩
    have hdet : ((Matrix.controllabilityMatrix witnessA₂ witnessB₂).submatrix
        (Equiv.refl _) e).det ≠ 0 := by
      have hmat : (Matrix.controllabilityMatrix witnessA₂ witnessB₂).submatrix
          (Equiv.refl _) e = Matrix.of ![![0, 1], ![1, Complex.I]] := by
        ext i j
        rw [Matrix.submatrix_apply, Equiv.refl_apply, Matrix.controllabilityMatrix_apply,
          (he j).1, (he j).2]
        fin_cases i <;> fin_cases j <;>
          simp [witnessA₂, witnessB₂, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hmat, Matrix.det_fin_two]
      norm_num
    have hr := Matrix.rank_submatrix_le (Matrix.controllabilityMatrix witnessA₂ witnessB₂)
      (Equiv.refl (Fin 2)) e
    have hfull : ((Matrix.controllabilityMatrix witnessA₂ witnessB₂).submatrix
        (Equiv.refl _) e).rank = 2 := by
      rw [Matrix.rank_of_isUnit _
          ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)),
        Fintype.card_fin]
    omega
  have hctrl_time : IsControllableInTime witnessA₂ witnessB₂ 1 :=
    (isControllableInTime_iff_isControllable witnessA₂ witnessB₂ zero_lt_one).mpr hctrl
  have hγ₀ : 0 < witnessγ₂ 0 := by simp [witnessγ₂]
  have hγ_mono : StrictMono witnessγ₂ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [witnessγ₂]
  have hunit : ∀ k : Fin 2,
      IsUnit (witnessA₂ + (witnessγ₂ k : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    intro k
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
    intro h
    have him := congrArg Complex.im h
    fin_cases k <;>
      (simp only [witnessA₂, witnessγ₂, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Complex.coe_smul, Complex.real_smul, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true, smul_zero, add_zero, mul_one, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at him
       norm_num at him)
  have hC_pd : (gramResolventSum witnessA₂ witnessB₂ (fun k ↦ (witnessγ₂ k : ℂ))).PosDef :=
    lemma_resolvent_sum_posDef hctrl_time hγ_mono hunit
  have hstab := theorem_poleShiftingGain_stabilizes hctrl_time hγ₀ hγ_mono hunit
  have hspec : ∀ z : ℂ,
      (witnessA₂ + witnessB₂ * poleShiftingGain witnessA₂ witnessB₂ witnessγ₂).charpoly.eval z = 0 →
      z.im = 0 ∧ z.re ≤ -(witnessγ₂ 0) :=
    fun z hz ↦ poleShiftingGain_eigenvalue_real_and_le le_rfl hctrl hγ_mono.injective
      (fun k ↦ hγ_mono.monotone (Fin.zero_le k)) hunit hz
  exact ⟨hctrl_time, ⟨hγ₀, hγ_mono⟩, hunit, hC_pd, hstab, hspec⟩

end ConcreteWitness

end Papers.arxiv_2402_10489
