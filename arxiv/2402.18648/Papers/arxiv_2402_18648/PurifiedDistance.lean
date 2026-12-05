module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Asadi, Richard Cleve, Eric Culf, Alex
   May, "Linear gate bounds against natural functions for position-verification",
   arXiv:2402.18648, https://arxiv.org/abs/2402.18648, DOI:
   https://doi.org/10.22331/q-2025-01-21-1604. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.Quantum.DensityMatrix.NoCloning
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.PMF.Coin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary entropy, purified distance, and quantum channels

This module formalizes the distance-measure foundations of Section 2.1 of `arXiv:2402.18648`
("Linear gate bounds against natural functions for position-verification" by Vahid Asadi,
Richard Cleve, Eric Culf, and Alex May), unconditionally under standard Lean axioms on top of
`CslibFrontier.Foundations.Quantum.DensityMatrix`.

## Main definitions

* `Papers.arxiv_2402_18648.binaryEntropy`: binary entropy `h(x)` in bits.
* `Papers.arxiv_2402_18648.purifiedDistance`: purified distance `P(ρ, σ) = √(1 - F(ρ, σ)²)`.
* `Papers.arxiv_2402_18648.QuantumChannel`: trace-preserving completely positive (Kraus) map.

## Main results

* `Papers.arxiv_2402_18648.rootFidelity_pureState`: `F(|ψ⟩⟨ψ|, |φ⟩⟨φ|) = |⟨ψ|φ⟩|`.
* `Papers.arxiv_2402_18648.traceDistance_pureState`: `D(|ψ⟩⟨ψ|, |φ⟩⟨φ|) = P(|ψ⟩⟨ψ|, |φ⟩⟨φ|)`.
* `Papers.arxiv_2402_18648.purifiedDistance_triangle`: triangle inequality for `P(ρ, σ)`.
* `Papers.arxiv_2402_18648.sum_mul_purifiedDistance_pureState_le`: expected purified distance
  to a pure state is bounded above by the purified distance of the mixture.
-/

public section

namespace Papers.arxiv_2402_18648

open Matrix Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker

/-! ### Binary entropy -/

section BinaryEntropy

/-- Base-2 binary entropy `h(x) = -x log₂ x - (1 - x) log₂ (1 - x)` (Section 2.1). -/
@[expose] noncomputable def binaryEntropy (x : ℝ) : ℝ :=
  Real.binEntropy x / Real.log 2

/-- Characterization of `binaryEntropy` in terms of `Real.binEntropy` and `Real.log 2`. -/
theorem binaryEntropy_eq_div_log_two (x : ℝ) :
    binaryEntropy x = Real.binEntropy x / Real.log 2 := rfl

/-- Binary entropy at `0` is `0`. -/
@[simp] theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy]

/-- Binary entropy at `1` is `0`. -/
@[simp] theorem binaryEntropy_one : binaryEntropy 1 = 0 := by
  simp [binaryEntropy]

/-- Binary entropy at `1 / 2` is `1`. -/
theorem binaryEntropy_half : binaryEntropy (1 / 2) = 1 := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [binaryEntropy, one_div, Real.binEntropy_two_inv, div_self hlog]

/-- Symmetry `h(1 - x) = h(x)`. -/
theorem binaryEntropy_one_sub (x : ℝ) : binaryEntropy (1 - x) = binaryEntropy x := by
  simp [binaryEntropy, Real.binEntropy_one_sub]

/-- Nonnegativity of `binaryEntropy` on `[0, 1]`. -/
theorem binaryEntropy_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ binaryEntropy x :=
  div_nonneg (Real.binEntropy_nonneg h0 h1) (Real.log_nonneg (by norm_num))

/-- `binaryEntropy` is strictly increasing on `[0, 1/2]`. -/
theorem binaryEntropy_strictMonoOn : StrictMonoOn binaryEntropy (Set.Icc 0 (1 / 2)) := by
  intro a ha b hb hab
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha' : a ∈ Set.Icc (0 : ℝ) 2⁻¹ := by simpa [one_div] using ha
  have hb' : b ∈ Set.Icc (0 : ℝ) 2⁻¹ := by simpa [one_div] using hb
  exact div_lt_div_of_pos_right (Real.binEntropy_strictMonoOn ha' hb' hab) hlog

/-- `binaryEntropy` is monotone on `[0, 1/2]`. -/
theorem binaryEntropy_mono {a b : ℝ} (ha0 : 0 ≤ a) (hb : b ≤ 1 / 2) (hab : a ≤ b) :
    binaryEntropy a ≤ binaryEntropy b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (binaryEntropy_strictMonoOn ⟨ha0, hab.trans hb⟩ ⟨ha0.trans hab, hb⟩ hlt).le

/-- `binaryEntropy` is bounded above by `1`. -/
theorem binaryEntropy_le_one (x : ℝ) : binaryEntropy x ≤ 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [binaryEntropy, div_le_one hlog]
  exact Real.binEntropy_le_log_two

end BinaryEntropy

/-! ### Purified distance and fidelity -/

section PurifiedDistance

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Purified distance `P(ρ, σ) = √(1 - F(ρ, σ)²)` (Section 2.1, L445-449). -/
noncomputable def purifiedDistance (ρ σ : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (1 - rootFidelity ρ σ ^ 2)

/-- Purified distance is nonnegative. -/
theorem purifiedDistance_nonneg (ρ σ : Matrix ι ι ℂ) : 0 ≤ purifiedDistance ρ σ :=
  Real.sqrt_nonneg _

/-- Root fidelity is symmetric. -/
theorem rootFidelity_comm (ρ σ : Matrix ι ι ℂ) :
    rootFidelity ρ σ = rootFidelity σ ρ := by
  unfold rootFidelity
  have hP : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hQ : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
  rw [← Matrix.traceNorm_conjTranspose (CFC.sqrt ρ * CFC.sqrt σ), conjTranspose_mul, hP, hQ]

/-- Purified distance is symmetric. -/
theorem purifiedDistance_comm (ρ σ : Matrix ι ι ℂ) :
    purifiedDistance ρ σ = purifiedDistance σ ρ := by
  rw [purifiedDistance, purifiedDistance, rootFidelity_comm]

/-- Purified distance from a density matrix to itself is zero. -/
theorem purifiedDistance_self {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    purifiedDistance ρ ρ = 0 := by
  rw [purifiedDistance, (rootFidelity_eq_one_iff_eq hρ hρ).mpr rfl]
  norm_num

/-- Purified distance between density matrices vanishes iff they are equal. -/
theorem purifiedDistance_eq_zero_iff {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    purifiedDistance ρ σ = 0 ↔ ρ = σ := by
  rw [purifiedDistance, Real.sqrt_eq_zero]
  · constructor
    · intro h
      have hsq : rootFidelity ρ σ ^ 2 = 1 := by linarith
      have hge : 0 ≤ rootFidelity ρ σ := rootFidelity_nonneg ρ σ
      have hle : rootFidelity ρ σ ≤ 1 := rootFidelity_le_one hρ hσ
      have heq : rootFidelity ρ σ = 1 := by nlinarith
      exact (rootFidelity_eq_one_iff_eq hρ hσ).mp heq
    · rintro rfl
      rw [(rootFidelity_eq_one_iff_eq hρ hρ).mpr rfl]
      norm_num
  · have hge : 0 ≤ rootFidelity ρ σ := rootFidelity_nonneg ρ σ
    have hle : rootFidelity ρ σ ≤ 1 := rootFidelity_le_one hρ hσ
    nlinarith

/-- Purified distance is at most `1`. -/
theorem purifiedDistance_le_one (ρ σ : Matrix ι ι ℂ) :
    purifiedDistance ρ σ ≤ 1 := by
  rw [purifiedDistance]
  have h1 : 1 - rootFidelity ρ σ ^ 2 ≤ 1 := by nlinarith [rootFidelity_nonneg ρ σ]
  exact (Real.sqrt_le_sqrt h1).trans (by norm_num)

/-- Squared purified distance equals `1 - F(ρ, σ)²` for density matrices. -/
theorem purifiedDistance_sq {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    purifiedDistance ρ σ ^ 2 = 1 - rootFidelity ρ σ ^ 2 := by
  rw [purifiedDistance, Real.sq_sqrt]
  nlinarith [rootFidelity_nonneg ρ σ, rootFidelity_le_one hρ hσ]

/-- Trace distance is bounded above by purified distance. -/
theorem traceDistance_le_purifiedDistance {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    traceDistance ρ σ ≤ purifiedDistance ρ σ :=
  traceDistance_le_sqrt_one_sub_rootFidelity_sq hρ hσ

private theorem norm_sq_eq_star_dotProduct_re {α : Type*} [Fintype α]
    (v : EuclideanSpace ℂ α) :
    ‖v‖ ^ 2 = (star v.ofLp ⬝ᵥ v.ofLp).re := by
  have h1 : inner ℂ v v = star v.ofLp ⬝ᵥ v.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have h2 := congrArg Complex.re h1
  rw [show (inner ℂ v v).re = ‖v‖ ^ 2 from norm_sq_eq_re_inner (𝕜 := ℂ) v |>.symm] at h2
  exact h2

private theorem star_dotProduct_pureState_mulVec {α : Type*} [Fintype α]
    (ψ ξ : EuclideanSpace ℂ α) :
    star ξ.ofLp ⬝ᵥ (pureState ψ *ᵥ ξ.ofLp) = ((‖inner ℂ ψ ξ‖ ^ 2 : ℝ) : ℂ) := by
  have hmul : star ξ.ofLp ⬝ᵥ (pureState ψ *ᵥ ξ.ofLp) = inner ℂ ξ ψ * inner ℂ ψ ξ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, mulVec, pureState_apply, Pi.star_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hmul, ← inner_conj_symm ξ ψ, RCLike.conj_mul]
  push_cast
  rfl

/-- Fidelity of a positive semidefinite matrix with a pure state `|ψ⟩⟨ψ|` is `√⟨ψ|ρ|ψ⟩`. -/
theorem rootFidelity_pureState_right {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    rootFidelity ρ (pureState ψ) = Real.sqrt (star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp)).re := by
  have hP : pureState ψ * pureState ψ = pureState ψ := pureState_mul_self_of_norm_eq_one ψ hψ
  have hsqrtP : CFC.sqrt (pureState ψ) = pureState ψ := by
    have hpsd := posSemidef_pureState ψ
    exact (CFC.sqrt_eq_iff (pureState ψ) (pureState ψ) hpsd.nonneg hpsd.nonneg).mpr hP
  have hQ : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hQsq : CFC.sqrt ρ * CFC.sqrt ρ = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 (CFC.sqrt ρ *ᵥ ψ.ofLp)
  have hv_norm_sq : ‖v‖ ^ 2 = (star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp)).re := by
    rw [norm_sq_eq_star_dotProduct_re v]
    have h2 : star v.ofLp ⬝ᵥ v.ofLp = star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp) := by
      change star (CFC.sqrt ρ *ᵥ ψ.ofLp) ⬝ᵥ (CFC.sqrt ρ *ᵥ ψ.ofLp) = _
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hQ, hQsq, dotProduct_mulVec]
    rw [h2]
  have hprod : CFC.sqrt ρ * pureState ψ = Matrix.of fun i j => v.ofLp i * star (ψ.ofLp j) := by
    ext i j
    simp only [Matrix.mul_apply, pureState_apply, of_apply, v, mulVec, dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hgram : (CFC.sqrt ρ * pureState ψ)ᴴ * (CFC.sqrt ρ * pureState ψ) =
      (‖v‖ ^ 2 : ℝ) • pureState ψ := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, pureState_apply, Complex.real_smul]
    simp only [conjTranspose_apply, hprod, of_apply, star_mul', star_star]
    have hsum : ∑ k : ι, star (v.ofLp k) * ψ.ofLp i * (v.ofLp k * star (ψ.ofLp j)) =
        (∑ k : ι, star (v.ofLp k) * v.ofLp k) * (ψ.ofLp i * star (ψ.ofLp j)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]
    have hdot : ∑ k : ι, star (v.ofLp k) * v.ofLp k = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      have : star v.ofLp ⬝ᵥ v.ofLp = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
        simp
      simpa only [dotProduct, Pi.star_apply] using this
    rw [hdot]
  have hsqrt_gram : CFC.sqrt ((CFC.sqrt ρ * pureState ψ)ᴴ * (CFC.sqrt ρ * pureState ψ)) =
      ‖v‖ • pureState ψ := by
    rw [hgram]
    have hpsd_rhs : (‖v‖ • pureState ψ).PosSemidef :=
      (posSemidef_pureState ψ).smul (norm_nonneg v)
    have hpsd_lhs : ((‖v‖ ^ 2 : ℝ) • pureState ψ).PosSemidef :=
      (posSemidef_pureState ψ).smul (sq_nonneg ‖v‖)
    refine (CFC.sqrt_eq_iff _ _ hpsd_lhs.nonneg hpsd_rhs.nonneg).mpr ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, hP, smul_smul, ← sq]
  unfold rootFidelity
  rw [hsqrtP, Matrix.traceNorm, hsqrt_gram, trace_smul, trace_pureState, hψ]
  simp only [one_pow, Complex.ofReal_one, Complex.real_smul, mul_one, Complex.ofReal_re]
  rw [← Real.sqrt_sq (norm_nonneg v), hv_norm_sq]

/-- For pure states `|ψ⟩, |φ⟩` with `‖φ‖ = 1`, `F(|ψ⟩⟨ψ|, |φ⟩⟨φ|) = |⟨ψ|φ⟩|` (Section 2.1). -/
theorem rootFidelity_pureState (ψ : EuclideanSpace ℂ ι) {φ : EuclideanSpace ℂ ι} (hφ : ‖φ‖ = 1) :
    rootFidelity (pureState ψ) (pureState φ) = ‖inner ℂ ψ φ‖ := by
  rw [rootFidelity_pureState_right (posSemidef_pureState ψ) hφ,
    star_dotProduct_pureState_mulVec ψ φ, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]

/-- For unit pure states, trace distance equals purified distance:
`D(|ψ⟩⟨ψ|, |φ⟩⟨φ|) = √(1 - |⟨ψ|φ⟩|²)`. -/
theorem traceDistance_pureState {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    traceDistance (pureState ψ) (pureState φ) = purifiedDistance (pureState ψ) (pureState φ) := by
  have hle := traceDistance_le_purifiedDistance
    (isDensityMatrix_pureState hψ) (isDensityMatrix_pureState hφ)
  refine le_antisymm hle ?_
  rw [purifiedDistance, rootFidelity_pureState ψ hφ]
  by_cases h1 : ‖inner ℂ ψ φ‖ = 1
  · rw [h1]; norm_num [traceDistance_nonneg]
  · have hlt : ‖inner ℂ ψ φ‖ < 1 := lt_of_le_of_ne
      (by simpa [hψ, hφ] using norm_inner_le_norm (𝕜 := ℂ) ψ φ) h1
    have hpos : 0 < 1 - ‖inner ℂ ψ φ‖ ^ 2 := by nlinarith [norm_nonneg (inner ℂ ψ φ)]
    let c : ℂ := inner ℂ ψ φ
    let s : ℝ := Real.sqrt (1 - ‖c‖ ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
    have hs2 : s ^ 2 = 1 - ‖c‖ ^ 2 := Real.sq_sqrt hpos.le
    let w : EuclideanSpace ℂ ι := φ - c • ψ
    have hw_orth : inner ℂ ψ w = 0 := by
      simp [w, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ, c]
    have hw_norm_sq : ‖w‖ ^ 2 = 1 - ‖c‖ ^ 2 := by
      have hinner : inner ℂ w w = ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) := by
        have hcc : starRingEnd ℂ c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
          rw [← Complex.star_def, Complex.star_def, Complex.conj_mul']
          exact_mod_cast rfl
        have hc1 : inner ℂ φ ψ = starRingEnd ℂ c := by simp [c]
        have hc2 : inner ℂ ψ φ = c := rfl
        have hexp : inner ℂ w w =
            inner ℂ φ φ - c * inner ℂ φ ψ - starRingEnd ℂ c * inner ℂ ψ φ +
              starRingEnd ℂ c * c * inner ℂ ψ ψ := by
          simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
          ring
        rw [hexp, hc1, hc2, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hψ, hφ]
        push_cast at hcc ⊢
        linear_combination -hcc
      have hre := congrArg Complex.re hinner
      rw [show (inner ℂ w w).re = ‖w‖ ^ 2 from (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm,
        Complex.ofReal_re] at hre
      exact hre
    have hw_norm : ‖w‖ = s := by
      rw [← Real.sqrt_sq (norm_nonneg w), hw_norm_sq]
    let u : EuclideanSpace ℂ ι := ((s⁻¹ : ℝ) : ℂ) • w
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), hw_norm,
        inv_mul_cancel₀ hs_pos.ne']
    have hu_orth : inner ℂ ψ u = 0 := by
      dsimp only [u]
      rw [inner_smul_right, hw_orth, mul_zero]
    let phase : ℂ := if c = 0 then 1 else c / (‖c‖ : ℂ)
    have hphase_norm : ‖phase‖ = 1 := by
      by_cases hc : c = 0
      · simp [phase, hc]
      · simp only [phase, hc, ↓reduceIte]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg c),
          div_self (norm_ne_zero_iff.mpr hc)]
    have hc_eq : c = phase * (‖c‖ : ℂ) := by
      by_cases hc : c = 0
      · simp [phase, hc]
      · simp only [phase, hc, ↓reduceIte]
        rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc))]
    have hs_le : s ≤ 1 := by
      have : 1 - ‖c‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c]
      exact (Real.sqrt_le_sqrt this).trans (by norm_num)
    let a : ℝ := Real.sqrt ((1 + s) / 2)
    let b : ℝ := Real.sqrt ((1 - s) / 2)
    have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
    have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
    have ha_sq : a ^ 2 = (1 + s) / 2 := Real.sq_sqrt (by linarith)
    have hb_sq : b ^ 2 = (1 - s) / 2 := Real.sq_sqrt (by linarith)
    have hab : a * b = ‖c‖ / 2 := by
      have h1 : (a * b) ^ 2 = (‖c‖ / 2) ^ 2 := by
        rw [mul_pow, ha_sq, hb_sq]
        nlinarith
      have hnn1 : 0 ≤ a * b := mul_nonneg ha_nn hb_nn
      have hnn2 : 0 ≤ ‖c‖ / 2 := div_nonneg (norm_nonneg c) (by norm_num)
      nlinarith
    let vPos : EuclideanSpace ℂ ι := (a : ℂ) • ψ - ((b : ℂ) * star phase) • u
    have hvPos_norm : ‖vPos‖ = 1 := by
      have hinner : inner ℂ vPos vPos = 1 := by
        have huψ : inner ℂ u ψ = 0 := by rw [← inner_conj_symm, hu_orth, map_zero]
        have hp2 : phase * star phase = 1 := by
          rw [Complex.star_def, Complex.mul_conj', hphase_norm]; simp
        have hψψ : inner ℂ ψ ψ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; simp
        have huu : inner ℂ u u = 1 := by rw [inner_self_eq_norm_sq_to_K, hu_norm]; simp
        have hexp : inner ℂ vPos vPos =
            (a : ℂ) * (a : ℂ) + (b : ℂ) * (b : ℂ) * (phase * star phase) := by
          simp only [vPos, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
            hψψ, huu, hu_orth, huψ, Complex.conj_ofReal, map_mul, ← Complex.star_def, star_star]
          ring
        rw [hexp, hp2, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
          ← sq, ← sq, ha_sq, hb_sq]
        have hsum1 : (1 + s) / 2 + (1 - s) / 2 = 1 := by ring
        rw [hsum1, Complex.ofReal_one]
      have hre := congrArg Complex.re hinner
      rw [show (inner ℂ vPos vPos).re = ‖vPos‖ ^ 2 from (norm_sq_eq_re_inner (𝕜 := ℂ) vPos).symm,
        Complex.one_re] at hre
      nlinarith [norm_nonneg vPos]
    have hproj_le : pureState vPos ≤ (1 : Matrix ι ι ℂ) := by
      rw [Matrix.le_iff]
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_one.sub
        (posSemidef_pureState vPos).isHermitian, fun x => ?_⟩
      let xv : EuclideanSpace ℂ ι := WithLp.toLp 2 x
      have hdot1 : star x ⬝ᵥ ((1 : Matrix ι ι ℂ) *ᵥ x) = ((‖xv‖ ^ 2 : ℝ) : ℂ) := by
        rw [one_mulVec, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
          inner_self_eq_norm_sq_to_K]
        simp [xv]
      have hdot2 : star x ⬝ᵥ (pureState vPos *ᵥ x) = ((‖inner ℂ vPos xv‖ ^ 2 : ℝ) : ℂ) :=
        star_dotProduct_pureState_mulVec vPos xv
      rw [sub_mulVec, dotProduct_sub, hdot1, hdot2, ← Complex.ofReal_sub, Complex.nonneg_iff]
      refine ⟨?_, (Complex.ofReal_im _).symm⟩
      rw [Complex.ofReal_re]
      have hcs := norm_inner_le_norm (𝕜 := ℂ) vPos xv
      rw [hvPos_norm, one_mul] at hcs
      nlinarith [norm_nonneg (inner ℂ vPos xv)]
    let M : POVM Bool ι :=
      { effect := fun t => bif t then (1 - pureState vPos) else pureState vPos
        posSemidef := fun t => by
          cases t
          · exact posSemidef_pureState vPos
          · exact Matrix.le_iff.mp hproj_le
        sum_effect := by simp }
    have hM := POVM.abs_sum_densityProb_sub_le_traceDistance M {false}
      (isDensityMatrix_pureState hψ) (isDensityMatrix_pureState hφ)
    simp only [Finset.sum_singleton, POVM.densityProb_pureState] at hM
    have hprob_eq (ξ : EuclideanSpace ℂ ι) : M.prob ξ false = ‖inner ℂ vPos ξ‖ ^ 2 := by
      have hc := M.ofReal_prob ξ false
      simp only [M, Bool.cond_false] at hc
      rw [star_dotProduct_pureState_mulVec vPos ξ] at hc
      exact_mod_cast hc
    have h_vψ : inner ℂ vPos ψ = (a : ℂ) := by
      have huψ : inner ℂ u ψ = 0 := by rw [← inner_conj_symm, hu_orth, map_zero]
      have hψψ : inner ℂ ψ ψ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; simp
      dsimp only [vPos]
      rw [inner_sub_left, inner_smul_left, inner_smul_left, huψ, hψψ, mul_zero, sub_zero, mul_one,
        Complex.conj_ofReal]
    have h_uφ : inner ℂ u φ = (s : ℂ) := by
      have hφ_eq : φ = c • ψ + (s : ℂ) • u := by
        simp only [u, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs_pos.ne',
          Complex.ofReal_one, one_smul, w, add_sub_cancel]
      rw [hφ_eq, inner_add_right, inner_smul_right, inner_smul_right,
        show inner ℂ u ψ = 0 by rw [← inner_conj_symm, hu_orth, map_zero],
        inner_self_eq_norm_sq_to_K, hu_norm]
      simp
    have h_vφ : inner ℂ vPos φ = phase * ((a * ‖c‖ - b * s : ℝ) : ℂ) := by
      simp only [vPos, inner_sub_left, inner_smul_left, Complex.conj_ofReal, map_mul,
        ← Complex.star_def, star_star, h_uφ]
      change (a : ℂ) * c - (b : ℂ) * phase * (s : ℂ) = _
      conv_lhs => rw [hc_eq]
      rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
      ring
    have h_vψ_norm_sq : ‖inner ℂ vPos ψ‖ ^ 2 = (1 + s) / 2 := by
      rw [h_vψ, Complex.norm_real, Real.norm_of_nonneg ha_nn, ha_sq]
    have h_vφ_norm_sq : ‖inner ℂ vPos φ‖ ^ 2 = (1 - s) / 2 := by
      rw [h_vφ, norm_mul, hphase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hc2 : ‖c‖ ^ 2 = 1 - s ^ 2 := by linarith [hs2]
      calc
        (a * ‖c‖ - b * s) ^ 2
            = a ^ 2 * ‖c‖ ^ 2 - 2 * (a * b) * ‖c‖ * s + b ^ 2 * s ^ 2 := by ring
        _ = (1 + s) / 2 * ‖c‖ ^ 2 - ‖c‖ ^ 2 * s + (1 - s) / 2 * s ^ 2 := by
              rw [ha_sq, hb_sq, hab]; ring
        _ = (1 - s) / 2 := by rw [hc2]; ring
    rw [hprob_eq ψ, hprob_eq φ, h_vψ_norm_sq, h_vφ_norm_sq] at hM
    have hsub : (1 + s) / 2 - (1 - s) / 2 = s := by ring
    rw [hsub, abs_of_nonneg hs_pos.le] at hM
    exact hM

omit [DecidableEq ι] in
/-- Every density matrix `ρ` on `ι` admits a unit purification `|ψ⟩ ∈ ℂ^{ι × ι}`
with `partialTraceRight (pureState ψ) = ρ`. -/
theorem exists_purification {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ∃ ψ : EuclideanSpace ℂ (ι × ι), ‖ψ‖ = 1 ∧ partialTraceRight (pureState ψ) = ρ := by
  classical
  let S := CFC.sqrt ρ
  have hS_herm : Sᴴ = S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hS_sq : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  let ψ : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun p => S p.1 p.2
  have hmarg : partialTraceRight (pureState ψ) = ρ := by
    rw [partialTraceRight_pureState_eq_coefficients]
    have hcoeff : coefficients ψ = S := rfl
    rw [hcoeff, hS_herm, hS_sq]
  have hnorm : ‖ψ‖ = 1 := by
    have htr := trace_partialTraceRight (pureState ψ)
    rw [hmarg, hρ.trace_eq_one, trace_pureState] at htr
    have hsq : ‖ψ‖ ^ 2 = 1 := by exact_mod_cast htr.symm
    nlinarith [norm_nonneg ψ]
  exact ⟨ψ, hnorm, hmarg⟩

/-- **Triangle inequality for purified distance** (Section 2.1, L449):
`P(ρ, σ) ≤ P(ρ, τ) + P(τ, σ)` for all density matrices `ρ, τ, σ`. -/
theorem purifiedDistance_triangle {ρ τ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hτ : IsDensityMatrix τ) (hσ : IsDensityMatrix σ) :
    purifiedDistance ρ σ ≤ purifiedDistance ρ τ + purifiedDistance τ σ := by
  obtain ⟨ψρ, hψρ_norm, hψρ_eq⟩ := exists_purification hρ
  obtain ⟨ψτ, hψτ_norm, hψτ_eq⟩ := exists_purification hτ
  obtain ⟨ψσ, hψσ_norm, hψσ_eq⟩ := exists_purification hσ
  obtain ⟨U₁, hU₁, hF₁⟩ := exists_localUnitary_inner_eq_rootFidelity ψρ ψτ
  obtain ⟨U₂, hU₂, hF₂⟩ := exists_localUnitary_inner_eq_rootFidelity ψσ ψτ
  let φρ : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U₁) *ᵥ ψρ.ofLp)
  let φσ : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U₂) *ᵥ ψσ.ofLp)
  have hnorm_unit (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ (ι × ι)) :
      ‖(WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ ψ.ofLp) : EuclideanSpace ℂ (ι × ι))‖ = ‖ψ‖ := by
    have h1 : (1 : Matrix ι ι ℂ) ⊗ₖ U ∈ unitaryGroup (ι × ι) ℂ := by
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
        ← mul_kronecker_mul, Matrix.one_mul, show Uᴴ * U = 1 from mem_unitaryGroup_iff'.mp hU,
        one_kronecker_one]
    have hmul : ((1 : Matrix ι ι ℂ) ⊗ₖ U)ᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ U) = 1 :=
      mem_unitaryGroup_iff'.mp h1
    have hsq : ‖(WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ ψ.ofLp) :
        EuclideanSpace ℂ (ι × ι))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [norm_sq_eq_star_dotProduct_re, norm_sq_eq_star_dotProduct_re]
      congr 1
      change star (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ ψ.ofLp) ⬝ᵥ
          (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ ψ.ofLp) = _
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hmul, vecMul_one]
    nlinarith [norm_nonneg (WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ (ι × ι)), norm_nonneg ψ]
  have hφρ_norm : ‖φρ‖ = 1 := (hnorm_unit U₁ hU₁ ψρ).trans hψρ_norm
  have hφσ_norm : ‖φσ‖ = 1 := (hnorm_unit U₂ hU₂ ψσ).trans hψσ_norm
  have hmarg_unit (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ (ι × ι)) :
      partialTraceRight (pureState (WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ ψ.ofLp))) =
        partialTraceRight (pureState ψ) := by
    rw [partialTraceRight_pureState_eq_coefficients, partialTraceRight_pureState_eq_coefficients,
      coefficients_one_kronecker, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ]
    have hUt : Uᵀ * Uᵀᴴ = 1 := by
      have h1 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
      have h2 := congrArg Matrix.transpose h1
      simpa only [transpose_mul, transpose_conjTranspose, transpose_one,
        conjTranspose_transpose] using h2
    rw [hUt, Matrix.one_mul]
  have hφρ_marg : partialTraceRight (pureState φρ) = ρ :=
    (hmarg_unit U₁ hU₁ ψρ).trans hψρ_eq
  have hφσ_marg : partialTraceRight (pureState φσ) = σ :=
    (hmarg_unit U₂ hU₂ ψσ).trans hψσ_eq
  have hcross_le : ‖inner ℂ φρ φσ‖ ≤ rootFidelity ρ σ := by
    let z := inner ℂ φρ φσ
    by_cases hz : z = 0
    · simp only [z] at hz; rw [hz, norm_zero]; exact rootFidelity_nonneg ρ σ
    · let phase : ℂ := z / (‖z‖ : ℂ)
      have hp_norm : ‖phase‖ = 1 := by
        dsimp only [phase]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          div_self (norm_ne_zero_iff.mpr hz)]
      let P : Matrix ι ι ℂ := phase • (1 : Matrix ι ι ℂ)
      have hP : P ∈ unitaryGroup ι ℂ := by
        rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_smul, conjTranspose_one,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Complex.star_def,
          Complex.conj_mul', hp_norm]
        simp
      have hle := inner_localUnitary_re_le_rootFidelity φρ φσ P hP
      rw [hφρ_marg, hφσ_marg] at hle
      have hscale : WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ P) *ᵥ φρ.ofLp) = phase • φρ := by
        ext ⟨i, j⟩
        change (((1 : Matrix ι ι ℂ) ⊗ₖ (phase • (1 : Matrix ι ι ℂ))) *ᵥ φρ.ofLp) (i, j) = _
        rw [kronecker_smul, smul_mulVec, one_kronecker_one, one_mulVec]
        rfl
      rw [hscale, inner_smul_left] at hle
      have hval : starRingEnd ℂ phase * z = (‖z‖ : ℂ) := by
        simp only [phase, map_div₀, Complex.conj_ofReal]
        rw [div_mul_eq_mul_div, Complex.conj_mul', sq,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
      change (starRingEnd ℂ phase * z).re ≤ _ at hle
      rwa [hval, Complex.ofReal_re] at hle
  have hP_le : purifiedDistance ρ σ ≤ purifiedDistance (pureState φρ) (pureState φσ) := by
    rw [purifiedDistance, purifiedDistance, rootFidelity_pureState φρ hφσ_norm]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [norm_nonneg (inner ℂ φρ φσ), rootFidelity_nonneg ρ σ]
  have hP1 : purifiedDistance (pureState φρ) (pureState ψτ) = purifiedDistance ρ τ := by
    rw [purifiedDistance, purifiedDistance, rootFidelity_pureState φρ hψτ_norm,
      hF₁, hψρ_eq, hψτ_eq, Complex.norm_real, Real.norm_of_nonneg (rootFidelity_nonneg ρ τ)]
  have hP2 : purifiedDistance (pureState ψτ) (pureState φσ) = purifiedDistance τ σ := by
    rw [purifiedDistance_comm (pureState ψτ) (pureState φσ),
      purifiedDistance_comm τ σ,
      purifiedDistance, purifiedDistance, rootFidelity_pureState φσ hψτ_norm,
      hF₂, hψσ_eq, hψτ_eq, Complex.norm_real, Real.norm_of_nonneg (rootFidelity_nonneg σ τ)]
  calc
    purifiedDistance ρ σ
        ≤ purifiedDistance (pureState φρ) (pureState φσ) := hP_le
    _ = traceDistance (pureState φρ) (pureState φσ) :=
          (traceDistance_pureState hφρ_norm hφσ_norm).symm
    _ ≤ traceDistance (pureState φρ) (pureState ψτ) +
          traceDistance (pureState ψτ) (pureState φσ) :=
          traceDistance_triangle _ _ _
    _ = purifiedDistance (pureState φρ) (pureState ψτ) +
          purifiedDistance (pureState ψτ) (pureState φσ) := by
          rw [traceDistance_pureState hφρ_norm hψτ_norm, traceDistance_pureState hψτ_norm hφσ_norm]
    _ = purifiedDistance ρ τ + purifiedDistance τ σ := by rw [hP1, hP2]

/-- Data processing for purified distance under Kraus channels. -/
theorem purifiedDistance_kraus_le {α : Type*} (s : Finset α) (K : α → Matrix κ ι ℂ)
    (hK : ∑ j ∈ s, (K j)ᴴ * K j = 1) {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    purifiedDistance (∑ j ∈ s, K j * ρ * (K j)ᴴ) (∑ j ∈ s, K j * σ * (K j)ᴴ) ≤
      purifiedDistance ρ σ := by
  rw [purifiedDistance, purifiedDistance]
  refine Real.sqrt_le_sqrt ?_
  have hF := rootFidelity_le_of_kraus s K hK hρ.posSemidef hσ.posSemidef
  have hnn := rootFidelity_nonneg ρ σ
  nlinarith

/-- Squared purified distance to a pure state is affine under convex combinations. -/
theorem purifiedDistance_sum_smul_pureState_sq {α : Type*} (s : Finset α) (p : α → ℝ)
    (hp : ∀ a ∈ s, 0 ≤ p a) (hsum : ∑ a ∈ s, p a = 1)
    (σ : α → Matrix ι ι ℂ) (hσ : ∀ a ∈ s, IsDensityMatrix (σ a))
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    purifiedDistance (∑ a ∈ s, (p a : ℂ) • σ a) (pureState ψ) ^ 2 =
      ∑ a ∈ s, p a * purifiedDistance (σ a) (pureState ψ) ^ 2 := by
  have havg_psd : (∑ a ∈ s, (p a : ℂ) • σ a).PosSemidef := by
    refine Matrix.posSemidef_sum s fun a ha => ?_
    have heq : (p a : ℂ) • σ a = p a • σ a := by ext i j; simp [Complex.real_smul]
    rw [heq]
    exact (hσ a ha).posSemidef.smul (hp a ha)
  have havg_tr : (∑ a ∈ s, (p a : ℂ) • σ a).trace = 1 := by
    rw [trace_sum]
    calc
      ∑ a ∈ s, ((p a : ℂ) • σ a).trace = ∑ a ∈ s, (p a : ℂ) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [trace_smul, (hσ a ha).trace_eq_one, smul_eq_mul, mul_one]
      _ = ((∑ a ∈ s, p a : ℝ) : ℂ) := by push_cast; rfl
      _ = 1 := by rw [hsum, Complex.ofReal_one]
  have havg : IsDensityMatrix (∑ a ∈ s, (p a : ℂ) • σ a) := ⟨havg_psd, havg_tr⟩
  have hF_sq (τ : Matrix ι ι ℂ) (hτ : IsDensityMatrix τ) :
      rootFidelity τ (pureState ψ) ^ 2 = (star ψ.ofLp ⬝ᵥ (τ *ᵥ ψ.ofLp)).re := by
    rw [rootFidelity_pureState_right hτ.posSemidef hψ, Real.sq_sqrt]
    exact (Complex.nonneg_iff.mp (hτ.posSemidef.dotProduct_mulVec_nonneg ψ.ofLp)).1
  rw [purifiedDistance_sq havg (isDensityMatrix_pureState hψ), hF_sq _ havg]
  have hlin : (star ψ.ofLp ⬝ᵥ ((∑ a ∈ s, (p a : ℂ) • σ a) *ᵥ ψ.ofLp)).re =
      ∑ a ∈ s, p a * (star ψ.ofLp ⬝ᵥ (σ a *ᵥ ψ.ofLp)).re := by
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hlin]
  calc
    1 - ∑ a ∈ s, p a * (star ψ.ofLp ⬝ᵥ (σ a *ᵥ ψ.ofLp)).re
        = (∑ a ∈ s, p a) - ∑ a ∈ s, p a * (star ψ.ofLp ⬝ᵥ (σ a *ᵥ ψ.ofLp)).re := by rw [hsum]
    _ = ∑ a ∈ s, p a * (1 - (star ψ.ofLp ⬝ᵥ (σ a *ᵥ ψ.ofLp)).re) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a ∈ s, p a * purifiedDistance (σ a) (pureState ψ) ^ 2 := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [purifiedDistance_sq (hσ a ha) (isDensityMatrix_pureState hψ), hF_sq _ (hσ a ha)]

/-- Expected purified distance to a pure state is bounded above by the purified distance of the
mixture (Section 5.1, proof of Theorem `thm:reduction`, L1090-1095). -/
theorem sum_mul_purifiedDistance_pureState_le {α : Type*} (s : Finset α) (p : α → ℝ)
    (hp : ∀ a ∈ s, 0 ≤ p a) (hsum : ∑ a ∈ s, p a = 1)
    (σ : α → Matrix ι ι ℂ) (hσ : ∀ a ∈ s, IsDensityMatrix (σ a))
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    ∑ a ∈ s, p a * purifiedDistance (σ a) (pureState ψ) ≤
      purifiedDistance (∑ a ∈ s, (p a : ℂ) • σ a) (pureState ψ) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun a => Real.sqrt (p a))
    (fun a => Real.sqrt (p a) * purifiedDistance (σ a) (pureState ψ))
  have hlhs : ∑ a ∈ s, Real.sqrt (p a) * (Real.sqrt (p a) * purifiedDistance (σ a) (pureState ψ)) =
      ∑ a ∈ s, p a * purifiedDistance (σ a) (pureState ψ) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hp a ha)]
  have hrhs1 : ∑ a ∈ s, Real.sqrt (p a) ^ 2 = 1 := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun a ha => Real.sq_sqrt (hp a ha)
  have hrhs2 : ∑ a ∈ s, (Real.sqrt (p a) * purifiedDistance (σ a) (pureState ψ)) ^ 2 =
      ∑ a ∈ s, p a * purifiedDistance (σ a) (pureState ψ) ^ 2 := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [mul_pow, Real.sq_sqrt (hp a ha)]
  rw [hlhs, hrhs1, one_mul, hrhs2,
    ← purifiedDistance_sum_smul_pureState_sq s p hp hsum σ hσ hψ] at hcs
  have hnn1 : 0 ≤ ∑ a ∈ s, p a * purifiedDistance (σ a) (pureState ψ) :=
    Finset.sum_nonneg fun a ha => mul_nonneg (hp a ha) (purifiedDistance_nonneg _ _)
  have hnn2 : 0 ≤ purifiedDistance (∑ a ∈ s, (p a : ℂ) • σ a) (pureState ψ) :=
    purifiedDistance_nonneg _ _
  nlinarith

end PurifiedDistance

/-! ### Quantum channels (CPTP Kraus maps) and Stinespring dilation -/

section QuantumChannels

/-- A completely positive trace-preserving (CPTP) quantum channel `ℂ^ι → ℂ^κ` in Kraus form. -/
structure QuantumChannel (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] where
  /-- Number of Kraus operators. -/
  numKraus : ℕ
  /-- Kraus operators `K_j : Matrix κ ι ℂ`. -/
  kraus : Fin numKraus → Matrix κ ι ℂ
  /-- Trace-preservation condition `∑_j K_jᴴ K_j = 1`. -/
  tracePreserving : ∑ j : Fin numKraus, (kraus j)ᴴ * kraus j = 1

namespace QuantumChannel

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

/-- Action of a quantum channel `ℰ(ρ) = ∑_j K_j ρ K_jᴴ`. -/
@[expose] noncomputable def apply (ℰ : QuantumChannel ι κ) (ρ : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  ∑ j : Fin ℰ.numKraus, ℰ.kraus j * ρ * (ℰ.kraus j)ᴴ

/-- Applying a channel preserves positive semidefiniteness. -/
theorem posSemidef_apply (ℰ : QuantumChannel ι κ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (ℰ.apply ρ).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun j _ => hρ.mul_mul_conjTranspose_same (ℰ.kraus j)

/-- Applying a channel preserves trace. -/
theorem trace_apply (ℰ : QuantumChannel ι κ) (ρ : Matrix ι ι ℂ) :
    (ℰ.apply ρ).trace = ρ.trace := by
  unfold apply
  rw [trace_sum]
  calc
    ∑ j : Fin ℰ.numKraus, (ℰ.kraus j * ρ * (ℰ.kraus j)ᴴ).trace
        = ∑ j : Fin ℰ.numKraus, ((ℰ.kraus j)ᴴ * ℰ.kraus j * ρ).trace := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [trace_mul_comm, ← Matrix.mul_assoc]
    _ = ((∑ j : Fin ℰ.numKraus, (ℰ.kraus j)ᴴ * ℰ.kraus j) * ρ).trace := by
          rw [Finset.sum_mul, trace_sum]
    _ = ρ.trace := by rw [ℰ.tracePreserving, Matrix.one_mul]

/-- Applying a channel maps density matrices to density matrices. -/
theorem isDensityMatrix_apply (ℰ : QuantumChannel ι κ) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (ℰ.apply ρ) :=
  ⟨ℰ.posSemidef_apply hρ.posSemidef, by rw [ℰ.trace_apply, hρ.trace_eq_one]⟩

/-- Action of `ℰ` is additive. -/
theorem apply_add (ℰ : QuantumChannel ι κ) (ρ σ : Matrix ι ι ℂ) :
    ℰ.apply (ρ + σ) = ℰ.apply ρ + ℰ.apply σ := by
  unfold apply
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_add, Matrix.add_mul]

/-- Action of `ℰ` expressed as its Kraus sum `∑ j, E_j ρ E_jᴴ`. -/
theorem apply_eq_sum (ℰ : QuantumChannel ι κ) (ρ : Matrix ι ι ℂ) :
    ℰ.apply ρ = ∑ j : Fin ℰ.numKraus, ℰ.kraus j * ρ * (ℰ.kraus j)ᴴ := rfl

/-- Action of `ℰ` preserves scalar multiplication. -/
theorem apply_smul (ℰ : QuantumChannel ι κ) (c : ℂ) (ρ : Matrix ι ι ℂ) :
    ℰ.apply (c • ρ) = c • ℰ.apply ρ := by
  unfold apply
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Action of `ℰ` preserves finite sums. -/
theorem apply_sum {α : Type*} (ℰ : QuantumChannel ι κ) (s : Finset α) (ρ : α → Matrix ι ι ℂ) :
    ℰ.apply (∑ a ∈ s, ρ a) = ∑ a ∈ s, ℰ.apply (ρ a) := by
  unfold apply
  simp_rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

/-- Identity quantum channel. -/
noncomputable def id (α : Type*) [Fintype α] [DecidableEq α] : QuantumChannel α α where
  numKraus := 1
  kraus := fun _ => 1
  tracePreserving := by simp

/-- Applying the identity channel is the identity map. -/
@[simp] theorem apply_id (ρ : Matrix ι ι ℂ) : (QuantumChannel.id ι).apply ρ = ρ := by
  unfold apply QuantumChannel.id
  simp

/-- Tensor product of the identity channel on `α` with `ℰ : ι → κ`. -/
@[expose] noncomputable def idTensor (α : Type*) [Fintype α] [DecidableEq α]
    (ℰ : QuantumChannel ι κ) : QuantumChannel (α × ι) (α × κ) where
  numKraus := ℰ.numKraus
  kraus := fun j => (1 : Matrix α α ℂ) ⊗ₖ ℰ.kraus j
  tracePreserving := by
    have hterm (j : Fin ℰ.numKraus) :
        ((1 : Matrix α α ℂ) ⊗ₖ ℰ.kraus j)ᴴ * ((1 : Matrix α α ℂ) ⊗ₖ ℰ.kraus j) =
          (1 : Matrix α α ℂ) ⊗ₖ ((ℰ.kraus j)ᴴ * ℰ.kraus j) := by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    simp_rw [hterm]
    ext ⟨m₁, i₁⟩ ⟨m₂, i₂⟩
    rw [Matrix.sum_apply]
    simp only [kroneckerMap_apply]
    rw [← Finset.mul_sum, ← Matrix.sum_apply, ℰ.tracePreserving]
    by_cases hm : m₁ = m₂ <;> by_cases hi : i₁ = i₂ <;> simp [hm, hi, Matrix.one_apply]

/-- Number of Kraus operators of `idTensor α ℰ`. -/
@[simp] theorem idTensor_numKraus (α : Type*) [Fintype α] [DecidableEq α]
    (ℰ : QuantumChannel ι κ) : (QuantumChannel.idTensor α ℰ).numKraus = ℰ.numKraus := rfl

/-- The `j`-th Kraus operator of `idTensor α ℰ` is `I_α ⊗ E_j`. -/
theorem idTensor_kraus (α : Type*) [Fintype α] [DecidableEq α]
    (ℰ : QuantumChannel ι κ) (j : Fin ℰ.numKraus) :
    (QuantumChannel.idTensor α ℰ).kraus j = (1 : Matrix α α ℂ) ⊗ₖ ℰ.kraus j := rfl

/-- Action of `idTensor α ℰ` expressed as a Kraus sum. -/
theorem idTensor_apply (α : Type*) [Fintype α] [DecidableEq α]
    (ℰ : QuantumChannel ι κ) (ρ : Matrix (α × ι) (α × ι) ℂ) :
    (QuantumChannel.idTensor α ℰ).apply ρ =
      ∑ j : Fin ℰ.numKraus,
        ((1 : Matrix α α ℂ) ⊗ₖ ℰ.kraus j) * ρ * ((1 : Matrix α α ℂ) ⊗ₖ ℰ.kraus j)ᴴ := rfl

/-- Stinespring dilation isometry `V : ι → κ × Fin ℰ.numKraus` of `ℰ`. -/
@[expose] noncomputable def stinespringIsometry (ℰ : QuantumChannel ι κ) :
    Matrix (κ × Fin ℰ.numKraus) ι ℂ :=
  Matrix.of fun p i => ℰ.kraus p.2 p.1 i

/-- Entrywise evaluation of `ℰ.stinespringIsometry`. -/
theorem stinespringIsometry_apply (ℰ : QuantumChannel ι κ) (p : κ × Fin ℰ.numKraus) (i : ι) :
    ℰ.stinespringIsometry p i = ℰ.kraus p.2 p.1 i := rfl

/-- The Stinespring dilation is an isometry: `Vᴴ V = 1`. -/
theorem stinespringIsometry_isometry (ℰ : QuantumChannel ι κ) :
    ℰ.stinespringIsometryᴴ * ℰ.stinespringIsometry = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
  calc
    ∑ a : Fin ℰ.numKraus, ∑ k : κ,
        ℰ.stinespringIsometryᴴ i (k, a) * ℰ.stinespringIsometry (k, a) j
        = ∑ a : Fin ℰ.numKraus, ((ℰ.kraus a)ᴴ * ℰ.kraus a) i j := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp [Matrix.mul_apply, stinespringIsometry]
    _ = (∑ a : Fin ℰ.numKraus, (ℰ.kraus a)ᴴ * ℰ.kraus a) i j := by rw [Matrix.sum_apply]
    _ = (1 : Matrix ι ι ℂ) i j := by rw [ℰ.tracePreserving]

/-- Recovering `ℰ(ρ)` as `tr_E(V ρ Vᴴ)`. -/
theorem apply_eq_partialTraceRight_stinespring (ℰ : QuantumChannel ι κ) (ρ : Matrix ι ι ℂ) :
    ℰ.apply ρ = partialTraceRight (ℰ.stinespringIsometry * ρ * ℰ.stinespringIsometryᴴ) := by
  ext k₁ k₂
  rw [partialTraceRight_apply, apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.mul_apply, conjTranspose_apply, stinespringIsometry, of_apply]

/-- Purified distance contracts under any quantum channel. -/
theorem purifiedDistance_le (ℰ : QuantumChannel ι κ) {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    purifiedDistance (ℰ.apply ρ) (ℰ.apply σ) ≤ purifiedDistance ρ σ :=
  purifiedDistance_kraus_le Finset.univ ℰ.kraus ℰ.tracePreserving hρ hσ

/-- Trace distance contracts under any quantum channel. -/
theorem traceDistance_le (ℰ : QuantumChannel ι κ) (ρ σ : Matrix ι ι ℂ) :
    traceDistance (ℰ.apply ρ) (ℰ.apply σ) ≤ traceDistance ρ σ :=
  traceDistance_kraus_le Finset.univ ℰ.kraus ℰ.tracePreserving ρ σ

/-- Quantum relative entropy contracts under any quantum channel. -/
theorem relativeEntropy_le (ℰ : QuantumChannel ι κ) {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropy (ℰ.apply ρ) (ℰ.apply σ) ≤ relativeEntropy ρ σ :=
  relativeEntropy_kraus_le Finset.univ ℰ.kraus ℰ.tracePreserving hρ hσ

end QuantumChannel

end QuantumChannels

end Papers.arxiv_2402_18648
