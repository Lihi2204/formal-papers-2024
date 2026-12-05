module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyang Xun, David Zuckerman, "Near-Optimal
   Averaging Samplers and Matrix Samplers", arXiv:2411.10870, https://arxiv.org/abs/2411.10870.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2411_10870.Composition
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyConvexity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Lieb's Concavity Theorem, Matrix Chernoff Bound, and Non-Explicit Matrix Samplers

This module proves Appendix A (`sec:non_explicit`) and Proposition 1 (`prop:non_explicit`) of
`arXiv:2411.10870` unconditionally under standard Lean axioms:

- `lieb_concavity`: Lieb's concavity theorem `A ↦ Re Tr exp(H + log A)` on positive definite
  matrices, derived from Klein's inequality (`TauCeti.Analysis.Matrix.Entropy`) and joint convexity
  of quantum relative entropy (`CslibFrontier` `RelativeEntropyConvexity`).
- `matrix_chernoff_bound` (`thm:matrix_chernoff_bound`): exact Matrix Chernoff / Hoeffding bound
  `Pr[‖(1/t) ∑ (X_i - E[X_i])‖ > ε] ≤ 2 d * exp(-(1/2) t ε²) ≤ 2 d * exp(-(3/8) t ε²)` for all
  `ε > 0` and independent `d × d` complex random matrices `‖X_i‖ ≤ 1`.
- `non_explicit_reduction` (`lem:non_explicit_reduction`): probabilistic seed-size reduction for
  `d`-dimensional matrix samplers.
- `non_explicit_matrix_sampler` (`prop:non_explicit`): non-explicit `d`-dimensional `(δ, ε)`
  matrix sampler using `O((1/ε²) log(d/δ))` samples and
  `m + 2 log₂(1/δ) + 2 log₂ d + log₂ log₂(d/ε) + O(1)` random bits.
-/

public section

namespace Papers.arxiv_2411_10870

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-! ### Scalar Hyperbolic Hoeffding Lemma -/

/-- Hyperbolic Hoeffding MGF lemma: for `-1 ≤ u ≤ 1` and `θ ∈ ℝ`,
`cosh θ + u * sinh θ ≤ exp (θ * u + θ ^ 2 / 2)`. -/
private lemma hoeffding_cosh_sinh_le {u : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1) (θ : ℝ) :
    Real.cosh θ + u * Real.sinh θ ≤ Real.exp (θ * u + θ ^ 2 / 2) := by
  rcases eq_or_lt_of_le hu1 with rfl | hu1_lt
  · have hrew : Real.cosh θ + (-1 : ℝ) * Real.sinh θ = Real.exp (-θ) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    rw [hrew]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg θ])
  rcases eq_or_lt_of_le hu2 with rfl | hu2_lt
  · have hrew : Real.cosh θ + (1 : ℝ) * Real.sinh θ = Real.exp θ := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    rw [hrew]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg θ])
  let D : ℝ → ℝ := fun s => Real.cosh s + u * Real.sinh s
  have hD_pos (s : ℝ) : 0 < D s := by
    have hrew : D s = ((1 + u) / 2) * Real.exp s + ((1 - u) / 2) * Real.exp (-s) := by
      dsimp only [D]; rw [Real.cosh_eq, Real.sinh_eq]; ring
    rw [hrew]
    have h1 : 0 < (1 + u) / 2 := by linarith
    have h2 : 0 < (1 - u) / 2 := by linarith
    positivity
  have hD_sq (s : ℝ) : 1 - u ^ 2 ≤ D s ^ 2 := by
    have hdiff : D s ^ 2 - (1 - u ^ 2) =
        (((1 + u) / 2) * Real.exp s - ((1 - u) / 2) * Real.exp (-s)) ^ 2 := by
      dsimp only [D]
      have hexp : Real.exp s * Real.exp (-s) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [Real.cosh_eq, Real.sinh_eq]
      linear_combination (1 - u ^ 2) * hexp
    nlinarith [sq_nonneg (((1 + u) / 2) * Real.exp s - ((1 - u) / 2) * Real.exp (-s))]
  let φ : ℝ → ℝ := fun s => Real.log (D s) - u * s
  let φ' : ℝ → ℝ := fun s => (Real.sinh s + u * Real.cosh s) / D s - u
  have hcosh_deriv (s : ℝ) : HasDerivAt Real.cosh (Real.sinh s) s := by
    have h1 : HasDerivAt (fun x : ℝ => Real.exp x) (Real.exp s) s := Real.hasDerivAt_exp s
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-s)) s := by
      have := (hasDerivAt_neg s).exp
      convert this using 1; ring
    have h3 : HasDerivAt (fun x : ℝ => (Real.exp x + Real.exp (-x)) / 2)
        ((Real.exp s + -Real.exp (-s)) / 2) s := (h1.add h2).div_const (2 : ℝ)
    convert h3 using 1
    · funext x; exact Real.cosh_eq x
    · rw [Real.sinh_eq]; ring
  have hsinh_deriv (s : ℝ) : HasDerivAt Real.sinh (Real.cosh s) s := by
    have h1 : HasDerivAt (fun x : ℝ => Real.exp x) (Real.exp s) s := Real.hasDerivAt_exp s
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-s)) s := by
      have := (hasDerivAt_neg s).exp
      convert this using 1; ring
    have h3 : HasDerivAt (fun x : ℝ => (Real.exp x - Real.exp (-x)) / 2)
        ((Real.exp s - -Real.exp (-s)) / 2) s := (h1.sub h2).div_const (2 : ℝ)
    convert h3 using 1
    · funext x; exact Real.sinh_eq x
    · rw [Real.cosh_eq]; ring
  have hD_deriv (s : ℝ) : HasDerivAt D (Real.sinh s + u * Real.cosh s) s :=
    (hcosh_deriv s).add ((hsinh_deriv s).const_mul u)
  have hφ_deriv (s : ℝ) : HasDerivAt φ (φ' s) s := by
    have hlog := (hD_deriv s).log (hD_pos s).ne'
    have hlin : HasDerivAt (fun x : ℝ => u * x) u s := by simpa using (hasDerivAt_id s).const_mul u
    exact hlog.sub hlin
  have hφ'_deriv (s : ℝ) : HasDerivAt φ' ((1 - u ^ 2) / D s ^ 2) s := by
    have hnum : HasDerivAt (fun x : ℝ => Real.sinh x + u * Real.cosh x) (D s) s :=
      (hsinh_deriv s).add ((hcosh_deriv s).const_mul u)
    have hdiv := (hnum.div (hD_deriv s) (hD_pos s).ne').sub_const u
    have hnum_eq :
        D s * D s - (Real.sinh s + u * Real.cosh s) * (Real.sinh s + u * Real.cosh s) =
          1 - u ^ 2 := by
      have hcs : Real.cosh s ^ 2 - Real.sinh s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq s
      dsimp only [D]
      linear_combination (1 - u ^ 2) * hcs
    rw [hnum_eq] at hdiv
    exact hdiv
  let ψ : ℝ → ℝ := fun s => s ^ 2 / 2 - φ s
  let ψ' : ℝ → ℝ := fun s => s - φ' s
  have hψ_deriv (s : ℝ) : HasDerivAt ψ (ψ' s) s := by
    have hq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) s s := by
      have := (hasDerivAt_pow 2 s).div_const (2 : ℝ)
      convert this using 1; ring
    exact hq.sub (hφ_deriv s)
  have hψ'_deriv (s : ℝ) : HasDerivAt ψ' (1 - (1 - u ^ 2) / D s ^ 2) s :=
    (hasDerivAt_id s).sub (hφ'_deriv s)
  have hψ'_mono : Monotone ψ' := by
    refine monotone_of_deriv_nonneg (fun s => (hψ'_deriv s).differentiableAt) fun s => ?_
    rw [(hψ'_deriv s).deriv]
    have hle : (1 - u ^ 2) / D s ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos (hD_pos s))).mpr (hD_sq s)
    linarith
  have hψ0 : ψ 0 = 0 := by simp [ψ, φ, D]
  have hψ'0 : ψ' 0 = 0 := by simp [ψ', φ', D]
  have hψ_nn : 0 ≤ ψ θ := by
    rcases le_total 0 θ with hθ | hθ
    · have hmono : MonotoneOn ψ (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun s _ => (hψ_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hψ_deriv s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hψ_deriv s).deriv]
            have : ψ' 0 ≤ ψ' s := hψ'_mono (le_of_lt (by simpa using hs))
            linarith)
      rw [← hψ0]; exact hmono (Set.mem_Ici.mpr le_rfl) hθ hθ
    · have hanti : AntitoneOn ψ (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun s _ => (hψ_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hψ_deriv s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hψ_deriv s).deriv]
            have : ψ' s ≤ ψ' 0 := hψ'_mono (le_of_lt (by simpa using hs))
            linarith)
      rw [← hψ0]; exact hanti hθ (Set.mem_Iic.mpr le_rfl) hθ
  have hlog_le : Real.log (D θ) ≤ θ * u + θ ^ 2 / 2 := by
    dsimp only [ψ, φ] at hψ_nn; linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rwa [Real.exp_log (hD_pos θ)] at hexp

/-! ### Lieb's Concavity Theorem and Matrix Exponential Monotonicity -/

/-- A nonnegative convex combination of positive definite matrices is positive definite. -/
private lemma posDef_sum_smul {d : ℕ} {κ : Type*} [Fintype κ]
    (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k : κ, w k = 1)
    (A : κ → Matrix (Fin d) (Fin d) ℂ) (hA : ∀ k, (A k).PosDef) :
    (∑ k : κ, w k • A k).PosDef := by
  have hHerm : (∑ k : κ, w k • A k).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_smul, star_trivial, (hA k).isHermitian.eq]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x hx => ?_⟩
  have hrew : star x ⬝ᵥ (∑ k : κ, w k • A k) *ᵥ x =
      ∑ k : κ, (w k : ℂ) * (star x ⬝ᵥ (A k) *ᵥ x) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]
  rw [hrew]
  -- Pick some `k₀` with `0 < w k₀`.
  have hex : ∃ k₀ : κ, 0 < w k₀ := by
    by_contra hall
    push Not at hall
    have h0 : ∑ k : κ, w k = 0 :=
      Finset.sum_eq_zero fun k _ => le_antisymm (hall k) (hw k)
    linarith
  obtain ⟨k₀, hk₀⟩ := hex
  have hterm_nn (k : κ) : (0 : ℂ) ≤ (w k : ℂ) * (star x ⬝ᵥ (A k) *ᵥ x) :=
    mul_nonneg (by rw [Complex.le_def]; simp [hw k]) ((hA k).posSemidef.dotProduct_mulVec_nonneg x)
  have hterm_pos : (0 : ℂ) < (w k₀ : ℂ) * (star x ⬝ᵥ (A k₀) *ᵥ x) :=
    mul_pos (by rw [Complex.lt_def]; simp [hk₀]) ((hA k₀).dotProduct_mulVec_pos hx)
  exact Finset.sum_pos' (fun k _ => hterm_nn k) ⟨k₀, mem_univ k₀, hterm_pos⟩

/-- A nonnegative weighted sum of positive semidefinite matrices is positive semidefinite. -/
private lemma posSemidef_sum_smul {d : ℕ} {κ : Type*} [Fintype κ]
    (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (A : κ → Matrix (Fin d) (Fin d) ℂ) (hA : ∀ k, (A k).PosSemidef) :
    (∑ k : κ, w k • A k).PosSemidef := by
  refine Matrix.posSemidef_sum univ fun k _ => ?_
  have hsmul : w k • A k = ((w k : ℂ) • A k) := by
    ext i j; simp [Complex.real_smul]
  rw [hsmul]
  exact (hA k).smul (by rw [Complex.le_def]; simp [hw k])

/-- Monotonicity of `A ↦ Re Tr (exp A)` with respect to the Loewner order on Hermitian matrices. -/
theorem re_trace_exp_mono {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) :
    (NormedSpace.exp A).trace.re ≤ (NormedSpace.exp B).trace.re := by
  let ρ := NormedSpace.exp A
  let σ := NormedSpace.exp B
  have hρ : ρ.PosDef := hA.posDef_exp
  have hσ : σ.PosDef := hB.posDef_exp
  have hklein := Matrix.PosSemidef.re_trace_sub_trace_le_relativeEntropy hρ.posSemidef hσ.posSemidef
  rw [Matrix.relativeEntropy_of_posDef hσ, EReal.coe_le_coe_iff] at hklein
  have hlogρ : cfc Real.log ρ = A := hA.cfc_log_exp
  have hlogσ : cfc Real.log σ = B := hB.cfc_log_exp
  rw [hlogρ, hlogσ] at hklein
  have hBA : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hmul_nn : (0 : ℂ) ≤ (ρ * (B - A)).trace :=
    Matrix.PosSemidef.trace_mul_nonneg hρ.posSemidef hBA
  have hre_nn : 0 ≤ (ρ * (B - A)).trace.re := (Complex.le_def.mp hmul_nn).1
  have hneg : (ρ * (A - B)).trace.re = -(ρ * (B - A)).trace.re := by
    rw [show A - B = -(B - A) by abel, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]
  dsimp only [RCLike.re_to_complex] at hklein
  rw [Complex.sub_re] at hklein
  linarith

/-- **Lieb's Concavity Theorem**: for any Hermitian matrix `H` and any convex combination of
positive definite matrices `A k`,
`∑ k, w k * Re Tr (exp (H + log (A k))) ≤ Re Tr (exp (H + log (∑ k, w k • A k)))`. -/
theorem lieb_concavity {d : ℕ} {κ : Type*} [Fintype κ]
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k : κ, w k = 1)
    (A : κ → Matrix (Fin d) (Fin d) ℂ) (hA : ∀ k, (A k).PosDef) :
    ∑ k : κ, w k * (NormedSpace.exp (H + cfc Real.log (A k))).trace.re ≤
      (NormedSpace.exp (H + cfc Real.log (∑ k : κ, w k • A k))).trace.re := by
  let Abar : Matrix (Fin d) (Fin d) ℂ := ∑ k : κ, w k • A k
  have hAbar : Abar.PosDef := posDef_sum_smul w hw hw1 A hA
  have hlog_herm (P : Matrix (Fin d) (Fin d) ℂ) : (cfc Real.log P).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log P)
  have hH_add_herm (P : Matrix (Fin d) (Fin d) ℂ) : (H + cfc Real.log P).IsHermitian :=
    hH.add (hlog_herm P)
  let ρ : κ → Matrix (Fin d) (Fin d) ℂ := fun k => NormedSpace.exp (H + cfc Real.log (A k))
  have hρ (k : κ) : (ρ k).PosDef := (hH_add_herm (A k)).posDef_exp
  let ρbar : Matrix (Fin d) (Fin d) ℂ := ∑ k : κ, w k • ρ k
  have hρbar : ρbar.PosSemidef := posSemidef_sum_smul w hw ρ (fun k => (hρ k).posSemidef)
  let σ : Matrix (Fin d) (Fin d) ℂ := NormedSpace.exp (H + cfc Real.log Abar)
  have hσ : σ.PosDef := (hH_add_herm Abar).posDef_exp
  -- Step 1: Klein's inequality on `(ρbar, σ)`.
  have hklein := Matrix.PosSemidef.re_trace_sub_trace_le_relativeEntropy hρbar hσ.posSemidef
  rw [Matrix.relativeEntropy_of_posDef hσ, EReal.coe_le_coe_iff,
    (hH_add_herm Abar).cfc_log_exp] at hklein
  dsimp only [RCLike.re_to_complex] at hklein
  have hklein_split :
      ρbar.trace.re - σ.trace.re ≤
        Cslib.Quantum.relativeEntropyReal ρbar Abar - (ρbar * H).trace.re := by
    have hrhs :
        (ρbar * (cfc Real.log ρbar - (H + cfc Real.log Abar))).trace.re =
          Cslib.Quantum.relativeEntropyReal ρbar Abar - (ρbar * H).trace.re := by
      rw [Cslib.Quantum.relativeEntropyReal]
      have hmat : ρbar * (cfc Real.log ρbar - (H + cfc Real.log Abar)) =
          ρbar * (cfc Real.log ρbar - cfc Real.log Abar) - ρbar * H := by
        rw [← Matrix.mul_sub]; congr 1; abel
      rw [hmat, Matrix.trace_sub, Complex.sub_re]
    rw [Complex.sub_re] at hklein
    linarith
  -- Step 2: Joint convexity of quantum relative entropy (`CslibFrontier`).
  have hconv_top := Cslib.Quantum.relativeEntropy_sum_smul_le w hw ρ A
    (fun k => (hρ k).posSemidef) (fun k => (hA k).posSemidef)
  have hsupp_bar : Cslib.Quantum.SupportLE ρbar Abar := fun v hv => by
    have hv0 : v = 0 := hAbar.mulVec_injective (by simpa using hv)
    simp [hv0]
  have hsupp_k (k : κ) : Cslib.Quantum.SupportLE (ρ k) (A k) := fun v hv => by
    have hv0 : v = 0 := (hA k).mulVec_injective (by simpa using hv)
    simp [hv0]
  change Cslib.Quantum.relativeEntropy ρbar Abar ≤ _ at hconv_top
  rw [Cslib.Quantum.relativeEntropy_of_supportLE hsupp_bar] at hconv_top
  have hrhs_top :
      ∑ k : κ, (w k : WithTop ℝ) * Cslib.Quantum.relativeEntropy (ρ k) (A k) =
        ((∑ k : κ, w k * Cslib.Quantum.relativeEntropyReal (ρ k) (A k) : ℝ) : WithTop ℝ) := by
    trans ∑ k : κ, ((w k * Cslib.Quantum.relativeEntropyReal (ρ k) (A k) : ℝ) : WithTop ℝ)
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Cslib.Quantum.relativeEntropy_of_supportLE (hsupp_k k), WithTop.coe_mul]
    · rw [WithTop.coe_sum]
  rw [hrhs_top, WithTop.coe_le_coe] at hconv_top
  -- Step 3: Each summand `relativeEntropyReal (ρ k) (A k)` equals `(ρ k * H).trace.re`!
  have hrel_k (k : κ) : Cslib.Quantum.relativeEntropyReal (ρ k) (A k) = (ρ k * H).trace.re := by
    rw [Cslib.Quantum.relativeEntropyReal, (hH_add_herm (A k)).cfc_log_exp]
    simp
  have hsum_rel :
      ∑ k : κ, w k * Cslib.Quantum.relativeEntropyReal (ρ k) (A k) = (ρbar * H).trace.re := by
    simp_rw [hrel_k]
    dsimp only [ρbar]
    rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have htr_bar : ρbar.trace.re = ∑ k : κ, w k * (ρ k).trace.re := by
    dsimp only [ρbar]
    rw [Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  linarith

/-! ### Unitary Conjugation and Matrix MGF Bounds -/

/-- Entrywise exponential of a complex real-valued diagonal matrix. -/
private lemma exp_diagonal_real {d : ℕ} (v : Fin d → ℝ) :
    NormedSpace.exp (Matrix.diagonal (fun i => (v i : ℂ))) =
      Matrix.diagonal (fun i => ((Real.exp (v i) : ℝ) : ℂ)) := by
  ext i j
  have hs := Matrix.exp_series_hasSum_exp_apply (Matrix.diagonal (fun k => (v k : ℂ))) i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    have hpow (k : ℕ) : (Matrix.diagonal (fun l => (v l : ℂ)) ^ k) i i = (v i : ℂ) ^ k := by
      rw [Matrix.diagonal_pow, Matrix.diagonal_apply_eq, Pi.pow_apply]
    simp_rw [hpow] at hs
    have hs' := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (v i : ℂ)
    rw [hs.unique hs', ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  · simp only [Matrix.diagonal_apply_ne _ hij]
    have hpow (k : ℕ) : (Matrix.diagonal (fun l => (v l : ℂ)) ^ k) i j = 0 := by
      rw [Matrix.diagonal_pow, Matrix.diagonal_apply_ne _ hij]
    simp_rw [hpow, smul_zero] at hs
    exact hs.unique hasSum_zero

/-- Unitary conjugation commutes with the matrix exponential. -/
private lemma exp_conj_unitary {d : ℕ} (U A : Matrix (Fin d) (Fin d) ℂ)
    (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) :
    NormedSpace.exp (U * A * Uᴴ) = U * NormedSpace.exp A * Uᴴ := by
  let u : (Matrix (Fin d) (Fin d) ℂ)ˣ := ⟨U, Uᴴ, hU', hU⟩
  exact Matrix.exp_units_conj u A

/-- Real scalar shift of the matrix exponential: `exp (A + c • 1) = exp c • exp A`. -/
private lemma exp_add_smul_one {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (c : ℝ) :
    NormedSpace.exp (A + c • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      Real.exp c • NormedSpace.exp A := by
  have hcomm : Commute A (c • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
    rw [Commute, SemiconjBy, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.exp_add_of_commute A _ hcomm]
  have hc1 : c • (1 : Matrix (Fin d) (Fin d) ℂ) = Matrix.diagonal (fun _ => (c : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]
  have hexp_c : NormedSpace.exp (c • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      Real.exp c • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [hc1, exp_diagonal_real]
    ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]
  rw [hexp_c, Matrix.mul_smul, Matrix.mul_one]

/-- Every eigenvalue of a Hermitian matrix `H` satisfies `|λ_i| ≤ ‖H‖`. -/
private lemma abs_eigenvalue_le_norm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (i : Fin d) : |hH.eigenvalues i| ≤ ‖H‖ := by
  have hspec := hH.spectral_theorem
  let U : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
  have hU_mul : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU_mul' : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hD_eq : D = Uᴴ * H * U := by
    have hH_eq : H = U * D * Uᴴ := by
      simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hspec
    rw [hH_eq]
    calc D = (Uᴴ * U) * D * (Uᴴ * U) := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
      _ = Uᴴ * (U * D * Uᴴ) * U := by simp only [Matrix.mul_assoc]
  have hnorm_U : ‖U‖ ≤ 1 := by
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self U
    rw [hU_mul] at h1
    have h1_le : ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg U]
  have hnorm_Uh : ‖Uᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hD_le_H : ‖D‖ ≤ ‖H‖ := by
    rw [hD_eq]
    calc ‖Uᴴ * H * U‖ ≤ ‖Uᴴ * H‖ * ‖U‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Uᴴ‖ * ‖H‖) * ‖U‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖H‖) * 1 := by gcongr
      _ = ‖H‖ := by ring
  have hdiag_le : |hH.eigenvalues i| ≤ ‖D‖ := by
    have h := Matrix.norm_apply_le_l2_opNorm D i i
    simpa [D] using h
  exact hdiag_le.trans hD_le_H

/-- Spectral domination: if `H` is Hermitian and `∀ i, f (λ_i) ≤ g (λ_i)`, then
`U * diag(f ∘ λ) * Uᴴ ≤ U * diag(g ∘ λ) * Uᴴ`. -/
private lemma unitary_conj_diagonal_le {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (a b : Fin d → ℝ) (hab : ∀ i, a i ≤ b i) :
    U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ ≤
      U * Matrix.diagonal (fun i => (b i : ℂ)) * Uᴴ := by
  rw [Matrix.le_iff]
  have hdiff :
      U * Matrix.diagonal (fun i => (b i : ℂ)) * Uᴴ -
          U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ =
        U * Matrix.diagonal (fun i => ((b i - a i : ℝ) : ℂ)) * Uᴴ := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiff]
  refine (Matrix.posSemidef_diagonal_iff.mpr fun i => ?_).mul_mul_conjTranspose_same U
  rw [Complex.le_def]; simp [sub_nonneg.mpr (hab i)]

/-- For Hermitian `H` with `‖H‖ ≤ 1` and any `θ ∈ ℝ`:
`exp (θ • H) ≤ (cosh θ) • 1 + (sinh θ) • H ≤ exp (θ • H + (θ ^ 2 / 2) • 1)`. -/
private lemma exp_smul_le_cosh_sinh_le_exp {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (hHnorm : ‖H‖ ≤ 1) (θ : ℝ) :
    NormedSpace.exp (θ • H) ≤ (Real.cosh θ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
        (Real.sinh θ) • H ∧
      (Real.cosh θ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (Real.sinh θ) • H ≤
        NormedSpace.exp (θ • H + (θ ^ 2 / 2) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  let U : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
  have hU_mul : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU_mul' : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  let ev : Fin d → ℝ := hH.eigenvalues
  have hev (i : Fin d) : -1 ≤ ev i ∧ ev i ≤ 1 :=
    abs_le.mp ((abs_eigenvalue_le_norm hH i).trans hHnorm)
  have hH_eq : H = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hH.spectral_theorem
  have h1_eq : (1 : Matrix (Fin d) (Fin d) ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
    simp [Matrix.diagonal_one, hU_mul']
  have hlin_eq :
      (Real.cosh θ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (Real.sinh θ) • H =
        U * Matrix.diagonal (fun i => ((Real.cosh θ + ev i * Real.sinh θ : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [h1_eq, hH_eq]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij, Complex.real_smul]; ring
  have hexp_diag (v : Fin d → ℝ) :
      NormedSpace.exp (U * Matrix.diagonal (fun i => (v i : ℂ)) * Uᴴ) =
        U * Matrix.diagonal (fun i => ((Real.exp (v i) : ℝ) : ℂ)) * Uᴴ := by
    rw [exp_conj_unitary U _ hU_mul hU_mul', exp_diagonal_real]
  have hθH_eq : θ • H = U * Matrix.diagonal (fun i => ((θ * ev i : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hH_eq]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij, Complex.real_smul]
  have hθH_shift_eq :
      θ • H + (θ ^ 2 / 2) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        U * Matrix.diagonal (fun i => ((θ * ev i + θ ^ 2 / 2 : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hθH_eq, h1_eq]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij, Complex.real_smul]
  constructor
  · rw [hθH_eq, hexp_diag, hlin_eq]
    refine unitary_conj_diagonal_le U _ _ fun i => ?_
    have hc := convexOn_exp.2 (Set.mem_univ (-θ)) (Set.mem_univ θ)
      (show 0 ≤ (1 - ev i) / 2 by linarith [(hev i).2])
      (show 0 ≤ (1 + ev i) / 2 by linarith [(hev i).1]) (by ring)
    simp only [smul_eq_mul] at hc
    have hL : (1 - ev i) / 2 * -θ + (1 + ev i) / 2 * θ = θ * ev i := by ring
    have hR : (1 - ev i) / 2 * Real.exp (-θ) + (1 + ev i) / 2 * Real.exp θ =
        Real.cosh θ + ev i * Real.sinh θ := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    rwa [hL, hR] at hc
  · rw [hθH_shift_eq, hexp_diag, hlin_eq]
    exact unitary_conj_diagonal_le U _ _ fun i =>
      hoeffding_cosh_sinh_le (hev i).1 (hev i).2 θ

/-! ### Tropp Master Bound and Matrix Chernoff Bound (`thm:matrix_chernoff_bound`) -/

/-- **Matrix Hoeffding MGF Bound**: for `t` independent Hermitian `n × n` random matrices `H i`
with `‖H i a‖ ≤ 1` and means `M i = E[H i]`, and any `θ ∈ ℝ`,
`𝔼 [Re Tr exp (θ • ∑ i, (H i - M i))] ≤ n * exp (t * θ ^ 2 / 2)`. -/
private lemma matrix_hoeffding_mgf {n t : ℕ} {α : Type*} [Fintype α]
    (μ : Fin t → PMF α) (H : Fin t → α → Matrix (Fin n) (Fin n) ℂ)
    (hHerm : ∀ i a, (H i a).IsHermitian) (hNorm : ∀ i a, ‖H i a‖ ≤ 1) (θ : ℝ) :
    ∑ ω : Fin t → α, (∏ i : Fin t, (μ i (ω i)).toReal) *
        (NormedSpace.exp (θ • ∑ i : Fin t,
          (H i (ω i) - ∑ a : α, (μ i a).toReal • H i a))).trace.re ≤
      (n : ℝ) * Real.exp ((t : ℝ) * θ ^ 2 / 2) := by
  induction t with
  | zero =>
    simp [NormedSpace.exp_zero]
  | succ t ih =>
    let e : α × (Fin t → α) ≃ (Fin (t + 1) → α) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun ω => (ω 0, fun j => ω j.succ)
        left_inv := fun ⟨a, ω⟩ => by ext <;> simp
        right_inv := fun ω => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    let M : Fin (t + 1) → Matrix (Fin n) (Fin n) ℂ :=
      fun i => ∑ a : α, (μ i a).toReal • H i a
    have hM_herm (i : Fin (t + 1)) : (M i).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.conjTranspose_smul, star_trivial, (hHerm i a).eq]
    have hM_norm (i : Fin (t + 1)) : ‖M i‖ ≤ 1 := by
      calc ‖M i‖ ≤ ∑ a : α, ‖(μ i a).toReal • H i a‖ := norm_sum_le _ _
        _ ≤ ∑ a : α, (μ i a).toReal := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hNorm i a)
        _ = 1 := sum_toReal (μ i)
    -- Swap sums so the inner sum is over `a : α` (coordinate `0`).
    rw [Finset.sum_comm]
    -- Bound the inner sum over `a : α` for each fixed tail `ω : Fin t → α` via `lieb_concavity`!
    have hinner (ω : Fin t → α) :
        ∑ a : α, (∏ i : Fin (t + 1), (μ i (e (a, ω) i)).toReal) *
            (NormedSpace.exp (θ • ∑ i : Fin (t + 1),
              (H i (e (a, ω) i) - M i))).trace.re ≤
          (∏ j : Fin t, (μ j.succ (ω j)).toReal) * Real.exp (θ ^ 2 / 2) *
            (NormedSpace.exp (θ • ∑ j : Fin t,
              (H j.succ (ω j) - M j.succ))).trace.re := by
      let S_tail : Matrix (Fin n) (Fin n) ℂ :=
        θ • ∑ j : Fin t, (H j.succ (ω j) - M j.succ)
      have hS_tail_herm : S_tail.IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.conjTranspose_sub, (hHerm j.succ (ω j)).eq, (hM_herm j.succ).eq]
      let S : Matrix (Fin n) (Fin n) ℂ := S_tail - θ • M 0
      have hS_herm : S.IsHermitian := by
        refine hS_tail_herm.sub ?_
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, (hM_herm 0).eq]
      let A : α → Matrix (Fin n) (Fin n) ℂ := fun a => NormedSpace.exp (θ • H 0 a)
      have hθH_herm (a : α) : (θ • H 0 a).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, (hHerm 0 a).eq]
      have hA_pd (a : α) : (A a).PosDef := (hθH_herm a).posDef_exp
      have hsplit (a : α) :
          (∏ i : Fin (t + 1), (μ i (e (a, ω) i)).toReal) *
              (NormedSpace.exp (θ • ∑ i : Fin (t + 1), (H i (e (a, ω) i) - M i))).trace.re =
            (∏ j : Fin t, (μ j.succ (ω j)).toReal) *
              ((μ 0 a).toReal * (NormedSpace.exp (S + cfc Real.log (A a))).trace.re) := by
        have hprod : ∏ i : Fin (t + 1), (μ i (e (a, ω) i)).toReal =
            (μ 0 a).toReal * ∏ j : Fin t, (μ j.succ (ω j)).toReal := by
          rw [Fin.prod_univ_succ]; rfl
        have hsum_eq : θ • ∑ i : Fin (t + 1), (H i (e (a, ω) i) - M i) =
            S + cfc Real.log (A a) := by
          rw [(hθH_herm a).cfc_log_exp, Fin.sum_univ_succ]
          change θ • ((H 0 a - M 0) + ∑ j : Fin t, (H j.succ (ω j) - M j.succ)) =
            S_tail - θ • M 0 + θ • H 0 a
          rw [smul_add, smul_sub]
          dsimp only [S_tail]
          abel
        rw [hprod, hsum_eq]; ring
      simp_rw [hsplit, ← Finset.mul_sum]
      have hlieb := lieb_concavity hS_herm (fun a => (μ 0 a).toReal)
        (fun _ => ENNReal.toReal_nonneg) (sum_toReal (μ 0)) A hA_pd
      -- Upper bound `∑ a, (μ 0 a).toReal • exp (θ • H 0 a) ≤ exp (θ • M 0 + (θ²/2) • 1)`.
      let Abar : Matrix (Fin n) (Fin n) ℂ := ∑ a : α, (μ 0 a).toReal • A a
      have hAbar_pd : Abar.PosDef :=
        posDef_sum_smul (fun a => (μ 0 a).toReal) (fun _ => ENNReal.toReal_nonneg)
          (sum_toReal (μ 0)) A hA_pd
      have hAbar_le : Abar ≤ NormedSpace.exp (θ • M 0 + (θ ^ 2 / 2) • 1) := by
        have hstep1 : Abar ≤ (Real.cosh θ) • 1 + (Real.sinh θ) • M 0 := by
          have hlin : (Real.cosh θ) • (1 : Matrix (Fin n) (Fin n) ℂ) + (Real.sinh θ) • M 0 =
              ∑ a : α, (μ 0 a).toReal • ((Real.cosh θ) • 1 + (Real.sinh θ) • H 0 a) := by
            dsimp only [M]
            simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, sum_toReal (μ 0),
              one_smul, smul_comm _ (Real.sinh θ), ← Finset.smul_sum]
          rw [hlin, Matrix.le_iff]
          have hdiff :
              (∑ a : α, (μ 0 a).toReal • ((Real.cosh θ) • 1 + (Real.sinh θ) • H 0 a)) - Abar =
                ∑ a : α, (μ 0 a).toReal •
                  (((Real.cosh θ) • 1 + (Real.sinh θ) • H 0 a) - A a) := by
            dsimp only [Abar]; rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun a _ => (smul_sub _ _ _).symm
          rw [hdiff]
          exact posSemidef_sum_smul (fun a => (μ 0 a).toReal) (fun _ => ENNReal.toReal_nonneg) _
            fun a => Matrix.le_iff.mp (exp_smul_le_cosh_sinh_le_exp (hHerm 0 a) (hNorm 0 a) θ).1
        exact hstep1.trans (exp_smul_le_cosh_sinh_le_exp (hM_herm 0) (hM_norm 0) θ).2
      have hlog_le : cfc Real.log Abar ≤ θ • M 0 + (θ ^ 2 / 2) • 1 := by
        have hlog_mono :=
          CFC.log_le_log hAbar_le (Matrix.isStrictlyPositive_iff_posDef.mpr hAbar_pd)
        unfold CFC.log at hlog_mono
        have hM_shift_herm : (θ • M 0 +
          (θ ^ 2 / 2) • (1 : Matrix (Fin n) (Fin n) ℂ)).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
            Matrix.conjTranspose_smul, star_trivial, star_trivial, Matrix.conjTranspose_one,
            (hM_herm 0).eq]
        rwa [hM_shift_herm.cfc_log_exp] at hlog_mono
      have hadd_le : S + cfc Real.log Abar ≤ S_tail + (θ ^ 2 / 2) • 1 := by
        have h := add_le_add_right hlog_le S
        convert h using 1
        dsimp only [S]; abel
      have hmono := re_trace_exp_mono
        (hS_herm.add (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log Abar)))
        (hS_tail_herm.add (by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
            Matrix.conjTranspose_one]))
        hadd_le
      rw [exp_add_smul_one, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hmono
      have htot := hlieb.trans hmono
      have hprod_nn : 0 ≤ ∏ j : Fin t, (μ j.succ (ω j)).toReal :=
        Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
      calc (∏ j : Fin t, (μ j.succ (ω j)).toReal) *
              ∑ a : α, (μ 0 a).toReal * (NormedSpace.exp (S + cfc Real.log (A a))).trace.re
          ≤ (∏ j : Fin t, (μ j.succ (ω j)).toReal) *
              (Real.exp (θ ^ 2 / 2) * (NormedSpace.exp S_tail).trace.re) :=
            mul_le_mul_of_nonneg_left htot hprod_nn
        _ = (∏ j : Fin t, (μ j.succ (ω j)).toReal) * Real.exp (θ ^ 2 / 2) *
              (NormedSpace.exp S_tail).trace.re := by ring
    calc ∑ ω : Fin t → α, ∑ a : α, (∏ i : Fin (t + 1), (μ i (e (a, ω) i)).toReal) *
            (NormedSpace.exp (θ • ∑ i : Fin (t + 1),
              (H i (e (a, ω) i) - M i))).trace.re
        ≤ ∑ ω : Fin t → α, (∏ j : Fin t, (μ j.succ (ω j)).toReal) * Real.exp (θ ^ 2 / 2) *
            (NormedSpace.exp (θ • ∑ j : Fin t,
              (H j.succ (ω j) - M j.succ))).trace.re :=
          Finset.sum_le_sum fun ω _ => hinner ω
      _ = Real.exp (θ ^ 2 / 2) *
            ∑ ω : Fin t → α, (∏ j : Fin t, (μ j.succ (ω j)).toReal) *
              (NormedSpace.exp (θ • ∑ j : Fin t,
                (H j.succ (ω j) - M j.succ))).trace.re := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => by ring
      _ ≤ Real.exp (θ ^ 2 / 2) * ((n : ℝ) * Real.exp ((t : ℝ) * θ ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left
            (ih (fun j => μ j.succ) (fun j => H j.succ) (fun j => hHerm j.succ)
              (fun j => hNorm j.succ))
            (Real.exp_pos _).le
      _ = (n : ℝ) * Real.exp (((t + 1 : ℕ) : ℝ) * θ ^ 2 / 2) := by
          push_cast; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- For any `d × d` complex matrix `A` (`d ≥ 1`) and `θ ≥ 0`,
`exp (θ * ‖A‖) ≤ Re Tr exp (θ • hermitianDilation A)`. -/
private lemma exp_mul_norm_le_re_trace_exp_hermitianDilation {d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin d) ℂ) {θ : ℝ} (hθ : 0 ≤ θ) :
    Real.exp (θ * ‖A‖) ≤ (NormedSpace.exp (θ • hermitianDilation A)).trace.re := by
  let H := hermitianDilation A
  have hH : H.IsHermitian := hermitianDilation_isHermitian A
  have hnorm : ‖H‖ = ‖A‖ := norm_hermitianDilation A
  -- Signature involution `J = diag(1, -1)` satisfies `Jᴴ = J`, `J * J = 1`, `J * H * J = -H`.
  let J : Matrix (Fin (d + d)) (Fin (d + d)) ℂ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℂ) 0 0 (-1))
  have hJh : Jᴴ = J := by
    dsimp only [J]
    rw [Matrix.conjTranspose_reindex, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
      Matrix.conjTranspose_zero, Matrix.conjTranspose_neg, Matrix.conjTranspose_one]
  have hJJ : J * J = 1 := by
    dsimp only [J]
    rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  have hJHJ : J * H * J = -H := hermitianDilation_conj_diagSign A
  have htr_neg : (NormedSpace.exp (-(θ • H))).trace.re = (NormedSpace.exp (θ • H)).trace.re := by
    have hconj : -(θ • H) = J * (θ • H) * Jᴴ := by
      rw [hJh, Matrix.mul_smul, Matrix.smul_mul, hJHJ, smul_neg]
    rw [hconj, exp_conj_unitary J (θ • H) (by rw [hJh, hJJ]) (by rw [hJh, hJJ]),
      Matrix.trace_mul_cycle, hJh, hJJ, Matrix.one_mul]
  -- Spectral expansion: `(exp (s • H)).trace.re = ∑ i, exp (s * ev i)`.
  have htr_exp (s : ℝ) :
      (NormedSpace.exp (s • H)).trace.re = ∑ i : Fin (d + d), Real.exp (s * hH.eigenvalues i) := by
    let U : Matrix (Fin (d + d)) (Fin (d + d)) ℂ := hH.eigenvectorUnitary
    have hU : Uᴴ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hU' : U * Uᴴ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have hsH : s • H = U * Matrix.diagonal (fun i => ((s * hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
      have hH_eq : H = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
          using hH.spectral_theorem
      conv_lhs => rw [hH_eq]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]
    rw [hsH, exp_conj_unitary U _ hU hU', Matrix.trace_mul_cycle, hU, Matrix.one_mul,
      exp_diagonal_real, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_re]
  -- `‖H‖` is attained by `|hH.eigenvalues i₀|` for some `i₀ : Fin (d + d)`.
  have hne : Nonempty (Fin (d + d)) := ⟨⟨0, by omega⟩⟩
  let U : Matrix (Fin (d + d)) (Fin (d + d)) ℂ := hH.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU' : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hnorm_U : ‖U‖ ≤ 1 := by
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self U
    rw [hU] at h1
    have h1_le : ‖(1 : Matrix (Fin (d + d)) (Fin (d + d)) ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg U]
  have hnorm_Uh : ‖Uᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hH_le_D : ‖H‖ ≤ ‖Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))‖ := by
    have hH_eq : H = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hH.spectral_theorem
    conv_lhs => rw [hH_eq]
    calc ‖U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ‖
        ≤ ‖U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))‖ * ‖Uᴴ‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ (‖U‖ * ‖Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))‖) * ‖Uᴴ‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))‖) * 1 := by gcongr
      _ = ‖Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))‖ := by ring
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup (univ : Finset (Fin (d + d))) univ_nonempty
    (fun i => ‖(hH.eigenvalues i : ℂ)‖₊)
  have hle_ev : ‖A‖ ≤ |hH.eigenvalues i₀| := by
    rw [← hnorm]
    refine hH_le_D.trans ?_
    rw [Matrix.l2_opNorm_diagonal, Pi.norm_def, hi₀, coe_nnNorm, Complex.norm_real,
      Real.norm_eq_abs]
  rcases le_total 0 (hH.eigenvalues i₀) with hpos | hneg
  · rw [abs_of_nonneg hpos] at hle_ev
    rw [htr_exp θ]
    calc Real.exp (θ * ‖A‖) ≤ Real.exp (θ * hH.eigenvalues i₀) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle_ev hθ)
      _ ≤ ∑ i : Fin (d + d), Real.exp (θ * hH.eigenvalues i) :=
          Finset.single_le_sum (f := fun i => Real.exp (θ * hH.eigenvalues i))
            (fun _ _ => (Real.exp_pos _).le) (mem_univ i₀)
  · rw [abs_of_nonpos hneg] at hle_ev
    rw [← htr_neg, ← neg_smul, htr_exp (-θ)]
    calc Real.exp (θ * ‖A‖) ≤ Real.exp ((-θ) * hH.eigenvalues i₀) :=
          Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ ∑ i : Fin (d + d), Real.exp ((-θ) * hH.eigenvalues i) :=
          Finset.single_le_sum (f := fun i => Real.exp ((-θ) * hH.eigenvalues i))
            (fun _ _ => (Real.exp_pos _).le) (mem_univ i₀)

/-- **Matrix Chernoff Bound (`thm:matrix_chernoff_bound`)**: for any `t ≥ 1` independent `d × d`
complex random matrices `X_1, ..., X_t` with `‖X_i‖ ≤ 1` and any `ε > 0`,
`Pr[‖(1 / t) ∑ (X_i - E[X_i])‖ > ε] ≤ 2 d * exp (-(3 / 8) * t * ε ^ 2)`
(proved via the sharper `2 d * exp (-(1 / 2) * t * ε ^ 2)` from Lieb's concavity theorem). -/
theorem matrix_chernoff_bound {d t : ℕ} (ht : 1 ≤ t) {α : Type*} [Fintype α]
    (μ : Fin t → PMF α) (X : Fin t → α → Matrix (Fin d) (Fin d) ℂ)
    (hX : ∀ i a, ‖X i a‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∑ ω : Fin t → α,
        (if ε < ‖((t : ℝ)⁻¹ • ∑ i : Fin t,
            (X i (ω i) - ∑ a : α, (μ i a).toReal • X i a))‖
          then ∏ i : Fin t, (μ i (ω i)).toReal else 0) ≤
      2 * (d : ℝ) * Real.exp (-(3 / 8 : ℝ) * (t : ℝ) * ε ^ 2) := by
  classical
  rcases eq_or_ne d 0 with rfl | hd
  · have hzero : ∀ ω : Fin t → α,
        ‖((t : ℝ)⁻¹ • ∑ i : Fin t, (X i (ω i) - ∑ a : α, (μ i a).toReal • X i a))‖ = 0 := by
      intro ω
      have h0 : ((t : ℝ)⁻¹ • ∑ i : Fin t, (X i (ω i) - ∑ a : α, (μ i a).toReal • X i a)) = 0 :=
        Subsingleton.elim _ _
      rw [h0, norm_zero]
    simp only [hzero, not_lt.mpr hε.le, ↓reduceIte, Finset.sum_const_zero]
    norm_num
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  -- Apply `matrix_hoeffding_mgf` to the Hermitian dilations `H i a = hermitianDilation (X i a)`
  -- with `θ = ε`!
  let H : Fin t → α → Matrix (Fin (d + d)) (Fin (d + d)) ℂ :=
    fun i a => hermitianDilation (X i a)
  have hH_herm (i : Fin t) (a : α) : (H i a).IsHermitian := hermitianDilation_isHermitian _
  have hH_norm (i : Fin t) (a : α) : ‖H i a‖ ≤ 1 := by
    dsimp only [H]; rw [norm_hermitianDilation]; exact hX i a
  have hmgf := matrix_hoeffding_mgf μ H hH_herm hH_norm ε
  have hdil_sum (ω : Fin t → α) :
      hermitianDilation (∑ i : Fin t, (X i (ω i) - ∑ a : α, (μ i a).toReal • X i a)) =
        ∑ i : Fin t, (H i (ω i) - ∑ a : α, (μ i a).toReal • H i a) := by
    rw [hermitianDilation_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hermitianDilation_sub, hermitianDilation_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => hermitianDilation_smul_real _ _
  have hmarkov :
      (∑ ω : Fin t → α,
          (if ε < ‖((t : ℝ)⁻¹ • ∑ i : Fin t,
              (X i (ω i) - ∑ a : α, (μ i a).toReal • X i a))‖
            then ∏ i : Fin t, (μ i (ω i)).toReal else 0)) * Real.exp ((t : ℝ) * ε ^ 2) ≤
        ∑ ω : Fin t → α, (∏ i : Fin t, (μ i (ω i)).toReal) *
          (NormedSpace.exp (ε • ∑ i : Fin t,
            (H i (ω i) - ∑ a : α, (μ i a).toReal • H i a))).trace.re := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun ω _ => ?_
    have hprod_nn : 0 ≤ ∏ i : Fin t, (μ i (ω i)).toReal :=
      Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
    split_ifs with hbad
    · refine mul_le_mul_of_nonneg_left ?_ hprod_nn
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), inv_mul_eq_div,
        lt_div_iff₀ ht_pos] at hbad
      have hexp_le : Real.exp ((t : ℝ) * ε ^ 2) ≤
          Real.exp (ε * ‖∑ i : Fin t, (X i (ω i) - ∑ a : α, (μ i a).toReal • X i a)‖) :=
        Real.exp_le_exp.mpr (by nlinarith)
      rw [← hdil_sum ω]
      exact hexp_le.trans (exp_mul_norm_le_re_trace_exp_hermitianDilation hd1 _ hε.le)
    · rw [zero_mul]
      refine mul_nonneg hprod_nn ?_
      have harg_herm :
          (ε • ∑ i : Fin t, (H i (ω i) - ∑ a : α, (μ i a).toReal • H i a)).IsHermitian := by
        rw [← hdil_sum ω, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
          (hermitianDilation_isHermitian _).eq]
      have hpos := harg_herm.posDef_exp.posSemidef.trace_nonneg
      exact (Complex.le_def.mp hpos).1
  have hdiv :
      (∑ ω : Fin t → α,
          (if ε < ‖((t : ℝ)⁻¹ • ∑ i : Fin t,
              (X i (ω i) - ∑ a : α, (μ i a).toReal • X i a))‖
            then ∏ i : Fin t, (μ i (ω i)).toReal else 0)) ≤
        ((d + d : ℕ) : ℝ) * Real.exp ((t : ℝ) * ε ^ 2 / 2) / Real.exp ((t : ℝ) * ε ^ 2) :=
    (le_div_iff₀ (Real.exp_pos _)).mpr (hmarkov.trans hmgf)
  have hhalf :
      ((d + d : ℕ) : ℝ) * Real.exp ((t : ℝ) * ε ^ 2 / 2) / Real.exp ((t : ℝ) * ε ^ 2) =
        2 * (d : ℝ) * Real.exp (-(1 / 2 : ℝ) * (t : ℝ) * ε ^ 2) := by
    rw [mul_div_assoc, ← Real.exp_sub]
    push_cast
    congr 1
    · ring
    · congr 1; ring
  rw [hhalf] at hdiv
  refine hdiv.trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  nlinarith [sq_nonneg ε]

/-- Uniform `BitString m` i.i.d. specialization of `matrix_chernoff_bound`: drawing `t ≥ 1`
independent uniform samples from `BitString m` gives a `d`-dimensional
`(2 d * exp (-(3 / 8) * t * ε ^ 2), ε)` matrix sampler using `t * m` random bits. -/
theorem matrix_chernoff_uniform_sampler {d m t : ℕ} (ht : 1 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ samp : BitString (t * m) → Fin t → BitString m,
      IsMatrixSampler d samp (2 * (d : ℝ) * Real.exp (-(3 / 8 : ℝ) * (t : ℝ) * ε ^ 2)) ε := by
  let splitBits : BitString (t * m) ≃ (Fin t → BitString m) :=
    { toFun := fun x i j => x (finProdFinEquiv (i, j))
      invFun := fun z k => z (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      left_inv := fun x => by funext k; exact congrArg x (finProdFinEquiv.apply_symm_apply k)
      right_inv := fun z => by funext i j; simp }
  refine ⟨splitBits, fun f hf => ?_⟩
  rw [one_sub_le_uniformProb_iff, uniformProb_eq_card_div]
  have hbound := matrix_chernoff_bound (d := d) (t := t) ht
    (fun _ => PMF.uniformOfFintype (BitString m)) (fun _ => f) (fun _ => hf) hε
  have hmean_eq :
      ∑ a : BitString m, ((PMF.uniformOfFintype (BitString m) a).toReal) • f a =
        expectUniformMatrix f := by
    rw [expectUniformMatrix_eq_smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [PMF.uniformOfFintype_apply]
  have havg_eq (ω : Fin t → BitString m) :
      ((t : ℝ)⁻¹ • ∑ i : Fin t, (f (ω i) - expectUniformMatrix f)) =
        avgMatrix (fun i => f (ω i)) - expectUniformMatrix f := by
    have ht_ne : (t : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ ht_ne, one_smul]
    rfl
  have hcard_eq :
      (#(univ.filter fun x : BitString (t * m) =>
          x ∈ {x | ‖avgMatrix (fun i => f (splitBits x i)) - expectUniformMatrix f‖ ≤ ε}ᶜ) : ℝ) /
          (2 : ℝ) ^ (t * m) =
        ∑ ω : Fin t → BitString m,
          (if ε < ‖((t : ℝ)⁻¹ • ∑ i : Fin t,
              (f (ω i) - ∑ a : BitString m,
                ((PMF.uniformOfFintype (BitString m) a).toReal) • f a))‖
            then ∏ _i : Fin t, (PMF.uniformOfFintype (BitString m) (ω _i)).toReal else 0) := by
    have hprod_val (ω : Fin t → BitString m) :
        ∏ _i : Fin t, (PMF.uniformOfFintype (BitString m) (ω _i)).toReal =
          ((2 : ℝ) ^ (t * m))⁻¹ := by
      simp [PMF.uniformOfFintype_apply, pow_mul, mul_comm t m]
    simp_rw [hprod_val, hmean_eq, havg_eq]
    rw [← Equiv.sum_comp splitBits]
    rw [div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  rw [hcard_eq]
  exact hbound

/-! ### Non-Explicit Matrix Sampler (`lem:non_explicit_reduction`, `prop:non_explicit`) -/

/-- One-sided scalar Hoeffding inequality for `k` i.i.d. draws from a finite set `α` with bad
fraction `p ≤ δ`: `Pr[#{j | bad (S j)} > 2 δ k] ≤ exp (-2 δ² k)`. -/
private lemma bernoulli_hoeffding_tail {α : Type*} [Fintype α] [Nonempty α]
    (bad : α → Prop) [DecidablePred bad] {δ : ℝ} (hδ : 0 < δ)
    (hp : (#(univ.filter bad) : ℝ) / (Fintype.card α : ℝ) ≤ δ) (k : ℕ) :
    (#(univ.filter fun S : Fin k → α =>
        2 * δ * (k : ℝ) < (#(univ.filter fun j : Fin k => bad (S j)) : ℝ)) : ℝ) /
        ((Fintype.card α : ℝ) ^ k) ≤
      Real.exp (-(2 * δ ^ 2 * (k : ℝ))) := by
  let M : ℕ := Fintype.card α
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  let p : ℝ := (#(univ.filter bad) : ℝ) / (M : ℝ)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one hMpos).mpr (by exact_mod_cast Finset.card_le_univ _)
  let ind : α → ℝ := fun x => if bad x then 1 else 0
  set θ : ℝ := 4 * δ
  have hθ_pos : 0 < θ := by positivity
  -- Single-step MGF: `(∑ x, exp (θ * (ind x - p))) / M ≤ exp (θ ^ 2 / 8)`.
  have hmgf1 : (∑ x : α, Real.exp (θ * (ind x - p))) / (M : ℝ) ≤ Real.exp (θ ^ 2 / 8) := by
    have hsum : ∑ x : α, Real.exp (θ * (ind x - p)) =
        (#(univ.filter bad) : ℝ) * Real.exp (θ * (1 - p)) +
          ((M : ℝ) - (#(univ.filter bad) : ℝ)) * Real.exp (-(θ * p)) := by
      have hsplit : ∑ x : α, Real.exp (θ * (ind x - p)) =
          (∑ x ∈ univ.filter bad, Real.exp (θ * (1 - p))) +
          (∑ x ∈ univ.filter (fun x => ¬ bad x), Real.exp (-(θ * p))) := by
        rw [← Finset.sum_filter_add_sum_filter_not univ bad]
        congr 1
        · refine Finset.sum_congr rfl fun x hx => ?_
          simp [ind, (mem_filter.mp hx).2]
        · refine Finset.sum_congr rfl fun x hx => ?_
          simp [ind, (mem_filter.mp hx).2]
      rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      congr 2
      have hcomp := Finset.card_filter_add_card_filter_not (s := (univ : Finset α)) bad
      rw [Finset.card_univ] at hcomp
      have hcast : (#(univ.filter bad) : ℝ) + (#(univ.filter fun x => ¬ bad x) : ℝ) = (M : ℝ) := by
        exact_mod_cast hcomp
      linarith
    rw [hsum, add_div, mul_div_right_comm, mul_div_right_comm, sub_div, div_self hMpos.ne']
    change p * Real.exp (θ * (1 - p)) + (1 - p) * Real.exp (-(θ * p)) ≤ Real.exp (θ ^ 2 / 8)
    have hch := hoeffding_cosh_sinh_le (u := 2 * p - 1) (by linarith) (by linarith) (θ / 2)
    have hL : Real.cosh (θ / 2) + (2 * p - 1) * Real.sinh (θ / 2) =
        (p * Real.exp (θ * (1 - p)) + (1 - p) * Real.exp (-(θ * p))) *
          Real.exp ((θ / 2) * (2 * p - 1)) := by
      rw [Real.cosh_eq, Real.sinh_eq]
      have h1 : Real.exp (θ * (1 - p)) * Real.exp (θ / 2 * (2 * p - 1)) = Real.exp (θ / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-(θ * p)) * Real.exp (θ / 2 * (2 * p - 1)) = Real.exp (-(θ / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [add_mul, mul_assoc, h1, mul_assoc, h2]; ring
    have hR : Real.exp (θ / 2 * (2 * p - 1) + (θ / 2) ^ 2 / 2) =
        Real.exp (θ ^ 2 / 8) * Real.exp (θ / 2 * (2 * p - 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hL, hR] at hch
    exact le_of_mul_le_mul_right hch (Real.exp_pos _)
  -- Product MGF over `k` independent coordinates.
  have hprod_mgf :
      (∑ S : Fin k → α, Real.exp (θ * ∑ j : Fin k, (ind (S j) - p))) / (M : ℝ) ^ k ≤
        Real.exp ((k : ℝ) * θ ^ 2 / 8) := by
    have hexp (S : Fin k → α) :
        Real.exp (θ * ∑ j : Fin k, (ind (S j) - p)) =
          ∏ j : Fin k, Real.exp (θ * (ind (S j) - p)) := by
      rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hexp]
    rw [← Fintype.prod_sum (fun (_ : Fin k) (x : α) => Real.exp (θ * (ind x - p))),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← div_pow]
    calc ((∑ x : α, Real.exp (θ * (ind x - p))) / (M : ℝ)) ^ k
        ≤ (Real.exp (θ ^ 2 / 8)) ^ k := pow_le_pow_left₀ (by positivity) hmgf1 k
      _ = Real.exp ((k : ℝ) * θ ^ 2 / 8) := by rw [← Real.exp_nat_mul]; congr 1; ring
  -- Markov's inequality on `∑ (ind (S j) - p) > δ * k`.
  have hmarkov :
      (#(univ.filter fun S : Fin k → α =>
          2 * δ * (k : ℝ) < (#(univ.filter fun j : Fin k => bad (S j)) : ℝ)) : ℝ) *
        Real.exp (θ * δ * (k : ℝ)) ≤
      ∑ S : Fin k → α, Real.exp (θ * ∑ j : Fin k, (ind (S j) - p)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun S hS => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun _ _ _ => (Real.exp_pos _).le)
    have hgt : 2 * δ * (k : ℝ) < (#(univ.filter fun j : Fin k => bad (S j)) : ℝ) :=
      (mem_filter.mp hS).2
    have hsum_ind : ∑ j : Fin k, (ind (S j) - p) =
        (#(univ.filter fun j : Fin k => bad (S j)) : ℝ) - p * (k : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_comm (k : ℝ) p]
      congr 1
      simp only [ind, Finset.sum_boole]
    have hdiff_gt : δ * (k : ℝ) < ∑ j : Fin k, (ind (S j) - p) := by
      rw [hsum_ind]
      have hpk : p * (k : ℝ) ≤ δ * (k : ℝ) := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg k)
      linarith
    exact Real.exp_le_exp.mpr
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdiff_gt.le hθ_pos.le)
  have hdiv :
      (#(univ.filter fun S : Fin k → α =>
          2 * δ * (k : ℝ) < (#(univ.filter fun j : Fin k => bad (S j)) : ℝ)) : ℝ) / (M : ℝ) ^ k ≤
        Real.exp ((k : ℝ) * θ ^ 2 / 8) / Real.exp (θ * δ * (k : ℝ)) := by
    rw [le_div_iff₀ (Real.exp_pos _), div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right hmarkov (by positivity)).trans hprod_mgf
  refine hdiv.trans_eq ?_
  rw [← Real.exp_sub]; congr 1; dsimp only [θ]; ring

/-- **Non-Explicit Seed Reduction (`lem:non_explicit_reduction`)**: any `d`-dimensional `(δ, ε)`
matrix sampler for domain `BitString m` using `t` samples yields a `d`-dimensional `(2 δ, 3 ε)`
matrix sampler for `BitString m` with the same `t` samples using at most
`m + 2 * log₂(1 / δ) + 2 * log₂ d + log₂ (max 2 (log₂ (d / ε))) + 3` random bits
(and `≤ m + 2 * log₂(1 / δ) + 2 * log₂ d + log₂ (log₂ (d / ε)) + 1` whenever `4 ≤ d / ε`). -/
theorem non_explicit_reduction {d m n₀ t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) (hε1 : ε < 1)
    {samp : BitString n₀ → Fin t → BitString m} (hsamp : IsMatrixSampler d samp δ ε) :
    ∃ (n : ℕ) (samp' : BitString n → Fin t → BitString m),
      (n : ℝ) ≤ (m : ℝ) + 2 * Real.logb 2 (1 / δ) + 2 * Real.logb 2 (d : ℝ) +
        Real.logb 2 (max 2 (Real.logb 2 ((d : ℝ) / ε))) + 4 ∧
      IsMatrixSampler d samp' (2 * δ) (3 * ε) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hde_gt1 : 1 < (d : ℝ) / ε := by
    rw [one_lt_div hε]; exact lt_of_lt_of_le hε1 (by exact_mod_cast hd)
  -- If `1 / 2 ≤ δ`, then `1 - 2 δ ≤ 0`, so any `0`-bit sampler works trivially!
  by_cases hδ_half : (1 / 2 : ℝ) ≤ δ
  · refine ⟨0, fun _ _ _ => false, ?_, fun f _ => ?_⟩
    · have hlog_δ_nn : 0 ≤ Real.logb 2 (1 / δ) :=
        Real.logb_nonneg (by norm_num) ((one_le_div hδ).mpr hδ1.le)
      have hlog_d_nn : 0 ≤ Real.logb 2 (d : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hd)
      have hlog_max_nn : 0 ≤ Real.logb 2 (max 2 (Real.logb 2 ((d : ℝ) / ε))) :=
        Real.logb_nonneg (by norm_num) (by linarith [le_max_left 2 (Real.logb 2 ((d : ℝ) / ε))])
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    · exact le_trans (by linarith) ENNReal.toReal_nonneg
  push Not at hδ_half
  -- Square discretization grid on `[-1, 1] × [-1, 1]` with `N` bins per axis,
  -- `N = max 1 ⌈2 * √2 * d / ε⌉₊`. Half-bin width `1 / N ≤ ε / (2 √2 d)`, so entry error is
  -- `≤ √2 / N ≤ ε / (2 d)` and spectral norm error is `≤ d * (ε / (2 d)) = ε / 2`.
  -- Rounding `(1 - ε / 2) • f(x)` guarantees `‖g(x)‖ ≤ (1 - ε / 2) + ε / 2 = 1` AND
  -- `‖f(x) - g(x)‖ ≤ ε / 2 + ε / 2 = ε`!
  set N : ℕ := max 1 ⌈2 * Real.sqrt 2 * (d : ℝ) / ε⌉₊
  have hN1 : 1 ≤ N := le_max_left _ _
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_ge : 2 * Real.sqrt 2 * (d : ℝ) / ε ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hN_le : (N : ℝ) ≤ 8 * ((d : ℝ) / ε) := by
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      have : Real.sqrt 2 ^ 2 ≤ (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt zero_le_two]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hceil : (⌈2 * Real.sqrt 2 * (d : ℝ) / ε⌉₊ : ℝ) ≤ 2 * Real.sqrt 2 * (d : ℝ) / ε + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hle1 : (1 : ℝ) ≤ 8 * ((d : ℝ) / ε) := by linarith
    dsimp only [N]; rw [Nat.cast_max, Nat.cast_one]
    refine max_le hle1 ?_
    have h1 : 2 * Real.sqrt 2 * (d : ℝ) / ε ≤ 4 * ((d : ℝ) / ε) := by
      have hrew : 2 * Real.sqrt 2 * (d : ℝ) / ε = (2 * Real.sqrt 2) * ((d : ℝ) / ε) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  let coord : Fin N → ℝ := fun a => -1 + (2 * (a : ℝ) + 1) / (N : ℝ)
  let gridPt : Fin N × Fin N → ℂ := fun p => ⟨coord p.1, coord p.2⟩
  have hround_real (r : ℝ) (hr1 : -1 ≤ r) (hr2 : r ≤ 1) :
      ∃ a : Fin N, |r - coord a| ≤ 1 / (N : ℝ) := by
    let idx : ℕ := min (N - 1) ⌊(N : ℝ) * (r + 1) / 2⌋₊
    have hidx : idx < N := by omega
    refine ⟨⟨idx, hidx⟩, ?_⟩
    have hu_nn : 0 ≤ (N : ℝ) * (r + 1) / 2 := by nlinarith
    have hu_le : (N : ℝ) * (r + 1) / 2 ≤ (N : ℝ) := by nlinarith
    dsimp only [coord, idx]
    by_cases hfl : ⌊(N : ℝ) * (r + 1) / 2⌋₊ ≤ N - 1
    · rw [Nat.min_eq_right hfl]
      have h1 : (⌊(N : ℝ) * (r + 1) / 2⌋₊ : ℝ) ≤ (N : ℝ) * (r + 1) / 2 := Nat.floor_le hu_nn
      have h2 : (N : ℝ) * (r + 1) / 2 < (⌊(N : ℝ) * (r + 1) / 2⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      rw [abs_le]
      constructor
      · have h3 : (2 * (⌊(N : ℝ) * (r + 1) / 2⌋₊ : ℝ) + 1 - 1) / (N : ℝ) ≤ r + 1 :=
          (div_le_iff₀ hNpos).mpr (by linarith)
        have hrew : (2 * (⌊(N : ℝ) * (r + 1) / 2⌋₊ : ℝ) + 1 - 1) / (N : ℝ) =
            (2 * (⌊(N : ℝ) * (r + 1) / 2⌋₊ : ℝ) + 1) / (N : ℝ) - 1 / (N : ℝ) := by ring
        linarith
      · have h3 : r + 1 ≤ (2 * (⌊(N : ℝ) * (r + 1) / 2⌋₊ : ℝ) + 1 + 1) / (N : ℝ) :=
          (le_div_iff₀ hNpos).mpr (by linarith)
        have hrew : (2 * (⌊(N : ℝ) * (r + 1) / 2⌋₊ : ℝ) + 1 + 1) / (N : ℝ) =
            (2 * (⌊(N : ℝ) * (r + 1) / 2⌋₊ : ℝ) + 1) / (N : ℝ) + 1 / (N : ℝ) := by ring
        linarith
    · push Not at hfl
      rw [Nat.min_eq_left (by omega : N - 1 ≤ ⌊(N : ℝ) * (r + 1) / 2⌋₊)]
      have hfl_ge : (N : ℝ) ≤ (⌊(N : ℝ) * (r + 1) / 2⌋₊ : ℝ) := by exact_mod_cast (by omega : N ≤ _)
      have hr_eq : r = 1 := by
        have := Nat.floor_le hu_nn
        nlinarith
      rw [hr_eq]
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub hN1, Nat.cast_one]
      rw [hcast]
      have heq : 1 - (-1 + (2 * ((N : ℝ) - 1) + 1) / (N : ℝ)) = 1 / (N : ℝ) := by
        field_simp [hNpos.ne']; ring
      rw [heq, abs_of_pos (by positivity)]
  let matOfGrid (g : BitString m → Fin d → Fin d → Fin N × Fin N) :
      BitString m → Matrix (Fin d) (Fin d) ℂ :=
    fun x i j => gridPt (g x i j)
  let F : Finset (BitString m → Fin d → Fin d → Fin N × Fin N) :=
    univ.filter fun g => ∀ x : BitString m, ‖matOfGrid g x‖ ≤ 1
  have hcard_F : (#F : ℝ) ≤ ((N : ℝ) ^ 2) ^ (2 ^ m * d ^ 2) := by
    have h1 : #F ≤ Fintype.card (BitString m → Fin d → Fin d → Fin N × Fin N) :=
      Finset.card_le_univ F
    have h2 : Fintype.card (BitString m → Fin d → Fin d → Fin N × Fin N) =
        (N ^ 2) ^ (2 ^ m * d ^ 2) := by
      simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      rw [← sq N, ← pow_mul (N ^ 2), ← pow_mul (N ^ 2)]
      congr 1; ring
    rw [h2] at h1
    exact_mod_cast h1
  have hlog_N : Real.logb 2 ((N : ℝ) ^ 2) ≤ 2 * Real.logb 2 ((d : ℝ) / ε) + 6 := by
    rw [Real.logb_pow]
    have h1 : Real.logb 2 (N : ℝ) ≤ Real.logb 2 (8 * ((d : ℝ) / ε)) :=
      Real.logb_le_logb_of_le (by norm_num) hNpos hN_le
    rw [Real.logb_mul (by norm_num) (by positivity),
      show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at h1
    push_cast at h1 ⊢
    linarith
  set req : ℝ := ((2 : ℝ) ^ m * (d : ℝ) ^ 2 * (2 * Real.logb 2 ((d : ℝ) / ε) + 6) + 1) /
      (2 * δ ^ 2)
  have hlog_de_pos : 0 < Real.logb 2 ((d : ℝ) / ε) := Real.logb_pos (by norm_num) hde_gt1
  have hreq_pos : 0 < req := by positivity
  set n : ℕ := Nat.clog 2 (⌊req⌋₊ + 1)
  set k : ℕ := 2 ^ n
  have hk_gt_req : req < (k : ℝ) := by
    have h1 : req < ((⌊req⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one req
    have h2 : ⌊req⌋₊ + 1 ≤ k := Nat.le_pow_clog (by omega) _
    exact lt_of_lt_of_le h1 (by exact_mod_cast h2)
  have hk1 : 1 ≤ k := Nat.one_le_two_pow
  have hn_le :
      (n : ℝ) ≤ (m : ℝ) + 2 * Real.logb 2 (1 / δ) + 2 * Real.logb 2 (d : ℝ) +
        Real.logb 2 (max 2 (Real.logb 2 ((d : ℝ) / ε))) + 4 := by
    have hk_le : (k : ℝ) ≤ 2 * (req + 1) := by
      by_cases hle1 : ⌊req⌋₊ + 1 ≤ 1
      · have hn0 : n = 0 := by
          have : ⌊req⌋₊ + 1 = 1 := by omega
          simp [n, this]
        dsimp only [k]; rw [hn0]; norm_num; linarith
      · push Not at hle1
        have hlt : 2 ^ (n - 1) < ⌊req⌋₊ + 1 := Nat.pow_pred_clog_lt_self 2 hle1
        have hn_pos : 1 ≤ n := by
          by_contra h0
          have hn0 : n = 0 := by omega
          have hle := Nat.le_pow_clog (by omega : 1 < 2) (⌊req⌋₊ + 1)
          change ⌊req⌋₊ + 1 ≤ 2 ^ n at hle
          rw [hn0] at hle; omega
        have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn_pos]
        have hfl : (⌊req⌋₊ : ℝ) ≤ req := Nat.floor_le hreq_pos.le
        have hnat : k ≤ 2 * (⌊req⌋₊ + 1) := by dsimp only [k]; rw [hpow]; omega
        have hreal : (k : ℝ) ≤ 2 * ((⌊req⌋₊ : ℝ) + 1) := by exact_mod_cast hnat
        linarith
    set L : ℝ := max 2 (Real.logb 2 ((d : ℝ) / ε))
    have hL2 : 2 ≤ L := le_max_left _ _
    have hL_ge : Real.logb 2 ((d : ℝ) / ε) ≤ L := le_max_right _ _
    have hδ_le : (1 : ℝ) ≤ (2 : ℝ) ^ m * (d : ℝ) ^ 2 * L := by
      have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
      have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hd)
      have hprod : (1 : ℝ) ≤ (2 : ℝ) ^ m * (d : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le h2m hd2
      nlinarith only [hprod, hL2]
    have hreq1_le : 2 * (req + 1) ≤ 16 * ((2 : ℝ) ^ m * (1 / δ) ^ 2 * (d : ℝ) ^ 2 * L) := by
      have hnum : (2 : ℝ) ^ m * (d : ℝ) ^ 2 * (2 * Real.logb 2 ((d : ℝ) / ε) + 6) + 1 ≤
          6 * ((2 : ℝ) ^ m * (d : ℝ) ^ 2 * L) := by
        have h26 : 2 * Real.logb 2 ((d : ℝ) / ε) + 6 ≤ 5 * L := by linarith
        have hmul := mul_le_mul_of_nonneg_left h26 (show 0 ≤
          (2 : ℝ) ^ m * (d : ℝ) ^ 2 by positivity)
        linarith
      have hreq_bd : req ≤ 3 * ((2 : ℝ) ^ m * (1 / δ) ^ 2 * (d : ℝ) ^ 2 * L) := by
        dsimp only [req]
        calc ((2 : ℝ) ^ m * (d : ℝ) ^ 2 * (2 * Real.logb 2 ((d : ℝ) / ε) + 6) + 1) / (2 * δ ^ 2)
            ≤ (6 * ((2 : ℝ) ^ m * (d : ℝ) ^ 2 * L)) / (2 * δ ^ 2) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = 3 * ((2 : ℝ) ^ m * (1 / δ) ^ 2 * (d : ℝ) ^ 2 * L) := by ring
      have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ m * (1 / δ) ^ 2 * (d : ℝ) ^ 2 * L := by
        have h1δ : (1 : ℝ) ≤ (1 / δ) ^ 2 := one_le_pow₀ ((one_le_div hδ).mpr hδ1.le)
        nlinarith
      linarith
    have hk_pow : (2 : ℝ) ^ n ≤ 16 * ((2 : ℝ) ^ m * (1 / δ) ^ 2 * (d : ℝ) ^ 2 * L) := by
      have hcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl
      rw [← hcast]; exact hk_le.trans hreq1_le
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ n) hk_pow
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Real.logb_mul (by norm_num) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Real.logb_pow, Real.logb_pow] at hlog
    have h16 : Real.logb 2 (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
    rw [h16] at hlog
    push_cast at hlog
    linarith
  let badSeed (g : BitString m → Fin d → Fin d → Fin N × Fin N) (x : BitString n₀) : Prop :=
    ε < ‖avgMatrix (fun i => matOfGrid g (samp x i)) - expectUniformMatrix (matOfGrid g)‖
  let badTuple (g : BitString m → Fin d → Fin d → Fin N × Fin N)
      (S : Fin k → BitString n₀) : Prop :=
    2 * δ * (k : ℝ) < (#(univ.filter fun j : Fin k => badSeed g (S j)) : ℝ)
  have hprob_g (g : BitString m → Fin d → Fin d → Fin N × Fin N) (hg : g ∈ F) :
      (#(univ.filter fun S : Fin k → BitString n₀ => badTuple g S) : ℝ) /
          ((Fintype.card (BitString n₀) : ℝ) ^ k) ≤
        Real.exp (-(2 * δ ^ 2 * (k : ℝ))) := by
    have hgs := hsamp (matOfGrid g) (mem_filter.mp hg).2
    rw [one_sub_le_uniformProb_iff, uniformProb_eq_card_div] at hgs
    have hp : (#(univ.filter (badSeed g)) : ℝ) / (Fintype.card (BitString n₀) : ℝ) ≤ δ := by
      rw [BitString.card]; push_cast
      convert hgs using 2
      congr 2; ext x; simp [badSeed]
    exact bernoulli_hoeffding_tail (badSeed g) hδ hp k
  have hprod_lt_one : (#F : ℝ) * Real.exp (-(2 * δ ^ 2 * (k : ℝ))) < 1 := by
    by_cases hF0 : #F = 0
    · simp [hF0]
    have hF_pos : (0 : ℝ) < (#F : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hF0
    have hln_F : Real.log (#F : ℝ) < 2 * δ ^ 2 * (k : ℝ) := by
      have hlog_le : Real.log (#F : ℝ) ≤
          (2 : ℝ) ^ m * (d : ℝ) ^ 2 * (2 * Real.logb 2 ((d : ℝ) / ε) + 6) := by
        have h1 := Real.log_le_log hF_pos hcard_F
        rw [Real.log_pow] at h1
        have hln2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have hlogN_le : Real.log ((N : ℝ) ^ 2) ≤ Real.logb 2 ((N : ℝ) ^ 2) := by
          rw [Real.logb]
          have hlnN_nn : 0 ≤ Real.log ((N : ℝ) ^ 2) :=
            Real.log_nonneg (one_le_pow₀ (by exact_mod_cast hN1))
          exact (le_div_iff₀ (Real.log_pos one_lt_two)).mpr
            (mul_le_of_le_one_right hlnN_nn hln2_le)
        have hcast : ((2 ^ m * d ^ 2 : ℕ) : ℝ) = (2 : ℝ) ^ m * (d : ℝ) ^ 2 := by push_cast; rfl
        rw [hcast] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (hlogN_le.trans hlog_N) (by positivity))
      have hk_mul : (2 : ℝ) ^ m * (d : ℝ) ^ 2 * (2 * Real.logb 2 ((d : ℝ) / ε) + 6) + 1 <
          2 * δ ^ 2 * (k : ℝ) := by
        have := (div_lt_iff₀ (show 0 < 2 * δ ^ 2 by positivity)).mp hk_gt_req
        linarith
      linarith
    have hexp_lt : (#F : ℝ) < Real.exp (2 * δ ^ 2 * (k : ℝ)) := by
      rw [← Real.exp_log hF_pos]; exact Real.exp_lt_exp.mpr hln_F
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact hexp_lt
  have hexists : ∃ S : Fin k → BitString n₀, ∀ g ∈ F, ¬ badTuple g S := by
    by_contra hall
    push Not at hall
    have hsub : (univ : Finset (Fin k → BitString n₀)) ⊆
        F.biUnion fun g => univ.filter fun S => badTuple g S := by
      intro S _
      obtain ⟨g, hgF, hbad⟩ := hall S
      exact mem_biUnion.mpr ⟨g, hgF, mem_filter.mpr ⟨mem_univ S, hbad⟩⟩
    have hcard_le : (Fintype.card (BitString n₀) : ℝ) ^ k ≤
        ∑ g ∈ F, (#(univ.filter fun S : Fin k → BitString n₀ => badTuple g S) : ℝ) := by
      have h1 : Fintype.card (Fin k → BitString n₀) ≤
          ∑ g ∈ F, #(univ.filter fun S : Fin k → BitString n₀ => badTuple g S) :=
        ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans_eq rfl
      rw [Fintype.card_fun, Fintype.card_fin] at h1
      exact_mod_cast h1
    have hden_pos : (0 : ℝ) < (Fintype.card (BitString n₀) : ℝ) ^ k := by
      have : 0 < Fintype.card (BitString n₀) := Fintype.card_pos
      positivity
    have h1_le : (1 : ℝ) ≤ (#F : ℝ) * Real.exp (-(2 * δ ^ 2 * (k : ℝ))) := by
      calc (1 : ℝ) = ((Fintype.card (BitString n₀) : ℝ) ^ k) /
              ((Fintype.card (BitString n₀) : ℝ) ^ k) := (div_self hden_pos.ne').symm
        _ ≤ (∑ g ∈ F, (#(univ.filter fun S : Fin k → BitString n₀ => badTuple g S) : ℝ)) /
              ((Fintype.card (BitString n₀) : ℝ) ^ k) :=
            div_le_div_of_nonneg_right hcard_le hden_pos.le
        _ = ∑ g ∈ F, (#(univ.filter fun S : Fin k → BitString n₀ => badTuple g S) : ℝ) /
              ((Fintype.card (BitString n₀) : ℝ) ^ k) := Finset.sum_div _ _ _
        _ ≤ ∑ _g ∈ F, Real.exp (-(2 * δ ^ 2 * (k : ℝ))) :=
            Finset.sum_le_sum fun g hg => hprob_g g hg
        _ = (#F : ℝ) * Real.exp (-(2 * δ ^ 2 * (k : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  obtain ⟨S, hS⟩ := hexists
  let enc : BitString n ≃ Fin k := BitString.equivFin n
  let samp' : BitString n → Fin t → BitString m := fun x => samp (S (enc x))
  refine ⟨n, samp', hn_le, ?_⟩
  intro f hf
  -- Shrink `f₁ x := (1 - ε / 2) • f x` and round each entry onto `gridPt`.
  let f₁ : BitString m → Matrix (Fin d) (Fin d) ℂ := fun x => (1 - ε / 2) • f x
  have hf₁_norm (x : BitString m) : ‖f₁ x‖ ≤ 1 - ε / 2 := by
    dsimp only [f₁]
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_right (by linarith) (hf x)
  have hf_sub_f₁ (x : BitString m) : ‖f x - f₁ x‖ ≤ ε / 2 := by
    have hrew : f x - f₁ x = (ε / 2) • f x := by
      dsimp only [f₁]; rw [sub_smul, one_smul, sub_sub_cancel]
    rw [hrew, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (hf x)
  have hround_entry (x : BitString m) (i j : Fin d) :
      ∃ p : Fin N × Fin N, ‖f₁ x i j - gridPt p‖ ≤ ε / (2 * (d : ℝ)) := by
    have hent : ‖f₁ x i j‖ ≤ 1 :=
      (norm_entry_le_l2_opNorm (f₁ x) i j).trans ((hf₁_norm x).trans (by linarith))
    have hre_bd : -1 ≤ (f₁ x i j).re ∧ (f₁ x i j).re ≤ 1 :=
      abs_le.mp ((Complex.abs_re_le_norm _).trans hent)
    have him_bd : -1 ≤ (f₁ x i j).im ∧ (f₁ x i j).im ≤ 1 :=
      abs_le.mp ((Complex.abs_im_le_norm _).trans hent)
    obtain ⟨a, ha⟩ := hround_real (f₁ x i j).re hre_bd.1 hre_bd.2
    obtain ⟨b, hb⟩ := hround_real (f₁ x i j).im him_bd.1 him_bd.2
    refine ⟨(a, b), ?_⟩
    have hsq : ‖f₁ x i j - gridPt (a, b)‖ ^ 2 ≤ 2 / (N : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (f₁ x i j - gridPt (a, b)).re ^ 2 ≤ (1 / (N : ℝ)) ^ 2 := by
        simpa [gridPt, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
      have him : (f₁ x i j - gridPt (a, b)).im ^ 2 ≤ (1 / (N : ℝ)) ^ 2 := by
        simpa [gridPt, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
      have hrew : (1 / (N : ℝ)) ^ 2 + (1 / (N : ℝ)) ^ 2 = 2 / (N : ℝ) ^ 2 := by ring
      nlinarith only [hre, him, hrew]
    have hnorm_le : ‖f₁ x i j - gridPt (a, b)‖ ≤ Real.sqrt 2 / (N : ℝ) := by
      have hsq2 : ‖f₁ x i j - gridPt (a, b)‖ ^ 2 ≤ (Real.sqrt 2 / (N : ℝ)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt zero_le_two]; exact hsq
      nlinarith only [hsq2, norm_nonneg (f₁ x i j - gridPt (a, b)),
        show 0 ≤ Real.sqrt 2 / (N : ℝ) by positivity]
    refine hnorm_le.trans ?_
    rw [div_le_div_iff₀ hNpos (by positivity)]
    have h1 := (div_le_iff₀ hε).mp hN_ge
    nlinarith only [h1, hd_pos, hε, hNpos]
  let g : BitString m → Fin d → Fin d → Fin N × Fin N :=
    fun x i j => Classical.choose (hround_entry x i j)
  have hf₁_sub_g (x : BitString m) : ‖f₁ x - matOfGrid g x‖ ≤ ε / 2 := by
    have hent (i j : Fin d) : ‖(f₁ x - matOfGrid g x) i j‖ ≤ ε / (2 * (d : ℝ)) :=
      Classical.choose_spec (hround_entry x i j)
    have hbd := (norm_bound_complex (f₁ x - matOfGrid g x) hent (by positivity)).2
    refine hbd.trans_eq ?_
    field_simp [hd_pos.ne']
  have hg_mem : g ∈ F := by
    simp only [F, mem_filter, mem_univ, true_and]
    intro x
    have hrew : matOfGrid g x = f₁ x - (f₁ x - matOfGrid g x) := by abel
    rw [hrew]
    calc ‖f₁ x - (f₁ x - matOfGrid g x)‖ ≤ ‖f₁ x‖ + ‖f₁ x - matOfGrid g x‖ := norm_sub_le _ _
      _ ≤ (1 - ε / 2) + ε / 2 := add_le_add (hf₁_norm x) (hf₁_sub_g x)
      _ = 1 := by ring
  have hf_sub_g (x : BitString m) : ‖f x - matOfGrid g x‖ ≤ ε := by
    have hrew : f x - matOfGrid g x = (f x - f₁ x) + (f₁ x - matOfGrid g x) := by abel
    rw [hrew]
    calc ‖(f x - f₁ x) + (f₁ x - matOfGrid g x)‖ ≤ ‖f x - f₁ x‖ + ‖f₁ x - matOfGrid g x‖ :=
          norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (hf_sub_f₁ x) (hf₁_sub_g x)
      _ = ε := add_halves ε
  have havg_diff (x : BitString n) :
      ‖avgMatrix (fun i => f (samp' x i)) - avgMatrix (fun i => matOfGrid g (samp' x i))‖ ≤ ε := by
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have hrew : avgMatrix (fun i => f (samp' x i)) - avgMatrix (fun i => matOfGrid g (samp' x i)) =
        (t : ℝ)⁻¹ • ∑ i : Fin t, (f (samp' x i) - matOfGrid g (samp' x i)) := by
      rw [avgMatrix_eq_smul_sum, avgMatrix_eq_smul_sum, ← smul_sub, ← Finset.sum_sub_distrib]
    rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    calc (t : ℝ)⁻¹ * ‖∑ i : Fin t, (f (samp' x i) - matOfGrid g (samp' x i))‖
        ≤ (t : ℝ)⁻¹ * ∑ i : Fin t, ‖f (samp' x i) - matOfGrid g (samp' x i)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr ht_pos.le)
      _ ≤ (t : ℝ)⁻¹ * ∑ _i : Fin t, ε :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hf_sub_g _)
            (inv_nonneg.mpr ht_pos.le)
      _ = ε := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ ht_pos.ne']
  have hexp_diff : ‖expectUniformMatrix f - expectUniformMatrix (matOfGrid g)‖ ≤ ε := by
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hrew : expectUniformMatrix f - expectUniformMatrix (matOfGrid g) =
        ((2 : ℝ) ^ m)⁻¹ • ∑ x : BitString m, (f x - matOfGrid g x) := by
      rw [expectUniformMatrix_eq_smul_sum, expectUniformMatrix_eq_smul_sum,
        ← smul_sub, ← Finset.sum_sub_distrib]
    rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2m_pos.le)]
    calc ((2 : ℝ) ^ m)⁻¹ * ‖∑ x : BitString m, (f x - matOfGrid g x)‖
        ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ x : BitString m, ‖f x - matOfGrid g x‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr h2m_pos.le)
      _ ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ _x : BitString m, ε :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hf_sub_g x)
            (inv_nonneg.mpr h2m_pos.le)
      _ = ε := by
          rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul]
          push_cast; rw [inv_mul_cancel_left₀ h2m_pos.ne']
  -- Compare bad seeds of `samp'` for `f` against `badSeed g (S (enc x))`.
  rw [one_sub_le_uniformProb_iff, uniformProb_eq_card_div]
  have hbad_le :
      #(univ.filter fun x : BitString n =>
          x ∈ {x | ‖avgMatrix (fun i => f (samp' x i)) - expectUniformMatrix f‖ ≤ 3 * ε}ᶜ) ≤
        #(univ.filter fun j : Fin k => badSeed g (S j)) := by
    refine Finset.card_le_card_of_injOn (fun x => enc x) (fun x hx => ?_)
      (fun _ _ _ _ h => enc.injective h)
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, Set.mem_compl_iff,
      Set.mem_ofPred_eq, not_le, badSeed] at hx ⊢
    have htri :
        ‖avgMatrix (fun i => f (samp' x i)) - expectUniformMatrix f‖ ≤
          ‖avgMatrix (fun i => f (samp' x i)) - avgMatrix (fun i => matOfGrid g (samp' x i))‖ +
          ‖avgMatrix (fun i => matOfGrid g (samp' x i)) - expectUniformMatrix (matOfGrid g)‖ +
          ‖expectUniformMatrix (matOfGrid g) - expectUniformMatrix f‖ := by
      have h1 : avgMatrix (fun i => f (samp' x i)) - expectUniformMatrix f =
          (avgMatrix (fun i => f (samp' x i)) - avgMatrix (fun i => matOfGrid g (samp' x i))) +
          ((avgMatrix (fun i => matOfGrid g (samp' x i)) - expectUniformMatrix (matOfGrid g)) +
            (expectUniformMatrix (matOfGrid g) - expectUniformMatrix f)) := by abel
      rw [h1]
      have ha1 := norm_add_le
        (avgMatrix (fun i => f (samp' x i)) - avgMatrix (fun i => matOfGrid g (samp' x i)))
        ((avgMatrix (fun i => matOfGrid g (samp' x i)) - expectUniformMatrix (matOfGrid g)) +
          (expectUniformMatrix (matOfGrid g) - expectUniformMatrix f))
      have ha2 := norm_add_le
        (avgMatrix (fun i => matOfGrid g (samp' x i)) - expectUniformMatrix (matOfGrid g))
        (expectUniformMatrix (matOfGrid g) - expectUniformMatrix f)
      linarith only [ha1, ha2]
    rw [norm_sub_rev (expectUniformMatrix (matOfGrid g))] at htri
    dsimp only [samp'] at htri
    linarith [havg_diff x, hexp_diff]
  have hnot_bad : (#(univ.filter fun j : Fin k => badSeed g (S j)) : ℝ) ≤ 2 * δ * (k : ℝ) :=
    not_lt.mp (hS g hg_mem)
  rw [div_le_iff₀ (by positivity)]
  calc (#(univ.filter fun x : BitString n =>
          x ∈ {x | ‖avgMatrix (fun i => f (samp' x i)) - expectUniformMatrix f‖ ≤ 3 * ε}ᶜ) : ℝ)
      ≤ (#(univ.filter fun j : Fin k => badSeed g (S j)) : ℝ) := by exact_mod_cast hbad_le
    _ ≤ 2 * δ * (k : ℝ) := hnot_bad
    _ = 2 * δ * (2 : ℝ) ^ n := by push_cast [k]; rfl

/-- **Non-Explicit Matrix Sampler (`prop:non_explicit`)**: for all `d ≥ 1`, `m ≥ 1`,
`0 < δ < 1`, and `0 < ε < 1`, there exists a (non-explicit) `d`-dimensional `(δ, ε)` matrix
sampler for domain `BitString m` with `t ≤ (24 / ε²) * log₂ (4 d / δ) + 1` samples using
`n ≤ m + 2 * log₂(1 / δ) + 2 * log₂ d + log₂ (max 2 (log₂ (3 d / ε))) + 6` random bits. -/
theorem non_explicit_matrix_sampler {d m : ℕ} (hd : 1 ≤ d) {δ ε : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (n t : ℕ) (samp : BitString n → Fin t → BitString m),
      1 ≤ t ∧
      (t : ℝ) ≤ (24 / ε ^ 2) * Real.logb 2 (4 * (d : ℝ) / δ) + 1 ∧
      (n : ℝ) ≤ (m : ℝ) + 2 * Real.logb 2 (1 / δ) + 2 * Real.logb 2 (d : ℝ) +
        Real.logb 2 (max 2 (Real.logb 2 (3 * (d : ℝ) / ε))) + 6 ∧
      IsMatrixSampler d samp δ ε := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have harg_gt1 : 1 < 4 * (d : ℝ) / δ := by
    rw [one_lt_div hδ]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hlog_pos : 0 < Real.logb 2 (4 * (d : ℝ) / δ) := Real.logb_pos (by norm_num) harg_gt1
  set t : ℕ := max 1 ⌈(24 / ε ^ 2) * Real.logb 2 (4 * (d : ℝ) / δ)⌉₊
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht_ge : (24 / ε ^ 2) * Real.logb 2 (4 * (d : ℝ) / δ) ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have ht_le : (t : ℝ) ≤ (24 / ε ^ 2) * Real.logb 2 (4 * (d : ℝ) / δ) + 1 := by
    dsimp only [t]; rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith [show 0 < (24 / ε ^ 2) * Real.logb 2 (4 * (d : ℝ) / δ) by positivity])
      (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨samp0, hsamp0⟩ :=
    matrix_chernoff_uniform_sampler (d := d) (m := m) (t := t) ht1 (ε := ε / 3) (by positivity)
  have hδ_err : 2 * (d : ℝ) * Real.exp (-(3 / 8 : ℝ) * (t : ℝ) * (ε / 3) ^ 2) ≤ δ / 2 := by
    have hln_le : Real.log (4 * (d : ℝ) / δ) ≤ (3 / 8 : ℝ) * (t : ℝ) * (ε / 3) ^ 2 := by
      have hln2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have h1 : Real.log (4 * (d : ℝ) / δ) ≤ Real.logb 2 (4 * (d : ℝ) / δ) := by
        rw [Real.logb]
        exact (le_div_iff₀ (Real.log_pos one_lt_two)).mpr
          (mul_le_of_le_one_right (Real.log_nonneg harg_gt1.le) hln2_le)
      have h2 : Real.logb 2 (4 * (d : ℝ) / δ) ≤ (3 / 8 : ℝ) * (t : ℝ) * (ε / 3) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left ht_ge (show 0 ≤ ε ^ 2 / 24 by positivity)
        have hL : ε ^ 2 / 24 * ((24 / ε ^ 2) * Real.logb 2 (4 * (d : ℝ) / δ)) =
            Real.logb 2 (4 * (d : ℝ) / δ) := by field_simp [hε.ne']
        have hR : ε ^ 2 / 24 * (t : ℝ) = (3 / 8 : ℝ) * (t : ℝ) * (ε / 3) ^ 2 := by ring
        linarith
      exact h1.trans h2
    have hexp_le : Real.exp (-(3 / 8 : ℝ) * (t : ℝ) * (ε / 3) ^ 2) ≤ (4 * (d : ℝ) / δ)⁻¹ := by
      rw [show -(3 / 8 : ℝ) * (t : ℝ) * (ε / 3) ^ 2 =
        -((3 / 8 : ℝ) * (t : ℝ) * (ε / 3) ^ 2) by ring,
        Real.exp_neg, ← Real.exp_log (by positivity : 0 < 4 * (d : ℝ) / δ)]
      exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hln_le)
    calc 2 * (d : ℝ) * Real.exp (-(3 / 8 : ℝ) * (t : ℝ) * (ε / 3) ^ 2)
        ≤ 2 * (d : ℝ) * (4 * (d : ℝ) / δ)⁻¹ := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = δ / 2 := by field_simp [hd_pos.ne', hδ.ne']; ring
  have hsamp0' : IsMatrixSampler d samp0 (δ / 2) (ε / 3) := fun f hf => by
    have h := hsamp0 f hf
    linarith
  obtain ⟨n, samp, hn_le, hsamp⟩ := non_explicit_reduction hd ht1 (δ := δ / 2) (ε := ε / 3)
    (by positivity) (by linarith) (by positivity) (by linarith) hsamp0'
  refine ⟨n, t, samp, ht1, ht_le, ?_, ?_⟩
  · have hlog_half : Real.logb 2 (1 / (δ / 2)) = Real.logb 2 (1 / δ) + 1 := by
      rw [show 1 / (δ / 2) = 2 * (1 / δ) by ring, Real.logb_mul two_ne_zero (by positivity),
        Real.logb_self_eq_one (by norm_num), add_comm]
    have h3 : (d : ℝ) / (ε / 3) = 3 * (d : ℝ) / ε := by ring
    rw [hlog_half, h3] at hn_le
    linarith
  · have hδ2 : 2 * (δ / 2) = δ := by ring
    have hε3 : 3 * (ε / 3) = ε := by ring
    rwa [hδ2, hε3] at hsamp

end Papers.arxiv_2411_10870
