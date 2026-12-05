module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chirag Wadhwa, Laura Lewis, Elham Kashefi,
   Mina Doosti, "Agnostic Process Tomography", arXiv:2410.11957,
   https://arxiv.org/abs/2410.11957, DOI: https://doi.org/10.1103/q2nb-zg9m. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2410_11957.Defs
public import Papers.arxiv_2410_11957.UnitaryPauliEstimation
import CslibFrontier.Computability.Circuit.Quantum.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Estimating Any Fourier Coefficient of a Quantum Channel (Lemma 3)

Formalization of Lemma 3 (`\label{lem:estimate-fourier-coeff-channel}`, `main.tex:311-352`) of
`arXiv:2410.11957` (*Agnostic Process Tomography*): given query access to an `n`-qubit quantum
channel `Φ` and Pauli strings `x, y ∈ P_n`, running `N = 4m = O(log(1/δ)/ε²)` SWAP tests between
the Choi state `v(Φ)` and the four pure probe states `|v(σ_x)⟩`, `|v(σ_y)⟩`, `|ψ(x,y)⁺⟩`, and
`|ψ(x,y)⁻⟩` yields an estimate `α_{x,y}` satisfying `‖α_{x,y} - Φ̂(x, y)‖ ≤ ε` with probability at
least `1 - δ`, in classical post-processing time `O(log(1/δ)/ε²)`.

## Main definitions

* `Papers.arxiv_2410_11957.swapTestUnitary`, `swapTestPMF`: explicit SWAP-test circuit and its
  measurement distribution.
* `Papers.arxiv_2410_11957.psiPlus`, `psiMinus`: superposition probe states `|ψ(x, y)⁺⟩` and
  `|ψ(x, y)⁻⟩` (`main.tex:332, 345`).
* `Papers.arxiv_2410_11957.channelFourierEstimate`: empirical estimator of `Φ̂(x, y)` from `4m`
  SWAP-test bits.

## Main results

* `Papers.arxiv_2410_11957.swapTest_reduced_diag`: exact SWAP-test control-qubit diagonal
  entries `(1 ± Tr(ρ σ)) / 2` (`main.tex:330`).
* `Papers.arxiv_2410_11957.overlap_psiPlus_choiState`, `overlap_psiMinus_choiState`: exact
  overlaps `(Φ̂(x,x) + Φ̂(y,y) + 2 Re Φ̂(x,y))/2` and `(Φ̂(x,x) + Φ̂(y,y) + 2 Im Φ̂(x,y))/2`.
* `Papers.arxiv_2410_11957.lemma_3_estimate_fourier_coeff_channel`: full sample- and
  post-processing-complexity guarantee for Lemma 3.
-/

public section

namespace Papers.arxiv_2410_11957

open Matrix Finset Cslib.Quantum Cslib.Probability
open scoped Kronecker BigOperators ComplexOrder

/-! ### The SWAP test on arbitrary finite-dimensional density matrices -/

/-- The SWAP-test unitary `U_SWAP = (H ⊗ I) · cSWAP · (H ⊗ I)` on `Bool × (κ × κ)`
(`main.tex:330`). -/
noncomputable def swapTestUnitary {κ : Type*} [DecidableEq κ] :
    Matrix (Bool × (κ × κ)) (Bool × (κ × κ)) ℂ :=
  fun ⟨b, p⟩ ⟨b', p'⟩ =>
    let swapMat : Bool → Matrix (κ × κ) (κ × κ) ℂ := fun c =>
      if c = false then 1 else fun ⟨x, y⟩ ⟨x', y'⟩ => if x = y' ∧ y = x' then 1 else 0
    ∑ c : Bool,
      Cslib.Quantum.Gate.hadamardMatrix b c *
        swapMat c p p' *
        Cslib.Quantum.Gate.hadamardMatrix c b'

/-- Symmetric / antisymmetric projector `(I ± SWAP) / 2` on `κ × κ`. -/
private noncomputable def swapProj {κ : Type*} [DecidableEq κ] (b : Bool) :
    Matrix (κ × κ) (κ × κ) ℂ :=
  fun ⟨x, y⟩ ⟨x', y'⟩ =>
    (1 / 2 : ℂ) * ((if x = x' ∧ y = y' then 1 else 0) +
      (if b then (-1 : ℂ) else 1) * (if x = y' ∧ y = x' then 1 else 0))

private theorem swapProj_apply_star {κ : Type*} [DecidableEq κ] (b : Bool) (p q : κ × κ) :
    star (swapProj b p q) = swapProj b p q := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨x', y'⟩
  have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
  simp only [swapProj, star_mul', star_add, hhalf]
  by_cases h1 : x = x' ∧ y = y' <;> by_cases h2 : x = y' ∧ y = x' <;> cases b <;>
    simp [h1, h2]

private theorem swapProj_symm {κ : Type*} [DecidableEq κ] (b : Bool) (p q : κ × κ) :
    swapProj b p q = swapProj b q p := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨x', y'⟩
  simp only [swapProj]
  cases b <;> simp [eq_comm, and_comm]

private theorem swapProj_isHermitian {κ : Type*} [DecidableEq κ] (b : Bool) :
    (swapProj (κ := κ) b).IsHermitian := by
  ext p q
  rw [conjTranspose_apply, swapProj_apply_star, swapProj_symm]

private theorem swapProj_mul_self {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Bool) :
    swapProj (κ := κ) b * swapProj (κ := κ) b = swapProj (κ := κ) b := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, swapProj]
  have hsum : ∀ a : κ,
      (∑ c : κ,
        (1 / 2 : ℂ) * ((if x = a ∧ y = c then 1 else 0) +
          (if b then (-1 : ℂ) else 1) * (if x = c ∧ y = a then 1 else 0)) *
        ((1 / 2 : ℂ) * ((if a = x' ∧ c = y' then 1 else 0) +
          (if b then (-1 : ℂ) else 1) * (if a = y' ∧ c = x' then 1 else 0)))) =
      (if a = x then (1 / 4 : ℂ) * ((if x = x' ∧ y = y' then 1 else 0) +
          (if b then (-1 : ℂ) else 1) * (if x = y' ∧ y = x' then 1 else 0)) else 0) +
      (if a = y then (1 / 4 : ℂ) * ((if b then (-1 : ℂ) else 1) *
          (if y = x' ∧ x = y' then 1 else 0) +
          (if y = y' ∧ x = x' then 1 else 0)) else 0) := by
    intro a
    have hexp : ∀ c : κ,
        (1 / 2 : ℂ) * ((if x = a ∧ y = c then 1 else 0) +
          (if b then (-1 : ℂ) else 1) * (if x = c ∧ y = a then 1 else 0)) *
        ((1 / 2 : ℂ) * ((if a = x' ∧ c = y' then 1 else 0) +
          (if b then (-1 : ℂ) else 1) * (if a = y' ∧ c = x' then 1 else 0))) =
        (if c = y then (if a = x then (1 / 4 : ℂ) * ((if x = x' ∧ y = y' then 1 else 0) +
            (if b then (-1 : ℂ) else 1) * (if x = y' ∧ y = x' then 1 else 0)) else 0) else 0) +
        (if c = x then (if a = y then (1 / 4 : ℂ) * ((if b then (-1 : ℂ) else 1) *
            (if y = x' ∧ x = y' then 1 else 0) +
            (if y = y' ∧ x = x' then 1 else 0)) else 0) else 0) := by
      intro c
      by_cases hax : a = x
      · subst hax
        by_cases hay : a = y
        · subst hay
          by_cases hca : c = a
          · subst hca
            by_cases h1 : c = x' <;> by_cases h2 : c = y' <;> cases b <;>
              simp only [h1, h2, and_self, true_and, and_true,
                ↓reduceIte, Bool.false_eq_true] <;> ring
          · have hac : a ≠ c := Ne.symm hca; simp [hca, hac]
        · by_cases hcy : c = y
          · subst hcy
            have hca : c ≠ a := Ne.symm hay
            cases b <;> simp [hay, hca] <;> ring
          · have hyc : y ≠ c := Ne.symm hcy
            simp [hay, hcy, hyc, Ne.symm hay]
      · have hxa : x ≠ a := Ne.symm hax
        by_cases hay : a = y
        · subst hay
          by_cases hcx : c = x
          · subst hcx
            cases b <;>
              simp only [hax, hxa, and_self, ↓reduceIte, Bool.false_eq_true] <;> ring
          · have hxc : x ≠ c := Ne.symm hcx
            simp [hax, hxa, hcx, hxc]
        · have hya : y ≠ a := Ne.symm hay
          simp [hax, hxa, hay, hya]
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ y, Finset.sum_ite_eq' Finset.univ x]
    simp
  simp_rw [hsum]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ x, Finset.sum_ite_eq' Finset.univ y]
  simp only [Finset.mem_univ, ↓reduceIte]
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true, and_comm] <;> ring

/-- Exact diagonal entries of the SWAP-test reduced control-qubit state (`main.tex:330`):
outcome `0` (`false`) occurs with probability `(1 + Tr(ρ σ)) / 2` and outcome `1` (`true`)
occurs with probability `(1 - Tr(ρ σ)) / 2`. -/
theorem swapTest_reduced_diag {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ρ σ : Matrix κ κ ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (b : Bool) :
    let init : Matrix (Bool × (κ × κ)) (Bool × (κ × κ)) ℂ :=
      pureState (ket false) ⊗ₖ (ρ ⊗ₖ σ)
    partialTraceRight (swapTestUnitary * init * swapTestUnitaryᴴ) b b =
      (1 + (if b then (-1 : ℂ) else 1) * (ρ * σ).trace) / 2 := by
  intro init
  have hU0 : ∀ (c : Bool) (p q : κ × κ), swapTestUnitary (c, p) (false, q) = swapProj c p q := by
    intro c ⟨x, y⟩ ⟨x', y'⟩
    simp only [swapTestUnitary, Fintype.sum_bool, swapProj]
    have hc2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast
      ring
    cases c <;> simp only [Cslib.Quantum.Gate.hadamardMatrix, Bool.false_and, Bool.true_and,
      Bool.and_false, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
      Matrix.one_apply, Prod.mk.injEq] <;> ring_nf <;>
      simp only [show (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 by rw [sq, hc2]] <;> ring
  have hU0_star : ∀ (c : Bool) (p q : κ × κ),
      swapTestUnitaryᴴ (false, q) (c, p) = swapProj c p q := by
    intro c p q
    rw [conjTranspose_apply, hU0, swapProj_apply_star]
  have htr : partialTraceRight (swapTestUnitary * init * swapTestUnitaryᴴ) b b =
      (swapProj b * (ρ ⊗ₖ σ) * (swapProj b)ᴴ).trace := by
    rw [(swapProj_isHermitian (κ := κ) b).eq, partialTraceRight_apply, Matrix.trace]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Matrix.diag, Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    have hinit_zero : ∀ a' : Bool,
        (∑ q : κ × κ, (∑ z : Bool × (κ × κ),
          swapTestUnitary (b, p) z * init z (a', q)) *
            swapTestUnitaryᴴ (a', q) (b, p)) =
        if a' = false then
          ∑ q : κ × κ, (∑ r : κ × κ, swapProj b p r * (ρ ⊗ₖ σ) r q) * swapProj b p q
        else 0 := by
      intro a'
      cases a'
      · simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hU0_star]
        congr 1
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        have htrue : ∑ r : κ × κ,
            swapTestUnitary (b, p) (true, r) * init (true, r) (false, q) = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          simp [init, kroneckerMap_apply, pureState_apply, ket_apply]
        rw [htrue, zero_add]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hU0]
        simp [init, kroneckerMap_apply, pureState_apply, ket_apply]
      · simp only [Bool.true_eq_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun q _ => ?_
        have hzero : ∀ z : Bool × (κ × κ), init z (true, q) = 0 := by
          intro ⟨a'', r⟩
          simp [init, kroneckerMap_apply, pureState_apply, ket_apply]
        simp [hzero]
    trans ∑ a' : Bool, if a' = false then
        ∑ q : κ × κ, (∑ r : κ × κ, swapProj b p r * (ρ ⊗ₖ σ) r q) * swapProj b p q
      else 0
    · exact Finset.sum_congr rfl fun a' _ => hinit_zero a'
    · rw [Fintype.sum_bool]
      simp only [Bool.true_eq_false, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [swapProj_symm]
  rw [htr, (swapProj_isHermitian (κ := κ) b).eq, Matrix.trace_mul_cycle,
    swapProj_mul_self (κ := κ)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, swapProj,
    kroneckerMap_apply]
  have hinner : ∀ x y : κ,
      (∑ x' : κ, ∑ y' : κ,
        (1 / 2 : ℂ) * ((if x = x' ∧ y = y' then 1 else 0) +
          (if b then (-1 : ℂ) else 1) * (if x = y' ∧ y = x' then 1 else 0)) *
        (ρ x' x * σ y' y)) =
      (1 / 2 : ℂ) * (ρ x x * σ y y + (if b then (-1 : ℂ) else 1) * (ρ y x * σ x y)) := by
    intro x y
    have hpt : ∀ x' : κ,
        (∑ y' : κ,
          (1 / 2 : ℂ) * ((if x = x' ∧ y = y' then 1 else 0) +
            (if b then (-1 : ℂ) else 1) * (if x = y' ∧ y = x' then 1 else 0)) *
          (ρ x' x * σ y' y)) =
        (if x' = x then (1 / 2 : ℂ) * (ρ x x * σ y y) else 0) +
        (if x' = y then (1 / 2 : ℂ) * ((if b then (-1 : ℂ) else 1) * (ρ y x * σ x y)) else 0) := by
      intro x'
      have h2 : ∀ y' : κ,
          (1 / 2 : ℂ) * ((if x = x' ∧ y = y' then 1 else 0) +
            (if b then (-1 : ℂ) else 1) * (if x = y' ∧ y = x' then 1 else 0)) *
          (ρ x' x * σ y' y) =
          (if y' = y then (if x' = x then (1 / 2 : ℂ) * (ρ x x * σ y y) else 0) else 0) +
          (if y' = x then (if x' = y then
            (1 / 2 : ℂ) * ((if b then (-1 : ℂ) else 1) * (ρ y x * σ x y)) else 0) else 0) := by
        intro y'
        by_cases h1 : x' = x
        · subst h1
          by_cases h2 : x' = y
          · subst h2
            by_cases h3 : y' = x'
            · subst h3; cases b <;> simp; ring
            · have h3' : x' ≠ y' := Ne.symm h3; simp [h3, h3']
          · by_cases h3 : y' = y
            · subst h3
              have h4 : y' ≠ x' := Ne.symm h2
              simp [h2, h4]
            · have h3' : y ≠ y' := Ne.symm h3
              simp [h2, h3, h3', Ne.symm h2]
        · have h1' : x ≠ x' := Ne.symm h1
          by_cases h2 : x' = y
          · subst h2
            by_cases h4 : y' = x
            · subst h4; simp [h1, h1']
            · have h4' : x ≠ y' := Ne.symm h4; simp [h1, h1', h4, h4']
          · have h2' : y ≠ x' := Ne.symm h2
            simp [h1, h1', h2, h2']
      simp_rw [h2]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ y,
        Finset.sum_ite_eq' Finset.univ x]
      simp
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ x, Finset.sum_ite_eq' Finset.univ y]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  trans ∑ x : κ, ∑ y : κ,
      (1 / 2 : ℂ) * (ρ x x * σ y y + (if b then (-1 : ℂ) else 1) * (ρ y x * σ x y))
  · exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hinner x y
  · simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    have htr1 : ∑ x : κ, ∑ y : κ, ρ x x * σ y y = 1 := by
      have hfact : ∑ x : κ, ∑ y : κ, ρ x x * σ y y = ρ.trace * σ.trace := by
        simp only [Matrix.trace, Matrix.diag, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      rw [hfact, hρ.trace_eq_one, hσ.trace_eq_one, one_mul]
    have htr2 : ∑ x : κ, ∑ y : κ, ρ y x * σ x y = ∑ x : κ, ∑ y : κ, ρ x y * σ y x :=
      Finset.sum_comm
    have h1 : (∑ x : κ, ρ x x * ∑ y : κ, σ y y) = 1 := by
      simpa only [Finset.mul_sum] using htr1
    rw [h1, htr2]
    ring

/-- For any two density matrices `ρ, σ`, the Hilbert–Schmidt overlap `Tr(ρ σ)` is real and lies
in `[0, 1]`. -/
theorem trace_mul_mem_Icc_of_isDensityMatrix {κ : Type*} [Fintype κ]
    {ρ σ : Matrix κ κ ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (ρ * σ).trace.im = 0 ∧ 0 ≤ (ρ * σ).trace.re ∧ (ρ * σ).trace.re ≤ 1 := by
  classical
  have hnonneg := Complex.nonneg_iff.mp (hρ.posSemidef.trace_mul_nonneg hσ.posSemidef)
  refine ⟨hnonneg.2.symm, hnonneg.1, ?_⟩
  have hle1 : (1 - σ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one.sub hσ.posSemidef.isHermitian, fun w => ?_⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    have hnorm : star w ⬝ᵥ w = ((‖WithLp.toLp 2 w‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
        Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun i _ => Complex.conj_mul' (w i)
    have htr_w : star w ⬝ᵥ (σ *ᵥ w) = (σ * pureState (WithLp.toLp 2 w)).trace := by
      simp only [dotProduct, mulVec, Pi.star_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        pureState_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hdiff : (((‖WithLp.toLp 2 w‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) -
        pureState (WithLp.toLp 2 w)).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      have hherm_s : (((‖WithLp.toLp 2 w‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)).IsHermitian := by
        ext i j
        simp only [conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          star_mul', Complex.star_def, Complex.conj_ofReal]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      refine ⟨hherm_s.sub (posSemidef_pureState _).isHermitian, fun u => ?_⟩
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      have hu : star u ⬝ᵥ u = ((‖WithLp.toLp 2 u‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
          Complex.ofReal_pow]
        refine Finset.sum_congr rfl fun i _ => Complex.conj_mul' (u i)
      have hwu : star u ⬝ᵥ (pureState (WithLp.toLp 2 w) *ᵥ u) =
          ((‖inner ℂ (WithLp.toLp 2 w) (WithLp.toLp 2 u)‖ ^ 2 : ℝ) : ℂ) := by
        have hin : inner ℂ (WithLp.toLp 2 w) (WithLp.toLp 2 u) = ∑ i, star (w i) * u i := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        have hmul : star u ⬝ᵥ (pureState (WithLp.toLp 2 w) *ᵥ u) =
            star (inner ℂ (WithLp.toLp 2 w) (WithLp.toLp 2 u)) *
              inner ℂ (WithLp.toLp 2 w) (WithLp.toLp 2 u) := by
          rw [hin, star_sum, Finset.sum_mul]
          simp only [dotProduct, mulVec, pureState_apply, Pi.star_apply, star_mul', star_star]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hmul, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hu, hwu, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.nonneg_iff]
      refine ⟨?_, (Complex.ofReal_im _).symm⟩
      rw [Complex.ofReal_re]
      have hcs := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 w) (WithLp.toLp 2 u)
      nlinarith [norm_nonneg (inner ℂ (WithLp.toLp 2 w) (WithLp.toLp 2 u)),
        norm_nonneg (WithLp.toLp 2 w), norm_nonneg (WithLp.toLp 2 u)]
    have htr_ge := hσ.posSemidef.trace_mul_nonneg hdiff
    rw [mul_sub, Matrix.mul_smul, mul_one, Matrix.trace_sub, Matrix.trace_smul, hσ.trace_eq_one,
      smul_eq_mul, mul_one, ← htr_w, ← hnorm] at htr_ge
    exact htr_ge
  have htr_ge := (Complex.nonneg_iff.mp (hρ.posSemidef.trace_mul_nonneg hle1)).1
  rw [mul_sub, mul_one, Matrix.trace_sub, hρ.trace_eq_one, Complex.sub_re, Complex.one_re] at htr_ge
  linarith

/-- Measurement outcome distribution of the SWAP test between density matrices `ρ` and `σ`
(`false` = outcome `0` with probability `(1 + Re Tr(ρ σ)) / 2`, `true` = outcome `1` with
probability `(1 - Re Tr(ρ σ)) / 2`). -/
noncomputable def swapTestPMF {κ : Type*} [Fintype κ]
    {ρ σ : Matrix κ κ ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) : PMF Bool :=
  PMF.ofFintype (fun b =>
    ENNReal.ofReal ((1 + (if b then (-1 : ℝ) else 1) * (ρ * σ).trace.re) / 2)) (by
    have hmem := trace_mul_mem_Icc_of_isDensityMatrix hρ hσ
    rw [Fintype.sum_bool]
    have h0 : 0 ≤ (1 + (-1 : ℝ) * (ρ * σ).trace.re) / 2 := by linarith [hmem.2.2]
    have h1 : 0 ≤ (1 + (1 : ℝ) * (ρ * σ).trace.re) / 2 := by linarith [hmem.2.1]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add h0 h1]
    have hsum : (1 + (-1 : ℝ) * (ρ * σ).trace.re) / 2 +
        (1 + (1 : ℝ) * (ρ * σ).trace.re) / 2 = 1 := by ring
    rw [hsum, ENNReal.ofReal_one])

theorem swapTestPMF_toReal {κ : Type*} [Fintype κ]
    {ρ σ : Matrix κ κ ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (b : Bool) :
    (swapTestPMF hρ hσ b).toReal =
      (1 + (if b then (-1 : ℝ) else 1) * (ρ * σ).trace.re) / 2 := by
  have hmem := trace_mul_mem_Icc_of_isDensityMatrix hρ hσ
  have hnn : 0 ≤ (1 + (if b then (-1 : ℝ) else 1) * (ρ * σ).trace.re) / 2 := by
    cases b <;> simp <;> linarith [hmem.2.1, hmem.2.2]
  simp only [swapTestPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal hnn]

/-! ### Superposition probe states and exact overlap identities (`main.tex:328-350`) -/

/-- The probe state `|ψ(x, y)⁺⟩ = (|v(σ_x)⟩ + |v(σ_y)⟩) / √2` (`main.tex:332`). -/
noncomputable def psiPlus {n : ℕ} (x y : PauliString n) :
    EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (vecState (pauliStringMatrix x) + vecState (pauliStringMatrix y))

/-- The probe state `|ψ(x, y)⁻⟩ = (|v(σ_x)⟩ - i |v(σ_y)⟩) / √2` (`main.tex:345`). -/
noncomputable def psiMinus {n : ℕ} (x y : PauliString n) :
    EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    (vecState (pauliStringMatrix x) - Complex.I • vecState (pauliStringMatrix y))

theorem norm_psiPlus {n : ℕ} {x y : PauliString n} (hxy : x ≠ y) : ‖psiPlus x y‖ = 1 := by
  have hsq : ‖psiPlus x y‖ ^ 2 = 1 := by
    rw [psiPlus, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [norm_add_sq (𝕜 := ℂ),
      norm_vecState_of_unitary (pauliStringMatrix_mem_unitaryGroup x),
      norm_vecState_of_unitary (pauliStringMatrix_mem_unitaryGroup y),
      inner_vecState_pauli, pauliCoeff_pauliStringMatrix]
    simp [hxy]
    norm_num
  nlinarith [norm_nonneg (psiPlus x y)]

theorem norm_psiMinus {n : ℕ} {x y : PauliString n} (hxy : x ≠ y) : ‖psiMinus x y‖ = 1 := by
  have hsq : ‖psiMinus x y‖ ^ 2 = 1 := by
    rw [psiMinus, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_I, one_mul,
      norm_vecState_of_unitary (pauliStringMatrix_mem_unitaryGroup x),
      norm_vecState_of_unitary (pauliStringMatrix_mem_unitaryGroup y),
      inner_smul_right, inner_vecState_pauli, pauliCoeff_pauliStringMatrix]
    simp [hxy]
    norm_num
  nlinarith [norm_nonneg (psiMinus x y)]

/-- Overlap between a matrix `M` and a pure state `|ψ⟩⟨ψ|` equals `⟨ψ | M | ψ⟩`. -/
private theorem trace_mul_pureState_eq_inner {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (M * pureState ψ).trace = inner ℂ ψ (WithLp.toLp 2 (M *ᵥ ψ.ofLp)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mulVec, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Inner-product expression for `channelFourierCoeff Φ x y` derived from
`channelFourierCoeff_eq_sum`. -/
private theorem channelFourierCoeff_eq_inner {n : ℕ}
    (Φ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ] Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x y : PauliString n) :
    channelFourierCoeff Φ x y =
      inner ℂ (vecState (pauliStringMatrix x))
        (WithLp.toLp 2 (choiState Φ *ᵥ (vecState (pauliStringMatrix y)).ofLp)) := by
  rw [channelFourierCoeff_eq_sum]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mulVec, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Exact diagonal overlap (`main.tex:328`):
`Tr(v(Φ) |v(σ_x)⟩⟨v(σ_x)|) = Φ̂(x, x)`. -/
theorem overlap_pauliVec_choiState {n : ℕ}
    (Φ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ] Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x : PauliString n) :
    (choiState Φ * pureState (vecState (pauliStringMatrix x))).trace =
      channelFourierCoeff Φ x x :=
  (trace_mul_pureState_eq_inner (choiState Φ) (vecState (pauliStringMatrix x))).trans
    (channelFourierCoeff_eq_inner Φ x x).symm

/-- Exact real-probe overlap (`main.tex:336-339`):
`⟨ψ(x, y)⁺ | v(Φ) | ψ(x, y)⁺⟩ = (Φ̂(x, x) + Φ̂(y, y) + 2 Re Φ̂(x, y)) / 2`. -/
theorem overlap_psiPlus_choiState {n : ℕ}
    {Φ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ] Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hΦ : IsQuantumChannel Φ) (x y : PauliString n) :
    (choiState Φ * pureState (psiPlus x y)).trace =
      (channelFourierCoeff Φ x x + channelFourierCoeff Φ y y +
        2 * ((channelFourierCoeff Φ x y).re : ℂ)) / 2 := by
  rw [trace_mul_pureState_eq_inner]
  set vx := vecState (pauliStringMatrix x)
  set vy := vecState (pauliStringMatrix y)
  set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hc2 : (starRingEnd ℂ) c * c = (1 / 2 : ℂ) := by
    simp only [c, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    ring
  have hmul : WithLp.toLp 2 (choiState Φ *ᵥ (psiPlus x y).ofLp) =
      c • (WithLp.toLp 2 (choiState Φ *ᵥ vx.ofLp) + WithLp.toLp 2 (choiState Φ *ᵥ vy.ofLp)) := by
    ext p
    simp [psiPlus, c, vx, vy, Matrix.mulVec_smul, Matrix.mulVec_add]
  rw [hmul, psiPlus, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    inner_add_right]
  have hconj : channelFourierCoeff Φ y x = (starRingEnd ℂ) (channelFourierCoeff Φ x y) := by
    simpa only [Complex.star_def] using channelFourierCoeff_conj_swap hΦ x y
  rw [← channelFourierCoeff_eq_inner Φ x x, ← channelFourierCoeff_eq_inner Φ x y,
    ← channelFourierCoeff_eq_inner Φ y x, ← channelFourierCoeff_eq_inner Φ y y]
  rw [← mul_assoc, hc2, hconj]
  have hre : channelFourierCoeff Φ x y + (starRingEnd ℂ) (channelFourierCoeff Φ x y) =
      2 * ((channelFourierCoeff Φ x y).re : ℂ) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
      Complex.add_conj (channelFourierCoeff Φ x y)
  linear_combination (1 / 2 : ℂ) * hre

/-- Exact imaginary-probe overlap (`main.tex:349`):
`⟨ψ(x, y)⁻ | v(Φ) | ψ(x, y)⁻⟩ = (Φ̂(x, x) + Φ̂(y, y) + 2 Im Φ̂(x, y)) / 2`. -/
theorem overlap_psiMinus_choiState {n : ℕ}
    {Φ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ] Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hΦ : IsQuantumChannel Φ) (x y : PauliString n) :
    (choiState Φ * pureState (psiMinus x y)).trace =
      (channelFourierCoeff Φ x x + channelFourierCoeff Φ y y +
        2 * ((channelFourierCoeff Φ x y).im : ℂ)) / 2 := by
  rw [trace_mul_pureState_eq_inner]
  set vx := vecState (pauliStringMatrix x)
  set vy := vecState (pauliStringMatrix y)
  set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hc2 : (starRingEnd ℂ) c * c = (1 / 2 : ℂ) := by
    simp only [c, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    ring
  have hmul : WithLp.toLp 2 (choiState Φ *ᵥ (psiMinus x y).ofLp) =
      c • (WithLp.toLp 2 (choiState Φ *ᵥ vx.ofLp) -
        Complex.I • WithLp.toLp 2 (choiState Φ *ᵥ vy.ofLp)) := by
    ext p
    simp [psiMinus, c, vx, vy, Matrix.mulVec_smul, Matrix.mulVec_sub]
  rw [hmul, psiMinus, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left]
  have hconj : channelFourierCoeff Φ y x = (starRingEnd ℂ) (channelFourierCoeff Φ x y) := by
    simpa only [Complex.star_def] using channelFourierCoeff_conj_swap hΦ x y
  rw [← channelFourierCoeff_eq_inner Φ x x, ← channelFourierCoeff_eq_inner Φ x y,
    ← channelFourierCoeff_eq_inner Φ y x, ← channelFourierCoeff_eq_inner Φ y y]
  rw [← mul_assoc, hc2, hconj, Complex.conj_I]
  have him : -Complex.I * channelFourierCoeff Φ x y +
      Complex.I * (starRingEnd ℂ) (channelFourierCoeff Φ x y) =
      2 * ((channelFourierCoeff Φ x y).im : ℂ) := by
    have hsub := Complex.sub_conj (channelFourierCoeff Φ x y)
    calc
      -Complex.I * channelFourierCoeff Φ x y +
          Complex.I * (starRingEnd ℂ) (channelFourierCoeff Φ x y)
          = -Complex.I * (channelFourierCoeff Φ x y -
              (starRingEnd ℂ) (channelFourierCoeff Φ x y)) := by ring
      _ = -Complex.I * (2 * ((channelFourierCoeff Φ x y).im : ℂ) * Complex.I) := by
            rw [hsub, Complex.ofReal_mul, Complex.ofReal_ofNat]
      _ = 2 * ((channelFourierCoeff Φ x y).im : ℂ) * -(Complex.I * Complex.I) := by ring
      _ = 2 * ((channelFourierCoeff Φ x y).im : ℂ) := by rw [Complex.I_mul_I]; ring
  linear_combination (1 / 2 : ℂ) * him -
    (1 / 2 : ℂ) * channelFourierCoeff Φ y y * Complex.I_mul_I

/-! ### Full channel Fourier coefficient estimation protocol (Lemma 3) -/

/-- Classical empirical overlap estimator from `m` SWAP-test outcomes `ω : Fin m → Bool`:
`τ̂ = (1 / m) ∑_{j=1}^m (if ω j then -1 else 1)`. -/
noncomputable def swapOverlapEstimate {m : ℕ} (ω : Fin m → Bool) : ℝ :=
  (∑ j : Fin m, if ω j then (-1 : ℝ) else 1) / (m : ℝ)

/-- Classical estimator for `Φ̂(x, y)` from 4 batches of `m` SWAP-test outcomes (`N = 4m` queries
to `Φ`): `(ω_x, ω_y, ω_+, ω_-)` for `|v(σ_x)⟩`, `|v(σ_y)⟩`, `|ψ(x, y)⁺⟩`, `|ψ(x, y)⁻⟩`
(`main.tex:330-351`). When `x = y`, only the first batch `ω_x` is needed (`Φ̂(x, x)` is real). -/
noncomputable def channelFourierEstimate {n m : ℕ} (x y : PauliString n)
    (ω : ((Fin m → Bool) × (Fin m → Bool)) × ((Fin m → Bool) × (Fin m → Bool))) : ℂ :=
  if x = y then
    ⟨swapOverlapEstimate ω.1.1, 0⟩
  else
    let a := swapOverlapEstimate ω.1.1
    let b := swapOverlapEstimate ω.1.2
    let cp := swapOverlapEstimate ω.2.1
    let cm := swapOverlapEstimate ω.2.2
    ⟨cp - (a + b) / 2, cm - (a + b) / 2⟩

/-- Classical post-processing operation count for `channelFourierEstimate` (`O(m) = O(N)`). -/
def channelFourierPostProcessOps (m : ℕ) : ℕ := 4 * m + 12

/-- Joint measurement distribution of the 4 independent batches of `m` SWAP tests (`N = 4m` total
queries to `Φ`) used in Lemma 3 (`main.tex:330-351`). -/
noncomputable def channelSwapTestJointPMF {n : ℕ}
    {Φ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ] Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hΦ : IsQuantumChannel Φ) (x y : PauliString n) (m : ℕ) :
    PMF (((Fin m → Bool) × (Fin m → Bool)) × ((Fin m → Bool) × (Fin m → Bool))) :=
  let hρ := hΦ.choiState_isDensityMatrix
  let hx : IsDensityMatrix (pureState (vecState (pauliStringMatrix x))) :=
    isDensityMatrix_pureState (norm_vecState_of_unitary (pauliStringMatrix_mem_unitaryGroup x))
  let hy : IsDensityMatrix (pureState (vecState (pauliStringMatrix y))) :=
    isDensityMatrix_pureState (norm_vecState_of_unitary (pauliStringMatrix_mem_unitaryGroup y))
  let px := Cslib.Probability.PMF.pi (fun _ : Fin m => swapTestPMF hρ hx)
  let py := Cslib.Probability.PMF.pi (fun _ : Fin m => swapTestPMF hρ hy)
  if hxy : x = y then
    pmfProd (pmfProd px py) (pmfProd px py)
  else
    let hp : IsDensityMatrix (pureState (psiPlus x y)) :=
      isDensityMatrix_pureState (norm_psiPlus hxy)
    let hm' : IsDensityMatrix (pureState (psiMinus x y)) :=
      isDensityMatrix_pureState (norm_psiMinus hxy)
    let pp := Cslib.Probability.PMF.pi (fun _ : Fin m => swapTestPMF hρ hp)
    let pm := Cslib.Probability.PMF.pi (fun _ : Fin m => swapTestPMF hρ hm')
    pmfProd (pmfProd px py) (pmfProd pp pm)

/-- **Lemma 3** (`\label{lem:estimate-fourier-coeff-channel}`, `main.tex:311-352`):
given query access to an `n`-qubit quantum channel `Φ` and Pauli strings `x, y ∈ P_n`,
using `N = 4m` queries (`m` SWAP tests for each of `|v(σ_x)⟩`, `|v(σ_y)⟩`, `|ψ(x,y)⁺⟩`,
`|ψ(x,y)⁻⟩`) with `m ≥ 16 log(8 / δ) / ε²`, `channelFourierEstimate x y` satisfies
`‖α_{x,y} - Φ̂(x, y)‖ ≤ ε` with probability at least `1 - δ`, in classical post-processing time
`4m + 12 = O(log(1/δ)/ε²)`. -/
theorem lemma_3_estimate_fourier_coeff_channel {n : ℕ}
    {Φ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ] Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hΦ : IsQuantumChannel Φ) (x y : PauliString n) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {m : ℕ} (hm : 16 * Real.log (8 / δ) / ε ^ 2 ≤ (m : ℝ)) :
    1 - δ ≤ ((channelSwapTestJointPMF hΦ x y m).toOuterMeasure
      {ω | ‖channelFourierEstimate x y ω - channelFourierCoeff Φ x y‖ ≤ ε}).toReal := by
  let hρ := hΦ.choiState_isDensityMatrix
  let s : Bool → ℝ := fun b => if b then -1 else 1
  have hs : ∀ b : Bool, |s b| ≤ 1 := fun b => by cases b <;> simp [s]
  have hmean : ∀ {σ : Matrix ((Fin n → Bool) × (Fin n → Bool))
      ((Fin n → Bool) × (Fin n → Bool)) ℂ} (hσ : IsDensityMatrix σ),
      ∑ b : Bool, (swapTestPMF hρ hσ b).toReal * s b = (choiState Φ * σ).trace.re := by
    intro σ hσ
    rw [Fintype.sum_bool, swapTestPMF_toReal, swapTestPMF_toReal]
    simp only [s, ↓reduceIte, Bool.false_eq_true]
    ring
  let γ : ℝ := ε / (2 * Real.sqrt 2)
  have hγ : 0 < γ := by positivity
  have hm' : 2 * Real.log (2 / (δ / 4)) / γ ^ 2 ≤ (m : ℝ) := by
    have heq : 2 * Real.log (2 / (δ / 4)) / γ ^ 2 = 16 * Real.log (8 / δ) / ε ^ 2 := by
      simp only [γ, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have h8 : (2 : ℝ) / (δ / 4) = 8 / δ := by field_simp [hδ.ne']; ring
      rw [h8]
      field_simp [hε.ne']
      ring
    linarith
  have htail_of : ∀ {σ : Matrix ((Fin n → Bool) × (Fin n → Bool))
      ((Fin n → Bool) × (Fin n → Bool)) ℂ} (hσ : IsDensityMatrix σ),
      ((Cslib.Probability.PMF.pi (fun _ : Fin m => swapTestPMF hρ hσ)).toOuterMeasure
        {ω | γ < |swapOverlapEstimate ω - (choiState Φ * σ).trace.re|}).toReal ≤ δ / 4 := by
    intro σ hσ
    have h := hoeffding_pm_one_tail (swapTestPMF hρ hσ) s hs hγ (by positivity) hm'
    rw [hmean hσ] at h
    exact h
  let hx : IsDensityMatrix (pureState (vecState (pauliStringMatrix x))) :=
    isDensityMatrix_pureState (norm_vecState_of_unitary (pauliStringMatrix_mem_unitaryGroup x))
  let hy : IsDensityMatrix (pureState (vecState (pauliStringMatrix y))) :=
    isDensityMatrix_pureState (norm_vecState_of_unitary (pauliStringMatrix_mem_unitaryGroup y))
  let px := Cslib.Probability.PMF.pi (fun _ : Fin m => swapTestPMF hρ hx)
  let py := Cslib.Probability.PMF.pi (fun _ : Fin m => swapTestPMF hρ hy)
  let good : Set (((Fin m → Bool) × (Fin m → Bool)) × ((Fin m → Bool) × (Fin m → Bool))) :=
    {ω | ‖channelFourierEstimate x y ω - channelFourierCoeff Φ x y‖ ≤ ε}
  by_cases hxy : x = y
  · subst hxy
    have hπ : channelSwapTestJointPMF hΦ x x m = pmfProd (pmfProd px py) (pmfProd px py) := by
      simp [channelSwapTestJointPMF, px, py]
    rw [hπ]
    let π := pmfProd (pmfProd px py) (pmfProd px py)
    let badX : Set (((Fin m → Bool) × (Fin m → Bool)) × ((Fin m → Bool) × (Fin m → Bool))) :=
      {ω | γ < |swapOverlapEstimate ω.1.1 - (channelFourierCoeff Φ x x).re|}
    have hsub : goodᶜ ⊆ badX := by
      intro ω hω
      simp only [Set.mem_compl_iff, good, Set.mem_ofPred_eq, not_le] at hω
      change γ < |swapOverlapEstimate ω.1.1 - (channelFourierCoeff Φ x x).re|
      have him0 : (channelFourierCoeff Φ x x).im = 0 :=
        (channelFourierCoeff_diag_mem_Icc hΦ x).1
      have hnorm : ‖channelFourierEstimate x x ω - channelFourierCoeff Φ x x‖ =
          |swapOverlapEstimate ω.1.1 - (channelFourierCoeff Φ x x).re| := by
        have hdiff : channelFourierEstimate x x ω - channelFourierCoeff Φ x x =
            ((swapOverlapEstimate ω.1.1 - (channelFourierCoeff Φ x x).re : ℝ) : ℂ) := by
          apply Complex.ext
          · simp [channelFourierEstimate]
          · simp [channelFourierEstimate, him0]
        rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm] at hω
      have hγ_le : γ ≤ ε := by
        dsimp only [γ]
        have h1 : (1 : ℝ) ≤ 2 * Real.sqrt 2 := by
          have : (1 : ℝ) ≤ Real.sqrt 2 := by
            rw [← Real.sqrt_one]
            exact Real.sqrt_le_sqrt (by norm_num)
          linarith
        exact div_le_self hε.le h1
      linarith
    have hbad_le : (π.toOuterMeasure badX).toReal ≤ δ / 4 := by
      have h3 : π.toOuterMeasure badX =
          px.toOuterMeasure {a | γ < |swapOverlapEstimate a - (channelFourierCoeff Φ x x).re|} :=
        (pmfProd_toOuterMeasure_fst (pmfProd px py) (pmfProd px py)
          {ab | γ < |swapOverlapEstimate ab.1 - (channelFourierCoeff Φ x x).re|}).trans
        (pmfProd_toOuterMeasure_fst px py
          {a | γ < |swapOverlapEstimate a - (channelFourierCoeff Φ x x).re|})
      rw [h3]
      have hov := overlap_pauliVec_choiState Φ x
      simpa only [hov] using htail_of hx
    have hmono := pmf_toOuterMeasure_toReal_mono π hsub
    linarith [pmf_toOuterMeasure_compl_add π good]
  · let hp : IsDensityMatrix (pureState (psiPlus x y)) :=
      isDensityMatrix_pureState (norm_psiPlus hxy)
    let hm'' : IsDensityMatrix (pureState (psiMinus x y)) :=
      isDensityMatrix_pureState (norm_psiMinus hxy)
    let pp := Cslib.Probability.PMF.pi (fun _ : Fin m => swapTestPMF hρ hp)
    let pm := Cslib.Probability.PMF.pi (fun _ : Fin m => swapTestPMF hρ hm'')
    have hπ : channelSwapTestJointPMF hΦ x y m = pmfProd (pmfProd px py) (pmfProd pp pm) := by
      simp [channelSwapTestJointPMF, hxy, px, py, pp, pm]
    rw [hπ]
    let π := pmfProd (pmfProd px py) (pmfProd pp pm)
    let tx := (channelFourierCoeff Φ x x).re
    let ty := (channelFourierCoeff Φ y y).re
    let tp := (tx + ty) / 2 + (channelFourierCoeff Φ x y).re
    let tm := (tx + ty) / 2 + (channelFourierCoeff Φ x y).im
    have htx : (choiState Φ * pureState (vecState (pauliStringMatrix x))).trace.re = tx := by
      rw [overlap_pauliVec_choiState]
    have hty : (choiState Φ * pureState (vecState (pauliStringMatrix y))).trace.re = ty := by
      rw [overlap_pauliVec_choiState]
    have htp : (choiState Φ * pureState (psiPlus x y)).trace.re = tp := by
      rw [overlap_psiPlus_choiState hΦ x y]
      have hre : ((channelFourierCoeff Φ x x + channelFourierCoeff Φ y y +
          2 * ((channelFourierCoeff Φ x y).re : ℂ)) / 2).re =
          ((channelFourierCoeff Φ x x).re + (channelFourierCoeff Φ y y).re +
            2 * (channelFourierCoeff Φ x y).re) / 2 := by
        simp only [Complex.div_ofNat_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
          Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre]
      dsimp only [tp, tx, ty]
      ring
    have htm : (choiState Φ * pureState (psiMinus x y)).trace.re = tm := by
      rw [overlap_psiMinus_choiState hΦ x y]
      have hre : ((channelFourierCoeff Φ x x + channelFourierCoeff Φ y y +
          2 * ((channelFourierCoeff Φ x y).im : ℂ)) / 2).re =
          ((channelFourierCoeff Φ x x).re + (channelFourierCoeff Φ y y).re +
            2 * (channelFourierCoeff Φ x y).im) / 2 := by
        simp only [Complex.div_ofNat_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
          Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre]
      dsimp only [tm, tx, ty]
      ring
    let b1 : Set (((Fin m → Bool) × (Fin m → Bool)) × ((Fin m → Bool) × (Fin m → Bool))) :=
      {ω | γ < |swapOverlapEstimate ω.1.1 - tx|}
    let b2 : Set (((Fin m → Bool) × (Fin m → Bool)) × ((Fin m → Bool) × (Fin m → Bool))) :=
      {ω | γ < |swapOverlapEstimate ω.1.2 - ty|}
    let b3 : Set (((Fin m → Bool) × (Fin m → Bool)) × ((Fin m → Bool) × (Fin m → Bool))) :=
      {ω | γ < |swapOverlapEstimate ω.2.1 - tp|}
    let b4 : Set (((Fin m → Bool) × (Fin m → Bool)) × ((Fin m → Bool) × (Fin m → Bool))) :=
      {ω | γ < |swapOverlapEstimate ω.2.2 - tm|}
    have hsub : goodᶜ ⊆ (b1 ∪ b2) ∪ (b3 ∪ b4) := by
      intro ω hω
      simp only [Set.mem_compl_iff, good, Set.mem_ofPred_eq, not_le] at hω
      by_contra hnot
      simp only [Set.mem_union, not_or, b1, b2, b3, b4, Set.mem_ofPred_eq, not_lt] at hnot
      rcases hnot with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      have hre_err : |(channelFourierEstimate x y ω - channelFourierCoeff Φ x y).re| ≤ 2 * γ := by
        have hdiff : (channelFourierEstimate x y ω - channelFourierCoeff Φ x y).re =
            (swapOverlapEstimate ω.2.1 - tp) -
              ((swapOverlapEstimate ω.1.1 - tx) + (swapOverlapEstimate ω.1.2 - ty)) / 2 := by
          simp only [channelFourierEstimate, hxy, ↓reduceIte, Complex.sub_re, tp]
          ring
        rw [hdiff]
        have htri : |(swapOverlapEstimate ω.2.1 - tp) -
            ((swapOverlapEstimate ω.1.1 - tx) + (swapOverlapEstimate ω.1.2 - ty)) / 2| ≤
            |swapOverlapEstimate ω.2.1 - tp| +
              (|swapOverlapEstimate ω.1.1 - tx| + |swapOverlapEstimate ω.1.2 - ty|) / 2 := by
          calc
            |(swapOverlapEstimate ω.2.1 - tp) -
                ((swapOverlapEstimate ω.1.1 - tx) + (swapOverlapEstimate ω.1.2 - ty)) / 2|
                ≤ |swapOverlapEstimate ω.2.1 - tp| +
                    |((swapOverlapEstimate ω.1.1 - tx) + (swapOverlapEstimate ω.1.2 - ty)) / 2| :=
              abs_sub _ _
            _ = |swapOverlapEstimate ω.2.1 - tp| +
                    |(swapOverlapEstimate ω.1.1 - tx) + (swapOverlapEstimate ω.1.2 - ty)| / 2 := by
              rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ |swapOverlapEstimate ω.2.1 - tp| +
                    (|swapOverlapEstimate ω.1.1 - tx| + |swapOverlapEstimate ω.1.2 - ty|) / 2 := by
              linarith
                [abs_add_le (swapOverlapEstimate ω.1.1 - tx) (swapOverlapEstimate ω.1.2 - ty)]
        linarith
      have him_err : |(channelFourierEstimate x y ω - channelFourierCoeff Φ x y).im| ≤ 2 * γ := by
        have hdiff : (channelFourierEstimate x y ω - channelFourierCoeff Φ x y).im =
            (swapOverlapEstimate ω.2.2 - tm) -
              ((swapOverlapEstimate ω.1.1 - tx) + (swapOverlapEstimate ω.1.2 - ty)) / 2 := by
          simp only [channelFourierEstimate, hxy, ↓reduceIte, Complex.sub_im, tm]
          ring
        rw [hdiff]
        have htri : |(swapOverlapEstimate ω.2.2 - tm) -
            ((swapOverlapEstimate ω.1.1 - tx) + (swapOverlapEstimate ω.1.2 - ty)) / 2| ≤
            |swapOverlapEstimate ω.2.2 - tm| +
              (|swapOverlapEstimate ω.1.1 - tx| + |swapOverlapEstimate ω.1.2 - ty|) / 2 := by
          calc
            |(swapOverlapEstimate ω.2.2 - tm) -
                ((swapOverlapEstimate ω.1.1 - tx) + (swapOverlapEstimate ω.1.2 - ty)) / 2|
                ≤ |swapOverlapEstimate ω.2.2 - tm| +
                    |((swapOverlapEstimate ω.1.1 - tx) + (swapOverlapEstimate ω.1.2 - ty)) / 2| :=
              abs_sub _ _
            _ = |swapOverlapEstimate ω.2.2 - tm| +
                    |(swapOverlapEstimate ω.1.1 - tx) + (swapOverlapEstimate ω.1.2 - ty)| / 2 := by
              rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ |swapOverlapEstimate ω.2.2 - tm| +
                    (|swapOverlapEstimate ω.1.1 - tx| + |swapOverlapEstimate ω.1.2 - ty|) / 2 := by
              linarith
                [abs_add_le (swapOverlapEstimate ω.1.1 - tx) (swapOverlapEstimate ω.1.2 - ty)]
        linarith
      have hsq : ‖channelFourierEstimate x y ω - channelFourierCoeff Φ x y‖ ^ 2 ≤ ε ^ 2 := by
        have hcsq : ‖channelFourierEstimate x y ω - channelFourierCoeff Φ x y‖ ^ 2 =
            (channelFourierEstimate x y ω - channelFourierCoeff Φ x y).re ^ 2 +
              (channelFourierEstimate x y ω - channelFourierCoeff Φ x y).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          ring
        have hre_sq : (channelFourierEstimate x y ω - channelFourierCoeff Φ x y).re ^ 2 ≤
            (2 * γ) ^ 2 := by
          nlinarith [sq_abs (channelFourierEstimate x y ω - channelFourierCoeff Φ x y).re,
            abs_nonneg (channelFourierEstimate x y ω - channelFourierCoeff Φ x y).re]
        have him_sq : (channelFourierEstimate x y ω - channelFourierCoeff Φ x y).im ^ 2 ≤
            (2 * γ) ^ 2 := by
          nlinarith [sq_abs (channelFourierEstimate x y ω - channelFourierCoeff Φ x y).im,
            abs_nonneg (channelFourierEstimate x y ω - channelFourierCoeff Φ x y).im]
        have h2γ : (2 * γ) ^ 2 + (2 * γ) ^ 2 = ε ^ 2 := by
          simp only [γ, mul_div_assoc', div_pow, mul_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          ring
        linarith
      nlinarith [norm_nonneg (channelFourierEstimate x y ω - channelFourierCoeff Φ x y)]
    have hb1 : (π.toOuterMeasure b1).toReal ≤ δ / 4 := by
      have heq : π.toOuterMeasure b1 = px.toOuterMeasure {a | γ < |swapOverlapEstimate a - tx|} :=
        (pmfProd_toOuterMeasure_fst (pmfProd px py) (pmfProd pp pm)
          {ab | γ < |swapOverlapEstimate ab.1 - tx|}).trans
        (pmfProd_toOuterMeasure_fst px py {a | γ < |swapOverlapEstimate a - tx|})
      rw [heq]
      simpa only [htx] using htail_of hx
    have hb2 : (π.toOuterMeasure b2).toReal ≤ δ / 4 := by
      have heq : π.toOuterMeasure b2 = py.toOuterMeasure {a | γ < |swapOverlapEstimate a - ty|} :=
        (pmfProd_toOuterMeasure_fst (pmfProd px py) (pmfProd pp pm)
          {ab | γ < |swapOverlapEstimate ab.2 - ty|}).trans
        (pmfProd_toOuterMeasure_snd px py {a | γ < |swapOverlapEstimate a - ty|})
      rw [heq]
      simpa only [hty] using htail_of hy
    have hb3 : (π.toOuterMeasure b3).toReal ≤ δ / 4 := by
      have heq : π.toOuterMeasure b3 = pp.toOuterMeasure {a | γ < |swapOverlapEstimate a - tp|} :=
        (pmfProd_toOuterMeasure_snd (pmfProd px py) (pmfProd pp pm)
          {cd | γ < |swapOverlapEstimate cd.1 - tp|}).trans
        (pmfProd_toOuterMeasure_fst pp pm {a | γ < |swapOverlapEstimate a - tp|})
      rw [heq]
      simpa only [htp] using htail_of hp
    have hb4 : (π.toOuterMeasure b4).toReal ≤ δ / 4 := by
      have heq : π.toOuterMeasure b4 = pm.toOuterMeasure {a | γ < |swapOverlapEstimate a - tm|} :=
        (pmfProd_toOuterMeasure_snd (pmfProd px py) (pmfProd pp pm)
          {cd | γ < |swapOverlapEstimate cd.2 - tm|}).trans
        (pmfProd_toOuterMeasure_snd pp pm {a | γ < |swapOverlapEstimate a - tm|})
      rw [heq]
      simpa only [htm] using htail_of hm''
    have hbad_le : (π.toOuterMeasure goodᶜ).toReal ≤ δ := by
      have hmono := pmf_toOuterMeasure_toReal_mono π hsub
      have hu0 := pmf_toOuterMeasure_union_toReal_le π (b1 ∪ b2) (b3 ∪ b4)
      have hu1 := pmf_toOuterMeasure_union_toReal_le π b1 b2
      have hu2 := pmf_toOuterMeasure_union_toReal_le π b3 b4
      linarith
    linarith [pmf_toOuterMeasure_compl_add π good]

/-- Non-vacuity witness for Lemma 3 on a 2-qubit unitary channel with distinct Pauli strings
`x ≠ y`, `ε = 1/2`, `δ = 1/4`, `m = 2048`. -/
theorem lemma_3_nonvacuity_witness :
    let x : PauliString 2 := fun i => if i.1 = 0 then Pauli1.X else Pauli1.I
    let y : PauliString 2 := fun i => if i.1 = 0 then Pauli1.Z else Pauli1.I
    let Φ := unitaryChannel (pauliStringMatrix x)
    let hΦ : IsQuantumChannel Φ :=
      isQuantumChannel_unitaryChannel (pauliStringMatrix_mem_unitaryGroup x)
    (3 / 4 : ℝ) ≤ ((channelSwapTestJointPMF hΦ x y 2048).toOuterMeasure
      {ω | ‖channelFourierEstimate x y ω - channelFourierCoeff Φ x y‖ ≤
        (1 / 2 : ℝ)}).toReal := by
  intro x y Φ hΦ
  have hlog : Real.log (8 / (1 / 4 : ℝ)) ≤ 31 := by
    have h1 : Real.log (8 / (1 / 4 : ℝ)) ≤ (8 / (1 / 4 : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hm : 16 * Real.log (8 / (1 / 4 : ℝ)) / (1 / 2 : ℝ) ^ 2 ≤ (2048 : ℕ) := by
    calc
      16 * Real.log (8 / (1 / 4 : ℝ)) / (1 / 2 : ℝ) ^ 2 =
          64 * Real.log (8 / (1 / 4 : ℝ)) := by ring
      _ ≤ 64 * 31 := by linarith
      _ ≤ (2048 : ℕ) := by norm_num
  have h := lemma_3_estimate_fourier_coeff_channel hΦ x y (ε := 1 / 2) (δ := 1 / 4)
    (by norm_num) (by norm_num) hm
  simpa only [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] using h

end Papers.arxiv_2410_11957
