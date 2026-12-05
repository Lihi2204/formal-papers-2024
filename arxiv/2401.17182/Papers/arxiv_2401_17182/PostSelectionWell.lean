module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbo Li and Christopher Phillips, "Detailed
   Error Analysis of the HHL Algorithm", arXiv:2401.17182 (v1),
   https://arxiv.org/abs/2401.17182. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17182.FinalStateError
public import Papers.arxiv_2401_17182.PostSelectionWellIll
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Error Analysis Under Flag Post-Selection onto `span{|well⟩}` and Unified HHL Error Bound

Formalizes Section 4.3, the third claim of Theorem 1, and the complete three-part HHL error
bound of *Detailed Error Analysis of the HHL
Algorithm* (`arXiv:2401.17182v1` by Xinbo Li and Christopher Phillips) under standard Lean axioms:

- Orthogonal projection `flagProjWell` and three-register projection `projWell` (`PS₂`) onto
  `span{|well⟩}`, two-stage projection absorption `projWell ∘ projWellIll = projWell`,
  self-adjointness, contractivity, and commutation with lifted input-clock unitaries and inverse
  QPE;
- Strict nonvanishing `qpeAmpOfPhase T δ ≠ 0` of the sine-tapered QPE amplitude for all `T ≥ 2`
  and `δ ∈ (-2π, 0]`, guaranteeing unconditional positivity of practical post-selection
  probabilities `practicalProbWell` and `secondStageProbWell` whenever `t₀ ≤ π T` and `|b⟩` lies
  in the well-conditioned subspace;
- Exact matrix inverse vector `HHLCircuit.invB` (`A⁻¹ b`) and unit-normalized solution ket
  `HHLCircuit.normalizedInvB` (`‖A⁻¹ b‖⁻¹ • A⁻¹ b`), proving invertibility `IsUnit cfg.A` for
  positive eigenvalues, eigenbasis expansion, and Euclidean norm formulas;
- Two-stage post-selection analysis in the well-conditioned support regime
  (`∀ j, β_j ≠ 0 → 1 / κ̃ ≤ λ_j`), fidelity amplification by `1 / √p₂ ≥ 1`, and `O(κ / t₀)`
  Euclidean state error bounds both on the three-register space `HHLState` and on the pure
  input/output register `EuclideanSpace ℂ (Fin cfg.dimI)`;
- The unified three-part error theorem `hhl_error_bound` and a joint non-vacuity theorem
  `intended_domain_nonvacuity` on a non-diagonal `4 × 4` Hermitian system with complex
  superposition input where all error bounds are strictly below `1`.

## Main declarations

- `Papers.arxiv_2401_17182.flagProjWell`, `Papers.arxiv_2401_17182.projWell`: orthogonal
  projections onto `span{|well⟩}` on the qutrit flag register and full three-register state space.
- `Papers.arxiv_2401_17182.qpeAmpOfPhase_ne_zero_of_neg_two_pi_lt`: nonvanishing of the QPE
  amplitude on `(-2π, 0]` for `T ≥ 2`.
- `Papers.arxiv_2401_17182.HHLCircuit.invB`,
  `Papers.arxiv_2401_17182.HHLCircuit.normalizedInvB`,
  `Papers.arxiv_2401_17182.HHLCircuit.isUnit_A`: exact inverse solution `A⁻¹ b`, unit
  solution state, and invertibility of `A`.
- `Papers.arxiv_2401_17182.HHLCircuit.idealProbWell`,
  `Papers.arxiv_2401_17182.HHLCircuit.practicalProbWell`,
  `Papers.arxiv_2401_17182.HHLCircuit.secondStageProbWell`,
  `Papers.arxiv_2401_17182.HHLCircuit.idealPostSelectWell`,
  `Papers.arxiv_2401_17182.HHLCircuit.practicalPostSelectWell`: post-selection probabilities and
  normalized states in `span{|well⟩}`.
- `Papers.arxiv_2401_17182.HHLCircuit.norm_practicalPostSelectWell_sub_idealPostSelectWell_le`,
  `Papers.arxiv_2401_17182.HHLCircuit.norm_practicalSolutionI_sub_normalizedInvB_le`:
  post-selected `|well⟩` state and pure register-`I` solution error bounds.
- `Papers.arxiv_2401_17182.hhl_error_bound`,
  `Papers.arxiv_2401_17182.intended_domain_nonvacuity`: unified three-part HHL error bound and
  concrete `4 × 4` non-diagonal joint non-vacuity witness.

## Source correspondence

- `manuscript.tex` (`arXiv:2401.17182v1`), and `\label{eq: x x bar inner product}`.

## Formalization Notes

- In `manuscript.tex` (`arXiv:2401.17182v1`), `\label{eq: bar x1}` and `\label{eq: bar x}` write
  `|Φ̄_f⟩ = A⁻¹ |b⟩ |well⟩` prior to `PS₁` and omit the normalization factor `‖A⁻¹ b‖` on
  `A⁻¹ |b⟩`, stating that both `PS₁` and `PS₂` succeed with probability `1`. Under the circuit
  definition `\label{eq: h(lambda) definition}` and `\label{eq: final state, ideal}`, even when
  `|b⟩` is supported on eigenvalues in `[1 / κ̃, 1]` (so `g(λ_j) = 0`), `|Φ̄_f⟩` retains the
  unrotated `w(λ_j)|nothing⟩` component and `PS₁` succeeds with probability
  `p̄ = ‖A⁻¹ b‖^2 / (4 κ̃^2) ≤ 1 / 4 < 1`. After `PS₁` projects onto `span{|well⟩, |ill⟩}`,
  however, the normalized state is `(‖A⁻¹ b‖⁻¹ • A⁻¹ b) ⊗ |0⟩_C ⊗ |well⟩_S`, so the second-stage
  post-selection `PS₂` onto `span{|well⟩}` indeed has success probability `1` and leaves the ideal
  post-selected state invariant, preserving the entire Section 4.3 derivation verbatim.
-/

public section

open scoped BigOperators ComplexInnerProductSpace Matrix

namespace Papers.arxiv_2401_17182

private lemma inner_single_ite {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    ⟪(EuclideanSpace.single a (1 : ℂ) : EuclideanSpace ℂ ι),
      EuclideanSpace.single b (1 : ℂ)⟫ = if a = b then (1 : ℂ) else 0 := by
  simp [EuclideanSpace.inner_single_left, PiLp.single_apply]

/-! ### Orthogonal Flag Projection onto `span{|well⟩}` -/

private noncomputable def flagProjWellLinear :
    EuclideanSpace ℂ FlagQutrit →ₗ[ℂ] EuclideanSpace ℂ FlagQutrit where
  toFun χ := WithLp.toLp 2 fun s : FlagQutrit ↦
    if s = FlagQutrit.well then χ s else 0
  map_add' χ₁ χ₂ := by
    apply PiLp.ext; intro s
    change (if s = FlagQutrit.well then (χ₁ + χ₂) s else 0) =
      (if s = FlagQutrit.well then χ₁ s else 0) +
        (if s = FlagQutrit.well then χ₂ s else 0)
    split_ifs <;> simp
  map_smul' c χ := by
    apply PiLp.ext; intro s
    change (if s = FlagQutrit.well then (c • χ) s else 0) =
      c * (if s = FlagQutrit.well then χ s else 0)
    split_ifs <;> simp

/-- Orthogonal projection on the qutrit flag register `EuclideanSpace ℂ FlagQutrit` onto
`span{|well⟩}`, preserving the `FlagQutrit.well` amplitude and zeroing `ill` and `nothing`. -/
noncomputable def flagProjWell :
    EuclideanSpace ℂ FlagQutrit →L[ℂ] EuclideanSpace ℂ FlagQutrit :=
  flagProjWellLinear.toContinuousLinearMap

@[simp]
theorem flagProjWell_apply (χ : EuclideanSpace ℂ FlagQutrit) (s : FlagQutrit) :
    flagProjWell χ s = if s = FlagQutrit.well then χ s else 0 := by rfl

/-- Idempotence of the qutrit projection `flagProjWell`. -/
@[simp]
theorem flagProjWell_idem (χ : EuclideanSpace ℂ FlagQutrit) :
    flagProjWell (flagProjWell χ) = flagProjWell χ := by
  apply PiLp.ext; intro s; simp only [flagProjWell_apply]; split_ifs <;> rfl

/-- Absorption identity `flagProjWell (flagProjWellIll χ) = flagProjWell χ`. -/
@[simp]
theorem flagProjWell_flagProjWellIll (χ : EuclideanSpace ℂ FlagQutrit) :
    flagProjWell (flagProjWellIll χ) = flagProjWell χ := by
  apply PiLp.ext; intro s; cases s <;> simp

/-- Absorption identity `flagProjWellIll (flagProjWell χ) = flagProjWell χ`. -/
@[simp]
theorem flagProjWellIll_flagProjWell (χ : EuclideanSpace ℂ FlagQutrit) :
    flagProjWellIll (flagProjWell χ) = flagProjWell χ := by
  apply PiLp.ext; intro s; cases s <;> simp

/-- Projecting `flagState κTilde lam` onto `span{|well⟩}` yields `f(λ)|well⟩`. -/
@[simp]
theorem flagProjWell_flagState (κTilde lam : ℝ) :
    flagProjWell (flagState κTilde lam) =
      (filterF κTilde lam : ℂ) • flagBasis FlagQutrit.well := by
  apply PiLp.ext; intro s; cases s <;> simp

/-- Projecting `flagWellIll κTilde lam` onto `span{|well⟩}` yields `f(λ)|well⟩`. -/
theorem flagProjWell_flagWellIll (κTilde lam : ℝ) :
    flagProjWell (flagWellIll κTilde lam) =
      (filterF κTilde lam : ℂ) • flagBasis FlagQutrit.well := by
  rw [← flagProjWellIll_flagState, flagProjWell_flagProjWellIll, flagProjWell_flagState]

private noncomputable def projWellLinear {N T : ℕ} :
    HHLState N T →ₗ[ℂ] HHLState N T where
  toFun Ψ := WithLp.toLp 2 fun idx : Fin N × Fin T × FlagQutrit ↦
    if idx.2.2 = FlagQutrit.well then Ψ idx else 0
  map_add' Ψ₁ Ψ₂ := by
    apply PiLp.ext; rintro ⟨i, k, s⟩
    change (if s = FlagQutrit.well then (Ψ₁ + Ψ₂) (i, k, s) else 0) =
      (if s = FlagQutrit.well then Ψ₁ (i, k, s) else 0) +
        (if s = FlagQutrit.well then Ψ₂ (i, k, s) else 0)
    split_ifs <;> simp
  map_smul' c Ψ := by
    apply PiLp.ext; rintro ⟨i, k, s⟩
    change (if s = FlagQutrit.well then (c • Ψ) (i, k, s) else 0) =
      c * (if s = FlagQutrit.well then Ψ (i, k, s) else 0)
    split_ifs <;> simp

/-- Orthogonal projection on the three-register space `HHLState N T` onto the subspace where the
flag qutrit lies in `span{|well⟩}`. -/
noncomputable def projWell {N T : ℕ} : HHLState N T →L[ℂ] HHLState N T :=
  projWellLinear.toContinuousLinearMap

@[simp]
theorem projWell_apply {N T : ℕ} (Ψ : HHLState N T)
    (i : Fin N) (k : Fin T) (s : FlagQutrit) :
    projWell Ψ (i, k, s) = if s = FlagQutrit.well then Ψ (i, k, s) else 0 := by rfl

/-- Idempotence `projWell (projWell Ψ) = projWell Ψ` of the `|well⟩`-subspace projection. -/
@[simp]
theorem projWell_idem {N T : ℕ} (Ψ : HHLState N T) :
    projWell (projWell Ψ) = projWell Ψ := by
  apply PiLp.ext; rintro ⟨i, k, s⟩; simp only [projWell_apply]; split_ifs <;> rfl

/-- Two-stage post-selection composition `projWell ∘ projWellIll = projWell` as continuous linear
maps. -/
theorem projWell_comp_projWellIll {N T : ℕ} :
    (projWell : HHLState N T →L[ℂ] HHLState N T).comp projWellIll = projWell := by
  ext Ψ : 1
  apply PiLp.ext; rintro ⟨i, k, s⟩
  cases s <;> simp

/-- Pointwise absorption `projWell (projWellIll Ψ) = projWell Ψ`. -/
@[simp]
theorem projWell_projWellIll {N T : ℕ} (Ψ : HHLState N T) :
    projWell (projWellIll Ψ) = projWell Ψ := by
  apply PiLp.ext; rintro ⟨i, k, s⟩; cases s <;> simp

/-- Pointwise absorption `projWellIll (projWell Ψ) = projWell Ψ`. -/
@[simp]
theorem projWellIll_projWell {N T : ℕ} (Ψ : HHLState N T) :
    projWellIll (projWell Ψ) = projWell Ψ := by
  apply PiLp.ext; rintro ⟨i, k, s⟩; cases s <;> simp

/-- Self-adjointness `⟪projWell Ψ₁, Ψ₂⟫ = ⟪Ψ₁, projWell Ψ₂⟫` of `projWell`. -/
theorem inner_projWell_eq {N T : ℕ} (Ψ₁ Ψ₂ : HHLState N T) :
    ⟪projWell Ψ₁, Ψ₂⟫ = ⟪Ψ₁, projWell Ψ₂⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun s _ ↦ ?_
  change Ψ₂ (i, k, s) * (starRingEnd ℂ) (projWell Ψ₁ (i, k, s)) =
    projWell Ψ₂ (i, k, s) * (starRingEnd ℂ) (Ψ₁ (i, k, s))
  rw [projWell_apply, projWell_apply]; split_ifs <;> simp

/-- Projection inner-product identity `⟪projWell Ψ₁, projWell Ψ₂⟫ = ⟪projWell Ψ₁, Ψ₂⟫`. -/
theorem inner_projWell_projWell {N T : ℕ} (Ψ₁ Ψ₂ : HHLState N T) :
    ⟪projWell Ψ₁, projWell Ψ₂⟫ = ⟪projWell Ψ₁, Ψ₂⟫ := by
  rw [← inner_projWell_eq, projWell_idem]

/-- Squared-norm identity `‖projWell Ψ‖^2 = Re ⟪projWell Ψ, Ψ⟫` for `projWell`. -/
theorem norm_sq_projWell {N T : ℕ} (Ψ : HHLState N T) :
    ‖projWell Ψ‖ ^ 2 = (⟪projWell Ψ, Ψ⟫).re := by
  have h : ((‖projWell Ψ‖ ^ 2 : ℝ) : ℂ) = ⟪projWell Ψ, Ψ⟫ := by
    rw [Complex.ofReal_pow, ← inner_projWell_projWell]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (projWell Ψ)).symm
  have hre := congrArg Complex.re h
  rwa [Complex.ofReal_re] at hre

/-- Norm contractivity `‖projWell Ψ‖ ≤ ‖Ψ‖` of the orthogonal projection `projWell`. -/
theorem norm_projWell_le {N T : ℕ} (Ψ : HHLState N T) : ‖projWell Ψ‖ ≤ ‖Ψ‖ := by
  rcases eq_or_lt_of_le (norm_nonneg (projWell Ψ)) with h0 | hpos
  · linarith [norm_nonneg Ψ]
  · have hsq : ‖projWell Ψ‖ ^ 2 ≤ ‖projWell Ψ‖ * ‖Ψ‖ := by
      rw [norm_sq_projWell]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    nlinarith

/-- Action of `projWell` on a tensor-product ket `ketProd ψ φ χ`. -/
@[simp]
theorem projWell_ketProd {N T : ℕ} (ψ : EuclideanSpace ℂ (Fin N))
    (φ : EuclideanSpace ℂ (Fin T)) (χ : EuclideanSpace ℂ FlagQutrit) :
    projWell (ketProd ψ φ χ) = ketProd ψ φ (flagProjWell χ) := by
  apply PiLp.ext; rintro ⟨i, k, s⟩
  rw [projWell_apply, ketProd_apply, ketProd_apply, flagProjWell_apply]
  split_ifs <;> simp

/-- Action of `projWell` on a product ket carrying `flagState κTilde lam` on the flag register. -/
theorem projWell_ketProd_flagState {N T : ℕ} (ψ : EuclideanSpace ℂ (Fin N))
    (φ : EuclideanSpace ℂ (Fin T)) (κTilde lam : ℝ) :
    projWell (ketProd ψ φ (flagState κTilde lam)) =
      ketProd ψ φ ((filterF κTilde lam : ℂ) • flagBasis FlagQutrit.well) := by
  rw [projWell_ketProd, flagProjWell_flagState]

/-- Commutation of `projWell` with lifted input-clock unitaries `liftICOp U`. -/
theorem projWell_liftICOp {N T : ℕ}
    (U : EuclideanSpace ℂ (Fin N × Fin T) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N × Fin T))
    (Ψ : HHLState N T) :
    projWell (liftICOp U Ψ) = liftICOp U (projWell Ψ) := by
  apply PiLp.ext; rintro ⟨i, k, s⟩
  rw [projWell_apply, liftICOp_apply, liftICOp_apply]
  split_ifs with hs
  · have hslice : (WithLp.toLp 2 fun p : Fin N × Fin T ↦ projWell Ψ (p.1, p.2, s)) =
        WithLp.toLp 2 fun p : Fin N × Fin T ↦ Ψ (p.1, p.2, s) := by
      apply PiLp.ext; rintro ⟨a, b⟩; simp [projWell_apply, hs]
    rw [hslice]
  · have hzero : (WithLp.toLp 2 fun p : Fin N × Fin T ↦ projWell Ψ (p.1, p.2, s)) = 0 := by
      apply PiLp.ext; rintro ⟨a, b⟩; simp [projWell_apply, hs]
    rw [hzero, map_zero]; rfl

namespace HHLCircuit

/-- Commutation of `projWell` with lifted QPE `cfg.qpeFullOp`. -/
theorem projWell_qpeFullOp (cfg : HHLCircuit) (Ψ : HHLState cfg.dimI cfg.dimC) :
    projWell (cfg.qpeFullOp Ψ) = cfg.qpeFullOp (projWell Ψ) := by
  rw [cfg.qpeFullOp_def]; exact projWell_liftICOp cfg.qpeOp Ψ

/-- Commutation of `projWell` with inverse QPE `cfg.qpeFullOp.symm`. -/
theorem projWell_qpeFullOp_symm (cfg : HHLCircuit) (Ψ : HHLState cfg.dimI cfg.dimC) :
    projWell (cfg.qpeFullOp.symm Ψ) = cfg.qpeFullOp.symm (projWell Ψ) := by
  rw [cfg.qpeFullOp_def, liftICOp_symm]; exact projWell_liftICOp cfg.qpeOp.symm Ψ

end HHLCircuit

/-! ### Nonvanishing QPE Amplitude on `(-2π, 0]` and Well-Conditioned Filter Values -/

private lemma sin_clock_angle_pos {T : ℕ} (τ : Fin T) :
    0 < Real.sin (Real.pi / T * ((τ : ℝ) + 1 / 2)) := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (Nat.zero_lt_of_lt τ.isLt)
  have hτ_lt : (τ : ℝ) + 1 / 2 < T := by
    have hle : (τ : ℕ) + 1 ≤ T := τ.isLt
    have hle_r : (τ : ℝ) + 1 ≤ T := by exact_mod_cast hle
    linarith
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  calc Real.pi / T * ((τ : ℝ) + 1 / 2)
      < Real.pi / T * T := mul_lt_mul_of_pos_left hτ_lt (by positivity)
    _ = Real.pi := div_mul_cancel₀ _ hT_pos.ne'

private lemma sin_ne_zero_on_Ioo {x : ℝ} (h1 : -Real.pi < x) (h2 : x < Real.pi) (hx : x ≠ 0) :
    Real.sin x ≠ 0 := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [show Real.sin x = -Real.sin (-x) by rw [Real.sin_neg, neg_neg]]
    exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  · exact absurd rfl hx
  · exact (Real.sin_pos_of_pos_of_lt_pi hpos h2).ne'

/-- Strict nonvanishing `qpeAmpOfPhase T δ ≠ 0` of the sine-tapered QPE amplitude across the
principal negative phase interval `(-2π, 0]` for all clock dimensions `T ≥ 2`. -/
theorem qpeAmpOfPhase_ne_zero_of_neg_two_pi_lt {T : ℕ} (hT : 2 ≤ T) {δ : ℝ}
    (hδ1 : -2 * Real.pi < δ) (hδ2 : δ ≤ 0) : qpeAmpOfPhase T δ ≠ 0 := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hT_ge : (2 : ℝ) ≤ T := by exact_mod_cast hT
  rcases eq_or_lt_of_le hδ2 with rfl | hδ_neg
  · intro hzero
    have hre : (qpeAmpOfPhase T 0).re =
        Real.sqrt 2 / T * ∑ τ : Fin T, Real.sin (Real.pi / T * ((τ : ℝ) + 1 / 2)) := by
      rw [qpeAmpOfPhase_def]
      have hexp : ∀ τ : Fin T,
          ((Real.sin (Real.pi / T * ((τ : ℝ) + 1 / 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((0 / T : ℝ) : ℂ) * ((τ : ℕ) : ℂ)) =
          ((Real.sin (Real.pi / T * ((τ : ℝ) + 1 / 2)) : ℝ) : ℂ) := fun τ ↦ by simp
      simp_rw [hexp, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hsum_pos : 0 < ∑ τ : Fin T, Real.sin (Real.pi / T * ((τ : ℝ) + 1 / 2)) :=
      Finset.sum_pos (fun τ _ ↦ sin_clock_angle_pos τ) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hre_pos : 0 < (qpeAmpOfPhase T 0).re := by rw [hre]; positivity
    rw [hzero, Complex.zero_re] at hre_pos
    exact lt_irrefl 0 hre_pos
  · rcases eq_or_ne δ (-Real.pi) with rfl | hδ_ne_neg_pi
    · intro hzero
      have him : (qpeAmpOfPhase T (-Real.pi)).im =
          -(Real.sqrt 2 / T) *
            ∑ τ : Fin T,
              Real.sin (Real.pi / T * ((τ : ℝ) + 1 / 2)) *
                Real.sin (Real.pi / T * (τ : ℝ)) := by
        rw [qpeAmpOfPhase_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          add_zero, Complex.im_sum]
        have hterm : ∀ τ : Fin T,
            (((Real.sin (Real.pi / T * ((τ : ℝ) + 1 / 2)) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((-Real.pi / T : ℝ) : ℂ) * ((τ : ℕ) : ℂ))).im =
              -(Real.sin (Real.pi / T * ((τ : ℝ) + 1 / 2)) *
                Real.sin (Real.pi / T * (τ : ℝ))) := fun τ ↦ by
          have harg : Complex.I * ((-Real.pi / T : ℝ) : ℂ) * ((τ : ℕ) : ℂ) =
              ((-(Real.pi / T * (τ : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [harg, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
            Complex.exp_ofReal_mul_I_im, Real.sin_neg, mul_neg]
        simp_rw [hterm, Finset.sum_neg_distrib]
        ring
      let f : Fin T → ℝ := fun τ ↦
        Real.sin (Real.pi / T * ((τ : ℝ) + 1 / 2)) * Real.sin (Real.pi / T * (τ : ℝ))
      have hf_nonneg : ∀ τ : Fin T, 0 ≤ f τ := fun τ ↦ by
        refine mul_nonneg (sin_clock_angle_pos τ).le (Real.sin_nonneg_of_nonneg_of_le_pi
          (by positivity) ?_)
        have hτ_le : (τ : ℝ) ≤ T := by exact_mod_cast τ.isLt.le
        calc Real.pi / T * (τ : ℝ)
            ≤ Real.pi / T * T := mul_le_mul_of_nonneg_left hτ_le (by positivity)
          _ = Real.pi := div_mul_cancel₀ _ hT_pos.ne'
      let τ₁ : Fin T := ⟨1, by omega⟩
      have hf1_pos : 0 < f τ₁ := by
        dsimp [f, τ₁]
        refine mul_pos (sin_clock_angle_pos ⟨1, by omega⟩) ?_
        rw [Nat.cast_one, mul_one]
        refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
        exact (div_lt_self Real.pi_pos (by linarith))
      have hsum_pos : 0 < ∑ τ : Fin T, f τ :=
        lt_of_lt_of_le hf1_pos (Finset.single_le_sum (fun τ _ ↦ hf_nonneg τ) (Finset.mem_univ τ₁))
      have him_neg : (qpeAmpOfPhase T (-Real.pi)).im < 0 := by
        rw [him]
        exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hsum_pos
      rw [hzero, Complex.zero_im] at him_neg
      exact lt_irrefl 0 him_neg
    · have h2T_pos : (0 : ℝ) < 2 * T := by positivity
      have hsin1 : Real.sin ((δ + Real.pi) / (2 * T)) ≠ 0 := by
        refine sin_ne_zero_on_Ioo ?_ ?_ ?_
        · rw [lt_div_iff₀ h2T_pos]; nlinarith [Real.pi_pos]
        · rw [div_lt_iff₀ h2T_pos]; nlinarith [Real.pi_pos]
        · exact div_ne_zero (fun h ↦ hδ_ne_neg_pi (by linarith)) h2T_pos.ne'
      have hsin2 : Real.sin ((δ - Real.pi) / (2 * T)) ≠ 0 := by
        refine sin_ne_zero_on_Ioo ?_ ?_ ?_
        · rw [lt_div_iff₀ h2T_pos]; nlinarith [Real.pi_pos]
        · rw [div_lt_iff₀ h2T_pos]; nlinarith [Real.pi_pos]
        · exact div_ne_zero (by linarith [Real.pi_pos]) h2T_pos.ne'
      rw [qpeAmpOfPhase_eq hT hsin1 hsin2]
      have hsin_pi : Real.sin (Real.pi / (2 * T)) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (by positivity)
          (div_lt_self Real.pi_pos (by linarith))).ne'
      have hcos_2T : Real.cos (δ / (2 * T)) ≠ 0 := by
        refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
        · rw [lt_div_iff₀ h2T_pos]; nlinarith [Real.pi_pos]
        · exact (div_neg_of_neg_of_pos hδ_neg h2T_pos).trans (by positivity)
      have hcos_half : Real.cos (δ / 2) ≠ 0 := by
        rw [← Real.sin_add_pi_div_two, show δ / 2 + Real.pi / 2 = (δ + Real.pi) / 2 by ring]
        exact sin_ne_zero_on_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
          (div_ne_zero (fun h ↦ hδ_ne_neg_pi (by linarith)) two_ne_zero)
      have hfrac_ne :
          Real.sin (Real.pi / (2 * T)) * (Real.cos (δ / (2 * T)) * Real.cos (δ / 2)) /
            (Real.sin ((δ + Real.pi) / (2 * T)) * Real.sin ((δ - Real.pi) / (2 * T))) ≠ 0 :=
        div_ne_zero (mul_ne_zero hsin_pi (mul_ne_zero hcos_2T hcos_half)) (mul_ne_zero hsin1 hsin2)
      have hc1 : -((Real.sqrt 2 / T : ℝ) : ℂ) ≠ 0 :=
        neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (by positivity))
      exact mul_ne_zero (mul_ne_zero hc1 (Complex.exp_ne_zero _))
        (Complex.ofReal_ne_zero.mpr hfrac_ne)

/-- Exact reciprocal formula `filterF κTilde lam = 1 / (2 * κTilde * lam)` on the well-conditioned
interval `[1 / κTilde, ∞)` for `0 < κTilde`. -/
theorem filterF_eq_of_one_div_le {κTilde lam : ℝ} (hκ : 0 < κTilde) (hlam : 1 / κTilde ≤ lam) :
    filterF κTilde lam = 1 / (2 * κTilde * lam) := by
  have h12 : 1 / (2 * κTilde) < 1 / κTilde :=
    one_div_lt_one_div_of_lt hκ (by linarith)
  rw [filterF_def]
  split_ifs with h1 h2
  · linarith
  · have heq : lam = 1 / κTilde := le_antisymm h2 hlam
    subst heq
    have harg : Real.pi * κTilde * (1 / κTilde) = Real.pi := by field_simp [hκ.ne']
    have hden : 2 * κTilde * (1 / κTilde) = 2 := by field_simp [hκ.ne']
    rw [harg, hden, Real.cos_pi]; norm_num
  · rfl

/-- Exact vanishing `filterG κTilde lam = 0` of the ill-conditioned filter amplitude on
`[1 / κTilde, ∞)` for `0 < κTilde`. -/
theorem filterG_eq_zero_of_one_div_le {κTilde lam : ℝ} (hκ : 0 < κTilde)
    (hlam : 1 / κTilde ≤ lam) : filterG κTilde lam = 0 := by
  have h12 : 1 / (2 * κTilde) < 1 / κTilde :=
    one_div_lt_one_div_of_lt hκ (by linarith)
  rw [filterG_def]
  split_ifs with h1 h2
  · linarith
  · have heq : lam = 1 / κTilde := le_antisymm h2 hlam
    subst heq
    have harg : Real.pi * κTilde * (1 / κTilde) = Real.pi := by field_simp [hκ.ne']
    rw [harg, Real.sin_pi, mul_zero]
  · rfl

/-- Strict positivity `0 < filterF κTilde lam` for `0 < κTilde` and `1 / κTilde ≤ lam`. -/
theorem filterF_pos_of_one_div_le {κTilde lam : ℝ} (hκ : 0 < κTilde) (hlam : 1 / κTilde ≤ lam) :
    0 < filterF κTilde lam := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (one_div_pos.mpr hκ) hlam
  rw [filterF_eq_of_one_div_le hκ hlam]
  positivity

/-- On the well-conditioned interval `[1 / κTilde, ∞)`, the projected flag ket `flagWellIll` lies
purely along `|well⟩`. -/
theorem flagWellIll_eq_of_one_div_le {κTilde lam : ℝ} (hκ : 0 < κTilde)
    (hlam : 1 / κTilde ≤ lam) :
    flagWellIll κTilde lam = (filterF κTilde lam : ℂ) • flagBasis FlagQutrit.well := by
  rw [flagWellIll_def, filterG_eq_zero_of_one_div_le hκ hlam, Complex.ofReal_zero, zero_smul,
    add_zero]

/-! ### Exact Matrix Inverse and Normalized Solution State -/

namespace HHLCircuit

/-- Unnormalized linear-system solution vector `A⁻¹ b` in `EuclideanSpace ℂ (Fin cfg.dimI)`. -/
noncomputable def invB (cfg : HHLCircuit) : EuclideanSpace ℂ (Fin cfg.dimI) :=
  WithLp.toLp 2 (cfg.A⁻¹ *ᵥ cfg.b.ofLp)

theorem invB_def (cfg : HHLCircuit) :
    cfg.invB = WithLp.toLp 2 (cfg.A⁻¹ *ᵥ cfg.b.ofLp) := by rfl

/-- Unit-normalized linear-system solution ket `‖A⁻¹ b‖⁻¹ • A⁻¹ b` in
`EuclideanSpace ℂ (Fin cfg.dimI)`. -/
noncomputable def normalizedInvB (cfg : HHLCircuit) : EuclideanSpace ℂ (Fin cfg.dimI) :=
  ‖cfg.invB‖⁻¹ • cfg.invB

theorem normalizedInvB_def (cfg : HHLCircuit) :
    cfg.normalizedInvB = ‖cfg.invB‖⁻¹ • cfg.invB := by rfl

/-- Positivity `0 < cfg.eig j` deduced from eigenvalue containment in `[1 / cfg.κ, 1]`. -/
theorem eig_pos_of_mem (cfg : HHLCircuit)
    (heig : ∀ j : Fin cfg.dimI, 1 / cfg.κ ≤ cfg.eig j ∧ cfg.eig j ≤ 1) (j : Fin cfg.dimI) :
    0 < cfg.eig j :=
  lt_of_lt_of_le (one_div_pos.mpr cfg.κ_pos) (heig j).1

/-- Invertibility `IsUnit cfg.A` of the Hermitian system matrix `cfg.A` whenever all eigenvalues
are strictly positive. -/
theorem isUnit_A (cfg : HHLCircuit) (heig_pos : ∀ j : Fin cfg.dimI, 0 < cfg.eig j) :
    IsUnit cfg.A := by
  have hdiag : (RCLike.ofReal ∘ cfg.hA.eigenvalues : Fin cfg.dimI → ℂ) =
      fun j ↦ (cfg.eig j : ℂ) := by ext j; simp [cfg.eig_def]
  let U : Matrix (Fin cfg.dimI) (Fin cfg.dimI) ℂ :=
    (cfg.hA.eigenvectorUnitary : Matrix (Fin cfg.dimI) (Fin cfg.dimI) ℂ)
  have hspec : cfg.A =
      U * Matrix.diagonal (fun j ↦ (cfg.eig j : ℂ)) * star U := by
    have hs := cfg.hA.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply] at hs
    rwa [hdiag] at hs
  set D : Matrix (Fin cfg.dimI) (Fin cfg.dimI) ℂ := Matrix.diagonal fun j ↦ (cfg.eig j : ℂ)
  set Dinv : Matrix (Fin cfg.dimI) (Fin cfg.dimI) ℂ :=
    Matrix.diagonal fun j ↦ ((cfg.eig j : ℂ))⁻¹
  have hDD : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin cfg.dimI) (α := ℂ) using 2
    ext j
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (heig_pos j).ne')
  have hDD' : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin cfg.dimI) (α := ℂ) using 2
    ext j
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (heig_pos j).ne')
  have hU1 : U * star U = 1 := Unitary.coe_mul_star_self cfg.hA.eigenvectorUnitary
  have hU2 : star U * U = 1 := Unitary.coe_star_mul_self cfg.hA.eigenvectorUnitary
  refine isUnit_iff_exists.mpr ⟨U * Dinv * star U, ?_, ?_⟩
  · calc cfg.A * (U * Dinv * star U)
        = U * (D * (star U * U) * Dinv) * star U := by rw [hspec]; simp only [Matrix.mul_assoc]
      _ = U * (D * Dinv) * star U := by rw [hU2, Matrix.mul_one]
      _ = U * star U := by rw [hDD, Matrix.mul_one]
      _ = 1 := hU1
  · calc (U * Dinv * star U) * cfg.A
        = U * (Dinv * (star U * U) * D) * star U := by rw [hspec]; simp only [Matrix.mul_assoc]
      _ = U * (Dinv * D) * star U := by rw [hU2, Matrix.mul_one]
      _ = U * star U := by rw [hDD', Matrix.mul_one]
      _ = 1 := hU1

/-- Linear-system solution identity `cfg.A *ᵥ cfg.invB.ofLp = cfg.b.ofLp`. -/
theorem mulVec_invB (cfg : HHLCircuit) (heig_pos : ∀ j : Fin cfg.dimI, 0 < cfg.eig j) :
    cfg.A *ᵥ cfg.invB.ofLp = cfg.b.ofLp := by
  have hdet : IsUnit cfg.A.det := (Matrix.isUnit_iff_isUnit_det cfg.A).mp (cfg.isUnit_A heig_pos)
  rw [invB_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv cfg.A hdet, Matrix.one_mulVec]

/-- Eigenbasis expansion `cfg.invB = ∑ j, (β_j / λ_j) • |u_j⟩` of `A⁻¹ b`. -/
theorem invB_eq_sum (cfg : HHLCircuit) (heig_pos : ∀ j : Fin cfg.dimI, 0 < cfg.eig j) :
    cfg.invB = ∑ j : Fin cfg.dimI, (cfg.beta j / (cfg.eig j : ℂ)) • cfg.u j := by
  have hdet : IsUnit cfg.A.det := (Matrix.isUnit_iff_isUnit_det cfg.A).mp (cfg.isUnit_A heig_pos)
  let rhs : EuclideanSpace ℂ (Fin cfg.dimI) :=
    ∑ j : Fin cfg.dimI, (cfg.beta j / (cfg.eig j : ℂ)) • cfg.u j
  have hmul : cfg.A *ᵥ rhs.ofLp = cfg.b.ofLp := by
    dsimp [rhs]
    rw [WithLp.ofLp_sum, Matrix.mulVec_sum]
    have hb := congrArg WithLp.ofLp cfg.b_eq_sum_beta_smul_u
    rw [WithLp.ofLp_sum] at hb
    rw [hb]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_ne : (cfg.eig j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (heig_pos j).ne'
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, cfg.mulVec_u j, smul_smul, div_mul_cancel₀ _ hj_ne,
      WithLp.ofLp_smul]
  apply WithLp.ofLp_injective 2
  calc cfg.invB.ofLp
      = cfg.A⁻¹ *ᵥ cfg.b.ofLp := rfl
    _ = cfg.A⁻¹ *ᵥ (cfg.A *ᵥ rhs.ofLp) := by rw [hmul]
    _ = (cfg.A⁻¹ * cfg.A) *ᵥ rhs.ofLp := by rw [Matrix.mulVec_mulVec]
    _ = rhs.ofLp := by rw [Matrix.nonsing_inv_mul cfg.A hdet, Matrix.one_mulVec]

/-- Squared Euclidean norm `‖cfg.invB‖^2 = ∑ j, ‖β_j‖^2 / λ_j^2` of `A⁻¹ b`. -/
theorem norm_sq_invB (cfg : HHLCircuit) (heig_pos : ∀ j : Fin cfg.dimI, 0 < cfg.eig j) :
    ‖cfg.invB‖ ^ 2 = ∑ j : Fin cfg.dimI, ‖cfg.beta j‖ ^ 2 / cfg.eig j ^ 2 := by
  rw [cfg.invB_eq_sum heig_pos, norm_sq_sum_smul_of_orthonormal cfg.u_orthonormal]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (heig_pos j), div_pow]

/-- Strict positivity `0 < ‖cfg.invB‖` of the Euclidean norm of `A⁻¹ b`. -/
theorem invB_pos (cfg : HHLCircuit) (heig_pos : ∀ j : Fin cfg.dimI, 0 < cfg.eig j) :
    0 < ‖cfg.invB‖ := by
  have hex : ∃ j : Fin cfg.dimI, 0 < ‖cfg.beta j‖ ^ 2 := by
    by_contra h; push Not at h
    have hz : ∀ j : Fin cfg.dimI, ‖cfg.beta j‖ ^ 2 = 0 := fun j ↦
      le_antisymm (h j) (sq_nonneg _)
    have hsum := cfg.sum_norm_sq_beta
    simp [hz] at hsum
  obtain ⟨j₀, hj₀⟩ := hex
  have hsq_pos : 0 < ‖cfg.invB‖ ^ 2 := by
    rw [cfg.norm_sq_invB heig_pos]
    exact lt_of_lt_of_le (div_pos hj₀ (sq_pos_of_pos (heig_pos j₀)))
      (Finset.single_le_sum (f := fun j : Fin cfg.dimI ↦ ‖cfg.beta j‖ ^ 2 / cfg.eig j ^ 2)
        (fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j₀))
  nlinarith [norm_nonneg cfg.invB]

/-- Unit Euclidean norm `‖cfg.normalizedInvB‖ = 1` of the normalized exact solution ket. -/
theorem norm_normalizedInvB (cfg : HHLCircuit) (heig_pos : ∀ j : Fin cfg.dimI, 0 < cfg.eig j) :
    ‖cfg.normalizedInvB‖ = 1 := by
  have hpos := cfg.invB_pos heig_pos
  rw [normalizedInvB_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
    inv_mul_cancel₀ hpos.ne']

/-- Scaled linear-system equation `cfg.A *ᵥ cfg.normalizedInvB.ofLp = ‖cfg.invB‖⁻¹ • cfg.b.ofLp`.
-/
theorem mulVec_normalizedInvB (cfg : HHLCircuit) (heig_pos : ∀ j : Fin cfg.dimI, 0 < cfg.eig j) :
    cfg.A *ᵥ cfg.normalizedInvB.ofLp = (‖cfg.invB‖⁻¹ : ℂ) • cfg.b.ofLp := by
  have hsmul : cfg.normalizedInvB.ofLp = (‖cfg.invB‖⁻¹ : ℂ) • cfg.invB.ofLp := by
    ext i; simp [normalizedInvB_def, Complex.real_smul]
  rw [hsmul, Matrix.mulVec_smul, cfg.mulVec_invB heig_pos]

/-! ### Well-Conditioned Support Regime and Post-Selection onto `|well⟩` -/

/-- Ideal post-selection probability `∑_j ‖β_j‖^2 f(λ_j)^2` onto `span{|well⟩}`. -/
noncomputable def idealProbWell (cfg : HHLCircuit) : ℝ :=
  cfg.expectEig (fun j ↦ filterF cfg.κTilde (cfg.eig j) ^ 2)

theorem idealProbWell_def (cfg : HHLCircuit) :
    cfg.idealProbWell = cfg.expectEig (fun j ↦ filterF cfg.κTilde (cfg.eig j) ^ 2) := by rfl

/-- Expansion of `projWell cfg.idealFinalState` in the eigenbasis of `A`. -/
theorem projWell_idealFinalState (cfg : HHLCircuit) :
    projWell cfg.idealFinalState =
      ∑ j : Fin cfg.dimI, cfg.beta j •
        ketProd (cfg.u j) (EuclideanSpace.single ⟨0, cfg.dimC_pos⟩ 1)
          ((filterF cfg.κTilde (cfg.eig j) : ℂ) • flagBasis FlagQutrit.well) := by
  rw [cfg.idealFinalState_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, projWell_ketProd_flagState]

/-- Identification `cfg.idealProbWell = ‖projWell cfg.idealFinalState‖^2`. -/
theorem idealProbWell_eq_norm_sq (cfg : HHLCircuit) :
    cfg.idealProbWell = ‖projWell cfg.idealFinalState‖ ^ 2 := by
  rw [cfg.projWell_idealFinalState]
  let w : Fin cfg.dimI → HHLState cfg.dimI cfg.dimC := fun j ↦
    ketProd (cfg.u j) (EuclideanSpace.single ⟨0, cfg.dimC_pos⟩ 1) (flagBasis FlagQutrit.well)
  have horth : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]; intro j₁ j₂
    simp [w, inner_ketProd, cfg.inner_u_eq_ite]
  have hsum : (∑ j : Fin cfg.dimI, cfg.beta j •
      ketProd (cfg.u j) (EuclideanSpace.single ⟨0, cfg.dimC_pos⟩ 1)
        ((filterF cfg.κTilde (cfg.eig j) : ℂ) • flagBasis FlagQutrit.well)) =
      ∑ j : Fin cfg.dimI, (cfg.beta j * (filterF cfg.κTilde (cfg.eig j) : ℂ)) • w j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [ketProd_smul_right, smul_smul]
  rw [hsum, norm_sq_sum_smul_of_orthonormal horth, idealProbWell_def, expectEig_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Nonnegativity `0 ≤ cfg.idealProbWell`. -/
theorem idealProbWell_nonneg (cfg : HHLCircuit) : 0 ≤ cfg.idealProbWell :=
  cfg.expectEig_nonneg fun _ ↦ sq_nonneg _

/-- Monotonicity `cfg.idealProbWell ≤ cfg.idealProbWellIll`. -/
theorem idealProbWell_le_idealProbWellIll (cfg : HHLCircuit) :
    cfg.idealProbWell ≤ cfg.idealProbWellIll := by
  rw [idealProbWell_def, idealProbWellIll_def]
  exact cfg.expectEig_mono fun _ ↦ le_add_of_nonneg_right (sq_nonneg _)

/-- Universal upper bound `cfg.idealProbWellIll ≤ 1 / 4` for every HHL circuit `cfg`. -/
theorem idealProbWellIll_le_one_fourth (cfg : HHLCircuit) : cfg.idealProbWellIll ≤ 1 / 4 := by
  rw [← cfg.expectEig_const (1 / 4), idealProbWellIll_def]
  exact cfg.expectEig_mono fun _ ↦ filterF_sq_add_filterG_sq_le_one_fourth cfg.κTilde_pos

/-- Universal upper bound `cfg.idealProbWell ≤ 1 / 4` for every HHL circuit `cfg`. -/
theorem idealProbWell_le_one_fourth (cfg : HHLCircuit) : cfg.idealProbWell ≤ 1 / 4 :=
  cfg.idealProbWell_le_idealProbWellIll.trans cfg.idealProbWellIll_le_one_fourth

/-- Practical post-selection probability `∑_j ‖β_j‖^2 ∑_k ‖α_{k|j}‖^2 f(λ̃_k)^2` onto
`span{|well⟩}`. -/
noncomputable def practicalProbWell (cfg : HHLCircuit) : ℝ :=
  cfg.expectQPE (fun k _ ↦ filterF cfg.κTilde (cfg.approxEig k) ^ 2)

theorem practicalProbWell_def (cfg : HHLCircuit) :
    cfg.practicalProbWell =
      cfg.expectQPE (fun k _ ↦ filterF cfg.κTilde (cfg.approxEig k) ^ 2) := by rfl

/-- Expansion of `projWell cfg.preInvQPEState` prior to inverse QPE. -/
theorem projWell_preInvQPEState (cfg : HHLCircuit) :
    projWell cfg.preInvQPEState =
      ∑ j : Fin cfg.dimI, cfg.beta j •
        ∑ k : Fin cfg.dimC, cfg.qpeAmp k j •
          ketProd (cfg.u j) (EuclideanSpace.single k 1)
            ((filterF cfg.κTilde (cfg.approxEig k) : ℂ) • flagBasis FlagQutrit.well) := by
  rw [cfg.preInvQPEState_def, cfg.preInvQPEStateWith_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_sum]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, projWell_ketProd_flagState]

/-- Expansion of `projWell cfg.practicalFinalState` under inverse QPE. -/
theorem projWell_practicalFinalState (cfg : HHLCircuit) :
    projWell cfg.practicalFinalState =
      cfg.qpeFullOp.symm (∑ j : Fin cfg.dimI, cfg.beta j •
        ∑ k : Fin cfg.dimC, cfg.qpeAmp k j •
          ketProd (cfg.u j) (EuclideanSpace.single k 1)
            ((filterF cfg.κTilde (cfg.approxEig k) : ℂ) • flagBasis FlagQutrit.well)) := by
  rw [cfg.practicalFinalState_def, cfg.projWell_qpeFullOp_symm, cfg.projWell_preInvQPEState]

/-- Identification `cfg.practicalProbWell = ‖projWell cfg.practicalFinalState‖^2`. -/
theorem practicalProbWell_eq_norm_sq (cfg : HHLCircuit) :
    cfg.practicalProbWell = ‖projWell cfg.practicalFinalState‖ ^ 2 := by
  rw [cfg.practicalFinalState_def, cfg.projWell_qpeFullOp_symm, cfg.qpeFullOp.symm.norm_map,
    cfg.projWell_preInvQPEState]
  let w : Fin cfg.dimI × Fin cfg.dimC → HHLState cfg.dimI cfg.dimC := fun p ↦
    ketProd (cfg.u p.1) (EuclideanSpace.single p.2 1) (flagBasis FlagQutrit.well)
  have horth : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]; rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩
    dsimp [w]
    rw [inner_ketProd, cfg.inner_u_eq_ite, inner_single_ite, inner_flagBasis]
    split_ifs <;> simp_all
  have hsum : (∑ j : Fin cfg.dimI, cfg.beta j • ∑ k : Fin cfg.dimC, cfg.qpeAmp k j •
      ketProd (cfg.u j) (EuclideanSpace.single k 1)
        ((filterF cfg.κTilde (cfg.approxEig k) : ℂ) • flagBasis FlagQutrit.well)) =
      ∑ p : Fin cfg.dimI × Fin cfg.dimC,
        (cfg.beta p.1 * cfg.qpeAmp p.2 p.1 *
          (filterF cfg.κTilde (cfg.approxEig p.2) : ℂ)) • w p := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ketProd_smul_right, smul_smul, smul_smul, mul_assoc]
  rw [hsum, norm_sq_sum_smul_of_orthonormal horth, Fintype.sum_prod_type, practicalProbWell_def,
    expectQPE_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_assoc]

/-- Nonnegativity `0 ≤ cfg.practicalProbWell`. -/
theorem practicalProbWell_nonneg (cfg : HHLCircuit) : 0 ≤ cfg.practicalProbWell :=
  cfg.expectQPE_nonneg fun _ _ ↦ sq_nonneg _

/-- Monotonicity `cfg.practicalProbWell ≤ cfg.practicalProbWellIll`. -/
theorem practicalProbWell_le_practicalProbWellIll (cfg : HHLCircuit) :
    cfg.practicalProbWell ≤ cfg.practicalProbWellIll := by
  rw [practicalProbWell_def, practicalProbWellIll_def]
  exact cfg.expectQPE_mono fun _ _ ↦ le_add_of_nonneg_right (sq_nonneg _)

/-- Second-stage post-selection probability `p₂ = ‖projWell cfg.practicalPostSelectWellIll‖^2`
of obtaining `|well⟩` conditioned on having projected onto `span{|well⟩, |ill⟩}`. -/
noncomputable def secondStageProbWell (cfg : HHLCircuit) : ℝ :=
  ‖projWell cfg.practicalPostSelectWellIll‖ ^ 2

theorem secondStageProbWell_def (cfg : HHLCircuit) :
    cfg.secondStageProbWell = ‖projWell cfg.practicalPostSelectWellIll‖ ^ 2 := by rfl

/-- Action of `projWell` on the first-stage post-selected state `practicalPostSelectWellIll`. -/
theorem projWell_practicalPostSelectWellIll (cfg : HHLCircuit) :
    projWell cfg.practicalPostSelectWellIll =
      ((Real.sqrt cfg.practicalProbWellIll)⁻¹ : ℂ) • projWell cfg.practicalFinalState := by
  rw [cfg.practicalPostSelectWellIll_def, map_smul, projWell_projWellIll]

/-- Bayes ratio identity
`cfg.secondStageProbWell = cfg.practicalProbWell / cfg.practicalProbWellIll` for the two-stage
post-selection probability. -/
theorem secondStageProbWell_eq_div (cfg : HHLCircuit) :
    cfg.secondStageProbWell = cfg.practicalProbWell / cfg.practicalProbWellIll := by
  have hp1 : 0 < cfg.practicalProbWellIll := cfg.practicalProbWellIll_pos
  have hsp1 : 0 < Real.sqrt cfg.practicalProbWellIll := Real.sqrt_pos.mpr hp1
  rw [secondStageProbWell_def, cfg.projWell_practicalPostSelectWellIll, norm_smul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsp1, mul_pow, inv_pow, Real.sq_sqrt hp1.le,
    ← cfg.practicalProbWell_eq_norm_sq, div_eq_inv_mul]

/-- Upper bound `cfg.secondStageProbWell ≤ 1` on the second-stage post-selection probability. -/
theorem secondStageProbWell_le_one (cfg : HHLCircuit) : cfg.secondStageProbWell ≤ 1 := by
  rw [secondStageProbWell_def]
  have hle : ‖projWell cfg.practicalPostSelectWellIll‖ ≤ 1 :=
    (norm_projWell_le _).trans_eq cfg.norm_practicalPostSelectWellIll
  nlinarith [norm_nonneg (projWell cfg.practicalPostSelectWellIll)]

/-- Normalized ideal state post-selected onto `span{|well⟩}`. -/
noncomputable def idealPostSelectWell (cfg : HHLCircuit) : HHLState cfg.dimI cfg.dimC :=
  ((Real.sqrt cfg.idealProbWell)⁻¹ : ℂ) • projWell cfg.idealFinalState

theorem idealPostSelectWell_def (cfg : HHLCircuit) :
    cfg.idealPostSelectWell =
      ((Real.sqrt cfg.idealProbWell)⁻¹ : ℂ) • projWell cfg.idealFinalState := by rfl

/-- Normalized practical state post-selected onto `span{|well⟩}` via the two-stage `PS₂ ∘ PS₁`
protocol. -/
noncomputable def practicalPostSelectWell (cfg : HHLCircuit) : HHLState cfg.dimI cfg.dimC :=
  ((Real.sqrt cfg.secondStageProbWell)⁻¹ : ℂ) • projWell cfg.practicalPostSelectWellIll

theorem practicalPostSelectWell_def (cfg : HHLCircuit) :
    cfg.practicalPostSelectWell =
      ((Real.sqrt cfg.secondStageProbWell)⁻¹ : ℂ) • projWell cfg.practicalPostSelectWellIll := by
  rfl

/-- Equivalence between two-stage post-selection `PS₂ (PS₁ |Φ_f⟩)` and direct post-selection onto
`span{|well⟩}` from `practicalFinalState`. -/
theorem practicalPostSelectWell_eq_from_final (cfg : HHLCircuit) :
    cfg.practicalPostSelectWell =
      ((Real.sqrt cfg.practicalProbWell)⁻¹ : ℂ) • projWell cfg.practicalFinalState := by
  have hp1 : 0 < cfg.practicalProbWellIll := cfg.practicalProbWellIll_pos
  have hsp1 : Real.sqrt cfg.practicalProbWellIll ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
  rw [practicalPostSelectWell_def, cfg.projWell_practicalPostSelectWellIll, smul_smul,
    cfg.secondStageProbWell_eq_div, Real.sqrt_div cfg.practicalProbWell_nonneg]
  congr 1
  rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  rw [inv_div, div_eq_mul_inv]
  calc Real.sqrt cfg.practicalProbWellIll * (Real.sqrt cfg.practicalProbWell)⁻¹ *
        (Real.sqrt cfg.practicalProbWellIll)⁻¹
      = (Real.sqrt cfg.practicalProbWellIll * (Real.sqrt cfg.practicalProbWellIll)⁻¹) *
          (Real.sqrt cfg.practicalProbWell)⁻¹ := by ring
    _ = (Real.sqrt cfg.practicalProbWell)⁻¹ := by rw [mul_inv_cancel₀ hsp1, one_mul]

/-- In the well-conditioned support regime `∀ j, β_j ≠ 0 → 1 / κ̃ ≤ λ_j`, the ideal `|well⟩` and
`span{|well⟩, |ill⟩}` post-selection probabilities coincide. -/
theorem idealProbWell_eq_idealProbWellIll (cfg : HHLCircuit)
    (hwell : ∀ j : Fin cfg.dimI, cfg.beta j ≠ 0 → 1 / cfg.κTilde ≤ cfg.eig j) :
    cfg.idealProbWell = cfg.idealProbWellIll := by
  rw [idealProbWell_def, idealProbWellIll_def, expectEig_def, expectEig_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases eq_or_ne (cfg.beta j) 0 with h0 | hne
  · simp [h0]
  · rw [filterG_eq_zero_of_one_div_le cfg.κTilde_pos (hwell j hne)]; ring

/-- Strict positivity `0 < cfg.idealProbWell` when `|b⟩` lies in the well-conditioned subspace. -/
theorem idealProbWell_pos (cfg : HHLCircuit)
    (hwell : ∀ j : Fin cfg.dimI, cfg.beta j ≠ 0 → 1 / cfg.κTilde ≤ cfg.eig j) :
    0 < cfg.idealProbWell := by
  rw [cfg.idealProbWell_eq_idealProbWellIll hwell]
  exact cfg.idealProbWellIll_pos

/-- Exact formula `cfg.idealProbWell = ‖cfg.invB‖^2 / (4 * cfg.κTilde^2)` in the well-conditioned
support regime. -/
theorem idealProbWell_eq_invB (cfg : HHLCircuit) (heig_pos : ∀ j : Fin cfg.dimI, 0 < cfg.eig j)
    (hwell : ∀ j : Fin cfg.dimI, cfg.beta j ≠ 0 → 1 / cfg.κTilde ≤ cfg.eig j) :
    cfg.idealProbWell = ‖cfg.invB‖ ^ 2 / (4 * cfg.κTilde ^ 2) := by
  rw [idealProbWell_def, expectEig_def, cfg.norm_sq_invB heig_pos, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases eq_or_ne (cfg.beta j) 0 with h0 | hne
  · simp [h0]
  · rw [filterF_eq_of_one_div_le cfg.κTilde_pos (hwell j hne)]; ring

/-- Equality `projWell cfg.idealFinalState = projWellIll cfg.idealFinalState` when `|b⟩` has
support in `[1 / κ̃, ∞)`. -/
theorem projWell_idealFinalState_eq_projWellIll (cfg : HHLCircuit)
    (hwell : ∀ j : Fin cfg.dimI, cfg.beta j ≠ 0 → 1 / cfg.κTilde ≤ cfg.eig j) :
    projWell cfg.idealFinalState = projWellIll cfg.idealFinalState := by
  rw [cfg.projWell_idealFinalState, cfg.projWellIll_idealFinalState]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases eq_or_ne (cfg.beta j) 0 with h0 | hne
  · simp [h0]
  · rw [flagWellIll_eq_of_one_div_le cfg.κTilde_pos (hwell j hne)]

/-- Invariance `projWell cfg.idealPostSelectWellIll = cfg.idealPostSelectWellIll` under `PS₂` in
the well-conditioned support regime. -/
theorem projWell_idealPostSelectWellIll (cfg : HHLCircuit)
    (hwell : ∀ j : Fin cfg.dimI, cfg.beta j ≠ 0 → 1 / cfg.κTilde ≤ cfg.eig j) :
    projWell cfg.idealPostSelectWellIll = cfg.idealPostSelectWellIll := by
  rw [cfg.idealPostSelectWellIll_def, map_smul, projWell_projWellIll,
    cfg.projWell_idealFinalState_eq_projWellIll hwell]

/-- Ideal second-stage post-selection probability `‖projWell cfg.idealPostSelectWellIll‖^2 = 1`
in the well-conditioned support regime. -/
theorem norm_sq_projWell_idealPostSelectWellIll (cfg : HHLCircuit)
    (hwell : ∀ j : Fin cfg.dimI, cfg.beta j ≠ 0 → 1 / cfg.κTilde ≤ cfg.eig j) :
    ‖projWell cfg.idealPostSelectWellIll‖ ^ 2 = 1 := by
  rw [cfg.projWell_idealPostSelectWellIll hwell, cfg.norm_idealPostSelectWellIll, one_pow]

/-- Coincidence `cfg.idealPostSelectWell = cfg.idealPostSelectWellIll` of the ideal post-selected
states in `span{|well⟩}` and `span{|well⟩, |ill⟩}` under well-conditioned support. -/
theorem idealPostSelectWell_eq_idealPostSelectWellIll (cfg : HHLCircuit)
    (hwell : ∀ j : Fin cfg.dimI, cfg.beta j ≠ 0 → 1 / cfg.κTilde ≤ cfg.eig j) :
    cfg.idealPostSelectWell = cfg.idealPostSelectWellIll := by
  rw [idealPostSelectWell_def, idealPostSelectWellIll_def,
    cfg.idealProbWell_eq_idealProbWellIll hwell,
    cfg.projWell_idealFinalState_eq_projWellIll hwell]

/-- Unit Euclidean norm `‖cfg.idealPostSelectWell‖ = 1` in the well-conditioned support regime. -/
theorem norm_idealPostSelectWell (cfg : HHLCircuit)
    (hwell : ∀ j : Fin cfg.dimI, cfg.beta j ≠ 0 → 1 / cfg.κTilde ≤ cfg.eig j) :
    ‖cfg.idealPostSelectWell‖ = 1 := by
  rw [cfg.idealPostSelectWell_eq_idealPostSelectWellIll hwell, cfg.norm_idealPostSelectWellIll]

/-- Identification of `cfg.idealPostSelectWell` with the product ket
`normalizedInvB ⊗ |0⟩_C ⊗ |well⟩_S` encoding the exact normalized linear-system solution. -/
theorem idealPostSelectWell_eq_normalizedInvB (cfg : HHLCircuit)
    (heig_pos : ∀ j : Fin cfg.dimI, 0 < cfg.eig j)
    (hwell : ∀ j : Fin cfg.dimI, cfg.beta j ≠ 0 → 1 / cfg.κTilde ≤ cfg.eig j) :
    cfg.idealPostSelectWell =
      ketProd cfg.normalizedInvB (EuclideanSpace.single ⟨0, cfg.dimC_pos⟩ 1)
        (flagBasis FlagQutrit.well) := by
  have hinv_pos : 0 < ‖cfg.invB‖ := cfg.invB_pos heig_pos
  have hκ_pos : 0 < cfg.κTilde := cfg.κTilde_pos
  have hκ_ne : (cfg.κTilde : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ_pos.ne'
  have hsqrt : (Real.sqrt cfg.idealProbWell)⁻¹ = 2 * cfg.κTilde * ‖cfg.invB‖⁻¹ := by
    rw [cfg.idealProbWell_eq_invB heig_pos hwell, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq hinv_pos.le,
      show (4 * cfg.κTilde ^ 2 : ℝ) = (2 * cfg.κTilde) ^ 2 by ring,
      Real.sqrt_sq (by positivity), inv_div, div_eq_mul_inv]
  have hproj : projWell cfg.idealFinalState =
      (((2 : ℂ) * (cfg.κTilde : ℂ))⁻¹) •
        ketProd cfg.invB (EuclideanSpace.single ⟨0, cfg.dimC_pos⟩ 1)
          (flagBasis FlagQutrit.well) := by
    rw [cfg.projWell_idealFinalState, cfg.invB_eq_sum heig_pos, ketProd_sum_left, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ketProd_smul_left, ketProd_smul_right, smul_smul, smul_smul]
    congr 1
    rcases eq_or_ne (cfg.beta j) 0 with h0 | hne
    · simp [h0]
    · rw [filterF_eq_of_one_div_le hκ_pos (hwell j hne)]
      have hj_ne : (cfg.eig j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (heig_pos j).ne'
      push_cast
      field_simp [hκ_ne, hj_ne]
  have hnorm_smul : cfg.normalizedInvB = ((‖cfg.invB‖⁻¹ : ℝ) : ℂ) • cfg.invB := by
    ext i; simp [normalizedInvB_def, Complex.real_smul]
  rw [idealPostSelectWell_def, ← Complex.ofReal_inv, hsqrt, hproj, smul_smul, hnorm_smul,
    ketProd_smul_left]
  congr 1
  push_cast
  field_simp [hκ_ne]

/-- Unconditional strict positivity `0 < cfg.practicalProbWell` for all `cfg.t₀ ≤ π * cfg.dimC`
when eigenvalues are at most `1` and `|b⟩` lies in the well-conditioned subspace. -/
theorem practicalProbWell_pos (cfg : HHLCircuit) (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC)
    (heig_le : ∀ j : Fin cfg.dimI, cfg.eig j ≤ 1)
    (hwell : ∀ j : Fin cfg.dimI, cfg.beta j ≠ 0 → 1 / cfg.κTilde ≤ cfg.eig j) :
    0 < cfg.practicalProbWell := by
  have hex : ∃ j : Fin cfg.dimI, cfg.beta j ≠ 0 := by
    by_contra h; push Not at h
    have hsum := cfg.sum_norm_sq_beta
    simp [h] at hsum
  obtain ⟨j₀, hj₀_ne⟩ := hex
  have hj₀_well : 1 / cfg.κTilde ≤ cfg.eig j₀ := hwell j₀ hj₀_ne
  have hj₀_pos : 0 < cfg.eig j₀ := lt_of_lt_of_le (one_div_pos.mpr cfg.κTilde_pos) hj₀_well
  let x : ℝ := cfg.eig j₀ * cfg.t₀ / (2 * Real.pi)
  have hx_pos : 0 < x := by dsimp [x]; positivity [cfg.ht₀, Real.pi_pos]
  let m : ℕ := ⌈x⌉₊
  have hm_le_sub : m ≤ cfg.dimC - 1 := by
    refine Nat.ceil_le.mpr ?_
    have hT2 : 2 ≤ cfg.dimC := cfg.two_le_dimC
    have hT2_r : (2 : ℝ) ≤ cfg.dimC := by exact_mod_cast hT2
    have hsub_cast : ((cfg.dimC - 1 : ℕ) : ℝ) = (cfg.dimC : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ cfg.dimC), Nat.cast_one]
    have hx_le_half : x ≤ (cfg.dimC : ℝ) / 2 := by
      dsimp [x]
      have hprod : cfg.eig j₀ * cfg.t₀ ≤ Real.pi * cfg.dimC := by
        calc cfg.eig j₀ * cfg.t₀ ≤ 1 * (Real.pi * cfg.dimC) :=
              mul_le_mul (heig_le j₀) ht₀ cfg.ht₀.le zero_le_one
          _ = Real.pi * cfg.dimC := one_mul _
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      linarith
    rw [hsub_cast]; linarith
  have hm_lt : m < cfg.dimC := Nat.lt_of_le_of_lt hm_le_sub (Nat.sub_lt cfg.dimC_pos zero_lt_one)
  let k₀ : Fin cfg.dimC := ⟨m, hm_lt⟩
  have hle_ceil : x ≤ (k₀ : ℝ) := Nat.le_ceil x
  have hceil_lt : (k₀ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
  have happrox_ge : 1 / cfg.κTilde ≤ cfg.approxEig k₀ := by
    refine hj₀_well.trans ?_
    rw [cfg.approxEig_def]
    have hmul := mul_le_mul_of_nonneg_left hle_ceil
      (by positivity [cfg.ht₀] : (0 : ℝ) ≤ 2 * Real.pi / cfg.t₀)
    have hlhs : 2 * Real.pi / cfg.t₀ * x = cfg.eig j₀ := by
      dsimp [x]; field_simp [cfg.ht₀.ne', Real.pi_pos.ne']
    rwa [hlhs] at hmul
  have hf_pos : 0 < filterF cfg.κTilde (cfg.approxEig k₀) ^ 2 :=
    sq_pos_of_pos (filterF_pos_of_one_div_le cfg.κTilde_pos happrox_ge)
  have hδ1 : -2 * Real.pi < cfg.phaseError k₀ j₀ := by
    rw [cfg.phaseError_def]
    have hmul := mul_lt_mul_of_pos_left hceil_lt (by positivity : (0 : ℝ) < 2 * Real.pi)
    have hrhs : 2 * Real.pi * (x + 1) = cfg.eig j₀ * cfg.t₀ + 2 * Real.pi := by
      dsimp [x]; field_simp [Real.pi_pos.ne']
    linarith
  have hδ2 : cfg.phaseError k₀ j₀ ≤ 0 := by
    rw [cfg.phaseError_def]
    have hmul := mul_le_mul_of_nonneg_left hle_ceil (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    have hlhs : 2 * Real.pi * x = cfg.eig j₀ * cfg.t₀ := by
      dsimp [x]; field_simp [Real.pi_pos.ne']
    linarith
  have hamp_ne : cfg.qpeAmp k₀ j₀ ≠ 0 := by
    rw [qpeAmp_eq_qpeAmpOfPhase]
    exact qpeAmpOfPhase_ne_zero_of_neg_two_pi_lt cfg.two_le_dimC hδ1 hδ2
  have hterm_pos :
      0 < ‖cfg.beta j₀‖ ^ 2 *
        (‖cfg.qpeAmp k₀ j₀‖ ^ 2 * filterF cfg.κTilde (cfg.approxEig k₀) ^ 2) :=
    mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hj₀_ne))
      (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hamp_ne)) hf_pos)
  rw [practicalProbWell_def, expectQPE_def]
  refine lt_of_lt_of_le ?_
    (Finset.single_le_sum
      (f := fun j : Fin cfg.dimI ↦ ‖cfg.beta j‖ ^ 2 *
        ∑ k : Fin cfg.dimC, ‖cfg.qpeAmp k j‖ ^ 2 * filterF cfg.κTilde (cfg.approxEig k) ^ 2)
      (fun _ _ ↦ mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      (Finset.mem_univ j₀))
  exact lt_of_lt_of_le hterm_pos
    (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum
        (f := fun k : Fin cfg.dimC ↦
          ‖cfg.qpeAmp k j₀‖ ^ 2 * filterF cfg.κTilde (cfg.approxEig k) ^ 2)
        (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (Finset.mem_univ k₀))
      (sq_nonneg _))

/-- Unconditional strict positivity `0 < cfg.secondStageProbWell` of the second-stage
post-selection probability `p₂` for all `cfg.t₀ ≤ π * cfg.dimC`. -/
theorem secondStageProbWell_pos (cfg : HHLCircuit) (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC)
    (heig_le : ∀ j : Fin cfg.dimI, cfg.eig j ≤ 1)
    (hwell : ∀ j : Fin cfg.dimI, cfg.beta j ≠ 0 → 1 / cfg.κTilde ≤ cfg.eig j) :
    0 < cfg.secondStageProbWell := by
  rw [cfg.secondStageProbWell_eq_div]
  exact div_pos (cfg.practicalProbWell_pos ht₀ heig_le hwell) cfg.practicalProbWellIll_pos

/-- Unit Euclidean norm `‖cfg.practicalPostSelectWell‖ = 1` for all `cfg.t₀ ≤ π * cfg.dimC` in the
well-conditioned support regime. -/
theorem norm_practicalPostSelectWell (cfg : HHLCircuit) (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC)
    (heig_le : ∀ j : Fin cfg.dimI, cfg.eig j ≤ 1)
    (hwell : ∀ j : Fin cfg.dimI, cfg.beta j ≠ 0 → 1 / cfg.κTilde ≤ cfg.eig j) :
    ‖cfg.practicalPostSelectWell‖ = 1 := by
  have hp2 : 0 < Real.sqrt cfg.secondStageProbWell :=
    Real.sqrt_pos.mpr (cfg.secondStageProbWell_pos ht₀ heig_le hwell)
  have hnorm : ‖projWell cfg.practicalPostSelectWellIll‖ = Real.sqrt cfg.secondStageProbWell := by
    rw [cfg.secondStageProbWell_def, Real.sqrt_sq (norm_nonneg _)]
  rw [practicalPostSelectWell_def, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hp2, hnorm, inv_mul_cancel₀ hp2.ne']

/-- Projection-invariance of the first-stage inner product
`⟪projWell cfg.practicalPostSelectWellIll, cfg.idealPostSelectWellIll⟫ =
⟪cfg.practicalPostSelectWellIll, cfg.idealPostSelectWellIll⟫` under well-conditioned support. -/
theorem inner_projWell_practicalPostSelectWellIll_ideal (cfg : HHLCircuit)
    (hwell : ∀ j : Fin cfg.dimI, cfg.beta j ≠ 0 → 1 / cfg.κTilde ≤ cfg.eig j) :
    ⟪projWell cfg.practicalPostSelectWellIll, cfg.idealPostSelectWellIll⟫ =
      ⟪cfg.practicalPostSelectWellIll, cfg.idealPostSelectWellIll⟫ := by
  rw [inner_projWell_eq, cfg.projWell_idealPostSelectWellIll hwell]

/-- Exact amplification identity
`⟪cfg.practicalPostSelectWell, cfg.idealPostSelectWell⟫ =
(√p₂)⁻¹ * ⟪cfg.practicalPostSelectWellIll, cfg.idealPostSelectWellIll⟫`. -/
theorem inner_practicalPostSelectWell_idealPostSelectWell (cfg : HHLCircuit)
    (hwell : ∀ j : Fin cfg.dimI, cfg.beta j ≠ 0 → 1 / cfg.κTilde ≤ cfg.eig j) :
    ⟪cfg.practicalPostSelectWell, cfg.idealPostSelectWell⟫ =
      ((Real.sqrt cfg.secondStageProbWell)⁻¹ : ℂ) *
        ⟪cfg.practicalPostSelectWellIll, cfg.idealPostSelectWellIll⟫ := by
  rw [practicalPostSelectWell_def, cfg.idealPostSelectWell_eq_idealPostSelectWellIll hwell,
    inner_smul_left, map_inv₀, Complex.conj_ofReal,
    cfg.inner_projWell_practicalPostSelectWellIll_ideal hwell]

/-- Monotonicity of the real inner product under second-stage post-selection onto `span{|well⟩}`:
`Re ⟪x₁, x̄₁⟫ ≤ Re ⟪x₂, x̄₂⟫`. -/
theorem re_inner_practicalPostSelectWell_ge_re_inner_wellIll (cfg : HHLCircuit)
    (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC) (heig_le : ∀ j : Fin cfg.dimI, cfg.eig j ≤ 1)
    (hwell : ∀ j : Fin cfg.dimI, cfg.beta j ≠ 0 → 1 / cfg.κTilde ≤ cfg.eig j) :
    Complex.re ⟪cfg.practicalPostSelectWellIll, cfg.idealPostSelectWellIll⟫ ≤
      Complex.re ⟪cfg.practicalPostSelectWell, cfg.idealPostSelectWell⟫ := by
  have hp2_pos : 0 < cfg.secondStageProbWell := cfg.secondStageProbWell_pos ht₀ heig_le hwell
  have hsp2_pos : 0 < Real.sqrt cfg.secondStageProbWell := Real.sqrt_pos.mpr hp2_pos
  have hsp2_le : Real.sqrt cfg.secondStageProbWell ≤ 1 :=
    Real.sqrt_le_one.mpr cfg.secondStageProbWell_le_one
  have hinv_ge : 1 ≤ (Real.sqrt cfg.secondStageProbWell)⁻¹ :=
    (one_le_inv₀ hsp2_pos).mpr hsp2_le
  rw [cfg.inner_practicalPostSelectWell_idealPostSelectWell hwell, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact le_mul_of_one_le_left
    cfg.re_inner_practicalPostSelectWellIll_idealPostSelectWellIll_nonneg hinv_ge

/-- Quadratic fidelity lower bound
`1 - postSelectErrorConst Cκ * (κ / t₀)^2 ≤ Re ⟪cfg.practicalPostSelectWell,
cfg.idealPostSelectWell⟫` under post-selection onto `span{|well⟩}`. -/
theorem re_inner_practicalPostSelectWell_idealPostSelectWell_ge (cfg : HHLCircuit) {Cκ : ℝ}
    (hκTilde : cfg.κTilde ≤ Cκ * cfg.κ) (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC)
    (heig : ∀ j : Fin cfg.dimI, 1 / cfg.κ ≤ cfg.eig j ∧ cfg.eig j ≤ 1)
    (hwell : ∀ j : Fin cfg.dimI, cfg.beta j ≠ 0 → 1 / cfg.κTilde ≤ cfg.eig j) :
    1 - postSelectErrorConst Cκ * (cfg.κ / cfg.t₀) ^ 2 ≤
      Complex.re ⟪cfg.practicalPostSelectWell, cfg.idealPostSelectWell⟫ :=
  (cfg.re_inner_practicalPostSelectWellIll_idealPostSelectWellIll_ge hκTilde ht₀ heig).trans
    (cfg.re_inner_practicalPostSelectWell_ge_re_inner_wellIll ht₀ (fun j ↦ (heig j).2) hwell)

/-- Euclidean distance upper bound
`‖cfg.practicalPostSelectWell - cfg.idealPostSelectWell‖ ≤
√(2 * postSelectErrorConst Cκ) * (κ / t₀)` between the practical and ideal states post-selected
onto `span{|well⟩}`. -/
theorem norm_practicalPostSelectWell_sub_idealPostSelectWell_le (cfg : HHLCircuit) {Cκ : ℝ}
    (hκTilde : cfg.κTilde ≤ Cκ * cfg.κ) (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC)
    (heig : ∀ j : Fin cfg.dimI, 1 / cfg.κ ≤ cfg.eig j ∧ cfg.eig j ≤ 1)
    (hwell : ∀ j : Fin cfg.dimI, cfg.beta j ≠ 0 → 1 / cfg.κTilde ≤ cfg.eig j) :
    ‖cfg.practicalPostSelectWell - cfg.idealPostSelectWell‖ ≤
      Real.sqrt (2 * postSelectErrorConst Cκ) * (cfg.κ / cfg.t₀) := by
  rw [norm_sub_eq_of_norm_eq_one
    (cfg.norm_practicalPostSelectWell ht₀ (fun j ↦ (heig j).2) hwell)
    (cfg.norm_idealPostSelectWell hwell)]
  have hfid := cfg.re_inner_practicalPostSelectWell_idealPostSelectWell_ge hκTilde ht₀ heig hwell
  have hle : 2 * (1 - Complex.re ⟪cfg.practicalPostSelectWell, cfg.idealPostSelectWell⟫) ≤
      (2 * postSelectErrorConst Cκ) * (cfg.κ / cfg.t₀) ^ 2 := by linarith
  calc Real.sqrt (2 * (1 - Complex.re ⟪cfg.practicalPostSelectWell, cfg.idealPostSelectWell⟫))
      ≤ Real.sqrt ((2 * postSelectErrorConst Cκ) * (cfg.κ / cfg.t₀) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = Real.sqrt (2 * postSelectErrorConst Cκ) * (cfg.κ / cfg.t₀) := by
        rw [Real.sqrt_mul (mul_pos zero_lt_two (postSelectErrorConst_pos Cκ)).le,
          Real.sqrt_sq (div_nonneg cfg.κ_pos.le cfg.ht₀.le)]

/-! ### Pure Register-`I` Solution State Extraction -/

/-- Subnormalized solution vector on register `I` extracted at clock state `|0⟩_C` and flag state
`|well⟩_S` from `practicalPostSelectWell`. -/
noncomputable def practicalSubnormalizedSolutionI (cfg : HHLCircuit) :
    EuclideanSpace ℂ (Fin cfg.dimI) :=
  WithLp.toLp 2 fun i ↦ cfg.practicalPostSelectWell (i, ⟨0, cfg.dimC_pos⟩, FlagQutrit.well)

theorem practicalSubnormalizedSolutionI_def (cfg : HHLCircuit) :
    cfg.practicalSubnormalizedSolutionI =
      WithLp.toLp 2 fun i ↦
        cfg.practicalPostSelectWell (i, ⟨0, cfg.dimC_pos⟩, FlagQutrit.well) := by rfl

@[simp]
theorem practicalSubnormalizedSolutionI_apply (cfg : HHLCircuit) (i : Fin cfg.dimI) :
    cfg.practicalSubnormalizedSolutionI i =
      cfg.practicalPostSelectWell (i, ⟨0, cfg.dimC_pos⟩, FlagQutrit.well) := by rfl

/-- Unit-normalized solution ket on register `I` obtained by normalizing
`practicalSubnormalizedSolutionI`. -/
noncomputable def practicalSolutionI (cfg : HHLCircuit) : EuclideanSpace ℂ (Fin cfg.dimI) :=
  ‖cfg.practicalSubnormalizedSolutionI‖⁻¹ • cfg.practicalSubnormalizedSolutionI

theorem practicalSolutionI_def (cfg : HHLCircuit) :
    cfg.practicalSolutionI =
      ‖cfg.practicalSubnormalizedSolutionI‖⁻¹ • cfg.practicalSubnormalizedSolutionI := by rfl

/-- Inner-product identity matching `⟪cfg.practicalSubnormalizedSolutionI, cfg.normalizedInvB⟫`
on register `I` with `⟪cfg.practicalPostSelectWell, cfg.idealPostSelectWell⟫` on `HHLState`. -/
theorem inner_practicalSubnormalizedSolutionI_normalizedInvB (cfg : HHLCircuit)
    (heig_pos : ∀ j : Fin cfg.dimI, 0 < cfg.eig j)
    (hwell : ∀ j : Fin cfg.dimI, cfg.beta j ≠ 0 → 1 / cfg.κTilde ≤ cfg.eig j) :
    ⟪cfg.practicalSubnormalizedSolutionI, cfg.normalizedInvB⟫ =
      ⟪cfg.practicalPostSelectWell, cfg.idealPostSelectWell⟫ := by
  rw [cfg.idealPostSelectWell_eq_normalizedInvB heig_pos hwell]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  symm
  rw [Finset.sum_eq_single ⟨0, cfg.dimC_pos⟩
    (fun k _ hk ↦ by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hk0 : EuclideanSpace.single ⟨0, cfg.dimC_pos⟩ (1 : ℂ) k = 0 := by
        rw [PiLp.single_apply, ite_eq_right_iff]
        exact fun h ↦ absurd h hk
      change ketProd cfg.normalizedInvB (EuclideanSpace.single ⟨0, cfg.dimC_pos⟩ 1)
          (flagBasis FlagQutrit.well) (i, k, s) * _ = 0
      rw [ketProd_apply, hk0, mul_zero, zero_mul, zero_mul])
    (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
  rw [Finset.sum_eq_single FlagQutrit.well
    (fun s _ hs ↦ by
      change ketProd cfg.normalizedInvB (EuclideanSpace.single ⟨0, cfg.dimC_pos⟩ 1)
          (flagBasis FlagQutrit.well) (i, ⟨0, cfg.dimC_pos⟩, s) * _ = 0
      simp [ketProd_apply, flagBasis_apply, eq_comm, hs])
    (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
  change ketProd cfg.normalizedInvB (EuclideanSpace.single ⟨0, cfg.dimC_pos⟩ 1)
      (flagBasis FlagQutrit.well) (i, ⟨0, cfg.dimC_pos⟩, FlagQutrit.well) *
      (starRingEnd ℂ) (cfg.practicalPostSelectWell (i, ⟨0, cfg.dimC_pos⟩, FlagQutrit.well)) =
    cfg.normalizedInvB i * (starRingEnd ℂ) (cfg.practicalSubnormalizedSolutionI i)
  simp [ketProd_apply]

private lemma slice_norm_le {N T : ℕ} (Ψ : HHLState N T) (k₀ : Fin T) (s₀ : FlagQutrit) :
    ‖(WithLp.toLp 2 fun i : Fin N ↦ Ψ (i, k₀, s₀) : EuclideanSpace ℂ (Fin N))‖ ≤ ‖Ψ‖ := by
  let v : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 fun i : Fin N ↦ Ψ (i, k₀, s₀)
  have hsq : ‖v‖ ^ 2 ≤ ‖Ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact Finset.single_le_sum
      (f := fun p : Fin T × FlagQutrit ↦ ‖Ψ.ofLp (i, p)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (k₀, s₀))
  nlinarith [norm_nonneg v, norm_nonneg Ψ]

/-- Universal norm bound `‖cfg.practicalSubnormalizedSolutionI‖ ≤ 1`. -/
theorem norm_practicalSubnormalizedSolutionI_le_one (cfg : HHLCircuit) :
    ‖cfg.practicalSubnormalizedSolutionI‖ ≤ 1 := by
  refine (slice_norm_le cfg.practicalPostSelectWell ⟨0, cfg.dimC_pos⟩ FlagQutrit.well).trans ?_
  rw [practicalPostSelectWell_def, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), cfg.secondStageProbWell_def,
    Real.sqrt_sq (norm_nonneg _)]
  rcases eq_or_lt_of_le (norm_nonneg (projWell cfg.practicalPostSelectWellIll)) with h0 | hpos
  · rw [← h0]; norm_num
  · rw [inv_mul_cancel₀ hpos.ne']

/-- Error bound on register `I` between `cfg.practicalSubnormalizedSolutionI` and
`cfg.normalizedInvB` for all `cfg.t₀ ≤ π * cfg.dimC`. -/
theorem norm_practicalSubnormalizedSolutionI_sub_normalizedInvB_le (cfg : HHLCircuit) {Cκ : ℝ}
    (hκTilde : cfg.κTilde ≤ Cκ * cfg.κ) (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC)
    (heig : ∀ j : Fin cfg.dimI, 1 / cfg.κ ≤ cfg.eig j ∧ cfg.eig j ≤ 1)
    (hwell : ∀ j : Fin cfg.dimI, cfg.beta j ≠ 0 → 1 / cfg.κTilde ≤ cfg.eig j) :
    ‖cfg.practicalSubnormalizedSolutionI - cfg.normalizedInvB‖ ≤
      Real.sqrt (2 * postSelectErrorConst Cκ) * (cfg.κ / cfg.t₀) := by
  have heq : cfg.practicalSubnormalizedSolutionI - cfg.normalizedInvB =
      WithLp.toLp 2 fun i : Fin cfg.dimI ↦
        (cfg.practicalPostSelectWell - cfg.idealPostSelectWell)
          (i, ⟨0, cfg.dimC_pos⟩, FlagQutrit.well) := by
    rw [cfg.idealPostSelectWell_eq_normalizedInvB (cfg.eig_pos_of_mem heig) hwell]
    apply PiLp.ext; intro i
    change cfg.practicalSubnormalizedSolutionI i - cfg.normalizedInvB i =
      cfg.practicalPostSelectWell (i, ⟨0, cfg.dimC_pos⟩, FlagQutrit.well) -
        ketProd cfg.normalizedInvB (EuclideanSpace.single ⟨0, cfg.dimC_pos⟩ 1)
          (flagBasis FlagQutrit.well) (i, ⟨0, cfg.dimC_pos⟩, FlagQutrit.well)
    simp [ketProd_apply]
  rw [heq]
  exact (slice_norm_le _ _ _).trans
    (cfg.norm_practicalPostSelectWell_sub_idealPostSelectWell_le hκTilde ht₀ heig hwell)

/-- Strict positivity `0 < ‖cfg.practicalSubnormalizedSolutionI‖` whenever
`postSelectErrorConst Cκ * (cfg.κ / cfg.t₀)^2 < 1`. -/
theorem practicalSubnormalizedSolutionI_pos (cfg : HHLCircuit) {Cκ : ℝ}
    (hκTilde : cfg.κTilde ≤ Cκ * cfg.κ) (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC)
    (heig : ∀ j : Fin cfg.dimI, 1 / cfg.κ ≤ cfg.eig j ∧ cfg.eig j ≤ 1)
    (hwell : ∀ j : Fin cfg.dimI, cfg.beta j ≠ 0 → 1 / cfg.κTilde ≤ cfg.eig j)
    (herr : postSelectErrorConst Cκ * (cfg.κ / cfg.t₀) ^ 2 < 1) :
    0 < ‖cfg.practicalSubnormalizedSolutionI‖ := by
  have heig_pos := cfg.eig_pos_of_mem heig
  have hre : 0 < Complex.re ⟪cfg.practicalSubnormalizedSolutionI, cfg.normalizedInvB⟫ := by
    rw [cfg.inner_practicalSubnormalizedSolutionI_normalizedInvB heig_pos hwell]
    linarith [cfg.re_inner_practicalPostSelectWell_idealPostSelectWell_ge hκTilde ht₀ heig hwell]
  have hle : Complex.re ⟪cfg.practicalSubnormalizedSolutionI, cfg.normalizedInvB⟫ ≤
      ‖cfg.practicalSubnormalizedSolutionI‖ := by
    calc Complex.re ⟪cfg.practicalSubnormalizedSolutionI, cfg.normalizedInvB⟫
        ≤ ‖⟪cfg.practicalSubnormalizedSolutionI, cfg.normalizedInvB⟫‖ := Complex.re_le_norm _
      _ ≤ ‖cfg.practicalSubnormalizedSolutionI‖ * ‖cfg.normalizedInvB‖ := norm_inner_le_norm _ _
      _ = ‖cfg.practicalSubnormalizedSolutionI‖ := by
          rw [cfg.norm_normalizedInvB heig_pos, mul_one]
  exact lt_of_lt_of_le hre hle

/-- Unit Euclidean norm `‖cfg.practicalSolutionI‖ = 1` whenever
`postSelectErrorConst Cκ * (cfg.κ / cfg.t₀)^2 < 1`. -/
theorem norm_practicalSolutionI (cfg : HHLCircuit) {Cκ : ℝ}
    (hκTilde : cfg.κTilde ≤ Cκ * cfg.κ) (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC)
    (heig : ∀ j : Fin cfg.dimI, 1 / cfg.κ ≤ cfg.eig j ∧ cfg.eig j ≤ 1)
    (hwell : ∀ j : Fin cfg.dimI, cfg.beta j ≠ 0 → 1 / cfg.κTilde ≤ cfg.eig j)
    (herr : postSelectErrorConst Cκ * (cfg.κ / cfg.t₀) ^ 2 < 1) :
    ‖cfg.practicalSolutionI‖ = 1 := by
  have hpos := cfg.practicalSubnormalizedSolutionI_pos hκTilde ht₀ heig hwell herr
  rw [practicalSolutionI_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
    inv_mul_cancel₀ hpos.ne']

/-- Euclidean error bound
`‖cfg.practicalSolutionI - cfg.normalizedInvB‖ ≤ √(2 * postSelectErrorConst Cκ) * (κ / t₀)`
for the normalized pure register-`I` solution ket whenever
`postSelectErrorConst Cκ * (cfg.κ / cfg.t₀)^2 < 1`. -/
theorem norm_practicalSolutionI_sub_normalizedInvB_le (cfg : HHLCircuit) {Cκ : ℝ}
    (hκTilde : cfg.κTilde ≤ Cκ * cfg.κ) (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC)
    (heig : ∀ j : Fin cfg.dimI, 1 / cfg.κ ≤ cfg.eig j ∧ cfg.eig j ≤ 1)
    (hwell : ∀ j : Fin cfg.dimI, cfg.beta j ≠ 0 → 1 / cfg.κTilde ≤ cfg.eig j)
    (herr : postSelectErrorConst Cκ * (cfg.κ / cfg.t₀) ^ 2 < 1) :
    ‖cfg.practicalSolutionI - cfg.normalizedInvB‖ ≤
      Real.sqrt (2 * postSelectErrorConst Cκ) * (cfg.κ / cfg.t₀) := by
  have heig_pos := cfg.eig_pos_of_mem heig
  have hpos := cfg.practicalSubnormalizedSolutionI_pos hκTilde ht₀ heig hwell herr
  have hinv_ge : 1 ≤ ‖cfg.practicalSubnormalizedSolutionI‖⁻¹ :=
    (one_le_inv₀ hpos).mpr cfg.norm_practicalSubnormalizedSolutionI_le_one
  have hsmul : cfg.practicalSolutionI =
      ((‖cfg.practicalSubnormalizedSolutionI‖⁻¹ : ℝ) : ℂ) •
        cfg.practicalSubnormalizedSolutionI := by
    ext i; simp [practicalSolutionI_def, Complex.real_smul]
  have hre_sub : 1 - postSelectErrorConst Cκ * (cfg.κ / cfg.t₀) ^ 2 ≤
      Complex.re ⟪cfg.practicalSubnormalizedSolutionI, cfg.normalizedInvB⟫ := by
    rw [cfg.inner_practicalSubnormalizedSolutionI_normalizedInvB heig_pos hwell]
    exact cfg.re_inner_practicalPostSelectWell_idealPostSelectWell_ge hκTilde ht₀ heig hwell
  have hre_nonneg : 0 ≤ Complex.re ⟪cfg.practicalSubnormalizedSolutionI, cfg.normalizedInvB⟫ := by
    linarith
  have hre_sol : 1 - postSelectErrorConst Cκ * (cfg.κ / cfg.t₀) ^ 2 ≤
      Complex.re ⟪cfg.practicalSolutionI, cfg.normalizedInvB⟫ := by
    rw [hsmul, inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact hre_sub.trans (le_mul_of_one_le_left hre_nonneg hinv_ge)
  rw [norm_sub_eq_of_norm_eq_one (cfg.norm_practicalSolutionI hκTilde ht₀ heig hwell herr)
    (cfg.norm_normalizedInvB heig_pos)]
  have hle : 2 * (1 - Complex.re ⟪cfg.practicalSolutionI, cfg.normalizedInvB⟫) ≤
      (2 * postSelectErrorConst Cκ) * (cfg.κ / cfg.t₀) ^ 2 := by linarith
  calc Real.sqrt (2 * (1 - Complex.re ⟪cfg.practicalSolutionI, cfg.normalizedInvB⟫))
      ≤ Real.sqrt ((2 * postSelectErrorConst Cκ) * (cfg.κ / cfg.t₀) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = Real.sqrt (2 * postSelectErrorConst Cκ) * (cfg.κ / cfg.t₀) := by
        rw [Real.sqrt_mul (mul_pos zero_lt_two (postSelectErrorConst_pos Cκ)).le,
          Real.sqrt_sq (div_nonneg cfg.κ_pos.le cfg.ht₀.le)]

end HHLCircuit

/-! ### Unified Error Bound and Joint Intended-Domain Non-Vacuity -/

/-- Unified three-part HHL state-preparation error bound establishing `O(κ / t₀)` Euclidean
accuracy without post-selection, under flag post-selection onto `span{|well⟩, |ill⟩}`, and under
flag post-selection onto `span{|well⟩}` for inputs supported on the well-conditioned subspace. -/
theorem hhl_error_bound (cfg : HHLCircuit) {Cκ : ℝ}
    (hκTilde : cfg.κTilde ≤ Cκ * cfg.κ) (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC)
    (heig : ∀ j : Fin cfg.dimI, 1 / cfg.κ ≤ cfg.eig j ∧ cfg.eig j ≤ 1) :
    ‖cfg.practicalFinalState - cfg.idealFinalState‖ ≤
        Real.sqrt (2 * finalStateErrorConst Cκ) * (cfg.κ / cfg.t₀) ∧
      ‖cfg.practicalPostSelectWellIll - cfg.idealPostSelectWellIll‖ ≤
        Real.sqrt (2 * postSelectErrorConst Cκ) * (cfg.κ / cfg.t₀) ∧
      ((∀ j : Fin cfg.dimI, cfg.beta j ≠ 0 → 1 / cfg.κTilde ≤ cfg.eig j) →
        ‖cfg.practicalPostSelectWell - cfg.idealPostSelectWell‖ ≤
          Real.sqrt (2 * postSelectErrorConst Cκ) * (cfg.κ / cfg.t₀)) := by
  have hCκ : 0 < Cκ :=
    pos_of_mul_pos_left (lt_of_lt_of_le cfg.κTilde_pos hκTilde) cfg.κ_pos.le
  exact ⟨norm_practicalFinalState_sub_idealFinalState_le cfg hCκ hκTilde ht₀ heig,
    cfg.norm_practicalPostSelectWellIll_sub_idealPostSelectWellIll_le hκTilde ht₀ heig,
    fun hwell ↦
      cfg.norm_practicalPostSelectWell_sub_idealPostSelectWell_le hκTilde ht₀ heig hwell⟩

private noncomputable def witnessMatrix : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ := fun i j ↦
  match i.1, j.1 with
  | 0, 0 => 3 / 4
  | 0, 1 => -1 / 4
  | 1, 0 => -1 / 4
  | 1, 1 => 3 / 4
  | 2, 2 => 7 / 8
  | 2, 3 => -1 / 8
  | 3, 2 => -1 / 8
  | 3, 3 => 7 / 8
  | _, _ => 0

private lemma witnessMatrix_isHermitian : witnessMatrix.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessMatrix, Matrix.conjTranspose_apply]

private lemma witnessMatrix_cubic :
    (witnessMatrix - (1 / 2 : ℂ) • (1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)) *
      (witnessMatrix - (3 / 4 : ℂ) • (1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)) *
      (witnessMatrix - (1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private noncomputable def witnessInput : EuclideanSpace ℂ (Fin (2 ^ 2)) :=
  WithLp.toLp 2 fun i : Fin (2 ^ 2) ↦
    match i.1 with
    | 0 => 3 / 5
    | 2 => (4 / 5 : ℂ) * Complex.I
    | _ => 0

private lemma norm_witnessInput : ‖witnessInput‖ = 1 := by
  have hsq : ‖witnessInput‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    change ∑ i : Fin 4, ‖witnessInput i‖ ^ 2 = 1
    rw [Fin.sum_univ_four]
    simp [witnessInput]
    norm_num
  nlinarith [norm_nonneg witnessInput]

private noncomputable def witnessCircuit : HHLCircuit where
  n := 2
  n_t := 11
  hn := by decide
  hnt := by decide
  A := witnessMatrix
  hA := witnessMatrix_isHermitian
  κ := 2
  κTilde := 2
  t₀ := 1024 * Real.pi
  hκ := by norm_num
  hκTilde := by norm_num
  ht₀ := by positivity [Real.pi_pos]
  b := witnessInput
  hb := norm_witnessInput

/-- Joint intended-domain non-vacuity: there exists a `4 × 4` non-diagonal Hermitian HHL circuit
instance with complex superposition input satisfying all hypotheses of `hhl_error_bound`, the
strict half-spectrum clock-cutoff theorem `norm_practicalFinalStateCutoff_sub_idealFinalState_le`,
and the pure register-`I` solution theorem `norm_practicalSolutionI_sub_normalizedInvB_le`
simultaneously, with every resulting error upper bound strictly below `1`. -/
theorem intended_domain_nonvacuity :
    ∃ (cfg : HHLCircuit) (h2 : 2 < cfg.dimI),
      cfg.dimI = 4 ∧
      cfg.A ⟨0, cfg.dimI_pos⟩ ⟨1, cfg.two_le_dimI⟩ ≠ 0 ∧
      cfg.b ⟨0, cfg.dimI_pos⟩ ≠ 0 ∧
      cfg.b ⟨2, h2⟩ ≠ 0 ∧
      cfg.κTilde ≤ 1 * cfg.κ ∧
      cfg.t₀ ≤ 2 * Real.pi * (1 / 4) * cfg.dimC ∧
      cfg.t₀ ≤ Real.pi * cfg.dimC ∧
      cfg.dimC ≤ 2 * 1024 ∧
      (∀ j : Fin cfg.dimI, 1 / cfg.κ ≤ cfg.eig j ∧ cfg.eig j ≤ 1) ∧
      (∀ j : Fin cfg.dimI, cfg.beta j ≠ 0 → 1 / cfg.κTilde ≤ cfg.eig j) ∧
      postSelectErrorConst 1 * (cfg.κ / cfg.t₀) ^ 2 < 1 ∧
      Real.sqrt (2 * finalStateErrorConst 1) * (cfg.κ / cfg.t₀) < 1 ∧
      Real.sqrt (2 * cutoffFinalStateErrorConst 1 (1 / 4)) * (cfg.κ / cfg.t₀) < 1 ∧
      Real.sqrt (2 * postSelectErrorConst 1) * (cfg.κ / cfg.t₀) < 1 := by
  let cfg := witnessCircuit
  have hdimI : cfg.dimI = 4 := by decide
  have hdimC : cfg.dimC = 2048 := by decide
  have h2 : 2 < cfg.dimI := by decide
  have heig : ∀ j : Fin cfg.dimI, 1 / cfg.κ ≤ cfg.eig j ∧ cfg.eig j ≤ 1 := by
    intro j
    let v : Fin (2 ^ 2) → ℂ := (cfg.u j).ofLp
    have hv_ne : v ≠ 0 := by
      intro hv0
      have h0 : cfg.u j = 0 := WithLp.ofLp_injective 2 hv0
      have hn := cfg.norm_u j
      rw [h0, norm_zero] at hn
      norm_num at hn
    have hAv : witnessMatrix *ᵥ v = (cfg.eig j : ℂ) • v := cfg.mulVec_u j
    have hshift : ∀ c : ℂ,
        (witnessMatrix - c • (1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)) *ᵥ v =
          ((cfg.eig j : ℂ) - c) • v := fun c ↦ by
      rw [Matrix.sub_mulVec, hAv, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
    have hzero :
        (((cfg.eig j : ℂ) - 1 / 2) * ((cfg.eig j : ℂ) - 3 / 4) * ((cfg.eig j : ℂ) - 1)) • v =
          0 := by
      have hcub := congrArg (fun M ↦ M *ᵥ v) witnessMatrix_cubic
      simp only [Matrix.zero_mulVec] at hcub
      rw [← Matrix.mulVec_mulVec,
        show (witnessMatrix - (1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)) =
          witnessMatrix - (1 : ℂ) • 1 by simp,
        hshift 1, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, hshift (3 / 4),
        Matrix.mulVec_smul, hshift (1 / 2), smul_smul, smul_smul] at hcub
      have hcomm : ((cfg.eig j : ℂ) - 1) * ((cfg.eig j : ℂ) - 3 / 4) *
          ((cfg.eig j : ℂ) - 1 / 2) =
          ((cfg.eig j : ℂ) - 1 / 2) * ((cfg.eig j : ℂ) - 3 / 4) *
            ((cfg.eig j : ℂ) - 1) := by ring
      rwa [hcomm] at hcub
    have hroot :
        ((cfg.eig j : ℂ) - 1 / 2) * ((cfg.eig j : ℂ) - 3 / 4) * ((cfg.eig j : ℂ) - 1) = 0 :=
      (smul_eq_zero.mp hzero).resolve_right hv_ne
    have hcases : cfg.eig j = 1 / 2 ∨ cfg.eig j = 3 / 4 ∨ cfg.eig j = 1 := by
      rcases mul_eq_zero.mp hroot with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2'
        · left
          exact Complex.ofReal_injective (sub_eq_zero.mp h1 |>.trans (by norm_num))
        · right; left
          exact Complex.ofReal_injective (sub_eq_zero.mp h2' |>.trans (by norm_num))
      · right; right
        exact Complex.ofReal_injective (sub_eq_zero.mp h3 |>.trans (by norm_num))
    change 1 / (2 : ℝ) ≤ cfg.eig j ∧ cfg.eig j ≤ 1
    rcases hcases with h | h | h <;> rw [h] <;> norm_num
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi2_gt : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hpi2_lt : Real.pi ^ 2 < 16 := by nlinarith
  have hpi4_lt : Real.pi ^ 4 < 256 := by nlinarith
  have hratio_sq : (cfg.κ / cfg.t₀) ^ 2 < 1 / 2000000 := by
    have ht₀_eq : cfg.t₀ = 1024 * Real.pi := rfl
    have hκ_eq : cfg.κ = 2 := rfl
    rw [hκ_eq, ht₀_eq, show (2 / (1024 * Real.pi)) ^ 2 = 1 / (262144 * Real.pi ^ 2) by ring]
    exact one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)
  have hpost_lt : 2 * postSelectErrorConst 1 < 200000 := by
    rw [postSelectErrorConst_def, postSelectDiffConst_def]
    linarith
  have hcut_lt : 2 * cutoffFinalStateErrorConst 1 (1 / 4) < 200000 := by
    rw [cutoffFinalStateErrorConst_def, finalStateErrorConst_def]
    norm_num
    nlinarith
  have hfin_lt : 2 * finalStateErrorConst 1 < 200000 := by
    rw [finalStateErrorConst_def]
    nlinarith
  have hsqrt_bound : ∀ C : ℝ, 0 < C → C < 200000 →
      Real.sqrt C * (cfg.κ / cfg.t₀) < 1 := fun C hC0 hC_lt ↦ by
    have hr_nonneg : 0 ≤ cfg.κ / cfg.t₀ := div_nonneg cfg.κ_pos.le cfg.ht₀.le
    have hprod_lt : C * (cfg.κ / cfg.t₀) ^ 2 < 1 := by
      calc C * (cfg.κ / cfg.t₀) ^ 2
          < 200000 * (1 / 2000000) :=
            mul_lt_mul'' hC_lt hratio_sq hC0.le (sq_nonneg _)
        _ < 1 := by norm_num
    rw [← Real.sqrt_sq hr_nonneg, ← Real.sqrt_mul hC0.le]
    exact (Real.sqrt_lt_sqrt (by positivity) hprod_lt).trans_eq Real.sqrt_one
  refine ⟨cfg, h2, hdimI, ?_, ?_, ?_, ?_, ?_, ?_, ?_, heig, fun j _ ↦ (heig j).1, ?_,
    hsqrt_bound _ (mul_pos zero_lt_two (finalStateErrorConst_pos 1)) hfin_lt,
    hsqrt_bound _ (mul_pos zero_lt_two (cutoffFinalStateErrorConst_pos 1 (1 / 4))) hcut_lt,
    hsqrt_bound _ (mul_pos zero_lt_two (postSelectErrorConst_pos 1)) hpost_lt⟩
  · change witnessMatrix ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ 0
    simp [witnessMatrix]
  · change witnessInput ⟨0, by decide⟩ ≠ 0
    simp [witnessInput]
  · change witnessInput ⟨2, by decide⟩ ≠ 0
    simp [witnessInput]
  · change (2 : ℝ) ≤ 1 * 2; norm_num
  · rw [hdimC]; change 1024 * Real.pi ≤ 2 * Real.pi * (1 / 4) * ((2048 : ℕ) : ℝ)
    push_cast; linarith [Real.pi_pos]
  · rw [hdimC]; change 1024 * Real.pi ≤ Real.pi * ((2048 : ℕ) : ℝ)
    push_cast; linarith [Real.pi_pos]
  · rw [hdimC]
  · have hpos := postSelectErrorConst_pos 1
    calc postSelectErrorConst 1 * (cfg.κ / cfg.t₀) ^ 2
        < 200000 * (1 / 2000000) :=
          mul_lt_mul'' (by linarith) hratio_sq hpos.le (sq_nonneg _)
      _ < 1 := by norm_num

end Papers.arxiv_2401_17182
