module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nöller, Nikolai Miklin, Martin Kliesch,
   Mariami Gachechiladze, "Classical certification of quantum gates under the dimension
   assumption", arXiv:2401.17006, https://arxiv.org/abs/2401.17006, DOI:
   https://doi.org/10.22331/q-2025-08-08-1825. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17006.Lemmas
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choi-matrix bounds, phase alignment, and completing-the-square algebra

This module provides the technical building blocks for Appendix A (`app:th_selftest_S`,
`main.tex:718-888`) of Nöller, Miklin, Kliesch, and Gachechiladze (`arXiv:2401.17006`):

- Relative phase alignment of two qubit orthonormal bases (`exists_aligned_onbs`).
- Product-basis Choi-matrix entry formulas (`choi_matrix_entry_eq`,
  `choi_matrix_entry_adjoint_eq`).
- The block-PSD Horn bound on `‖b₂ + b₃‖` (`horn_b2_add_b3_bound`).
- The completing-the-square real-algebra core (`algebraic_choi_overlap_bound`).
- The explicit gauge unitary `U = |ψ⟩⟨+| - i |ψ⊥⟩⟨-|` (`gaugeUnitary`) and its action on
  `|+⟩⟨+|`, `S`, and `S†`.
-/

public section

namespace Papers.arxiv_2401_17006

open Matrix Finset
open scoped ComplexOrder

/-! ### Phase alignment and Choi-matrix representation in product ONBs -/

section ChoiTools

/-- Unit-modulus complex phase `z / ‖z‖` (or `1` if `z = 0`), satisfying `star (unitPhase z) * z =
‖z‖` without dividing by zero. -/
noncomputable def unitPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

/-- `unitPhase z` always has modulus `1`. -/
theorem norm_unitPhase (z : ℂ) : ‖unitPhase z‖ = 1 := by
  unfold unitPhase
  split_ifs with hz
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]

/-- Multiplying `z` on the left by `star (unitPhase z)` yields `‖z‖`. -/
theorem star_unitPhase_mul (z : ℂ) : star (unitPhase z) * z = (‖z‖ : ℂ) := by
  unfold unitPhase
  split_ifs with hz
  · subst hz; simp
  · have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
      Complex.conj_mul', div_eq_iff hnz]
    ring

/-- Multiplying `star z` on the left by `unitPhase z` yields `‖z‖`. -/
theorem unitPhase_mul_star (z : ℂ) : unitPhase z * star z = (‖z‖ : ℂ) := by
  have h := congrArg star (star_unitPhase_mul z)
  simpa [star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm] using h

/-- Relative phase convention of Eq. `app:eq:overlaps_convention` (`main.tex:771-775`):
any two qubit ONBs `{ψ, ψ⊥}` and `{φ, φ⊥}` admit phase-aligned representatives with the exact same
rank-1 projectors such that `⟨ψ' | φ'⟩ = ⟨ψ'⊥ | φ'⊥⟩ = c ≥ 0` and
`-⟨ψ' | φ'⊥⟩ = ⟨ψ'⊥ | φ'⟩ = s ≥ 0` with `c² + s² = 1`. -/
theorem exists_aligned_onbs {ψ ψp φ φp : EuclideanSpace ℂ Bool}
    (hψ : ‖ψ‖ = 1) (hψp : ‖ψp‖ = 1) (hψo : inner ℂ ψ ψp = 0)
    (hφ : ‖φ‖ = 1) (hφp : ‖φp‖ = 1) (hφo : inner ℂ φ φp = 0) :
    ∃ (ψ' ψp' φ' φp' : EuclideanSpace ℂ Bool) (c s : ℝ),
      0 ≤ c ∧ 0 ≤ s ∧ c ^ 2 + s ^ 2 = 1 ∧
      ‖ψ'‖ = 1 ∧ ‖ψp'‖ = 1 ∧ inner ℂ ψ' ψp' = 0 ∧
      ‖φ'‖ = 1 ∧ ‖φp'‖ = 1 ∧ inner ℂ φ' φp' = 0 ∧
      Cslib.Quantum.pureState ψ' = Cslib.Quantum.pureState ψ ∧
      Cslib.Quantum.pureState ψp' = Cslib.Quantum.pureState ψp ∧
      Cslib.Quantum.pureState φ' = Cslib.Quantum.pureState φ ∧
      Cslib.Quantum.pureState φp' = Cslib.Quantum.pureState φp ∧
      inner ℂ ψ' φ' = (c : ℂ) ∧ inner ℂ ψp' φ' = (s : ℂ) ∧
      inner ℂ ψ' φp' = -(s : ℂ) ∧ inner ℂ ψp' φp' = (c : ℂ) := by
  let α : ℂ := star (unitPhase (inner ℂ ψ φ))
  have hα : ‖α‖ = 1 := by simp [α, norm_unitPhase]
  let φ' : EuclideanSpace ℂ Bool := α • φ
  have hφ'_norm : ‖φ'‖ = 1 := by rw [norm_smul, hα, hφ, mul_one]
  have hφ'_proj : Cslib.Quantum.pureState φ' = Cslib.Quantum.pureState φ :=
    Cslib.Quantum.pureState_smul_of_norm_eq_one α hα φ
  let β : ℂ := unitPhase (inner ℂ ψp φ')
  have hβ : ‖β‖ = 1 := norm_unitPhase _
  let ψp' : EuclideanSpace ℂ Bool := β • ψp
  have hψp'_norm : ‖ψp'‖ = 1 := by rw [norm_smul, hβ, hψp, mul_one]
  have hψp'_proj : Cslib.Quantum.pureState ψp' = Cslib.Quantum.pureState ψp :=
    Cslib.Quantum.pureState_smul_of_norm_eq_one β hβ ψp
  have hψo' : inner ℂ ψ ψp' = 0 := by rw [inner_smul_right, hψo, mul_zero]
  let c : ℝ := ‖inner ℂ ψ φ‖
  let s : ℝ := ‖inner ℂ ψp φ'‖
  have hinner_ψφ' : inner ℂ ψ φ' = (c : ℂ) := by
    dsimp only [φ', α, c]
    rw [inner_smul_right]
    exact star_unitPhase_mul (inner ℂ ψ φ)
  have hinner_ψp'φ' : inner ℂ ψp' φ' = (s : ℂ) := by
    dsimp only [ψp', β, s]
    rw [inner_smul_left, ← Complex.star_def]
    exact star_unitPhase_mul (inner ℂ ψp φ')
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
    have hp := qubit_parseval hψ hψp'_norm hψo' φ'
    rw [hφ'_norm, one_pow, hinner_ψφ', hinner_ψp'φ', Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hp
    exact hp.symm
  have hφ'_exp : φ' = (c : ℂ) • ψ + (s : ℂ) • ψp' := by
    have hexp := qubit_vector_expand hψ hψp'_norm hψo' φ'
    rwa [hinner_ψφ', hinner_ψp'φ'] at hexp
  let φp' : EuclideanSpace ℂ Bool := (-(s : ℂ)) • ψ + (c : ℂ) • ψp'
  have h11 : inner ℂ ψ ψ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; norm_num
  have h22 : inner ℂ ψp' ψp' = 1 := by rw [inner_self_eq_norm_sq_to_K, hψp'_norm]; norm_num
  have hψo'' : inner ℂ ψp' ψ = 0 := by rw [← inner_conj_symm, hψo', map_zero]
  have hinner_ψφp' : inner ℂ ψ φp' = -(s : ℂ) := by
    simp only [φp', inner_add_right, inner_smul_right, h11, hψo', mul_one, mul_zero, add_zero]
  have hinner_ψp'φp' : inner ℂ ψp' φp' = (c : ℂ) := by
    simp only [φp', inner_add_right, inner_smul_right, h22, hψo'', mul_one, mul_zero, zero_add]
  have hφp'_norm : ‖φp'‖ = 1 := by
    have hp := qubit_parseval hψ hψp'_norm hψo' φp'
    rw [hinner_ψφp', hinner_ψp'φp', norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hp
    nlinarith [norm_nonneg φp']
  have hφ'_orth : inner ℂ φ' φp' = 0 := by
    rw [hφ'_exp]
    simp only [inner_add_left, inner_smul_left, hinner_ψφp', hinner_ψp'φp', Complex.conj_ofReal]
    ring
  have hφp'_proj : Cslib.Quantum.pureState φp' = Cslib.Quantum.pureState φp := by
    have h1 := pureState_add_orth_eq_one hφ'_norm hφp'_norm hφ'_orth
    have h2 := pureState_add_orth_eq_one hφ hφp hφo
    rw [hφ'_proj] at h1
    have hsub := congrArg (fun M ↦ M - Cslib.Quantum.pureState φ) (h1.trans h2.symm)
    simpa [add_sub_cancel_left] using hsub
  exact ⟨ψ, ψp', φ', φp', c, s, norm_nonneg _, norm_nonneg _, hcs_sq,
    hψ, hψp'_norm, hψo', hφ'_norm, hφp'_norm, hφ'_orth,
    rfl, hψp'_proj, hφ'_proj, hφp'_proj,
    hinner_ψφ', hinner_ψp'φ', hinner_ψφp', hinner_ψp'φp'⟩

/-- Entrywise complex conjugate of a qubit vector in the computational basis (`|v⟩*`). -/
noncomputable def conjVec (v : EuclideanSpace ℂ Bool) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b ↦ star (v.ofLp b)

@[simp]
theorem conjVec_apply (v : EuclideanSpace ℂ Bool) (b : Bool) :
    (conjVec v).ofLp b = star (v.ofLp b) := by rfl

/-- Tensor product vector `|u⟩ ⊗ |v⟩` in `EuclideanSpace ℂ (Bool × Bool)`. -/
noncomputable def prodVec (u v : EuclideanSpace ℂ Bool) :
    EuclideanSpace ℂ (Bool × Bool) :=
  WithLp.toLp 2 fun p ↦ u.ofLp p.1 * v.ofLp p.2

@[simp]
theorem prodVec_apply (u v : EuclideanSpace ℂ Bool) (p : Bool × Bool) :
    (prodVec u v).ofLp p = u.ofLp p.1 * v.ofLp p.2 := by rfl

/-- Matrix element of the qubit Choi state in a product basis `|u₁⟩|v₁⟩*`, `|u₂⟩|v₂⟩*`. -/
theorem choi_matrix_entry_eq (Λ : QuantumChannel Bool)
    (u₁ v₁ u₂ v₂ : EuclideanSpace ℂ Bool) :
    star (prodVec u₁ (conjVec v₁)).ofLp ⬝ᵥ (Λ.choiState *ᵥ (prodVec u₂ (conjVec v₂)).ofLp) =
      (2 : ℂ)⁻¹ * (star u₁.ofLp ⬝ᵥ (Λ (ketBra v₁ v₂) *ᵥ u₂.ofLp)) := by
  have hexp : ketBra v₁ v₂ =
      ∑ a : Bool, ∑ b : Bool, (v₁.ofLp a * star (v₂.ofLp b)) • Matrix.single a b (1 : ℂ) := by
    ext r s
    cases r <;> cases s <;>
      simp [ketBra_apply, Matrix.sum_apply, Matrix.single_apply]
  have hΛ : Λ (ketBra v₁ v₂) =
      ∑ a : Bool, ∑ b : Bool, (v₁.ofLp a * star (v₂.ofLp b)) • Λ (Matrix.single a b 1) := by
    conv_lhs => rw [hexp]
    simp only [map_sum, map_smul]
  rw [hΛ]
  simp only [dotProduct, Matrix.mulVec, prodVec, conjVec, WithLp.ofLp_toLp, Pi.star_apply,
    star_mul', star_star, Fintype.sum_prod_type, QuantumChannel.choiState_apply,
    Fintype.card_bool, Nat.cast_ofNat, Matrix.sum_apply, Fintype.sum_bool, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- Adjoint form of the qubit Choi-state matrix element in a product basis. -/
theorem choi_matrix_entry_adjoint_eq (Λ : QuantumChannel Bool)
    (u₁ v₁ u₂ v₂ : EuclideanSpace ℂ Bool) :
    star (prodVec u₁ (conjVec v₁)).ofLp ⬝ᵥ (Λ.choiState *ᵥ (prodVec u₂ (conjVec v₂)).ofLp) =
      (2 : ℂ)⁻¹ * (star v₂.ofLp ⬝ᵥ (Λ.adjoint (ketBra u₂ u₁) *ᵥ v₁.ofLp)) := by
  rw [choi_matrix_entry_eq, ← trace_mul_ketBra, Matrix.trace_mul_comm, ← Λ.trace_adjoint_mul,
    trace_mul_ketBra]

/-- Horn's block-PSD inequality applied to the `4 × 4` Choi matrix in `ONB₁` yields the tight
bound `‖b₂ + b₃‖ ≤ √(2δ) √(1 - 2‖a₃‖)` of Eq. `app:eq:proof_S_upper_bound_b2b3`
(`main.tex:744-762`) without dividing by `a₃`. -/
theorem horn_b2_add_b3_bound {a₁ a₂ c₁ c₂ δ : ℝ} {a₃ b₁ b₂ b₃ c₃ : ℂ}
    (hδ : 0 ≤ δ) (ha1 : a₁ ≤ 1 / 2) (ha2 : a₂ ≤ 1 / 2)
    (hc1 : c₁ ≤ δ / 2) (hc2 : c₂ ≤ δ / 2)
    (hJ :
      (Matrix.fromBlocks
        (Matrix.of fun i j : Bool ↦
          if i then (if j then (a₂ : ℂ) else star a₃)
          else (if j then a₃ else (a₁ : ℂ)))
        (Matrix.of fun i j : Bool ↦
          if i then (if j then -star b₁ else star b₃)
          else (if j then b₂ else b₁))
        (Matrix.of fun i j : Bool ↦
          if i then (if j then -star b₁ else star b₃)
          else (if j then b₂ else b₁))ᴴ
        (Matrix.of fun i j : Bool ↦
          if i then (if j then (c₁ : ℂ) else star c₃)
          else (if j then c₃ else (c₂ : ℂ)))).PosSemidef) :
    ‖a₃‖ ≤ 1 / 2 ∧ ‖c₃‖ ≤ δ / 2 ∧ ‖b₁‖ ≤ Real.sqrt δ / 2 ∧
      ‖b₂‖ ≤ Real.sqrt δ / 2 ∧ ‖b₃‖ ≤ Real.sqrt δ / 2 ∧
      ‖b₂ + b₃‖ ≤ Real.sqrt (2 * δ) * Real.sqrt (1 - 2 * ‖a₃‖) := by
  let A : Matrix Bool Bool ℂ := Matrix.of fun i j ↦
    if i then (if j then (a₂ : ℂ) else star a₃) else (if j then a₃ else (a₁ : ℂ))
  let B : Matrix Bool Bool ℂ := Matrix.of fun i j ↦
    if i then (if j then -star b₁ else star b₃) else (if j then b₂ else b₁)
  let C : Matrix Bool Bool ℂ := Matrix.of fun i j ↦
    if i then (if j then (c₁ : ℂ) else star c₃) else (if j then c₃ else (c₂ : ℂ))
  have hJ' : (Matrix.fromBlocks A B Bᴴ C).PosSemidef := hJ
  have ha1_nn : 0 ≤ a₁ := by
    have h := (Complex.nonneg_iff.mp
      (hJ'.dotProduct_mulVec_nonneg (Sum.elim (fun b ↦ if b then 0 else 1) 0))).1
    simpa [A, B, C, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_bool] using h
  have ha2_nn : 0 ≤ a₂ := by
    have h := (Complex.nonneg_iff.mp
      (hJ'.dotProduct_mulVec_nonneg (Sum.elim (fun b ↦ if b then 1 else 0) 0))).1
    simpa [A, B, C, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_bool] using h
  have hc1_nn : 0 ≤ c₁ := by
    have h := (Complex.nonneg_iff.mp
      (hJ'.dotProduct_mulVec_nonneg (Sum.elim 0 (fun b ↦ if b then 1 else 0)))).1
    simpa [A, B, C, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_bool] using h
  have hc2_nn : 0 ≤ c₂ := by
    have h := (Complex.nonneg_iff.mp
      (hJ'.dotProduct_mulVec_nonneg (Sum.elim 0 (fun b ↦ if b then 0 else 1)))).1
    simpa [A, B, C, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_bool] using h
  have ha3_le : ‖a₃‖ ≤ 1 / 2 := by
    have h := posSemidef_entry_norm_sq_le hJ' (Sum.inl false) (Sum.inl true)
    simp only [Matrix.fromBlocks_apply₁₁, A, Matrix.of_apply, Bool.false_eq_true, ↓reduceIte,
      Complex.ofReal_re] at h
    nlinarith [norm_nonneg a₃]
  have hc3_le : ‖c₃‖ ≤ δ / 2 := by
    have h := posSemidef_entry_norm_sq_le hJ' (Sum.inr false) (Sum.inr true)
    simp only [Matrix.fromBlocks_apply₂₂, C, Matrix.of_apply, Bool.false_eq_true, ↓reduceIte,
      Complex.ofReal_re] at h
    nlinarith [norm_nonneg c₃]
  have hb1_le : ‖b₁‖ ≤ Real.sqrt δ / 2 := by
    have h := posSemidef_entry_norm_sq_le hJ' (Sum.inl false) (Sum.inr false)
    simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
      A, B, C, Matrix.of_apply, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_re] at h
    have hsq : ‖b₁‖ ^ 2 ≤ (Real.sqrt δ / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hδ]
      nlinarith
    nlinarith [norm_nonneg b₁, Real.sqrt_nonneg δ]
  have hb2_le : ‖b₂‖ ≤ Real.sqrt δ / 2 := by
    have h := posSemidef_entry_norm_sq_le hJ' (Sum.inl false) (Sum.inr true)
    simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
      A, B, C, Matrix.of_apply, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_re] at h
    have hsq : ‖b₂‖ ^ 2 ≤ (Real.sqrt δ / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hδ]
      nlinarith
    nlinarith [norm_nonneg b₂, Real.sqrt_nonneg δ]
  have hb3_le : ‖b₃‖ ≤ Real.sqrt δ / 2 := by
    have h := posSemidef_entry_norm_sq_le hJ' (Sum.inl true) (Sum.inr false)
    simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
      A, B, C, Matrix.of_apply, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_re, norm_star] at h
    have hsq : ‖b₃‖ ^ 2 ≤ (Real.sqrt δ / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hδ]
      nlinarith
    nlinarith [norm_nonneg b₃, Real.sqrt_nonneg δ]
  -- Choose unit phase `ω` with `ω * star a₃ = ‖a₃‖` and `star ω * a₃ = ‖a₃‖`.
  let ω : ℂ := unitPhase a₃
  have hω_norm : ‖ω‖ = 1 := norm_unitPhase a₃
  have hω_sq : star ω * ω = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hω_norm]; norm_num
  have hω_sq' : ω * star ω = 1 := by rw [mul_comm, hω_sq]
  have hωa : star ω * a₃ = (‖a₃‖ : ℂ) := star_unitPhase_mul a₃
  have hωa' : ω * star a₃ = (‖a₃‖ : ℂ) := unitPhase_mul_star a₃
  have h1_nonneg : 0 ≤ 1 - 2 * ‖a₃‖ := by linarith
  -- First Horn application: `v₁ = (-ω, 1)`, `w₁ = (1, 0)`.
  let v₁ : Bool → ℂ := fun b ↦ if b then 1 else -ω
  let w₁ : Bool → ℂ := fun b ↦ if b then 0 else 1
  have hh1 := horn_block_posSemidef_ineq hJ' v₁ w₁
  have hv1A : (star v₁ ⬝ᵥ (A *ᵥ v₁)).re = a₁ + a₂ - 2 * ‖a₃‖ := by
    have hval : star v₁ ⬝ᵥ (A *ᵥ v₁) = ((a₁ + a₂ - 2 * ‖a₃‖ : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, v₁, A, Matrix.of_apply, Pi.star_apply,
        Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, star_one, star_neg, one_mul, mul_one,
        neg_mul, mul_neg]
      have hrew :
          (a₂ : ℂ) + -(star a₃ * ω) + -(star ω * (a₃ + -((a₁ : ℂ) * ω))) =
            (a₂ : ℂ) - (ω * star a₃) - (star ω * a₃) + (star ω * ω) * (a₁ : ℂ) := by ring
      rw [hrew, hωa, hωa', hω_sq]
      push_cast
      ring
    rw [hval, Complex.ofReal_re]
  have hw1C : (star w₁ ⬝ᵥ (C *ᵥ w₁)).re = c₂ := by
    simp [dotProduct, Matrix.mulVec, w₁, C]
  have hv1Bw1 : ‖star v₁ ⬝ᵥ (B *ᵥ w₁)‖ = ‖b₃ - ω * star b₁‖ := by
    have heq : star (star v₁ ⬝ᵥ (B *ᵥ w₁)) = b₃ - ω * star b₁ := by
      simp only [dotProduct, Matrix.mulVec, v₁, w₁, B, Matrix.of_apply, Pi.star_apply,
        Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, star_one, star_neg,
        one_mul, mul_one, mul_zero, zero_add, star_add, star_mul', star_star, neg_mul]
      ring
    rw [← norm_star, heq]
  rw [hv1A, hw1C, hv1Bw1] at hh1
  have hbound1 : ‖b₃ - ω * star b₁‖ ≤ Real.sqrt ((1 - 2 * ‖a₃‖) * (δ / 2)) := by
    have hsq : ‖b₃ - ω * star b₁‖ ^ 2 ≤ (1 - 2 * ‖a₃‖) * (δ / 2) := by
      have ha_sum : a₁ + a₂ - 2 * ‖a₃‖ ≤ 1 - 2 * ‖a₃‖ := by linarith
      exact hh1.trans (mul_le_mul ha_sum hc2 hc2_nn h1_nonneg)
    have hr := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at hr
  -- Second Horn application: `v₂ = (1, -star ω)`, `w₂ = (0, 1)`.
  let v₂ : Bool → ℂ := fun b ↦ if b then -star ω else 1
  let w₂ : Bool → ℂ := fun b ↦ if b then 1 else 0
  have hh2 := horn_block_posSemidef_ineq hJ' v₂ w₂
  have hv2A : (star v₂ ⬝ᵥ (A *ᵥ v₂)).re = a₁ + a₂ - 2 * ‖a₃‖ := by
    have hval : star v₂ ⬝ᵥ (A *ᵥ v₂) = ((a₁ + a₂ - 2 * ‖a₃‖ : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, v₂, A, Matrix.of_apply, Pi.star_apply,
        Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, star_one, star_neg, star_star,
        one_mul, mul_one, neg_mul, mul_neg]
      have hrew :
          -(ω * (-((a₂ : ℂ) * star ω) + star a₃)) + (-(a₃ * star ω) + (a₁ : ℂ)) =
            (ω * star ω) * (a₂ : ℂ) - (ω * star a₃) - (star ω * a₃) + (a₁ : ℂ) := by ring
      rw [hrew, hωa, hωa', hω_sq']
      push_cast
      ring
    rw [hval, Complex.ofReal_re]
  have hw2C : (star w₂ ⬝ᵥ (C *ᵥ w₂)).re = c₁ := by
    simp [dotProduct, Matrix.mulVec, w₂, C]
  have hv2Bw2 : ‖star v₂ ⬝ᵥ (B *ᵥ w₂)‖ = ‖b₂ + ω * star b₁‖ := by
    have heq : star v₂ ⬝ᵥ (B *ᵥ w₂) = b₂ + ω * star b₁ := by
      simp only [dotProduct, Matrix.mulVec, v₂, w₂, B, Matrix.of_apply, Pi.star_apply,
        Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, star_one, star_neg, star_star,
        one_mul, mul_one, mul_zero, add_zero, mul_neg, neg_mul, neg_neg]
      ring
    rw [heq]
  rw [hv2A, hw2C, hv2Bw2] at hh2
  have hbound2 : ‖b₂ + ω * star b₁‖ ≤ Real.sqrt ((1 - 2 * ‖a₃‖) * (δ / 2)) := by
    have hsq : ‖b₂ + ω * star b₁‖ ^ 2 ≤ (1 - 2 * ‖a₃‖) * (δ / 2) := by
      have ha_sum : a₁ + a₂ - 2 * ‖a₃‖ ≤ 1 - 2 * ‖a₃‖ := by linarith
      exact hh2.trans (mul_le_mul ha_sum hc1 hc1_nn h1_nonneg)
    have hr := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at hr
  have htri : ‖b₂ + b₃‖ ≤ Real.sqrt (2 * δ) * Real.sqrt (1 - 2 * ‖a₃‖) := by
    have hsplit : b₂ + b₃ = (b₂ + ω * star b₁) + (b₃ - ω * star b₁) := by ring
    have hsqrt_eq :
        2 * Real.sqrt ((1 - 2 * ‖a₃‖) * (δ / 2)) =
          Real.sqrt (2 * δ) * Real.sqrt (1 - 2 * ‖a₃‖) := by
      have hsq :
          (2 * Real.sqrt ((1 - 2 * ‖a₃‖) * (δ / 2))) ^ 2 =
            (Real.sqrt (2 * δ) * Real.sqrt (1 - 2 * ‖a₃‖)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          Real.sq_sqrt h1_nonneg]
        ring
      have hr := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hr
    calc
      ‖b₂ + b₃‖ = ‖(b₂ + ω * star b₁) + (b₃ - ω * star b₁)‖ := by rw [hsplit]
      _ ≤ ‖b₂ + ω * star b₁‖ + ‖b₃ - ω * star b₁‖ := norm_add_le _ _
      _ ≤ Real.sqrt ((1 - 2 * ‖a₃‖) * (δ / 2)) + Real.sqrt ((1 - 2 * ‖a₃‖) * (δ / 2)) :=
          add_le_add hbound2 hbound1
      _ = Real.sqrt (2 * δ) * Real.sqrt (1 - 2 * ‖a₃‖) := by linarith [hsqrt_eq]
  exact ⟨ha3_le, hc3_le, hb1_le, hb2_le, hb3_le, htri⟩

end ChoiTools

/-! ### Core completing-the-square algebra and single-channel fidelity bound -/

section CoreBound

private theorem algebraic_term1_bound
    {δ c s a₁ a₂ c₁ c₂ : ℝ} {a₃ b₁ b₂ b₃ c₃ : ℂ}
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1)
    (ha1_hi : a₁ ≤ 1 / 2) (ha2_hi : a₂ ≤ 1 / 2)
    (hc1_hi : c₁ ≤ δ / 2) (hc2_hi : c₂ ≤ δ / 2)
    (hc3_hi : ‖c₃‖ ≤ δ / 2)
    (hb1_hi : ‖b₁‖ ≤ Real.sqrt δ / 2) (hb2_hi : ‖b₂‖ ≤ Real.sqrt δ / 2)
    (hb3_hi : ‖b₃‖ ≤ Real.sqrt δ / 2)
    (hb23_hi : ‖b₂ + b₃‖ ≤ Real.sqrt (2 * δ) * Real.sqrt (1 - 2 * ‖a₃‖)) :
    2 * (c₁ * c ^ 4 + c₂ * s ^ 4 + 2 * c₃.re * c ^ 2 * s ^ 2) +
      2 * (a₁ + a₂ + 2 * a₃.re) * c ^ 2 * s ^ 2 -
      4 * c * s * (c ^ 2 * b₂.re + s ^ 2 * b₃.re + (s ^ 2 - c ^ 2) * b₁.re) ≤
      δ + (1 / 2 : ℝ) * (1 - (s ^ 2 - c ^ 2) ^ 2) * (2 - (1 - 2 * a₃.re)) +
        Real.sqrt (1 - (s ^ 2 - c ^ 2) ^ 2) * Real.sqrt (1 - 2 * a₃.re) * Real.sqrt (2 * δ) +
        2 * |s ^ 2 - c ^ 2| * Real.sqrt δ := by
  set f : ℝ := s ^ 2 - c ^ 2 with hf_def
  set g : ℝ := 1 - 2 * a₃.re with hg_def
  have hc2_eq : c ^ 2 = (1 - f) / 2 := by rw [hf_def]; linarith
  have hs2_eq : s ^ 2 = (1 + f) / 2 := by rw [hf_def]; linarith
  have h2cs_sq : (2 * c * s) ^ 2 = 1 - f ^ 2 := by
    have : (2 * c * s) ^ 2 + (s ^ 2 - c ^ 2) ^ 2 = (c ^ 2 + s ^ 2) ^ 2 := by ring
    rw [hcs, one_pow] at this
    rw [hf_def]
    linarith
  have h1mf2_nn : 0 ≤ 1 - f ^ 2 := by rw [← h2cs_sq]; positivity
  have h2cs_eq : 2 * c * s = Real.sqrt (1 - f ^ 2) := by
    rw [← h2cs_sq, Real.sqrt_sq (by positivity)]
  have h2cs_le1 : 2 * c * s ≤ 1 := by
    have hsq : (2 * c * s) ^ 2 ≤ 1 ^ 2 := by rw [h2cs_sq]; nlinarith [sq_nonneg f]
    have hr := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq zero_le_one] at hr
  have ha3_re_le : a₃.re ≤ ‖a₃‖ := Complex.re_le_norm a₃
  have hb23_g : ‖b₂ + b₃‖ ≤ Real.sqrt (2 * δ) * Real.sqrt g := by
    refine hb23_hi.trans ?_
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by rw [hg_def]; linarith))
      (Real.sqrt_nonneg _)
  have hterm1_c : 2 * (c₁ * c ^ 4 + c₂ * s ^ 4 + 2 * c₃.re * c ^ 2 * s ^ 2) ≤ δ := by
    have hc3_re : c₃.re ≤ δ / 2 := (Complex.re_le_norm c₃).trans hc3_hi
    have h1 : c₁ * c ^ 4 ≤ (δ / 2) * c ^ 4 := mul_le_mul_of_nonneg_right hc1_hi (by positivity)
    have h2 : c₂ * s ^ 4 ≤ (δ / 2) * s ^ 4 := mul_le_mul_of_nonneg_right hc2_hi (by positivity)
    have h3 : 2 * c₃.re * c ^ 2 * s ^ 2 ≤ 2 * (δ / 2) * c ^ 2 * s ^ 2 := by
      have : c₃.re * (2 * c ^ 2 * s ^ 2) ≤ (δ / 2) * (2 * c ^ 2 * s ^ 2) :=
        mul_le_mul_of_nonneg_right hc3_re (by positivity)
      linarith
    have h4 : (δ / 2) * c ^ 4 + (δ / 2) * s ^ 4 + 2 * (δ / 2) * c ^ 2 * s ^ 2 =
        (δ / 2) * (c ^ 2 + s ^ 2) ^ 2 := by ring
    rw [hcs, one_pow, mul_one] at h4
    linarith
  have hterm1_a :
      2 * (a₁ + a₂ + 2 * a₃.re) * c ^ 2 * s ^ 2 ≤ (1 / 2 : ℝ) * (1 - f ^ 2) * (2 - g) := by
    have hsum : a₁ + a₂ + 2 * a₃.re ≤ 2 - g := by rw [hg_def]; linarith
    have hcs_eq : 2 * c ^ 2 * s ^ 2 = (1 / 2 : ℝ) * (1 - f ^ 2) := by
      have : (2 * c * s) ^ 2 = 4 * c ^ 2 * s ^ 2 := by ring
      linarith [h2cs_sq]
    have hrew : 2 * (a₁ + a₂ + 2 * a₃.re) * c ^ 2 * s ^ 2 =
        (2 * c ^ 2 * s ^ 2) * (a₁ + a₂ + 2 * a₃.re) := by ring
    rw [hrew, hcs_eq]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hterm1_b :
      -(4 * c * s * (c ^ 2 * b₂.re + s ^ 2 * b₃.re + f * b₁.re)) ≤
        Real.sqrt (1 - f ^ 2) * Real.sqrt g * Real.sqrt (2 * δ) + 2 * |f| * Real.sqrt δ := by
    have hsplit :
        c ^ 2 * b₂.re + s ^ 2 * b₃.re + f * b₁.re =
          (1 / 2 : ℝ) * (b₂ + b₃).re + (f / 2) * (b₃.re - b₂.re) + f * b₁.re := by
      rw [hc2_eq, hs2_eq, Complex.add_re]; ring
    rw [hsplit]
    have hrew :
        -(4 * c * s * ((1 / 2 : ℝ) * (b₂ + b₃).re + (f / 2) * (b₃.re - b₂.re) + f * b₁.re)) =
          -(2 * c * s) * (b₂ + b₃).re - (2 * c * s) * f * (b₃.re - b₂.re) -
            2 * (2 * c * s) * f * b₁.re := by ring
    rw [hrew]
    have hp1 : -(2 * c * s) * (b₂ + b₃).re ≤
        Real.sqrt (1 - f ^ 2) * Real.sqrt g * Real.sqrt (2 * δ) := by
      have habs : -(b₂ + b₃).re ≤ ‖b₂ + b₃‖ := by
        linarith [neg_abs_le (b₂ + b₃).re, Complex.abs_re_le_norm (b₂ + b₃)]
      calc
        -(2 * c * s) * (b₂ + b₃).re = (2 * c * s) * (-(b₂ + b₃).re) := by ring
        _ ≤ (2 * c * s) * ‖b₂ + b₃‖ := mul_le_mul_of_nonneg_left habs (by positivity)
        _ ≤ (2 * c * s) * (Real.sqrt (2 * δ) * Real.sqrt g) :=
            mul_le_mul_of_nonneg_left hb23_g (by positivity)
        _ = Real.sqrt (1 - f ^ 2) * Real.sqrt g * Real.sqrt (2 * δ) := by rw [h2cs_eq]; ring
    have hp2 : -((2 * c * s) * f * (b₃.re - b₂.re)) ≤ |f| * Real.sqrt δ := by
      have hdiff : |b₃.re - b₂.re| ≤ Real.sqrt δ := by
        calc
          |b₃.re - b₂.re| ≤ |b₃.re| + |b₂.re| := abs_sub _ _
          _ ≤ ‖b₃‖ + ‖b₂‖ := add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)
          _ ≤ Real.sqrt δ := by linarith
      calc
        -((2 * c * s) * f * (b₃.re - b₂.re))
            ≤ |(2 * c * s) * f * (b₃.re - b₂.re)| := neg_le_abs _
        _ = (2 * c * s) * |f| * |b₃.re - b₂.re| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ 1 * |f| * Real.sqrt δ := by
            have h1 : (2 * c * s) * |f| ≤ 1 * |f| :=
              mul_le_mul_of_nonneg_right h2cs_le1 (abs_nonneg f)
            exact mul_le_mul h1 hdiff (abs_nonneg _) (by positivity)
        _ = |f| * Real.sqrt δ := by ring
    have hp3 : -(2 * (2 * c * s) * f * b₁.re) ≤ |f| * Real.sqrt δ := by
      have hb1_re : |b₁.re| ≤ Real.sqrt δ / 2 := (Complex.abs_re_le_norm b₁).trans hb1_hi
      calc
        -(2 * (2 * c * s) * f * b₁.re)
            ≤ |2 * (2 * c * s) * f * b₁.re| := neg_le_abs _
        _ = 2 * (2 * c * s) * |f| * |b₁.re| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
              abs_of_nonneg (by positivity)]
        _ ≤ 2 * 1 * |f| * (Real.sqrt δ / 2) := by
            have h1 : 2 * (2 * c * s) * |f| ≤ 2 * 1 * |f| := by
              have : 2 * (2 * c * s) ≤ 2 * 1 := by linarith
              exact mul_le_mul_of_nonneg_right this (abs_nonneg f)
            exact mul_le_mul h1 hb1_re (abs_nonneg _) (by positivity)
        _ = |f| * Real.sqrt δ := by ring
    linarith
  linarith

private theorem algebraic_term2_bound
    {δ c s a₁ a₂ c₁ c₂ : ℝ} {a₃ b₁ b₂ b₃ c₃ d₃ : ℂ}
    (hδ_nn : 0 ≤ δ) (hδ_le2 : δ ≤ 2) (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1)
    (ha1_lo : 1 / 2 - δ / 2 ≤ a₁) (ha1_hi : a₁ ≤ 1 / 2)
    (ha2_lo : 1 / 2 - δ / 2 ≤ a₂) (ha2_hi : a₂ ≤ 1 / 2)
    (hc1_nn : 0 ≤ c₁) (hc1_hi : c₁ ≤ δ / 2)
    (hc2_nn : 0 ≤ c₂) (hc2_hi : c₂ ≤ δ / 2)
    (ha3_hi : ‖a₃‖ ≤ 1 / 2) (hc3_hi : ‖c₃‖ ≤ δ / 2)
    (hb1_hi : ‖b₁‖ ≤ Real.sqrt δ / 2) (hb2_hi : ‖b₂‖ ≤ Real.sqrt δ / 2)
    (hb3_hi : ‖b₃‖ ≤ Real.sqrt δ / 2)
    (hd3_hi : ‖d₃‖ ≤ Real.sqrt (3 / 2 * δ)) (hd3_half : ‖d₃‖ ≤ 1 / 2) :
    2 * (d₃ * (2 * (c * s : ℂ) * ((c₁ : ℂ) * (c : ℂ) ^ 2 - (c₂ : ℂ) * (s : ℂ) ^ 2 +
        c₃ * (s : ℂ) ^ 2 - star c₃ * (c : ℂ) ^ 2) +
      2 * (c * s : ℂ) * (((a₁ : ℂ) + star a₃) * (s : ℂ) ^ 2 -
        ((a₂ : ℂ) + a₃) * (c : ℂ) ^ 2 +
        2 * (c * s : ℂ) * ((b₃.re - b₂.re : ℝ) : ℂ)) +
      2 * ((s ^ 2 - c ^ 2 : ℝ) : ℂ) * (b₁ * (c : ℂ) ^ 2 - star b₁ * (s : ℂ) ^ 2))).re ≤
      δ + δ / 4 + 2 * Real.sqrt (3 / 2 * δ) * |s ^ 2 - c ^ 2| +
        Real.sqrt (3 * δ) * Real.sqrt (1 - (s ^ 2 - c ^ 2) ^ 2) * Real.sqrt (1 - 2 * a₃.re) +
        4 * Real.sqrt (3 / 2) * δ := by
  set f : ℝ := s ^ 2 - c ^ 2 with hf_def
  set g : ℝ := 1 - 2 * a₃.re with hg_def
  have hc2_eq : c ^ 2 = (1 - f) / 2 := by rw [hf_def]; linarith
  have hs2_eq : s ^ 2 = (1 + f) / 2 := by rw [hf_def]; linarith
  have hf_le1 : |f| ≤ 1 := by
    rw [abs_le, hf_def]
    constructor <;> linarith [sq_nonneg c, sq_nonneg s]
  have h2cs_sq : (2 * c * s) ^ 2 = 1 - f ^ 2 := by
    have : (2 * c * s) ^ 2 + (s ^ 2 - c ^ 2) ^ 2 = (c ^ 2 + s ^ 2) ^ 2 := by ring
    rw [hcs, one_pow] at this
    rw [hf_def]
    linarith
  have h2cs_eq : 2 * c * s = Real.sqrt (1 - f ^ 2) := by
    rw [← h2cs_sq, Real.sqrt_sq (by positivity)]
  have h2cs_le1 : 2 * c * s ≤ 1 := by
    have hsq : (2 * c * s) ^ 2 ≤ 1 ^ 2 := by rw [h2cs_sq]; linarith [sq_nonneg f]
    have hr := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq zero_le_one] at hr
  have ha3_abs_re : |a₃.re| ≤ 1 / 2 := (Complex.abs_re_le_norm a₃).trans ha3_hi
  have hg_nn : 0 ≤ g := by
    have := Complex.re_le_norm a₃
    rw [hg_def]; linarith
  have hg_im : |a₃.im| ≤ Real.sqrt (g / 2) := by
    have hnorm_sq : a₃.re ^ 2 + a₃.im ^ 2 = ‖a₃‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have ha3_sq : ‖a₃‖ ^ 2 ≤ (1 / 2) ^ 2 := by
      have := mul_self_le_mul_self (norm_nonneg a₃) ha3_hi
      linarith [sq ‖a₃‖, sq (1 / 2 : ℝ)]
    have hre_eq : a₃.re = (1 - g) / 2 := by rw [hg_def]; ring
    have him_sq : a₃.im ^ 2 ≤ g / 2 := by
      rw [hre_eq] at hnorm_sq
      have : ((1 - g) / 2) ^ 2 = 1 / 4 - g / 2 + g ^ 2 / 4 := by ring
      linarith [sq_nonneg g]
    have hr := Real.sqrt_le_sqrt him_sq
    rwa [Real.sqrt_sq_eq_abs] at hr
  let T1 : ℂ := 2 * (c * s : ℂ) * ((c₁ : ℂ) * (c : ℂ) ^ 2 - (c₂ : ℂ) * (s : ℂ) ^ 2 +
      c₃ * (s : ℂ) ^ 2 - star c₃ * (c : ℂ) ^ 2)
  let T2 : ℂ := 2 * (c * s : ℂ) * (((a₁ : ℂ) + star a₃) * (s : ℂ) ^ 2 -
      ((a₂ : ℂ) + a₃) * (c : ℂ) ^ 2)
  let T3 : ℂ := 2 * (c * s : ℂ) * (2 * (c * s : ℂ) * ((b₃.re - b₂.re : ℝ) : ℂ))
  let T4 : ℂ := 2 * ((s ^ 2 - c ^ 2 : ℝ) : ℂ) * (b₁ * (c : ℂ) ^ 2 - star b₁ * (s : ℂ) ^ 2)
  have hnorm_2cs : ‖(2 * (c * s : ℂ))‖ = 2 * c * s := by
    have : (2 * (c * s : ℂ)) = ((2 * c * s : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hT1 : ‖T1‖ ≤ δ := by
    have hinner :
        ‖(c₁ : ℂ) * (c : ℂ) ^ 2 - (c₂ : ℂ) * (s : ℂ) ^ 2 +
          c₃ * (s : ℂ) ^ 2 - star c₃ * (c : ℂ) ^ 2‖ ≤ δ := by
      have h1 : ‖(c₁ : ℂ) * (c : ℂ) ^ 2‖ ≤ (δ / 2) * c ^ 2 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg hc1_nn, abs_of_nonneg hc]
        exact mul_le_mul_of_nonneg_right hc1_hi (sq_nonneg c)
      have h2 : ‖(c₂ : ℂ) * (s : ℂ) ^ 2‖ ≤ (δ / 2) * s ^ 2 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg hc2_nn, abs_of_nonneg hs]
        exact mul_le_mul_of_nonneg_right hc2_hi (sq_nonneg s)
      have h3 : ‖c₃ * (s : ℂ) ^ 2‖ ≤ (δ / 2) * s ^ 2 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
        exact mul_le_mul_of_nonneg_right hc3_hi (sq_nonneg s)
      have h4 : ‖star c₃ * (c : ℂ) ^ 2‖ ≤ (δ / 2) * c ^ 2 := by
        rw [norm_mul, norm_star, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
        exact mul_le_mul_of_nonneg_right hc3_hi (sq_nonneg c)
      have htri := norm_sub_le ((c₁ : ℂ) * (c : ℂ) ^ 2 - (c₂ : ℂ) * (s : ℂ) ^ 2 +
          c₃ * (s : ℂ) ^ 2) (star c₃ * (c : ℂ) ^ 2)
      have htri2 := norm_add_le ((c₁ : ℂ) * (c : ℂ) ^ 2 - (c₂ : ℂ) * (s : ℂ) ^ 2)
          (c₃ * (s : ℂ) ^ 2)
      have htri3 := norm_sub_le ((c₁ : ℂ) * (c : ℂ) ^ 2) ((c₂ : ℂ) * (s : ℂ) ^ 2)
      have hsum : (δ / 2) * c ^ 2 + (δ / 2) * s ^ 2 + (δ / 2) * s ^ 2 + (δ / 2) * c ^ 2 =
          δ * (c ^ 2 + s ^ 2) := by ring
      rw [hcs, mul_one] at hsum
      linarith
    calc
      ‖T1‖ = ‖2 * (c * s : ℂ)‖ * ‖(c₁ : ℂ) * (c : ℂ) ^ 2 - (c₂ : ℂ) * (s : ℂ) ^ 2 +
          c₃ * (s : ℂ) ^ 2 - star c₃ * (c : ℂ) ^ 2‖ := norm_mul _ _
      _ ≤ 1 * δ := by rw [hnorm_2cs]; exact mul_le_mul h2cs_le1 hinner (norm_nonneg _) zero_le_one
      _ = δ := one_mul δ
  have hT2 : ‖T2‖ ≤ Real.sqrt (1 - f ^ 2) * (δ / 4 + |f| + Real.sqrt (g / 2)) := by
    have hsplit :
        ((a₁ : ℂ) + star a₃) * (s : ℂ) ^ 2 - ((a₂ : ℂ) + a₃) * (c : ℂ) ^ 2 =
          (((a₁ - a₂) / 2 + (a₁ + a₂) / 2 * f + a₃.re * f : ℝ) : ℂ) -
            (a₃.im : ℂ) * Complex.I := by
      apply Complex.ext
      · simp only [← Complex.ofReal_pow, Complex.sub_re, Complex.add_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.I_re,
          Complex.I_im, mul_zero, zero_mul, sub_zero]
        rw [hc2_eq, hs2_eq]; ring
      · simp only [← Complex.ofReal_pow, Complex.sub_im, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_im, Complex.I_re,
          Complex.I_im, mul_zero, add_zero, mul_one]
        rw [hc2_eq, hs2_eq]; ring
    have hre_bound : |(a₁ - a₂) / 2 + (a₁ + a₂) / 2 * f + a₃.re * f| ≤ δ / 4 + |f| := by
      have h1 : |(a₁ - a₂) / 2| ≤ δ / 4 := by
        rw [abs_le]; constructor <;> linarith
      have h2 : |(a₁ + a₂) / 2 * f| ≤ (1 / 2) * |f| := by
        rw [abs_mul]
        have ha_abs : |(a₁ + a₂) / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
        exact mul_le_mul_of_nonneg_right ha_abs (abs_nonneg f)
      have h3 : |a₃.re * f| ≤ (1 / 2) * |f| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ha3_abs_re (abs_nonneg f)
      have ht1 := abs_add_le ((a₁ - a₂) / 2 + (a₁ + a₂) / 2 * f) (a₃.re * f)
      have ht2 := abs_add_le ((a₁ - a₂) / 2) ((a₁ + a₂) / 2 * f)
      linarith
    have hinner :
        ‖((a₁ : ℂ) + star a₃) * (s : ℂ) ^ 2 - ((a₂ : ℂ) + a₃) * (c : ℂ) ^ 2‖ ≤
          δ / 4 + |f| + Real.sqrt (g / 2) := by
      rw [hsplit]
      calc
        ‖(((a₁ - a₂) / 2 + (a₁ + a₂) / 2 * f + a₃.re * f : ℝ) : ℂ) -
            (a₃.im : ℂ) * Complex.I‖
            ≤ ‖(((a₁ - a₂) / 2 + (a₁ + a₂) / 2 * f + a₃.re * f : ℝ) : ℂ)‖ +
              ‖(a₃.im : ℂ) * Complex.I‖ := norm_sub_le _ _
        _ = |(a₁ - a₂) / 2 + (a₁ + a₂) / 2 * f + a₃.re * f| + |a₃.im| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ δ / 4 + |f| + Real.sqrt (g / 2) := add_le_add hre_bound hg_im
    calc
      ‖T2‖ = ‖2 * (c * s : ℂ)‖ *
          ‖((a₁ : ℂ) + star a₃) * (s : ℂ) ^ 2 - ((a₂ : ℂ) + a₃) * (c : ℂ) ^ 2‖ := norm_mul _ _
      _ ≤ Real.sqrt (1 - f ^ 2) * (δ / 4 + |f| + Real.sqrt (g / 2)) := by
          rw [hnorm_2cs, h2cs_eq]
          exact mul_le_mul_of_nonneg_left hinner (Real.sqrt_nonneg _)
  have hT3 : ‖T3‖ ≤ Real.sqrt δ := by
    have hdiff : |b₃.re - b₂.re| ≤ Real.sqrt δ := by
      calc
        |b₃.re - b₂.re| ≤ |b₃.re| + |b₂.re| := abs_sub _ _
        _ ≤ ‖b₃‖ + ‖b₂‖ := add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)
        _ ≤ Real.sqrt δ := by linarith
    have h1 : ‖T3‖ = (2 * c * s) * ((2 * c * s) * |b₃.re - b₂.re|) := by
      simp only [T3, norm_mul, hnorm_2cs, Complex.norm_real, Real.norm_eq_abs]
    rw [h1]
    have h2 : (2 * c * s) * |b₃.re - b₂.re| ≤ 1 * Real.sqrt δ :=
      mul_le_mul h2cs_le1 hdiff (abs_nonneg _) zero_le_one
    have h3 : (2 * c * s) * ((2 * c * s) * |b₃.re - b₂.re|) ≤ 1 * (1 * Real.sqrt δ) :=
      mul_le_mul h2cs_le1 h2 (by positivity) zero_le_one
    linarith
  have hT4 : ‖T4‖ ≤ Real.sqrt δ := by
    have hinner : ‖b₁ * (c : ℂ) ^ 2 - star b₁ * (s : ℂ) ^ 2‖ ≤ Real.sqrt δ / 2 := by
      have h1 : ‖b₁ * (c : ℂ) ^ 2‖ ≤ (Real.sqrt δ / 2) * c ^ 2 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
        exact mul_le_mul_of_nonneg_right hb1_hi (sq_nonneg c)
      have h2 : ‖star b₁ * (s : ℂ) ^ 2‖ ≤ (Real.sqrt δ / 2) * s ^ 2 := by
        rw [norm_mul, norm_star, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
        exact mul_le_mul_of_nonneg_right hb1_hi (sq_nonneg s)
      have htri := norm_sub_le (b₁ * (c : ℂ) ^ 2) (star b₁ * (s : ℂ) ^ 2)
      have hsum : (Real.sqrt δ / 2) * c ^ 2 + (Real.sqrt δ / 2) * s ^ 2 =
          (Real.sqrt δ / 2) * (c ^ 2 + s ^ 2) := by ring
      rw [hcs, mul_one] at hsum
      linarith
    have hnorm4 : ‖T4‖ = 2 * |f| * ‖b₁ * (c : ℂ) ^ 2 - star b₁ * (s : ℂ) ^ 2‖ := by
      simp only [T4, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, hf_def]
    rw [hnorm4]
    have hstep : 2 * |f| * ‖b₁ * (c : ℂ) ^ 2 - star b₁ * (s : ℂ) ^ 2‖ ≤
        2 * 1 * (Real.sqrt δ / 2) :=
      mul_le_mul (by linarith) hinner (norm_nonneg _) (by norm_num)
    linarith
  have hterm2_eq :
      2 * (d₃ * (2 * (c * s : ℂ) * ((c₁ : ℂ) * (c : ℂ) ^ 2 - (c₂ : ℂ) * (s : ℂ) ^ 2 +
            c₃ * (s : ℂ) ^ 2 - star c₃ * (c : ℂ) ^ 2) +
          2 * (c * s : ℂ) * (((a₁ : ℂ) + star a₃) * (s : ℂ) ^ 2 -
            ((a₂ : ℂ) + a₃) * (c : ℂ) ^ 2 +
            2 * (c * s : ℂ) * ((b₃.re - b₂.re : ℝ) : ℂ)) +
          2 * ((s ^ 2 - c ^ 2 : ℝ) : ℂ) * (b₁ * (c : ℂ) ^ 2 - star b₁ * (s : ℂ) ^ 2))).re =
      2 * (d₃ * (T1 + T2 + T3 + T4)).re := by
    congr 2; dsimp [T1, T2, T3, T4]; ring
  rw [hterm2_eq]
  have hre_le : (d₃ * (T1 + T2 + T3 + T4)).re ≤ ‖d₃‖ * (‖T1‖ + ‖T2‖ + ‖T3‖ + ‖T4‖) := by
    calc
      (d₃ * (T1 + T2 + T3 + T4)).re ≤ ‖d₃ * (T1 + T2 + T3 + T4)‖ := Complex.re_le_norm _
      _ = ‖d₃‖ * ‖T1 + T2 + T3 + T4‖ := norm_mul _ _
      _ ≤ ‖d₃‖ * (‖T1‖ + ‖T2‖ + ‖T3‖ + ‖T4‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg d₃)
          linarith [norm_add_le (T1 + T2 + T3) T4, norm_add_le (T1 + T2) T3, norm_add_le T1 T2]
  have h1 : 2 * ‖d₃‖ * ‖T1‖ ≤ δ := by
    have : 2 * ‖d₃‖ * ‖T1‖ ≤ 2 * (1 / 2) * δ :=
      mul_le_mul (by linarith only [hd3_half]) hT1 (norm_nonneg _) (by norm_num)
    linarith only [this]
  have hsq1 : Real.sqrt (1 - f ^ 2) ≤ 1 := by rw [← h2cs_eq]; exact h2cs_le1
  have h2a : 2 * ‖d₃‖ * (Real.sqrt (1 - f ^ 2) * (δ / 4)) ≤ δ / 4 := by
    have hstep1 : Real.sqrt (1 - f ^ 2) * (δ / 4) ≤ 1 * (δ / 4) :=
      mul_le_mul_of_nonneg_right hsq1 (by positivity)
    have hstep2 : 2 * ‖d₃‖ * (Real.sqrt (1 - f ^ 2) * (δ / 4)) ≤ 2 * (1 / 2) * (1 * (δ / 4)) :=
      mul_le_mul (by linarith only [hd3_half]) hstep1 (by positivity) (by norm_num)
    linarith only [hstep2]
  have h2b : 2 * ‖d₃‖ * (Real.sqrt (1 - f ^ 2) * |f|) ≤ 2 * Real.sqrt (3 / 2 * δ) * |f| := by
    have hle1 : Real.sqrt (1 - f ^ 2) * |f| ≤ 1 * |f| :=
      mul_le_mul_of_nonneg_right hsq1 (abs_nonneg f)
    have hle2 : 2 * ‖d₃‖ ≤ 2 * Real.sqrt (3 / 2 * δ) := by linarith only [hd3_hi]
    simpa [one_mul] using mul_le_mul hle2 hle1 (by positivity) (by positivity)
  have h2c : 2 * ‖d₃‖ * (Real.sqrt (1 - f ^ 2) * Real.sqrt (g / 2)) ≤
      Real.sqrt (3 * δ) * Real.sqrt (1 - f ^ 2) * Real.sqrt g := by
    have hprod : 2 * Real.sqrt (3 / 2 * δ) * Real.sqrt (g / 2) =
        Real.sqrt (3 * δ) * Real.sqrt g := by
      have hsq :
          (2 * Real.sqrt (3 / 2 * δ) * Real.sqrt (g / 2)) ^ 2 =
            (Real.sqrt (3 * δ) * Real.sqrt g) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt hg_nn]
        ring
      have hr := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hr
    calc
      2 * ‖d₃‖ * (Real.sqrt (1 - f ^ 2) * Real.sqrt (g / 2))
          ≤ 2 * Real.sqrt (3 / 2 * δ) * (Real.sqrt (1 - f ^ 2) * Real.sqrt (g / 2)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hd3_hi]) (by positivity)
      _ = (2 * Real.sqrt (3 / 2 * δ) * Real.sqrt (g / 2)) * Real.sqrt (1 - f ^ 2) := by ring
      _ = Real.sqrt (3 * δ) * Real.sqrt (1 - f ^ 2) * Real.sqrt g := by rw [hprod]; ring
  have h2 : 2 * ‖d₃‖ * ‖T2‖ ≤
      δ / 4 + 2 * Real.sqrt (3 / 2 * δ) * |f| +
        Real.sqrt (3 * δ) * Real.sqrt (1 - f ^ 2) * Real.sqrt g := by
    have hle : 2 * ‖d₃‖ * ‖T2‖ ≤
        2 * ‖d₃‖ * (Real.sqrt (1 - f ^ 2) * (δ / 4 + |f| + Real.sqrt (g / 2))) :=
      mul_le_mul_of_nonneg_left hT2 (by positivity)
    linarith only [hle, h2a, h2b, h2c]
  have h34 : 2 * ‖d₃‖ * (‖T3‖ + ‖T4‖) ≤ 4 * Real.sqrt (3 / 2) * δ := by
    have hsqrt_prod : Real.sqrt (3 / 2 * δ) * Real.sqrt δ = Real.sqrt (3 / 2) * δ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2), mul_assoc, Real.mul_self_sqrt hδ_nn]
    calc
      2 * ‖d₃‖ * (‖T3‖ + ‖T4‖) ≤ 2 * Real.sqrt (3 / 2 * δ) * (2 * Real.sqrt δ) :=
        mul_le_mul (by linarith only [hd3_hi]) (by linarith only [hT3, hT4])
          (by positivity) (by positivity)
      _ = 4 * (Real.sqrt (3 / 2 * δ) * Real.sqrt δ) := by ring
      _ = 4 * Real.sqrt (3 / 2) * δ := by rw [hsqrt_prod]; ring
  linarith only [hre_le, h1, h2, h34]

private theorem algebraic_fg_bounds {δ f g : ℝ}
    (hδ_nn : 0 ≤ δ) (hδ_small : δ ≤ 1 / 128)
    (hf2_le1 : f ^ 2 ≤ 1) (hg_nn : 0 ≤ g)
    (hcombined :
      f ^ 2 + (1 / 2 : ℝ) * (1 - f ^ 2) * g - 5 * Real.sqrt δ * |f| -
        4 * Real.sqrt δ * Real.sqrt (1 - f ^ 2) * Real.sqrt g ≤ 11 * δ) :
    |f| ≤ 8 * Real.sqrt δ ∧ f ^ 2 ≤ 64 * δ ∧ g ≤ 288 * δ := by
  have h1mf2_nn : 0 ≤ 1 - f ^ 2 := by linarith
  have hsquares :
      (|f| - (5 / 2 : ℝ) * Real.sqrt δ) ^ 2 +
        (1 / 2 : ℝ) * (Real.sqrt (1 - f ^ 2) * Real.sqrt g - 4 * Real.sqrt δ) ^ 2 ≤ 26 * δ := by
    have hf_sq : |f| ^ 2 = f ^ 2 := sq_abs f
    have hrg_sq : (Real.sqrt (1 - f ^ 2) * Real.sqrt g) ^ 2 = (1 - f ^ 2) * g := by
      rw [mul_pow, Real.sq_sqrt h1mf2_nn, Real.sq_sqrt hg_nn]
    have hd_sq : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ_nn
    have hexp :
        (|f| - (5 / 2 : ℝ) * Real.sqrt δ) ^ 2 +
          (1 / 2 : ℝ) * (Real.sqrt (1 - f ^ 2) * Real.sqrt g - 4 * Real.sqrt δ) ^ 2 =
        |f| ^ 2 + (1 / 2 : ℝ) * (Real.sqrt (1 - f ^ 2) * Real.sqrt g) ^ 2 -
          5 * Real.sqrt δ * |f| - 4 * Real.sqrt δ * Real.sqrt (1 - f ^ 2) * Real.sqrt g +
          (57 / 4 : ℝ) * Real.sqrt δ ^ 2 := by ring
    rw [hexp, hf_sq, hrg_sq, hd_sq]
    linarith
  have hf_bound : |f| ≤ 8 * Real.sqrt δ := by
    have h1 : (|f| - (5 / 2 : ℝ) * Real.sqrt δ) ^ 2 ≤ 26 * δ := by
      linarith [sq_nonneg (Real.sqrt (1 - f ^ 2) * Real.sqrt g - 4 * Real.sqrt δ)]
    have h2 : (|f| - (5 / 2 : ℝ) * Real.sqrt δ) ^ 2 ≤ ((11 / 2 : ℝ) * Real.sqrt δ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hδ_nn]
      linarith
    have h3 : |(|f| - (5 / 2 : ℝ) * Real.sqrt δ)| ≤ (11 / 2 : ℝ) * Real.sqrt δ := by
      have hr := Real.sqrt_le_sqrt h2
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at hr
    linarith [(abs_le.mp h3).2]
  have hf_sq_bound : f ^ 2 ≤ 64 * δ := by
    rw [← sq_abs]
    have hsq := mul_self_le_mul_self (abs_nonneg f) hf_bound
    have h8 : (8 * Real.sqrt δ) * (8 * Real.sqrt δ) = 64 * δ := by
      have : (8 * Real.sqrt δ) * (8 * Real.sqrt δ) = 64 * (Real.sqrt δ) ^ 2 := by ring
      rw [this, Real.sq_sqrt hδ_nn]
    linarith [sq |f|]
  have h1mf2_ge_half : (1 / 2 : ℝ) ≤ 1 - f ^ 2 := by linarith
  have hg_bound : g ≤ 288 * δ := by
    have h1 : (Real.sqrt (1 - f ^ 2) * Real.sqrt g - 4 * Real.sqrt δ) ^ 2 ≤ 52 * δ := by
      linarith [sq_nonneg (|f| - (5 / 2 : ℝ) * Real.sqrt δ)]
    have h2 : (Real.sqrt (1 - f ^ 2) * Real.sqrt g - 4 * Real.sqrt δ) ^ 2 ≤
        (8 * Real.sqrt δ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hδ_nn]
      linarith
    have h3 : Real.sqrt (1 - f ^ 2) * Real.sqrt g ≤ 12 * Real.sqrt δ := by
      have hr := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at hr
      linarith [(abs_le.mp hr).2]
    have h4 : (Real.sqrt (1 - f ^ 2) * Real.sqrt g) ^ 2 ≤ (12 * Real.sqrt δ) ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self (by positivity) h3
    rw [mul_pow, mul_pow, Real.sq_sqrt h1mf2_nn, Real.sq_sqrt hg_nn, Real.sq_sqrt hδ_nn] at h4
    have h5 : (1 / 2 : ℝ) * g ≤ (1 - f ^ 2) * g := mul_le_mul_of_nonneg_right h1mf2_ge_half hg_nn
    linarith
  exact ⟨hf_bound, hf_sq_bound, hg_bound⟩

private theorem algebraic_final_overlap
    {δ c s a₁ a₂ : ℝ} {a₃ b₁ b₂ b₃ : ℂ}
    (hδ_nn : 0 ≤ δ) (hδ_small : δ ≤ 1 / 150)
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1)
    (ha1_lo : 1 / 2 - δ / 2 ≤ a₁) (ha2_lo : 1 / 2 - δ / 2 ≤ a₂)
    (hb1_hi : ‖b₁‖ ≤ Real.sqrt δ / 2) (hb2_hi : ‖b₂‖ ≤ Real.sqrt δ / 2)
    (hb3_hi : ‖b₃‖ ≤ Real.sqrt δ / 2)
    (hg_nn : 0 ≤ 1 - 2 * a₃.re)
    (hf_bound : |s ^ 2 - c ^ 2| ≤ 8 * Real.sqrt δ)
    (hf_sq_bound : (s ^ 2 - c ^ 2) ^ 2 ≤ 64 * δ)
    (hg_bound : 1 - 2 * a₃.re ≤ 288 * δ) :
    1 - 190 * δ ≤
      (1 / 4 : ℝ) * ((c + s) ^ 2 * (a₁ + a₂ + 2 * a₃.re) +
        2 * (c ^ 2 - s ^ 2) * (2 * b₁.re - b₂.re + b₃.re)) := by
  set f : ℝ := s ^ 2 - c ^ 2 with hf_def
  set g : ℝ := 1 - 2 * a₃.re with hg_def
  have h2cs_sq : (2 * c * s) ^ 2 = 1 - f ^ 2 := by
    have : (2 * c * s) ^ 2 + (s ^ 2 - c ^ 2) ^ 2 = (c ^ 2 + s ^ 2) ^ 2 := by ring
    rw [hcs, one_pow] at this
    rw [hf_def]
    linarith
  have h1mf2_nn : 0 ≤ 1 - f ^ 2 := by rw [← h2cs_sq]; positivity
  have h2cs_eq : 2 * c * s = Real.sqrt (1 - f ^ 2) := by
    rw [← h2cs_sq, Real.sqrt_sq (by positivity)]
  have hcs_plus_sq : 2 - f ^ 2 ≤ (c + s) ^ 2 := by
    have hsq_ge : 1 - f ^ 2 ≤ Real.sqrt (1 - f ^ 2) := by
      have hle1 : 1 - f ^ 2 ≤ 1 := by linarith [sq_nonneg f]
      have hsq : (1 - f ^ 2) ^ 2 ≤ 1 - f ^ 2 := by
        simpa [sq, mul_one] using mul_le_mul_of_nonneg_left hle1 h1mf2_nn
      have hr := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq h1mf2_nn] at hr
    have hexp : (c + s) ^ 2 = 1 + 2 * c * s := by
      have : (c + s) ^ 2 = c ^ 2 + s ^ 2 + 2 * c * s := by ring
      linarith
    rw [hexp, h2cs_eq]
    linarith
  have ha_sum_lo : 2 - δ - g ≤ a₁ + a₂ + 2 * a₃.re := by rw [hg_def]; linarith
  have hb_cross :
      2 * (c ^ 2 - s ^ 2) * (2 * b₁.re - b₂.re + b₃.re) ≥ -32 * δ := by
    have hcs_abs : |c ^ 2 - s ^ 2| = |f| := by
      rw [hf_def, ← abs_neg, neg_sub]
    have hb_abs : |2 * b₁.re - b₂.re + b₃.re| ≤ 2 * Real.sqrt δ := by
      have h1 : |2 * b₁.re| ≤ Real.sqrt δ := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith [Complex.abs_re_le_norm b₁]
      have h2 : |b₂.re| ≤ Real.sqrt δ / 2 := (Complex.abs_re_le_norm b₂).trans hb2_hi
      have h3 : |b₃.re| ≤ Real.sqrt δ / 2 := (Complex.abs_re_le_norm b₃).trans hb3_hi
      linarith [abs_add_le (2 * b₁.re - b₂.re) b₃.re, abs_sub (2 * b₁.re) b₂.re]
    have hprod_le :
        |2 * (c ^ 2 - s ^ 2) * (2 * b₁.re - b₂.re + b₃.re)| ≤ 32 * δ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hcs_abs]
      have hstep : 2 * |f| * |2 * b₁.re - b₂.re + b₃.re| ≤
          2 * (8 * Real.sqrt δ) * (2 * Real.sqrt δ) :=
        mul_le_mul (by linarith) hb_abs (abs_nonneg _) (by positivity)
      have h32 : 2 * (8 * Real.sqrt δ) * (2 * Real.sqrt δ) = 32 * δ := by
        have : 2 * (8 * Real.sqrt δ) * (2 * Real.sqrt δ) = 32 * (Real.sqrt δ) ^ 2 := by ring
        rw [this, Real.sq_sqrt hδ_nn]
      linarith
    linarith [neg_abs_le (2 * (c ^ 2 - s ^ 2) * (2 * b₁.re - b₂.re + b₃.re))]
  have hmain_prod :
      (2 - f ^ 2) * (2 - δ - g) ≤ (c + s) ^ 2 * (a₁ + a₂ + 2 * a₃.re) := by
    have h2dg_nn : 0 ≤ 2 - δ - g := by linarith
    exact mul_le_mul hcs_plus_sq ha_sum_lo h2dg_nn (by positivity)
  have hprod_expand : 4 - 706 * δ ≤ (2 - f ^ 2) * (2 - δ - g) := by
    have hdg_nn : 0 ≤ δ + g := by linarith
    have hexp : (2 - f ^ 2) * (2 - δ - g) = 4 - 2 * (δ + g) - 2 * f ^ 2 + f ^ 2 * (δ + g) := by
      ring
    have h0 : 0 ≤ f ^ 2 * (δ + g) := by positivity
    linarith
  linarith

/-- Pure real-algebra heart of Appendix A (`main.tex:823-888`): given the entry bounds on the Choi
matrix and initial state together with the combined overlap inequality `app:eq:proof_S_5`, derives
the linear-in-`δ` lower bound on the Choi overlap. -/
theorem algebraic_choi_overlap_bound
    {δ c s a₁ a₂ c₁ c₂ : ℝ} {a₃ b₁ b₂ b₃ c₃ d₃ : ℂ}
    (hδ_nn : 0 ≤ δ) (hδ_small : δ ≤ 1 / 150)
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1)
    (ha1_lo : 1 / 2 - δ / 2 ≤ a₁) (ha1_hi : a₁ ≤ 1 / 2)
    (ha2_lo : 1 / 2 - δ / 2 ≤ a₂) (ha2_hi : a₂ ≤ 1 / 2)
    (hc1_nn : 0 ≤ c₁) (hc1_hi : c₁ ≤ δ / 2)
    (hc2_nn : 0 ≤ c₂) (hc2_hi : c₂ ≤ δ / 2)
    (ha3_hi : ‖a₃‖ ≤ 1 / 2) (hc3_hi : ‖c₃‖ ≤ δ / 2)
    (hb1_hi : ‖b₁‖ ≤ Real.sqrt δ / 2)
    (hb2_hi : ‖b₂‖ ≤ Real.sqrt δ / 2)
    (hb3_hi : ‖b₃‖ ≤ Real.sqrt δ / 2)
    (hb23_hi : ‖b₂ + b₃‖ ≤ Real.sqrt (2 * δ) * Real.sqrt (1 - 2 * ‖a₃‖))
    (hd3_hi : ‖d₃‖ ≤ Real.sqrt (3 / 2 * δ))
    (hd3_half : ‖d₃‖ ≤ 1 / 2)
    (hmain :
      1 - 2 * δ ≤
        (2 * (c₁ * c ^ 4 + c₂ * s ^ 4 + 2 * c₃.re * c ^ 2 * s ^ 2) +
          2 * (a₁ + a₂ + 2 * a₃.re) * c ^ 2 * s ^ 2 -
          4 * c * s * (c ^ 2 * b₂.re + s ^ 2 * b₃.re + (s ^ 2 - c ^ 2) * b₁.re)) +
        2 * (d₃ * (2 * (c * s : ℂ) * ((c₁ : ℂ) * (c : ℂ) ^ 2 - (c₂ : ℂ) * (s : ℂ) ^ 2 +
            c₃ * (s : ℂ) ^ 2 - star c₃ * (c : ℂ) ^ 2) +
          2 * (c * s : ℂ) * (((a₁ : ℂ) + star a₃) * (s : ℂ) ^ 2 -
            ((a₂ : ℂ) + a₃) * (c : ℂ) ^ 2 +
            2 * (c * s : ℂ) * ((b₃.re - b₂.re : ℝ) : ℂ)) +
          2 * ((s ^ 2 - c ^ 2 : ℝ) : ℂ) * (b₁ * (c : ℂ) ^ 2 - star b₁ * (s : ℂ) ^ 2))).re) :
    1 - 190 * δ ≤
      (1 / 4 : ℝ) * ((c + s) ^ 2 * (a₁ + a₂ + 2 * a₃.re) +
        2 * (c ^ 2 - s ^ 2) * (2 * b₁.re - b₂.re + b₃.re)) := by
  have ht1 := algebraic_term1_bound hc hs hcs ha1_hi ha2_hi hc1_hi hc2_hi hc3_hi
    hb1_hi hb2_hi hb3_hi hb23_hi
  have ht2 := algebraic_term2_bound hδ_nn (by linarith) hc hs hcs ha1_lo ha1_hi ha2_lo ha2_hi
    hc1_nn hc1_hi hc2_nn hc2_hi ha3_hi hc3_hi hb1_hi hb2_hi hb3_hi hd3_hi hd3_half
  set f : ℝ := s ^ 2 - c ^ 2
  set g : ℝ := 1 - 2 * a₃.re
  have hf2_le1 : f ^ 2 ≤ 1 := by
    have : (2 * c * s) ^ 2 + f ^ 2 = (c ^ 2 + s ^ 2) ^ 2 := by ring
    rw [hcs, one_pow] at this
    linarith [sq_nonneg (2 * c * s)]
  have hg_nn : 0 ≤ g := by
    have := Complex.re_le_norm a₃
    linarith
  have hsqrt32 : Real.sqrt (3 / 2 : ℝ) ≤ 3 / 2 := by
    have : (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 := by norm_num
    exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)])
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
    have : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 := by norm_num
    exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)])
  have hsqrt3 : Real.sqrt 3 ≤ 2 := by
    have : (3 : ℝ) ≤ (2 : ℝ) ^ 2 := by norm_num
    exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)])
  have hcoeff_f : 2 * Real.sqrt δ + 2 * Real.sqrt (3 / 2 * δ) ≤ 5 * Real.sqrt δ := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    have : 2 * Real.sqrt (3 / 2 : ℝ) * Real.sqrt δ ≤ 3 * Real.sqrt δ := by
      have : 2 * Real.sqrt (3 / 2 : ℝ) ≤ 3 := by linarith
      exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg δ)
    linarith
  have hcoeff_g : Real.sqrt (2 * δ) + Real.sqrt (3 * δ) ≤ 4 * Real.sqrt δ := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    have : (Real.sqrt 2 + Real.sqrt 3) * Real.sqrt δ ≤ 4 * Real.sqrt δ :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg δ)
    linarith
  have hcombined :
      f ^ 2 + (1 / 2 : ℝ) * (1 - f ^ 2) * g - 5 * Real.sqrt δ * |f| -
        4 * Real.sqrt δ * Real.sqrt (1 - f ^ 2) * Real.sqrt g ≤ 11 * δ := by
    have h1 : (1 / 2 : ℝ) * (1 - f ^ 2) * (2 - g) = 1 - f ^ 2 - (1 / 2 : ℝ) * (1 - f ^ 2) * g := by
      ring
    have hfg1 :
        2 * |f| * Real.sqrt δ + 2 * Real.sqrt (3 / 2 * δ) * |f| ≤ 5 * Real.sqrt δ * |f| := by
      have : (2 * Real.sqrt δ + 2 * Real.sqrt (3 / 2 * δ)) * |f| ≤ 5 * Real.sqrt δ * |f| :=
        mul_le_mul_of_nonneg_right hcoeff_f (abs_nonneg f)
      linarith
    have hfg2 :
        Real.sqrt (1 - f ^ 2) * Real.sqrt g * Real.sqrt (2 * δ) +
          Real.sqrt (3 * δ) * Real.sqrt (1 - f ^ 2) * Real.sqrt g ≤
        4 * Real.sqrt δ * Real.sqrt (1 - f ^ 2) * Real.sqrt g := by
      have hfac :
          Real.sqrt (1 - f ^ 2) * Real.sqrt g * Real.sqrt (2 * δ) +
            Real.sqrt (3 * δ) * Real.sqrt (1 - f ^ 2) * Real.sqrt g =
          (Real.sqrt (2 * δ) + Real.sqrt (3 * δ)) * (Real.sqrt (1 - f ^ 2) * Real.sqrt g) := by
        ring
      have hmul :
          (Real.sqrt (2 * δ) + Real.sqrt (3 * δ)) * (Real.sqrt (1 - f ^ 2) * Real.sqrt g) ≤
            (4 * Real.sqrt δ) * (Real.sqrt (1 - f ^ 2) * Real.sqrt g) :=
        mul_le_mul_of_nonneg_right hcoeff_g (by positivity)
      linarith
    have hconst : 4 * Real.sqrt (3 / 2) * δ ≤ 6 * δ := by
      have : 4 * Real.sqrt (3 / 2 : ℝ) ≤ 6 := by linarith
      exact mul_le_mul_of_nonneg_right this hδ_nn
    linarith
  have ⟨hf_b, hf2_b, hg_b⟩ :=
    algebraic_fg_bounds hδ_nn (by linarith) hf2_le1 hg_nn hcombined
  exact algebraic_final_overlap hδ_nn hδ_small hc hs hcs ha1_lo ha2_lo hb1_hi hb2_hi hb3_hi
    hg_nn hf_b hf2_b hg_b

/-- Explicit gauge unitary `U = |ψ⟩⟨+| - i |ψ⊥⟩⟨-|` of Eq. `app:eq:proof_S_U` (`main.tex:861`). -/
noncomputable def gaugeUnitary (ψ ψp : EuclideanSpace ℂ Bool) : Matrix Bool Bool ℂ :=
  ketBra ψ ketPlus - Complex.I • ketBra ψp ketMinus

/-- The gauge operator `gaugeUnitary ψ ψp` is unitary for any qubit ONB `{ψ, ψp}`. -/
theorem gaugeUnitary_mem_unitaryGroup {ψ ψp : EuclideanSpace ℂ Bool}
    (hψ : ‖ψ‖ = 1) (hψp : ‖ψp‖ = 1) (hψo : inner ℂ ψ ψp = 0) :
    gaugeUnitary ψ ψp ∈ Matrix.unitaryGroup Bool ℂ := by
  have hpp : inner ℂ ketPlus ketPlus = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_ketPlus]; norm_num
  have hmm : inner ℂ ketMinus ketMinus = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_ketMinus]; norm_num
  have hpm : inner ℂ ketPlus ketMinus = 0 := inner_ketPlus_ketMinus
  have hmp : inner ℂ ketMinus ketPlus = 0 := by rw [← inner_conj_symm, hpm, map_zero]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  simp only [gaugeUnitary, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    ketBra_conjTranspose, Complex.star_def, Complex.conj_I, neg_smul, sub_neg_eq_add,
    Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, ketBra_mul_ketBra,
    hpp, hmm, hpm, hmp, zero_smul, smul_zero, one_smul, sub_zero, zero_sub,
    smul_smul, smul_neg, neg_neg, Complex.I_mul_I, ketBra_self]
  exact pureState_add_orth_eq_one hψ hψp hψo

private theorem inv_sqrt_two_mul_self_c :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Conjugating `|+⟩⟨+|` by `gaugeUnitary ψ ψp` recovers `|ψ⟩⟨ψ|`. -/
theorem gaugeUnitary_conj_projPlus {ψ ψp : EuclideanSpace ℂ Bool} :
    gaugeUnitary ψ ψp * projPlus * (gaugeUnitary ψ ψp)ᴴ = Cslib.Quantum.pureState ψ := by
  have hpp : inner ℂ ketPlus ketPlus = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_ketPlus]; norm_num
  have hpm : inner ℂ ketPlus ketMinus = 0 := inner_ketPlus_ketMinus
  have hmp : inner ℂ ketMinus ketPlus = 0 := by rw [← inner_conj_symm, hpm, map_zero]
  have hproj : projPlus = ketBra ketPlus ketPlus := by
    ext x y
    rw [projPlus_apply, ketBra_apply, ketPlus_apply, ketPlus_apply, Complex.star_def,
      Complex.conj_ofReal, inv_sqrt_two_mul_self_c]
  rw [hproj]
  simp only [gaugeUnitary, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    ketBra_conjTranspose, Complex.star_def, Complex.conj_I, neg_smul, sub_neg_eq_add,
    Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, ketBra_mul_ketBra,
    hpp, hpm, hmp, zero_smul, smul_zero, one_smul, add_zero, sub_zero]
  rw [ketBra_self]

/-- Eq. `app:eq_ideal_S` (`main.tex:865`): in the `{|ψ⟩, |ψ⊥⟩}` basis,
`U S U† = ((1 + i) / 2) (|ψ⟩⟨ψ| + |ψ⊥⟩⟨ψ⊥| + |ψ⟩⟨ψ⊥| - |ψ⊥⟩⟨ψ|)`. -/
theorem gaugeUnitary_conj_sGate {ψ ψp : EuclideanSpace ℂ Bool} :
    gaugeUnitary ψ ψp * sGate * (gaugeUnitary ψ ψp)ᴴ =
      ((1 + Complex.I) / 2 : ℂ) •
        (ketBra ψ ψ + ketBra ψp ψp + ketBra ψ ψp - ketBra ψp ψ) := by
  have hs_exp : sGate =
      ((1 + Complex.I) / 2 : ℂ) • (ketBra ketPlus ketPlus + ketBra ketMinus ketMinus) +
      ((1 - Complex.I) / 2 : ℂ) • (ketBra ketPlus ketMinus + ketBra ketMinus ketPlus) := by
    ext a b
    have hp (x y : Bool) : ketBra ketPlus ketPlus x y = (2 : ℂ)⁻¹ := by
      rw [ketBra_apply, ketPlus_apply, ketPlus_apply, Complex.star_def, Complex.conj_ofReal,
        inv_sqrt_two_mul_self_c]
    have hm (x y : Bool) :
        ketBra ketMinus ketMinus x y = (if x = y then (1 : ℂ) else -1) * (2 : ℂ)⁻¹ := by
      cases x <;> cases y <;>
        simp only [ketBra_apply, ketMinus_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
          one_mul, star_neg, Complex.star_def, Complex.conj_ofReal, mul_neg, neg_mul, neg_neg,
          inv_sqrt_two_mul_self_c]
    have hpm (x y : Bool) :
        ketBra ketPlus ketMinus x y = (if y then (-1 : ℂ) else 1) * (2 : ℂ)⁻¹ := by
      cases x <;> cases y <;>
        simp only [ketBra_apply, ketPlus_apply, ketMinus_apply, ↓reduceIte, Bool.false_eq_true,
          one_mul, star_neg, Complex.star_def, Complex.conj_ofReal, mul_neg, neg_mul,
          inv_sqrt_two_mul_self_c]
    have hmp (x y : Bool) :
        ketBra ketMinus ketPlus x y = (if x then (-1 : ℂ) else 1) * (2 : ℂ)⁻¹ := by
      have h := congrFun (congrFun (ketBra_conjTranspose ketPlus ketMinus) x) y
      rw [Matrix.conjTranspose_apply, hpm y x] at h
      rw [← h]
      cases x <;> simp
    cases a <;> cases b <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sGate_apply,
        hp, hm, hpm, hmp, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
      ring
  have hpp : inner ℂ ketPlus ketPlus = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_ketPlus]; norm_num
  have hmm : inner ℂ ketMinus ketMinus = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_ketMinus]; norm_num
  have hpm : inner ℂ ketPlus ketMinus = 0 := inner_ketPlus_ketMinus
  have hmp : inner ℂ ketMinus ketPlus = 0 := by rw [← inner_conj_symm, hpm, map_zero]
  have hUdag : (gaugeUnitary ψ ψp)ᴴ = ketBra ketPlus ψ + Complex.I • ketBra ketMinus ψp := by
    simp [gaugeUnitary, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, ketBra_conjTranspose]
  rw [hs_exp, hUdag]
  simp only [gaugeUnitary, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, ketBra_mul_ketBra,
    hpp, hmm, hpm, hmp, zero_smul, smul_zero, one_smul, zero_add, sub_zero, zero_sub]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
    Matrix.zero_apply, smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
  ring

/-- Symmetry identity for `S†`: negating `|ψ⊥⟩` in `gaugeUnitary` conjugates `S` into `i · S†`,
which generates the exact same unitary channel as `U S† U†`. -/
theorem gaugeUnitary_neg_conj_sGate (ψ ψp : EuclideanSpace ℂ Bool) :
    gaugeUnitary ψ (-ψp) * sGate * (gaugeUnitary ψ (-ψp))ᴴ =
      Complex.I • (gaugeUnitary ψ ψp * sGateᴴ * (gaugeUnitary ψ ψp)ᴴ) := by
  have h1 := gaugeUnitary_conj_sGate (ψ := ψ) (ψp := -ψp)
  have h2 := congrArg Matrix.conjTranspose (gaugeUnitary_conj_sGate (ψ := ψ) (ψp := ψp))
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
    ketBra_conjTranspose] at h2
  rw [h1, Matrix.mul_assoc, h2]
  have hneg1 : ketBra (-ψp) (-ψp) = ketBra ψp ψp := by
    ext i j; simp [ketBra_apply]
  have hneg2 : ketBra ψ (-ψp) = -ketBra ψ ψp := by
    ext i j; simp [ketBra_apply]
  have hneg3 : ketBra (-ψp) ψ = -ketBra ψp ψ := by
    ext i j; simp [ketBra_apply]
  rw [hneg1, hneg2, hneg3]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul,
    Complex.star_def, map_div₀, map_add, map_one, Complex.conj_I, map_ofNat]
  ring_nf
  simp only [Complex.I_sq]
  ring

end CoreBound

end Papers.arxiv_2401_17006
