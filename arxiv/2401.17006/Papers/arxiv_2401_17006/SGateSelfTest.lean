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

public import Papers.arxiv_2401_17006.ChoiBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Self-testing and certification of the single-qubit S gate

This module formalizes Section 3.1 and Appendix A (`main.tex:374-467`, `645-915`) of Nöller,
Miklin, Kliesch, and Gachechiladze (`arXiv:2401.17006`):

- **Theorem 3** (`selftest_S_gate` and `selftest_S_gate_explicit`, `th:selftest_S` /
  `app:eq:th_selftest_S`, `main.tex:401-413`, `650-662`): linear-scaling `O(ε)` robust
  self-testing of the single-qubit quantum model `(|+⟩⟨+|, (S, S†), (|+⟩⟨+|, |-⟩⟨-|))` under
  uniform sampling over the five gate sequences `{ε, ss, ss⁻¹, s⁻¹s, s⁻¹s⁻¹}`.
- Ideal (`ε = 0`) exact specialization (`selftest_S_gate_ideal`), used in Theorem 5.
- **Corollary 4** (`sample_complexity_S_gate`, `sample_complexity_S_gate_iid`, and completeness
  `sGateTargetModel_passProb_eq_one`, `cor:sample_S`, `main.tex:444-467`): completeness with
  acceptance probability `1` and `O(ε⁻¹) ln(δ⁻¹)` sample complexity for `N` independent
  (possibly non-identical) repetitions at confidence level `1 - δ`.
-/

public section

namespace Papers.arxiv_2401_17006

open Matrix Finset
open scoped ComplexOrder


section CoreBound

/-- Evaluates `Tr[J(Λ) J(U S U†)]` directly in terms of the `ONB₁` block entries of `J₁ = Eᴴ J(Λ) E`
(`app:eq:proof_S_final`, `main.tex:868-886`) and bounds the `C`-block contribution below by `0`. -/
private theorem choi_overlap_lower_of_block_form
    (Λ : QuantumChannel Bool) {ψ ψp φ φp : EuclideanSpace ℂ Bool} {c s : ℝ}
    {a₁ a₂ c₁ c₂ : ℝ} {a₃ b₁ b₂ b₃ c₃ : ℂ}
    (hψ : ‖ψ‖ = 1) (hψp : ‖ψp‖ = 1) (hψo : inner ℂ ψ ψp = 0)
    (hφ : ‖φ‖ = 1) (hφp : ‖φp‖ = 1) (hφo : inner ℂ φ φp = 0)
    (hψφ : inner ℂ ψ φ = (c : ℂ)) (hψpφ : inner ℂ ψp φ = (s : ℂ))
    (hψφp : inner ℂ ψ φp = -(s : ℂ)) (hψpφp : inner ℂ ψp φp = (c : ℂ))
    (hJ₁_blocks :
      let colVec : Bool ⊕ Bool → EuclideanSpace ℂ (Bool × Bool) :=
        Sum.elim
          (fun b ↦ if b then prodVec ψp (conjVec φp) else prodVec ψ (conjVec φ))
          (fun b ↦ if b then prodVec ψp (conjVec φ) else prodVec ψ (conjVec φp))
      let E : Matrix (Bool × Bool) (Bool ⊕ Bool) ℂ := Matrix.of fun p q ↦ (colVec q).ofLp p
      Eᴴ * Λ.choiState * E =
        Matrix.fromBlocks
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
            else (if j then c₃ else (c₂ : ℂ)))) :
    (1 / 4 : ℝ) * ((c + s) ^ 2 * (a₁ + a₂ + 2 * a₃.re) +
      2 * (c ^ 2 - s ^ 2) * (2 * b₁.re - b₂.re + b₃.re)) ≤
      (Λ.choiState *
        (QuantumChannel.ofUnitary (gaugeUnitary ψ ψp * sGate * (gaugeUnitary ψ ψp)ᴴ)
          (unitaryGroup_conj (gaugeUnitary_mem_unitaryGroup hψ hψp hψo)
            sGate_mem_unitaryGroup)).choiState).trace.re := by
  let e₀ := prodVec ψ (conjVec φ)
  let e₁ := prodVec ψp (conjVec φp)
  let e₂ := prodVec ψ (conjVec φp)
  let e₃ := prodVec ψp (conjVec φ)
  let colVec : Bool ⊕ Bool → EuclideanSpace ℂ (Bool × Bool) :=
    Sum.elim (fun b ↦ if b then e₁ else e₀) (fun b ↦ if b then e₃ else e₂)
  let E : Matrix (Bool × Bool) (Bool ⊕ Bool) ℂ := Matrix.of fun p q ↦ (colVec q).ofLp p
  let J₁ : Matrix (Bool ⊕ Bool) (Bool ⊕ Bool) ℂ := Eᴴ * Λ.choiState * E
  have hJ₁_psd : J₁.PosSemidef := Λ.choiState_posSemidef.conjTranspose_mul_mul_same E
  let V : Matrix Bool Bool ℂ := gaugeUnitary ψ ψp * sGate * (gaugeUnitary ψ ψp)ᴴ
  have hV_unit : V ∈ Matrix.unitaryGroup Bool ℂ :=
    unitaryGroup_conj (gaugeUnitary_mem_unitaryGroup hψ hψp hψo) sGate_mem_unitaryGroup
  have hEE : Eᴴ * E = 1 := by
    have hprod_inner (u₁ v₁ u₂ v₂ : EuclideanSpace ℂ Bool) :
        star (prodVec u₁ (conjVec v₁)).ofLp ⬝ᵥ (prodVec u₂ (conjVec v₂)).ofLp =
          inner ℂ u₁ u₂ * inner ℂ v₂ v₁ := by
      simp only [dotProduct, prodVec_apply, conjVec_apply, Pi.star_apply, star_mul',
        star_star, Fintype.sum_prod_type, inner_eq_star_dotProduct, Fintype.sum_bool]
      ring
    have hψo' : inner ℂ ψp ψ = 0 := by rw [← inner_conj_symm, hψo, map_zero]
    have hφo' : inner ℂ φp φ = 0 := by rw [← inner_conj_symm, hφo, map_zero]
    ext q₁ q₂
    have hent : (Eᴴ * E) q₁ q₂ = star (colVec q₁).ofLp ⬝ᵥ (colVec q₂).ofLp := by
      simp [E, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct]
    rw [hent]
    rcases q₁ with (q₁ | q₁) <;> cases q₁ <;> rcases q₂ with (q₂ | q₂) <;> cases q₂ <;>
      simp [colVec, e₀, e₁, e₂, e₃, hprod_inner, hψ, hψp, hψo, hψo', hφ, hφp, hφo, hφo']
  have hE_mul_EH : E * Eᴴ = 1 := by
    let equiv : Bool × Bool ≃ Bool ⊕ Bool :=
      { toFun := fun p ↦ if p.1 then Sum.inr p.2 else Sum.inl p.2
        invFun := Sum.elim (fun b ↦ (false, b)) (fun b ↦ (true, b))
        left_inv := fun p ↦ by rcases p with ⟨a, b⟩; cases a <;> rfl
        right_inv := fun x ↦ by cases x <;> rfl }
    let E' : Matrix (Bool ⊕ Bool) (Bool ⊕ Bool) ℂ := E.submatrix equiv.symm id
    have hE' : E'ᴴ * E' = 1 := by
      ext q₁ q₂
      have h := congrFun (congrFun hEE q₁) q₂
      rw [← h]
      simp only [E', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
      exact Equiv.sum_comp equiv.symm (fun p ↦ star (E p q₁) * E p q₂)
    have hE'_mem : E' ∈ Matrix.unitaryGroup (Bool ⊕ Bool) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      exact hE'
    have hE'2 : E' * E'ᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hE'_mem
    ext p₁ p₂
    have h := congrFun (congrFun hE'2 (equiv p₁)) (equiv p₂)
    simp only [E', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
      Equiv.symm_apply_apply, Matrix.one_apply, equiv.injective.eq_iff] at h
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  let w : Bool ⊕ Bool → ℂ := Eᴴ *ᵥ (QuantumChannel.choiVec V).ofLp
  have hchoi_tr :
      (Λ.choiState * (QuantumChannel.ofUnitary V hV_unit).choiState).trace =
        star w ⬝ᵥ (J₁ *ᵥ w) := by
    rw [QuantumChannel.choiState_ofUnitary, trace_mul_pureState]
    have h1 : E *ᵥ w = (QuantumChannel.choiVec V).ofLp := by
      simp only [w, Matrix.mulVec_mulVec, hE_mul_EH, Matrix.one_mulVec]
    calc
      star (QuantumChannel.choiVec V).ofLp ⬝ᵥ (Λ.choiState *ᵥ (QuantumChannel.choiVec V).ofLp)
          = star (E *ᵥ w) ⬝ᵥ (Λ.choiState *ᵥ (E *ᵥ w)) := by rw [h1]
      _ = star w ⬝ᵥ (Eᴴ *ᵥ (Λ.choiState *ᵥ (E *ᵥ w))) := by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
      _ = star w ⬝ᵥ (J₁ *ᵥ w) := by simp only [J₁, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  let α : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((1 + Complex.I) / 2 : ℂ)
  let w₀ : Bool ⊕ Bool → ℂ :=
    Sum.elim (fun _ ↦ ((c + s : ℝ) : ℂ))
      (fun b ↦ if b then -((c - s : ℝ) : ℂ) else ((c - s : ℝ) : ℂ))
  have hw_entry (u v : EuclideanSpace ℂ Bool) :
      star (prodVec u (conjVec v)).ofLp ⬝ᵥ (QuantumChannel.choiVec V).ofLp =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (star u.ofLp ⬝ᵥ (V *ᵥ v.ofLp)) := by
    simp only [dotProduct, Matrix.mulVec, prodVec_apply, conjVec_apply,
      QuantumChannel.choiVec_apply, Fintype.card_bool, Nat.cast_ofNat, Pi.star_apply, star_mul',
      star_star, Fintype.sum_prod_type, Fintype.sum_bool]
    ring
  have hV_form : V = ((1 + Complex.I) / 2 : ℂ) •
      (ketBra ψ ψ + ketBra ψp ψp + ketBra ψ ψp - ketBra ψp ψ) := gaugeUnitary_conj_sGate
  have hV_quad (u v : EuclideanSpace ℂ Bool) :
      star u.ofLp ⬝ᵥ (V *ᵥ v.ofLp) =
        ((1 + Complex.I) / 2 : ℂ) *
          (inner ℂ u ψ * inner ℂ ψ v + inner ℂ u ψp * inner ℂ ψp v +
            inner ℂ u ψ * inner ℂ ψp v - inner ℂ u ψp * inner ℂ ψ v) := by
    rw [hV_form]
    simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, ketBra_mulVec,
      dotProduct_smul, dotProduct_sub, dotProduct_add, ← inner_eq_star_dotProduct, smul_eq_mul]
    ring
  have hw_eq : w = α • w₀ := by
    have hψ11 : inner ℂ ψ ψ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; norm_num
    have hψ22 : inner ℂ ψp ψp = 1 := by rw [inner_self_eq_norm_sq_to_K, hψp]; norm_num
    have hψo' : inner ℂ ψp ψ = 0 := by rw [← inner_conj_symm, hψo, map_zero]
    ext q
    have hq : w q = star (colVec q).ofLp ⬝ᵥ (QuantumChannel.choiVec V).ofLp := by
      simp [w, E, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
    rw [hq]
    rcases q with (q | q) <;> cases q
    · simp only [colVec, Sum.elim_inl, Bool.false_eq_true, ↓reduceIte, e₀, hw_entry, hV_quad,
        hψ11, hψo, hψφ, hψpφ, w₀, Pi.smul_apply, smul_eq_mul, α]
      push_cast; ring
    · simp only [colVec, Sum.elim_inl, ↓reduceIte, e₁, hw_entry, hV_quad,
        hψ22, hψo', hψφp, hψpφp, w₀, Pi.smul_apply, smul_eq_mul, α]
      push_cast; ring
    · simp only [colVec, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte, e₂, hw_entry, hV_quad,
        hψ11, hψo, hψφp, hψpφp, w₀, Pi.smul_apply, smul_eq_mul, α]
      push_cast; ring
    · simp only [colVec, Sum.elim_inr, ↓reduceIte, e₃, hw_entry, hV_quad,
        hψ22, hψo', hψφ, hψpφ, w₀, Pi.smul_apply, smul_eq_mul, α]
      push_cast; ring
  have hα_sq : star α * α = (4 : ℂ)⁻¹ := by
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    simp only [α, star_mul', Complex.star_def, Complex.conj_ofReal, map_div₀, map_add, map_one,
      Complex.conj_I, map_ofNat]
    calc
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((1 - Complex.I) / 2) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((1 + Complex.I) / 2))
          = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
              ((1 - Complex.I) * (1 + Complex.I) / 4) := by ring
      _ = (2 : ℂ)⁻¹ * (2 / 4) := by rw [h2]; congr 1; ring_nf; simp [Complex.I_sq]; ring
      _ = (4 : ℂ)⁻¹ := by norm_num
  have hC_nn : 0 ≤ (c - s) ^ 2 * (c₁ + c₂ - 2 * c₃.re) := by
    let uC : Bool ⊕ Bool → ℂ :=
      Sum.elim 0 (fun b ↦ if b then -((c - s : ℝ) : ℂ) else ((c - s : ℝ) : ℂ))
    have hnn := (Complex.nonneg_iff.mp (hJ₁_psd.dotProduct_mulVec_nonneg uC)).1
    change 0 ≤ (star uC ⬝ᵥ ((Eᴴ * Λ.choiState * E) *ᵥ uC)).re at hnn
    rw [hJ₁_blocks] at hnn
    simp only [uC, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_bool,
      Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, Pi.zero_apply, Pi.star_apply, zero_mul, mul_zero, add_zero, zero_add,
      ↓reduceIte, Bool.false_eq_true, Complex.star_def, map_zero, map_neg, Complex.conj_ofReal,
      Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im] at hnn
    have heq : (c - s) ^ 2 * (c₁ + c₂ - 2 * c₃.re) =
        -(c - s) * (c₁ * -(c - s) - 0 + (c₃.re * (c - s) - 0)) - 0 +
          ((c - s) * (c₃.re * -(c - s) - 0 + (c₂ * (c - s) - 0)) - 0) := by ring
    linarith
  have hchoi_re :
      (Λ.choiState * (QuantumChannel.ofUnitary V hV_unit).choiState).trace.re =
        (1 / 4 : ℝ) * ((c + s) ^ 2 * (a₁ + a₂ + 2 * a₃.re) +
          2 * (c ^ 2 - s ^ 2) * (2 * b₁.re - b₂.re + b₃.re) +
          (c - s) ^ 2 * (c₁ + c₂ - 2 * c₃.re)) := by
    rw [hchoi_tr, hw_eq, Matrix.mulVec_smul, star_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm α (star α), hα_sq]
    change (((4 : ℂ)⁻¹ * (star w₀ ⬝ᵥ ((Eᴴ * Λ.choiState * E) *ᵥ w₀)))).re = _
    rw [hJ₁_blocks]
    simp only [w₀, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_bool,
      Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
      Matrix.conjTranspose_apply, Pi.star_apply, ↓reduceIte, Bool.false_eq_true,
      Complex.star_def, map_neg, Complex.conj_ofReal, Complex.add_re, Complex.mul_re,
      Complex.neg_re, Complex.neg_im, Complex.inv_re, Complex.inv_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.normSq_ofNat, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, neg_zero, zero_div, mul_zero, zero_mul, sub_zero]
    ring
  rw [hchoi_re]
  linarith

/-- Evaluates `Tr[Λ†(|φ⊥⟩⟨φ⊥|) |ψ⟩⟨ψ|]` and `Tr[Λ†(|φ⊥⟩⟨φ⊥|) |ψ⟩⟨ψ⊥|]` in terms of the `ONB₁`
Choi-state entries (`app:eq:proof_S_7`, `9`, `10`, `main.tex:794-822`). -/
private theorem choi_M_trace_identities
    (Λ : QuantumChannel Bool) {ψ ψp φ φp : EuclideanSpace ℂ Bool} {c s : ℝ}
    {a₁ a₂ c₁ c₂ : ℝ} {a₃ b₁ b₂ b₃ c₃ : ℂ}
    (hψ : ‖ψ‖ = 1) (hψp : ‖ψp‖ = 1) (hψo : inner ℂ ψ ψp = 0)
    (hφ : ‖φ‖ = 1) (hφp : ‖φp‖ = 1) (hφo : inner ℂ φ φp = 0)
    (hψφ : inner ℂ ψ φ = (c : ℂ)) (hψpφ : inner ℂ ψp φ = (s : ℂ))
    (hψφp : inner ℂ ψ φp = -(s : ℂ)) (hψpφp : inner ℂ ψp φp = (c : ℂ))
    (hJ₁_blocks :
      let colVec : Bool ⊕ Bool → EuclideanSpace ℂ (Bool × Bool) :=
        Sum.elim
          (fun b ↦ if b then prodVec ψp (conjVec φp) else prodVec ψ (conjVec φ))
          (fun b ↦ if b then prodVec ψp (conjVec φ) else prodVec ψ (conjVec φp))
      let E : Matrix (Bool × Bool) (Bool ⊕ Bool) ℂ := Matrix.of fun p q ↦ (colVec q).ofLp p
      Eᴴ * Λ.choiState * E =
        Matrix.fromBlocks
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
            else (if j then c₃ else (c₂ : ℂ)))) :
    (Λ.adjoint (Cslib.Quantum.pureState φp) * Cslib.Quantum.pureState ψ).trace.re =
      2 * (c₁ * c ^ 4 + c₂ * s ^ 4 + 2 * c₃.re * c ^ 2 * s ^ 2) +
      2 * (a₁ + a₂ + 2 * a₃.re) * c ^ 2 * s ^ 2 -
      4 * c * s * (c ^ 2 * b₂.re + s ^ 2 * b₃.re + (s ^ 2 - c ^ 2) * b₁.re) ∧
    (Λ.adjoint (Cslib.Quantum.pureState φp) * ketBra ψ ψp).trace =
      2 * (c * s : ℂ) * ((c₁ : ℂ) * (c : ℂ) ^ 2 - (c₂ : ℂ) * (s : ℂ) ^ 2 +
          c₃ * (s : ℂ) ^ 2 - star c₃ * (c : ℂ) ^ 2) +
        2 * (c * s : ℂ) * (((a₁ : ℂ) + star a₃) * (s : ℂ) ^ 2 -
          ((a₂ : ℂ) + a₃) * (c : ℂ) ^ 2 +
          2 * (c * s : ℂ) * ((b₃.re - b₂.re : ℝ) : ℂ)) +
        2 * ((s ^ 2 - c ^ 2 : ℝ) : ℂ) * (b₁ * (c : ℂ) ^ 2 - star b₁ * (s : ℂ) ^ 2) := by
  let colVec : Bool ⊕ Bool → EuclideanSpace ℂ (Bool × Bool) :=
    Sum.elim
      (fun b ↦ if b then prodVec ψp (conjVec φp) else prodVec ψ (conjVec φ))
      (fun b ↦ if b then prodVec ψp (conjVec φ) else prodVec ψ (conjVec φp))
  let E : Matrix (Bool × Bool) (Bool ⊕ Bool) ℂ := Matrix.of fun p q ↦ (colVec q).ofLp p
  have hJ₁_entry (q₁ q₂ : Bool ⊕ Bool) :
      (Eᴴ * Λ.choiState * E) q₁ q₂ =
        star (colVec q₁).ofLp ⬝ᵥ (Λ.choiState *ᵥ (colVec q₂).ofLp) := by
    simp only [E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  have hE_ent (q₁ q₂ : Bool ⊕ Bool) :
      star (colVec q₁).ofLp ⬝ᵥ (Λ.choiState *ᵥ (colVec q₂).ofLp) =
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
            else (if j then c₃ else (c₂ : ℂ)))) q₁ q₂ := by
    rw [← hJ₁_entry, hJ₁_blocks]
  have hφp_vec : φp = (-(s : ℂ)) • ψ + (c : ℂ) • ψp := by
    have hexp := qubit_vector_expand hψ hψp hψo φp
    rwa [hψφp, hψpφp] at hexp
  have hφp_proj :
      Cslib.Quantum.pureState φp =
        ((s ^ 2 : ℝ) : ℂ) • Cslib.Quantum.pureState ψ +
        ((c ^ 2 : ℝ) : ℂ) • Cslib.Quantum.pureState ψp -
        ((c * s : ℝ) : ℂ) • (ketBra ψ ψp + ketBra ψp ψ) := by
    rw [← ketBra_self, hφp_vec, ketBra_add_left, ketBra_add_right, ketBra_add_right,
      ketBra_smul_left, ketBra_smul_left, ketBra_smul_left, ketBra_smul_left,
      ketBra_smul_right, ketBra_smul_right, ketBra_smul_right, ketBra_smul_right,
      smul_smul, smul_smul, smul_smul, smul_smul, ketBra_self, ketBra_self]
    simp only [star_neg, Complex.star_def, Complex.conj_ofReal, neg_mul, mul_neg, neg_neg,
      Complex.ofReal_mul, sq]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  let M : Matrix Bool Bool ℂ := Λ.adjoint (Cslib.Quantum.pureState φp)
  have hM_entry (v₂ v₁ : EuclideanSpace ℂ Bool) :
      star v₂.ofLp ⬝ᵥ (M *ᵥ v₁.ofLp) =
        2 * ((s ^ 2 : ℝ) : ℂ) *
            (star (prodVec ψ (conjVec v₁)).ofLp ⬝ᵥ
              (Λ.choiState *ᵥ (prodVec ψ (conjVec v₂)).ofLp)) +
        2 * ((c ^ 2 : ℝ) : ℂ) *
            (star (prodVec ψp (conjVec v₁)).ofLp ⬝ᵥ
              (Λ.choiState *ᵥ (prodVec ψp (conjVec v₂)).ofLp)) -
        2 * ((c * s : ℝ) : ℂ) *
            (star (prodVec ψp (conjVec v₁)).ofLp ⬝ᵥ
              (Λ.choiState *ᵥ (prodVec ψ (conjVec v₂)).ofLp) +
             star (prodVec ψ (conjVec v₁)).ofLp ⬝ᵥ
              (Λ.choiState *ᵥ (prodVec ψp (conjVec v₂)).ofLp)) := by
    simp only [M, hφp_proj, map_sub, map_add, map_smul, Matrix.sub_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
      choi_matrix_entry_adjoint_eq, ketBra_self]
    ring
  have hM00 : star φ.ofLp ⬝ᵥ (M *ᵥ φ.ofLp) =
      2 * (c₁ : ℂ) * ((c ^ 2 : ℝ) : ℂ) +
        2 * ((a₁ : ℂ) * ((s ^ 2 : ℝ) : ℂ) - 2 * (b₂.re : ℂ) * ((c * s : ℝ) : ℂ)) := by
    rw [hM_entry]
    have h0 := hE_ent (Sum.inl false) (Sum.inl false)
    have h1 := hE_ent (Sum.inr true) (Sum.inr true)
    have h2 := hE_ent (Sum.inl false) (Sum.inr true)
    have h3 := hE_ent (Sum.inr true) (Sum.inl false)
    simp only [colVec, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.conjTranspose_apply] at h0 h1 h2 h3
    rw [h0, h1, h2, h3]
    have hre : star b₂ + b₂ = 2 * (b₂.re : ℂ) := by
      rw [add_comm, Complex.star_def, Complex.add_conj]; push_cast; ring
    rw [hre]; ring
  have hM11 : star φp.ofLp ⬝ᵥ (M *ᵥ φp.ofLp) =
      2 * (c₂ : ℂ) * ((s ^ 2 : ℝ) : ℂ) +
        2 * ((a₂ : ℂ) * ((c ^ 2 : ℝ) : ℂ) - 2 * (b₃.re : ℂ) * ((c * s : ℝ) : ℂ)) := by
    rw [hM_entry]
    have h0 := hE_ent (Sum.inr false) (Sum.inr false)
    have h1 := hE_ent (Sum.inl true) (Sum.inl true)
    have h2 := hE_ent (Sum.inr false) (Sum.inl true)
    have h3 := hE_ent (Sum.inl true) (Sum.inr false)
    simp only [colVec, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.conjTranspose_apply,
      star_star] at h0 h1 h2 h3
    rw [h0, h1, h2, h3]
    have hre : star b₃ + b₃ = 2 * (b₃.re : ℂ) := by
      rw [add_comm, Complex.star_def, Complex.add_conj]; push_cast; ring
    rw [hre]; ring
  have hM01 : star φ.ofLp ⬝ᵥ (M *ᵥ φp.ofLp) =
      -2 * c₃ * ((c * s : ℝ) : ℂ) +
        2 * (star b₁ * (((s ^ 2 : ℝ) : ℂ) - ((c ^ 2 : ℝ) : ℂ)) - star a₃ * ((c * s : ℝ) : ℂ)) := by
    rw [hM_entry]
    have h0 := hE_ent (Sum.inr false) (Sum.inl false)
    have h1 := hE_ent (Sum.inl true) (Sum.inr true)
    have h2 := hE_ent (Sum.inl true) (Sum.inl false)
    have h3 := hE_ent (Sum.inr false) (Sum.inr true)
    simp only [colVec, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.conjTranspose_apply] at h0 h1 h2 h3
    rw [h0, h1, h2, h3]; ring
  have hM10 : star φp.ofLp ⬝ᵥ (M *ᵥ φ.ofLp) =
      -2 * star c₃ * ((c * s : ℝ) : ℂ) +
        2 * (b₁ * (((s ^ 2 : ℝ) : ℂ) - ((c ^ 2 : ℝ) : ℂ)) - a₃ * ((c * s : ℝ) : ℂ)) := by
    have hMherm : M.IsHermitian :=
      Λ.adjoint_isHermitian (Cslib.Quantum.posSemidef_pureState φp).isHermitian
    have hh := hMherm.star_dotProduct_mulVec_comm φ.ofLp φp.ofLp
    change star (star φ.ofLp ⬝ᵥ (M *ᵥ φp.ofLp)) = star φp.ofLp ⬝ᵥ (M *ᵥ φ.ofLp) at hh
    rw [← hh, hM01]
    simp only [star_add, star_sub, star_mul', star_neg, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_conj, map_ofNat]
  have hψ_in_φ : ψ = (c : ℂ) • φ + (-(s : ℂ)) • φp := by
    have h1 : inner ℂ φ ψ = (c : ℂ) := by
      rw [← inner_conj_symm, hψφ, Complex.conj_ofReal]
    have h2 : inner ℂ φp ψ = -(s : ℂ) := by
      rw [← inner_conj_symm, hψφp, map_neg, Complex.conj_ofReal]
    have hexp := qubit_vector_expand hφ hφp hφo ψ
    rwa [h1, h2] at hexp
  have hψp_in_φ : ψp = (s : ℂ) • φ + (c : ℂ) • φp := by
    have h1 : inner ℂ φ ψp = (s : ℂ) := by
      rw [← inner_conj_symm, hψpφ, Complex.conj_ofReal]
    have h2 : inner ℂ φp ψp = (c : ℂ) := by
      rw [← inner_conj_symm, hψpφp, Complex.conj_ofReal]
    have hexp := qubit_vector_expand hφ hφp hφo ψp
    rwa [h1, h2] at hexp
  constructor
  · change (M * Cslib.Quantum.pureState ψ).trace.re = _
    rw [trace_mul_pureState]
    have hvec : ψ.ofLp = (c : ℂ) • φ.ofLp + (-(s : ℂ)) • φp.ofLp := congrArg WithLp.ofLp hψ_in_φ
    have hval : star ψ.ofLp ⬝ᵥ (M *ᵥ ψ.ofLp) =
        ((c ^ 2 : ℝ) : ℂ) * (star φ.ofLp ⬝ᵥ (M *ᵥ φ.ofLp)) +
        ((s ^ 2 : ℝ) : ℂ) * (star φp.ofLp ⬝ᵥ (M *ᵥ φp.ofLp)) -
        ((c * s : ℝ) : ℂ) * (star φ.ofLp ⬝ᵥ (M *ᵥ φp.ofLp) + star φp.ofLp ⬝ᵥ (M *ᵥ φ.ofLp)) := by
      rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, star_add, star_smul,
        star_smul]
      simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        star_neg, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow, Complex.ofReal_mul]
      ring
    rw [hval, hM00, hM11, hM01, hM10]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.star_def, Complex.conj_re,
      Complex.conj_im, mul_zero, zero_mul, sub_zero]
    ring
  · change (M * ketBra ψ ψp).trace = _
    rw [trace_mul_ketBra]
    have hvec1 : ψ.ofLp = (c : ℂ) • φ.ofLp + (-(s : ℂ)) • φp.ofLp := congrArg WithLp.ofLp hψ_in_φ
    have hvec2 : ψp.ofLp = (s : ℂ) • φ.ofLp + (c : ℂ) • φp.ofLp := congrArg WithLp.ofLp hψp_in_φ
    have hval : star ψp.ofLp ⬝ᵥ (M *ᵥ ψ.ofLp) =
        ((c * s : ℝ) : ℂ) * (star φ.ofLp ⬝ᵥ (M *ᵥ φ.ofLp) - star φp.ofLp ⬝ᵥ (M *ᵥ φp.ofLp)) +
        ((c ^ 2 : ℝ) : ℂ) * (star φp.ofLp ⬝ᵥ (M *ᵥ φ.ofLp)) -
        ((s ^ 2 : ℝ) : ℂ) * (star φ.ofLp ⬝ᵥ (M *ᵥ φp.ofLp)) := by
      rw [hvec1, hvec2, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, star_add,
        star_smul, star_smul]
      simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow, Complex.ofReal_mul]
      ring
    rw [hval, hM00, hM11, hM01, hM10]
    push_cast
    ring

/-- Single-channel core of Appendix A (`main.tex:718-893`): from the four trace conditions on a
qubit channel `Λ` and density matrix `ρ` in aligned ONBs `{ψ, ψ⊥}` and `{φ, φ⊥}`, proves the
linear-in-`δ` lower bound on `avgGateFidelity Λ (ofUnitary (U S U†))`. -/
private theorem single_channel_fidelity_bound
    (Λ : QuantumChannel Bool) {ρ : Matrix Bool Bool ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    {ψ ψp φ φp : EuclideanSpace ℂ Bool} {c s δ : ℝ}
    (hδ_nn : 0 ≤ δ) (hδ_small : δ ≤ 1 / 150)
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1)
    (hψ : ‖ψ‖ = 1) (hψp : ‖ψp‖ = 1) (hψo : inner ℂ ψ ψp = 0)
    (hφ : ‖φ‖ = 1) (hφp : ‖φp‖ = 1) (hφo : inner ℂ φ φp = 0)
    (hψφ : inner ℂ ψ φ = (c : ℂ)) (hψpφ : inner ℂ ψp φ = (s : ℂ))
    (hψφp : inner ℂ ψ φp = -(s : ℂ)) (hψpφp : inner ℂ ψp φp = (c : ℂ))
    (hcond1 : 1 - δ ≤ (Λ.adjoint (Cslib.Quantum.pureState ψ) * Cslib.Quantum.pureState φ).trace.re)
    (hcond2 : 1 - δ ≤
      (Λ.adjoint (Cslib.Quantum.pureState ψp) * Cslib.Quantum.pureState φp).trace.re)
    (hcond3 : 1 - δ / 2 ≤ (Λ.adjoint (Cslib.Quantum.pureState φp) * ρ).trace.re)
    (hρψ : 1 - 3 / 2 * δ ≤ (Cslib.Quantum.pureState ψ * ρ).trace.re) :
    1 - 150 * δ ≤
      QuantumChannel.avgGateFidelity Λ
        (QuantumChannel.ofUnitary (gaugeUnitary ψ ψp * sGate * (gaugeUnitary ψ ψp)ᴴ)
          (unitaryGroup_conj (gaugeUnitary_mem_unitaryGroup hψ hψp hψo)
            sGate_mem_unitaryGroup)) := by
  -- Step 1: Build the `ONB₁` change-of-basis matrix `E` and `J₁ = Eᴴ J(Λ) E ≥ 0`.
  let e₀ := prodVec ψ (conjVec φ)
  let e₁ := prodVec ψp (conjVec φp)
  let e₂ := prodVec ψ (conjVec φp)
  let e₃ := prodVec ψp (conjVec φ)
  let colVec : Bool ⊕ Bool → EuclideanSpace ℂ (Bool × Bool) :=
    Sum.elim (fun b ↦ if b then e₁ else e₀) (fun b ↦ if b then e₃ else e₂)
  let E : Matrix (Bool × Bool) (Bool ⊕ Bool) ℂ := Matrix.of fun p q ↦ (colVec q).ofLp p
  let J₁ : Matrix (Bool ⊕ Bool) (Bool ⊕ Bool) ℂ := Eᴴ * Λ.choiState * E
  have hJ₁_psd : J₁.PosSemidef := Λ.choiState_posSemidef.conjTranspose_mul_mul_same E
  have hJ₁_entry (q₁ q₂ : Bool ⊕ Bool) :
      J₁ q₁ q₂ = star (colVec q₁).ofLp ⬝ᵥ (Λ.choiState *ᵥ (colVec q₂).ofLp) := by
    simp only [J₁, E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  -- Name the entries matching `app:eq:proof_S_char` (`main.tex:726-731`).
  let a₁ : ℝ := (J₁ (Sum.inl false) (Sum.inl false)).re
  let a₂ : ℝ := (J₁ (Sum.inl true) (Sum.inl true)).re
  let c₁ : ℝ := (J₁ (Sum.inr true) (Sum.inr true)).re
  let c₂ : ℝ := (J₁ (Sum.inr false) (Sum.inr false)).re
  let a₃ : ℂ := J₁ (Sum.inl false) (Sum.inl true)
  let b₁ : ℂ := J₁ (Sum.inl false) (Sum.inr false)
  let b₂ : ℂ := J₁ (Sum.inl false) (Sum.inr true)
  let b₃ : ℂ := J₁ (Sum.inr false) (Sum.inl true)
  let c₃ : ℂ := J₁ (Sum.inr false) (Sum.inr true)
  have hdiag_real (q : Bool ⊕ Bool) : ((J₁ q q).re : ℂ) = J₁ q q := by
    have him := hJ₁_psd.isHermitian.apply q q
    have : (J₁ q q).im = 0 := by
      have h := congrArg Complex.im him
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    exact Complex.ext rfl this.symm
  have ha1_eq : J₁ (Sum.inl false) (Sum.inl false) = (a₁ : ℂ) := (hdiag_real _).symm
  have ha2_eq : J₁ (Sum.inl true) (Sum.inl true) = (a₂ : ℂ) := (hdiag_real _).symm
  have hc1_eq : J₁ (Sum.inr true) (Sum.inr true) = (c₁ : ℂ) := (hdiag_real _).symm
  have hc2_eq : J₁ (Sum.inr false) (Sum.inr false) = (c₂ : ℂ) := (hdiag_real _).symm
  -- Trace preservation yields `a₁ + c₁ = 1/2`, `a₂ + c₂ = 1/2`, `J₁ (inl true) (inr true) = -b₁*`.
  have hψ_comp := pureState_add_orth_eq_one hψ hψp hψo
  have ha1_add_c1 : a₁ + c₁ = 1 / 2 := by
    have hsum : J₁ (Sum.inl false) (Sum.inl false) + J₁ (Sum.inr true) (Sum.inr true) =
        (2 : ℂ)⁻¹ := by
      rw [hJ₁_entry, hJ₁_entry]
      simp only [colVec, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte, e₀, e₃]
      rw [choi_matrix_entry_eq, choi_matrix_entry_eq, ← mul_add, ← trace_mul_ketBra,
        ← trace_mul_ketBra, ← Matrix.trace_add, ← Matrix.mul_add]
      simp only [ketBra_self]
      rw [hψ_comp, Matrix.mul_one, Λ.trace_map,
        (Cslib.Quantum.isDensityMatrix_pureState hφ).trace_eq_one, mul_one]
    have hre := congrArg Complex.re hsum
    simp only [Complex.add_re, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat] at hre
    linarith
  have ha2_add_c2 : a₂ + c₂ = 1 / 2 := by
    have hsum : J₁ (Sum.inl true) (Sum.inl true) + J₁ (Sum.inr false) (Sum.inr false) =
        (2 : ℂ)⁻¹ := by
      rw [hJ₁_entry, hJ₁_entry]
      simp only [colVec, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte, e₁, e₂]
      rw [choi_matrix_entry_eq, choi_matrix_entry_eq, ← mul_add, ← trace_mul_ketBra,
        ← trace_mul_ketBra, ← Matrix.trace_add, ← Matrix.mul_add]
      simp only [ketBra_self]
      rw [add_comm (Cslib.Quantum.pureState ψp), hψ_comp, Matrix.mul_one, Λ.trace_map,
        (Cslib.Quantum.isDensityMatrix_pureState hφp).trace_eq_one, mul_one]
    have hre := congrArg Complex.re hsum
    simp only [Complex.add_re, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat] at hre
    linarith
  have h13_eq : J₁ (Sum.inl true) (Sum.inr true) = -star b₁ := by
    have hsum : J₁ (Sum.inl false) (Sum.inr false) + J₁ (Sum.inr true) (Sum.inl true) = 0 := by
      rw [hJ₁_entry, hJ₁_entry]
      simp only [colVec, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte, e₀, e₁, e₂, e₃]
      rw [choi_matrix_entry_eq, choi_matrix_entry_eq, ← mul_add, ← trace_mul_ketBra,
        ← trace_mul_ketBra, ← Matrix.trace_add, ← Matrix.mul_add]
      simp only [ketBra_self]
      rw [hψ_comp, Matrix.mul_one, Λ.trace_map, trace_ketBra,
        show inner ℂ φp φ = 0 by rw [← inner_conj_symm, hφo, map_zero], mul_zero]
    have h31 : J₁ (Sum.inr true) (Sum.inl true) = -b₁ := eq_neg_of_add_eq_zero_right hsum
    have hh := hJ₁_psd.isHermitian.apply (Sum.inl true) (Sum.inr true)
    rw [← hh, h31, star_neg]
  -- Check `a₁, a₂ ≥ 1/2 - δ/2` and `c₁, c₂ ≥ 0, ≤ δ/2`.
  have ha1_lo : 1 / 2 - δ / 2 ≤ a₁ := by
    have h : J₁ (Sum.inl false) (Sum.inl false) =
        (2 : ℂ)⁻¹ * (Λ.adjoint (Cslib.Quantum.pureState ψ) * Cslib.Quantum.pureState φ).trace := by
      rw [hJ₁_entry]
      simp only [colVec, Sum.elim_inl, Bool.false_eq_true, ↓reduceIte, e₀]
      rw [choi_matrix_entry_adjoint_eq, ketBra_self, ← trace_mul_pureState]
    have hre := congrArg Complex.re h
    simp only [Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.normSq_ofNat, neg_zero, zero_div, zero_mul, sub_zero] at hre
    change a₁ = _ at hre
    linarith
  have ha2_lo : 1 / 2 - δ / 2 ≤ a₂ := by
    have h : J₁ (Sum.inl true) (Sum.inl true) =
        (2 : ℂ)⁻¹ *
          (Λ.adjoint (Cslib.Quantum.pureState ψp) * Cslib.Quantum.pureState φp).trace := by
      rw [hJ₁_entry]
      simp only [colVec, Sum.elim_inl, ↓reduceIte, e₁]
      rw [choi_matrix_entry_adjoint_eq, ketBra_self, ← trace_mul_pureState]
    have hre := congrArg Complex.re h
    simp only [Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.normSq_ofNat, neg_zero, zero_div, zero_mul, sub_zero] at hre
    change a₂ = _ at hre
    linarith
  have hc1_nn : 0 ≤ c₁ := (Complex.nonneg_iff.mp (hJ₁_psd.diag_nonneg (i := Sum.inr true))).1
  have hc2_nn : 0 ≤ c₂ := (Complex.nonneg_iff.mp (hJ₁_psd.diag_nonneg (i := Sum.inr false))).1
  have ha1_hi : a₁ ≤ 1 / 2 := by linarith
  have ha2_hi : a₂ ≤ 1 / 2 := by linarith
  have hc1_hi : c₁ ≤ δ / 2 := by linarith
  have hc2_hi : c₂ ≤ δ / 2 := by linarith
  -- Verify `J₁` matches the explicit block matrix in `horn_b2_add_b3_bound`.
  have hJ₁_blocks :
      J₁ = Matrix.fromBlocks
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
          else (if j then c₃ else (c₂ : ℂ))) := by
    ext x y
    rcases x with (x | x) <;> cases x <;> rcases y with (y | y) <;> cases y
    · simp [ha1_eq]
    · simp [a₃]
    · simp [b₁]
    · simp [b₂]
    · simp [a₃, ← hJ₁_psd.isHermitian.apply (Sum.inl false) (Sum.inl true)]
    · simp [ha2_eq]
    · simp [b₃, ← hJ₁_psd.isHermitian.apply (Sum.inr false) (Sum.inl true)]
    · simp [h13_eq]
    · simp [b₁, Matrix.conjTranspose_apply,
        ← hJ₁_psd.isHermitian.apply (Sum.inl false) (Sum.inr false)]
    · simp [b₃, Matrix.conjTranspose_apply]
    · simp [hc2_eq]
    · simp [c₃]
    · simp [b₂, Matrix.conjTranspose_apply,
        ← hJ₁_psd.isHermitian.apply (Sum.inl false) (Sum.inr true)]
    · have hh := congrArg star (hJ₁_psd.isHermitian.apply (Sum.inl true) (Sum.inr true))
      rw [star_star, h13_eq, star_neg, star_star] at hh
      simp [Matrix.conjTranspose_apply, hh]
    · simp [c₃, ← hJ₁_psd.isHermitian.apply (Sum.inr false) (Sum.inr true)]
    · simp [hc1_eq]
  obtain ⟨ha3_hi, hc3_hi, hb1_hi, hb2_hi, hb3_hi, hb23_hi⟩ :=
    horn_b2_add_b3_bound hδ_nn ha1_hi ha2_hi hc1_hi hc2_hi (hJ₁_blocks ▸ hJ₁_psd)
  -- Step 2: Expand `ρ` in `{|ψ⟩, |ψ⊥⟩}` (`app:eq:proof_S_4`, `main.tex:778-787`).
  let d₁ : ℝ := (star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp)).re
  let d₂ : ℝ := (star ψp.ofLp ⬝ᵥ (ρ *ᵥ ψp.ofLp)).re
  let d₃ : ℂ := star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψp.ofLp)
  have hd1_eq : (d₁ : ℂ) = star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp) := by
    have him := (Complex.nonneg_iff.mp (hρ.posSemidef.dotProduct_mulVec_nonneg ψ.ofLp)).2
    exact Complex.ext rfl him
  have hd2_eq : (d₂ : ℂ) = star ψp.ofLp ⬝ᵥ (ρ *ᵥ ψp.ofLp) := by
    have him := (Complex.nonneg_iff.mp (hρ.posSemidef.dotProduct_mulVec_nonneg ψp.ofLp)).2
    exact Complex.ext rfl him
  have hd1_lo : 1 - 3 / 2 * δ ≤ d₁ := by
    simpa [d₁, ← trace_pureState_mul] using hρψ
  have hd1_add_d2 : d₁ + d₂ = 1 := by
    have hsum : (Cslib.Quantum.pureState ψ * ρ).trace +
        (Cslib.Quantum.pureState ψp * ρ).trace = 1 := by
      rw [← Matrix.trace_add, ← Matrix.add_mul, hψ_comp, Matrix.one_mul, hρ.trace_eq_one]
    have hre := congrArg Complex.re hsum
    simp only [Complex.add_re, Complex.one_re, trace_pureState_mul] at hre
    exact hre
  have hd1_nn : 0 ≤ d₁ := (Complex.nonneg_iff.mp (hρ.posSemidef.dotProduct_mulVec_nonneg ψ.ofLp)).1
  have hd2_nn : 0 ≤ d₂ :=
    (Complex.nonneg_iff.mp (hρ.posSemidef.dotProduct_mulVec_nonneg ψp.ofLp)).1
  have hd2_hi : d₂ ≤ 3 / 2 * δ := by linarith
  have hd3_sq : ‖d₃‖ ^ 2 ≤ d₁ * d₂ := by
    let V : Matrix Bool Bool ℂ := Matrix.of fun i b ↦ if b then ψp.ofLp i else ψ.ofLp i
    have hV_psd : (Vᴴ * ρ * V).PosSemidef := hρ.posSemidef.conjTranspose_mul_mul_same V
    have h := posSemidef_entry_norm_sq_le hV_psd false true
    have h00 : (Vᴴ * ρ * V) false false = star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp) := by
      simp [V, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec]; ring
    have h11 : (Vᴴ * ρ * V) true true = star ψp.ofLp ⬝ᵥ (ρ *ᵥ ψp.ofLp) := by
      simp [V, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec]; ring
    have h01 : (Vᴴ * ρ * V) false true = d₃ := by
      simp [V, d₃, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec]; ring
    rwa [h00, h11, h01] at h
  have hd3_hi : ‖d₃‖ ≤ Real.sqrt (3 / 2 * δ) := by
    have hsq : ‖d₃‖ ^ 2 ≤ 3 / 2 * δ := by nlinarith
    have hr := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg d₃)] at hr
  have hd3_half : ‖d₃‖ ≤ 1 / 2 := by nlinarith [norm_nonneg d₃]
  have hρ_exp : ρ = (d₁ : ℂ) • Cslib.Quantum.pureState ψ +
      (d₂ : ℂ) • Cslib.Quantum.pureState ψp +
      d₃ • ketBra ψ ψp + star d₃ • ketBra ψp ψ := by
    have hexp := qubit_matrix_expand hψ hψp hψo ρ
    have hd3s : star ψp.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp) = star d₃ := by
      have h := hρ.posSemidef.isHermitian.star_dotProduct_mulVec_comm ψ.ofLp ψp.ofLp
      exact h.symm
    rw [← hd1_eq, ← hd2_eq, hd3s, ketBra_self, ketBra_self] at hexp
    rw [hexp]
    abel
  -- Derive `app:eq:proof_S_5` (`main.tex:786`): `1 - 2δ ≤ Tr[Λ†(φ⊥) ψ] + 2 Re(d₃ Tr[...])`.
  have hS5 :
      1 - 2 * δ ≤
        (Λ.adjoint (Cslib.Quantum.pureState φp) * Cslib.Quantum.pureState ψ).trace.re +
        2 * (d₃ * (Λ.adjoint (Cslib.Quantum.pureState φp) * ketBra ψ ψp).trace).re := by
    have hA_psd : (Λ.adjoint (Cslib.Quantum.pureState φp)).PosSemidef :=
      Λ.adjoint_posSemidef (Cslib.Quantum.posSemidef_pureState φp)
    have hA_le1 : (1 - Λ.adjoint (Cslib.Quantum.pureState φp)).PosSemidef :=
      Λ.adjoint_le_one (posSemidef_one_sub_pureState hφp)
    have htψ_nn :
        0 ≤ (Λ.adjoint (Cslib.Quantum.pureState φp) * Cslib.Quantum.pureState ψ).trace.re :=
      (Complex.nonneg_iff.mp (hA_psd.trace_mul_nonneg (Cslib.Quantum.posSemidef_pureState ψ))).1
    have htψp_le1 :
        (Λ.adjoint (Cslib.Quantum.pureState φp) * Cslib.Quantum.pureState ψp).trace.re ≤ 1 := by
      have hnn := (Complex.nonneg_iff.mp
        (hA_le1.trace_mul_nonneg (Cslib.Quantum.posSemidef_pureState ψp))).1
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
        (Cslib.Quantum.isDensityMatrix_pureState hψp).trace_eq_one, Complex.sub_re,
        Complex.one_re] at hnn
      linarith
    have hconj :
        (Λ.adjoint (Cslib.Quantum.pureState φp) * ketBra ψp ψ).trace =
          star (Λ.adjoint (Cslib.Quantum.pureState φp) * ketBra ψ ψp).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, ketBra_conjTranspose,
        hA_psd.isHermitian.eq, Matrix.trace_mul_comm]
    have htr_exp :
        (Λ.adjoint (Cslib.Quantum.pureState φp) * ρ).trace.re =
          d₁ * (Λ.adjoint (Cslib.Quantum.pureState φp) * Cslib.Quantum.pureState ψ).trace.re +
          d₂ * (Λ.adjoint (Cslib.Quantum.pureState φp) * Cslib.Quantum.pureState ψp).trace.re +
          2 * (d₃ * (Λ.adjoint (Cslib.Quantum.pureState φp) * ketBra ψ ψp).trace).re := by
      conv_lhs => rw [hρ_exp]
      have hre_conj (z : ℂ) : (star d₃ * star z).re = (d₃ * z).re := by
        rw [← star_mul', Complex.star_def, Complex.conj_re, mul_comm]
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        hconj, hre_conj, Complex.add_re, Complex.re_ofReal_mul]
      ring
    rw [htr_exp] at hcond3
    nlinarith
  obtain ⟨htr_Mψ, htr_Mψψp⟩ := choi_M_trace_identities Λ hψ hψp hψo hφ hφp hφo
    hψφ hψpφ hψφp hψpφp hJ₁_blocks
  rw [htr_Mψ, htr_Mψψp] at hS5
  -- Step 5: Combine the real-algebra lower bound with `choi_overlap_lower_of_block_form`.
  have halg := algebraic_choi_overlap_bound hδ_nn hδ_small hc hs hcs ha1_lo ha1_hi ha2_lo ha2_hi
    hc1_nn hc1_hi hc2_nn hc2_hi ha3_hi hc3_hi hb1_hi hb2_hi hb3_hi hb23_hi hd3_hi hd3_half hS5
  have hoverlap := choi_overlap_lower_of_block_form Λ hψ hψp hψo hφ hφp hφo
    hψφ hψpφ hψφp hψpφp hJ₁_blocks
  rw [QuantumChannel.avgGateFidelity_qubit]
  linarith only [halg, hoverlap, hδ_nn]

end CoreBound

/-! ### Theorem 3 (`th:selftest_S`) and Corollary 4 (`cor:sample_S`) -/

section SGateMainTheorems

/-- Small-`δ` regime of Theorem 3 (`main.tex:697-915`): given an ONB `{ψ, ψp}` such that
`Sψ ≥ 2 - δ` and `Tr(|ψ⟩⟨ψ| ρ) ≥ 1 - 3/2 δ` with `0 ≤ δ ≤ 1/150`, produces phase-aligned
representatives `{ψ', ψp'}` with the same rank-1 projectors whose gauge unitary `U = gaugeUnitary
ψ' ψp'` achieves `avgGateFidelity ≥ 1 - 150 δ` for both `Λs` and `Λsi`. -/
private theorem selftest_S_gate_small_delta
    {ρ : Matrix Bool Bool ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (Λs Λsi : QuantumChannel Bool) {ψ ψp : EuclideanSpace ℂ Bool} {δ : ℝ}
    (hδ_nn : 0 ≤ δ) (hδ_small : δ ≤ 1 / 150)
    (hψ : ‖ψ‖ = 1) (hψp : ‖ψp‖ = 1) (hψo : inner ℂ ψ ψp = 0)
    (hSψ_lo : 2 - δ ≤
      (Cslib.Quantum.pureState ψ * Λs (Λsi ρ)).trace.re +
      (Cslib.Quantum.pureState ψ * Λsi (Λs ρ)).trace.re -
      (Cslib.Quantum.pureState ψ * Λs (Λs ρ)).trace.re -
      (Cslib.Quantum.pureState ψ * Λsi (Λsi ρ)).trace.re)
    (hρψ_bound : 1 - 3 / 2 * δ ≤ (Cslib.Quantum.pureState ψ * ρ).trace.re) :
    ∃ (ψ' ψp' : EuclideanSpace ℂ Bool),
      ‖ψ'‖ = 1 ∧ ‖ψp'‖ = 1 ∧ inner ℂ ψ' ψp' = 0 ∧
      Cslib.Quantum.pureState ψ' = Cslib.Quantum.pureState ψ ∧
      Cslib.Quantum.pureState ψp' = Cslib.Quantum.pureState ψp ∧
      ∃ (hU : gaugeUnitary ψ' ψp' ∈ Matrix.unitaryGroup Bool ℂ),
        1 - 150 * δ ≤ QuantumChannel.avgGateFidelity Λs
          (QuantumChannel.ofUnitary (gaugeUnitary ψ' ψp' * sGate * (gaugeUnitary ψ' ψp')ᴴ)
            (unitaryGroup_conj hU sGate_mem_unitaryGroup)) ∧
        1 - 150 * δ ≤ QuantumChannel.avgGateFidelity Λsi
          (QuantumChannel.ofUnitary (gaugeUnitary ψ' ψp' * sGateᴴ * (gaugeUnitary ψ' ψp')ᴴ)
            (unitaryGroup_conj hU (unitaryGroup_conjTranspose sGate_mem_unitaryGroup))) := by
  have hψ_comp := pureState_add_orth_eq_one hψ hψp hψo
  -- Move outer channels to adjoints (`app:eq:proof_S_2`, `main.tex:698`).
  let H : Matrix Bool Bool ℂ :=
    Λs.adjoint (Cslib.Quantum.pureState ψ) - Λsi.adjoint (Cslib.Quantum.pureState ψ)
  have hH_herm : H.IsHermitian :=
    (Λs.adjoint_isHermitian (Cslib.Quantum.posSemidef_pureState ψ).isHermitian).sub
      (Λsi.adjoint_isHermitian (Cslib.Quantum.posSemidef_pureState ψ).isHermitian)
  have hS2 : 2 - δ ≤ (H * (Λsi ρ - Λs ρ)).trace.re := by
    have heq : (H * (Λsi ρ - Λs ρ)).trace =
        (Cslib.Quantum.pureState ψ * Λs (Λsi ρ)).trace +
        (Cslib.Quantum.pureState ψ * Λsi (Λs ρ)).trace -
        (Cslib.Quantum.pureState ψ * Λs (Λs ρ)).trace -
        (Cslib.Quantum.pureState ψ * Λsi (Λsi ρ)).trace := by
      simp only [H, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
        QuantumChannel.trace_adjoint_mul]
      ring
    have hre := congrArg Complex.re heq
    simp only [Complex.sub_re, Complex.add_re] at hre
    rw [hre]
    exact hSψ_lo
  -- Spectral decomposition `H = η_+ |φ⟩⟨φ| - η_- |φ⊥⟩⟨φ⊥|` (`main.tex:701-710`).
  obtain ⟨η₁, η₂, φ₀, φp₀, hη_le, hφ₀, hφp₀, hφo₀, hH_eq⟩ :=
    exists_qubit_spectral_decomp hH_herm
  let ηp : ℝ := η₁
  let ηm : ℝ := -η₂
  have hη_sum_nn : 0 ≤ ηp + ηm := by dsimp [ηp, ηm]; linarith
  have hΛ_adj_bounds (Λ : QuantumChannel Bool) (u : EuclideanSpace ℂ Bool) (hu : ‖u‖ = 1) :
      0 ≤ (Λ.adjoint (Cslib.Quantum.pureState ψ) * Cslib.Quantum.pureState u).trace.re ∧
        (Λ.adjoint (Cslib.Quantum.pureState ψ) * Cslib.Quantum.pureState u).trace.re ≤ 1 := by
    have hlo := (Complex.nonneg_iff.mp
      ((Λ.adjoint_posSemidef (Cslib.Quantum.posSemidef_pureState ψ)).trace_mul_nonneg
        (Cslib.Quantum.posSemidef_pureState u))).1
    have hhi := (Complex.nonneg_iff.mp
      ((Λ.adjoint_le_one (posSemidef_one_sub_pureState hψ)).trace_mul_nonneg
        (Cslib.Quantum.posSemidef_pureState u))).1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
      (Cslib.Quantum.isDensityMatrix_pureState hu).trace_eq_one, Complex.sub_re,
      Complex.one_re] at hhi
    exact ⟨hlo, by linarith⟩
  have hηp_eq : ηp =
      (Λs.adjoint (Cslib.Quantum.pureState ψ) * Cslib.Quantum.pureState φ₀).trace.re -
      (Λsi.adjoint (Cslib.Quantum.pureState ψ) * Cslib.Quantum.pureState φ₀).trace.re := by
    have h1 : (H * Cslib.Quantum.pureState φ₀).trace.re = ηp := by
      rw [hH_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, trace_pureState_mul_pureState,
        trace_pureState_mul_pureState, inner_self_eq_norm_sq_to_K, hφ₀,
        show inner ℂ φp₀ φ₀ = 0 by rw [← inner_conj_symm, hφo₀, map_zero]]
      simp [ηp]
    rw [← h1]
    simp [H, Matrix.sub_mul, Matrix.trace_sub]
  have hηm_eq : ηm =
      (Λsi.adjoint (Cslib.Quantum.pureState ψ) * Cslib.Quantum.pureState φp₀).trace.re -
      (Λs.adjoint (Cslib.Quantum.pureState ψ) * Cslib.Quantum.pureState φp₀).trace.re := by
    have h1 : (H * Cslib.Quantum.pureState φp₀).trace.re = -ηm := by
      rw [hH_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, trace_pureState_mul_pureState,
        trace_pureState_mul_pureState, inner_self_eq_norm_sq_to_K, hφp₀, hφo₀]
      simp [ηm]
    have h2 : (H * Cslib.Quantum.pureState φp₀).trace.re =
        (Λs.adjoint (Cslib.Quantum.pureState ψ) * Cslib.Quantum.pureState φp₀).trace.re -
        (Λsi.adjoint (Cslib.Quantum.pureState ψ) * Cslib.Quantum.pureState φp₀).trace.re := by
      simp [H, Matrix.sub_mul, Matrix.trace_sub]
    linarith
  have hηp_le1 : ηp ≤ 1 := by
    have h1 := hΛ_adj_bounds Λs φ₀ hφ₀
    have h2 := hΛ_adj_bounds Λsi φ₀ hφ₀
    linarith
  have hηm_le1 : ηm ≤ 1 := by
    have h1 := hΛ_adj_bounds Λs φp₀ hφp₀
    have h2 := hΛ_adj_bounds Λsi φp₀ hφp₀
    linarith
  -- Derive `app:eq:proof_S_3`: `(η_+ + η_-) Tr[φ (Λ_{s⁻¹}(ρ) - Λ_s(ρ))] ≥ 2 - δ`.
  have hS3 :
      2 - δ ≤ (ηp + ηm) * (Cslib.Quantum.pureState φ₀ * (Λsi ρ - Λs ρ)).trace.re := by
    have hφ_comp := pureState_add_orth_eq_one hφ₀ hφp₀ hφo₀
    have htr0 : ((Λsi ρ - Λs ρ)).trace = 0 := by
      rw [Matrix.trace_sub, Λsi.trace_map, Λs.trace_map, sub_self]
    have horth : (Cslib.Quantum.pureState φp₀ * (Λsi ρ - Λs ρ)).trace =
        -(Cslib.Quantum.pureState φ₀ * (Λsi ρ - Λs ρ)).trace := by
      have hsum : (Cslib.Quantum.pureState φ₀ * (Λsi ρ - Λs ρ)).trace +
          (Cslib.Quantum.pureState φp₀ * (Λsi ρ - Λs ρ)).trace = 0 := by
        rw [← Matrix.trace_add, ← Matrix.add_mul, hφ_comp, Matrix.one_mul, htr0]
      exact eq_neg_of_add_eq_zero_right hsum
    have hH_val : (H * (Λsi ρ - Λs ρ)).trace.re =
        (ηp + ηm) * (Cslib.Quantum.pureState φ₀ * (Λsi ρ - Λs ρ)).trace.re := by
      rw [hH_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, horth]
      simp only [Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul, Complex.neg_re, ηp, ηm]
      ring
    linarith
  have htr_diff_le1 : (Cslib.Quantum.pureState φ₀ * (Λsi ρ - Λs ρ)).trace.re ≤ 1 := by
    have h1 := (Complex.nonneg_iff.mp
      ((posSemidef_one_sub_pureState hφ₀).trace_mul_nonneg
        (Λsi.map_isDensityMatrix hρ).posSemidef)).1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
      (Λsi.map_isDensityMatrix hρ).trace_eq_one, Complex.sub_re, Complex.one_re] at h1
    have h2 := (Complex.nonneg_iff.mp
      ((Cslib.Quantum.posSemidef_pureState φ₀).trace_mul_nonneg
        (Λs.map_isDensityMatrix hρ).posSemidef)).1
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    linarith
  have hη_sum_lo : 2 - δ ≤ ηp + ηm := by
    have hprod_le : (ηp + ηm) * (Cslib.Quantum.pureState φ₀ * (Λsi ρ - Λs ρ)).trace.re ≤
        (ηp + ηm) * 1 := mul_le_mul_of_nonneg_left htr_diff_le1 hη_sum_nn
    linarith
  have hηp_lo : 1 - δ ≤ ηp := by linarith
  have hηm_lo : 1 - δ ≤ ηm := by linarith
  have htr_diff_lo : 1 - δ / 2 ≤ (Cslib.Quantum.pureState φ₀ * (Λsi ρ - Λs ρ)).trace.re := by
    have hpos : 0 < (Cslib.Quantum.pureState φ₀ * (Λsi ρ - Λs ρ)).trace.re := by
      by_contra hle
      push Not at hle
      have : (ηp + ηm) * (Cslib.Quantum.pureState φ₀ * (Λsi ρ - Λs ρ)).trace.re ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hη_sum_nn hle
      linarith
    have hprod_le : (ηp + ηm) * (Cslib.Quantum.pureState φ₀ * (Λsi ρ - Λs ρ)).trace.re ≤
        2 * (Cslib.Quantum.pureState φ₀ * (Λsi ρ - Λs ρ)).trace.re :=
      mul_le_mul_of_nonneg_right (by linarith) hpos.le
    linarith
  -- Align the ONBs `{ψ, ψp}` and `{φ₀, φp₀}` via `exists_aligned_onbs`.
  obtain ⟨ψ', ψp', φ', φp', c, s, hc, hs, hcs, hψ', hψp', hψo', hφ', hφp', hφo',
    hpψ, hpψp, hpφ, hpφp, hψφ, hψpφ, hψφp, hψpφp⟩ :=
    exists_aligned_onbs hψ hψp hψo hφ₀ hφp₀ hφo₀
  have hcond_s1 : 1 - δ ≤
      (Λs.adjoint (Cslib.Quantum.pureState ψ') * Cslib.Quantum.pureState φ').trace.re := by
    rw [hpψ, hpφ]; linarith [(hΛ_adj_bounds Λsi φ₀ hφ₀).1]
  have hcond_si1 : 1 - δ ≤
      (Λsi.adjoint (Cslib.Quantum.pureState ψ') * Cslib.Quantum.pureState φp').trace.re := by
    rw [hpψ, hpφp]; linarith [(hΛ_adj_bounds Λs φp₀ hφp₀).1]
  have hcond_s2 : 1 - δ ≤
      (Λs.adjoint (Cslib.Quantum.pureState ψp') * Cslib.Quantum.pureState φp').trace.re := by
    rw [hpψp, hpφp]
    have hsum : (Λs.adjoint (Cslib.Quantum.pureState ψ) * Cslib.Quantum.pureState φp₀).trace.re +
        (Λs.adjoint (Cslib.Quantum.pureState ψp) * Cslib.Quantum.pureState φp₀).trace.re = 1 := by
      rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, ← map_add, hψ_comp,
        Λs.adjoint_one, Matrix.one_mul,
        (Cslib.Quantum.isDensityMatrix_pureState hφp₀).trace_eq_one, Complex.one_re]
    linarith [(hΛ_adj_bounds Λsi φp₀ hφp₀).2]
  have hcond_si2 : 1 - δ ≤
      (Λsi.adjoint (Cslib.Quantum.pureState ψp') * Cslib.Quantum.pureState φ').trace.re := by
    rw [hpψp, hpφ]
    have hsum : (Λsi.adjoint (Cslib.Quantum.pureState ψ) * Cslib.Quantum.pureState φ₀).trace.re +
        (Λsi.adjoint (Cslib.Quantum.pureState ψp) * Cslib.Quantum.pureState φ₀).trace.re = 1 := by
      rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, ← map_add, hψ_comp,
        Λsi.adjoint_one, Matrix.one_mul,
        (Cslib.Quantum.isDensityMatrix_pureState hφ₀).trace_eq_one, Complex.one_re]
    linarith [(hΛ_adj_bounds Λs φ₀ hφ₀).2]
  have hcond_s3 : 1 - δ / 2 ≤ (Λs.adjoint (Cslib.Quantum.pureState φp') * ρ).trace.re := by
    rw [hpφp, QuantumChannel.trace_adjoint_mul]
    have hφ_comp := pureState_add_orth_eq_one hφ₀ hφp₀ hφo₀
    have hsum : (Cslib.Quantum.pureState φ₀ * Λs ρ).trace.re +
        (Cslib.Quantum.pureState φp₀ * Λs ρ).trace.re = 1 := by
      rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, hφ_comp, Matrix.one_mul,
        (Λs.map_isDensityMatrix hρ).trace_eq_one, Complex.one_re]
    have hsi_le1 : (Cslib.Quantum.pureState φ₀ * Λsi ρ).trace.re ≤ 1 := by
      have h := (Complex.nonneg_iff.mp
        ((posSemidef_one_sub_pureState hφ₀).trace_mul_nonneg
          (Λsi.map_isDensityMatrix hρ).posSemidef)).1
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
        (Λsi.map_isDensityMatrix hρ).trace_eq_one, Complex.sub_re, Complex.one_re] at h
      linarith
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at htr_diff_lo
    linarith
  have hcond_si3 : 1 - δ / 2 ≤ (Λsi.adjoint (Cslib.Quantum.pureState φ') * ρ).trace.re := by
    rw [hpφ, QuantumChannel.trace_adjoint_mul]
    have hs_nn : 0 ≤ (Cslib.Quantum.pureState φ₀ * Λs ρ).trace.re :=
      (Complex.nonneg_iff.mp
        ((Cslib.Quantum.posSemidef_pureState φ₀).trace_mul_nonneg
          (Λs.map_isDensityMatrix hρ).posSemidef)).1
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at htr_diff_lo
    linarith
  have hU : gaugeUnitary ψ' ψp' ∈ Matrix.unitaryGroup Bool ℂ :=
    gaugeUnitary_mem_unitaryGroup hψ' hψp' hψo'
  have hfid_s := single_channel_fidelity_bound Λs hρ hδ_nn hδ_small
    hc hs hcs hψ' hψp' hψo' hφ' hφp' hφo' hψφ hψpφ hψφp hψpφp
    hcond_s1 hcond_s2 hcond_s3 (by rwa [hpψ])
  have hfid_si_raw := single_channel_fidelity_bound Λsi hρ
    (ψ := ψ') (ψp := -ψp') (φ := -φp') (φp := -φ') (c := s) (s := c)
    hδ_nn hδ_small hs hc (by linarith) hψ' (by simpa using hψp') (by simp [hψo'])
    (by simpa using hφp') (by simpa using hφ')
    (by rw [inner_neg_left, inner_neg_right, neg_neg, ← inner_conj_symm, hφo', map_zero])
    (by rw [inner_neg_right, hψφp, neg_neg])
    (by rw [inner_neg_left, inner_neg_right, neg_neg, hψpφp])
    (by rw [inner_neg_right, hψφ])
    (by rw [inner_neg_left, inner_neg_right, neg_neg, hψpφ])
    (by simpa [Cslib.Quantum.pureState_neg] using hcond_si1)
    (by simpa [Cslib.Quantum.pureState_neg] using hcond_si2)
    (by simpa [Cslib.Quantum.pureState_neg] using hcond_si3)
    (by rwa [hpψ])
  have hchan_eq :
      QuantumChannel.ofUnitary (gaugeUnitary ψ' (-ψp') * sGate * (gaugeUnitary ψ' (-ψp'))ᴴ)
          (unitaryGroup_conj (gaugeUnitary_mem_unitaryGroup hψ' (by simpa using hψp')
            (by simp [hψo'])) sGate_mem_unitaryGroup) =
        QuantumChannel.ofUnitary (gaugeUnitary ψ' ψp' * sGateᴴ * (gaugeUnitary ψ' ψp')ᴴ)
          (unitaryGroup_conj hU (unitaryGroup_conjTranspose sGate_mem_unitaryGroup)) := by
    have hmat := gaugeUnitary_neg_conj_sGate ψ' ψp'
    have hphase := QuantumChannel.ofUnitary_smul_phase
      (unitaryGroup_conj hU (unitaryGroup_conjTranspose sGate_mem_unitaryGroup))
      Complex.norm_I
    convert hphase using 2
  rw [hchan_eq] at hfid_si_raw
  exact ⟨ψ', ψp', hψ', hψp', hψo', hpψ, hpψp, hU, hfid_s, hfid_si_raw⟩

/-- **Theorem 3 (explicit constant form)** (`th:selftest_S` / `app:eq:th_selftest_S`,
`main.tex:401-413`, `650-662`): any single-qubit quantum model passing a single repetition of
Protocol 1 on `sGateSequences` under uniform sampling with probability at least `1 - ε` is
`O(ε)`-close (with explicit linear constant `750` for the average gate infidelities, `15/2` for
the state infidelity, and `5/2` for the POVM spectral distance) to `sGateTargetModel` up to a
single unitary gauge `U ∈ U(2)`. -/
theorem selftest_S_gate_explicit (model : QuantumModel SGateLabel Outcome Bool) (ε : ℝ)
    (hpass : 1 - ε ≤ sGateSingleRoundPassProb model) :
    ∃ (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ),
      1 - 750 * ε ≤ QuantumChannel.avgGateFidelity (model.channel .s)
        (QuantumChannel.ofUnitary (U * sGate * Uᴴ)
          (unitaryGroup_conj hU sGate_mem_unitaryGroup)) ∧
      1 - 750 * ε ≤ QuantumChannel.avgGateFidelity (model.channel .sInv)
        (QuantumChannel.ofUnitary (U * sGateᴴ * Uᴴ)
          (unitaryGroup_conj hU (unitaryGroup_conjTranspose sGate_mem_unitaryGroup))) ∧
      1 - (15 / 2 : ℝ) * ε ≤ (model.state * (U * projPlus * Uᴴ)).trace.re ∧
      ‖Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)
        (model.povm.effect .plus - U * projPlus * Uᴴ)‖ ≤ (5 / 2 : ℝ) * ε := by
  have hε_nn : 0 ≤ ε := by linarith [sGateSingleRoundPassProb_le_one model]
  let ρ := model.state
  let Λs := model.channel .s
  let Λsi := model.channel .sInv
  let Mp := model.povm.effect .plus
  let Mm := model.povm.effect .minus
  have hMm_eq : Mm = 1 - Mp := by
    have hsum := model.povm.sum_effect
    change ∑ a ∈ ({.plus, .minus} : Finset Outcome), model.povm.effect a = 1 at hsum
    rw [Finset.sum_pair (by decide)] at hsum
    change Mp + Mm = 1 at hsum
    exact eq_sub_of_add_eq' hsum
  -- Step 1: Eigendecompose `M_+ = (1 - λ_+) |ψ⟩⟨ψ| + λ_- |ψ⊥⟩⟨ψ⊥|` (`main.tex:692`).
  obtain ⟨μ₁, μ₂, ψ, ψp, hμ_le, hψ, hψp, hψo, hMp_eq⟩ :=
    exists_qubit_spectral_decomp (model.povm.posSemidef .plus).isHermitian
  change Mp = (μ₁ : ℂ) • Cslib.Quantum.pureState ψ + (μ₂ : ℂ) • Cslib.Quantum.pureState ψp at hMp_eq
  have hψ_comp := pureState_add_orth_eq_one hψ hψp hψo
  have hμ_bounds (u : EuclideanSpace ℂ Bool) (hu : ‖u‖ = 1) (μ : ℝ)
      (hval : (Cslib.Quantum.pureState u * Mp).trace.re = μ) : 0 ≤ μ ∧ μ ≤ 1 := by
    have hlo : 0 ≤ (Cslib.Quantum.pureState u * Mp).trace.re :=
      (Complex.nonneg_iff.mp
        ((Cslib.Quantum.posSemidef_pureState u).trace_mul_nonneg (model.povm.posSemidef .plus))).1
    have hhi : 0 ≤ (Cslib.Quantum.pureState u * Mm).trace.re :=
      (Complex.nonneg_iff.mp
        ((Cslib.Quantum.posSemidef_pureState u).trace_mul_nonneg (model.povm.posSemidef .minus))).1
    rw [hMm_eq, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
      (Cslib.Quantum.isDensityMatrix_pureState hu).trace_eq_one, Complex.sub_re,
      Complex.one_re] at hhi
    constructor <;> linarith
  have hμ1_val : (Cslib.Quantum.pureState ψ * Mp).trace.re = μ₁ := by
    rw [hMp_eq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, trace_pureState_mul_pureState,
      trace_pureState_mul_pureState, inner_self_eq_norm_sq_to_K, hψ, hψo]
    simp
  have hμ2_val : (Cslib.Quantum.pureState ψp * Mp).trace.re = μ₂ := by
    have hψo' : inner ℂ ψp ψ = 0 := by rw [← inner_conj_symm, hψo, map_zero]
    rw [hMp_eq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, trace_pureState_mul_pureState,
      trace_pureState_mul_pureState, inner_self_eq_norm_sq_to_K, hψp, hψo']
    simp
  obtain ⟨hμ1_nn, hμ1_le1⟩ := hμ_bounds ψ hψ μ₁ hμ1_val
  obtain ⟨hμ2_nn, hμ2_le1⟩ := hμ_bounds ψp hψp μ₂ hμ2_val
  let lamP : ℝ := 1 - μ₁
  let lamM : ℝ := μ₂
  have hlam_sum_le1 : lamP + lamM ≤ 1 := by dsimp [lamP, lamM]; linarith
  have hlamP_nn : 0 ≤ lamP := by dsimp [lamP]; linarith
  have hlamM_nn : 0 ≤ lamM := hμ2_nn
  -- Rescale `δ = 5 * ε` as in `main.tex:687`.
  let δ : ℝ := 5 * ε
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; linarith
  -- Rewrite the passing probability into `Tr[M_+ ρ] ≥ 1 - δ` and `app:eq:proof_S_1`.
  have h5pass :
      5 - δ ≤
        model.outcomeProb [] .plus + model.outcomeProb [.s, .sInv] .plus +
        model.outcomeProb [.sInv, .s] .plus + model.outcomeProb [.s, .s] .minus +
        model.outcomeProb [.sInv, .sInv] .minus := by
    rw [sGateSingleRoundPassProb_eq] at hpass
    dsimp [δ]; linarith
  have htr_Mpρ : 1 - δ ≤ (Mp * ρ).trace.re := by
    have h1 := model.outcomeProb_le_one [.s, .sInv] .plus
    have h2 := model.outcomeProb_le_one [.sInv, .s] .plus
    have h3 := model.outcomeProb_le_one [.s, .s] .minus
    have h4 := model.outcomeProb_le_one [.sInv, .sInv] .minus
    have h0 : model.outcomeProb [] .plus = (Mp * ρ).trace.re := by
      rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_nil]
    linarith
  have hprob_minus (xs : List SGateLabel) :
      model.outcomeProb xs .minus = 1 - model.outcomeProb xs .plus := by
    rw [QuantumModel.outcomeProb_eq, QuantumModel.outcomeProb_eq]
    change (Mm * model.applySequence xs).trace.re = 1 - (Mp * model.applySequence xs).trace.re
    rw [hMm_eq, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
      (model.applySequence_isDensityMatrix xs).trace_eq_one, Complex.sub_re, Complex.one_re]
  have hS1_Mp :
      2 - δ ≤
        (Mp * Λs (Λsi ρ)).trace.re + (Mp * Λsi (Λs ρ)).trace.re -
        (Mp * Λs (Λs ρ)).trace.re - (Mp * Λsi (Λsi ρ)).trace.re := by
    have h0 := model.outcomeProb_le_one [] .plus
    have hm1 := hprob_minus [.s, .s]
    have hm2 := hprob_minus [.sInv, .sInv]
    have hs1 : model.outcomeProb [.s, .sInv] .plus = (Mp * Λsi (Λs ρ)).trace.re := by
      rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_pair]
    have hs2 : model.outcomeProb [.sInv, .s] .plus = (Mp * Λs (Λsi ρ)).trace.re := by
      rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_pair]
    have hs3 : model.outcomeProb [.s, .s] .plus = (Mp * Λs (Λs ρ)).trace.re := by
      rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_pair]
    have hs4 : model.outcomeProb [.sInv, .sInv] .plus = (Mp * Λsi (Λsi ρ)).trace.re := by
      rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_pair]
    linarith
  -- Substitute `M_+ = (1 - lamP - lamM) |ψ⟩⟨ψ| + lamM • 1` (`main.tex:693-694`).
  let Sψ : ℝ :=
    (Cslib.Quantum.pureState ψ * Λs (Λsi ρ)).trace.re +
    (Cslib.Quantum.pureState ψ * Λsi (Λs ρ)).trace.re -
    (Cslib.Quantum.pureState ψ * Λs (Λs ρ)).trace.re -
    (Cslib.Quantum.pureState ψ * Λsi (Λsi ρ)).trace.re
  have hMp_alt : Mp = ((1 - lamP - lamM : ℝ) : ℂ) • Cslib.Quantum.pureState ψ +
      (lamM : ℂ) • (1 : Matrix Bool Bool ℂ) := by
    rw [hMp_eq, ← hψ_comp]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, lamP, lamM]
    push_cast; ring
  have hS1_factor : (1 - lamP - lamM) * Sψ =
      (Mp * Λs (Λsi ρ)).trace.re + (Mp * Λsi (Λs ρ)).trace.re -
      (Mp * Λs (Λs ρ)).trace.re - (Mp * Λsi (Λsi ρ)).trace.re := by
    have hterm (σ : Matrix Bool Bool ℂ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
        (Mp * σ).trace.re =
          (1 - lamP - lamM) * (Cslib.Quantum.pureState ψ * σ).trace.re + lamM := by
      rw [hMp_alt, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hσ.trace_eq_one]
      simp only [Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul, mul_one, Complex.ofReal_re]
    rw [hterm _ (Λs.map_isDensityMatrix (Λsi.map_isDensityMatrix model.state_isDensityMatrix)),
      hterm _ (Λsi.map_isDensityMatrix (Λs.map_isDensityMatrix model.state_isDensityMatrix)),
      hterm _ (Λs.map_isDensityMatrix (Λs.map_isDensityMatrix model.state_isDensityMatrix)),
      hterm _ (Λsi.map_isDensityMatrix (Λsi.map_isDensityMatrix model.state_isDensityMatrix))]
    dsimp [Sψ]; ring
  have hSψ_le2 : Sψ ≤ 2 := by
    have htr_bounds (σ : Matrix Bool Bool ℂ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
        0 ≤ (Cslib.Quantum.pureState ψ * σ).trace.re ∧
          (Cslib.Quantum.pureState ψ * σ).trace.re ≤ 1 := by
      have hlo := (Complex.nonneg_iff.mp
        ((Cslib.Quantum.posSemidef_pureState ψ).trace_mul_nonneg hσ.posSemidef)).1
      have hhi := (Complex.nonneg_iff.mp
        ((posSemidef_one_sub_pureState hψ).trace_mul_nonneg hσ.posSemidef)).1
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hσ.trace_eq_one, Complex.sub_re,
        Complex.one_re] at hhi
      exact ⟨hlo, by linarith⟩
    have hρdm := model.state_isDensityMatrix
    have h1 := htr_bounds _ (Λs.map_isDensityMatrix (Λsi.map_isDensityMatrix hρdm))
    have h2 := htr_bounds _ (Λsi.map_isDensityMatrix (Λs.map_isDensityMatrix hρdm))
    have h3 := htr_bounds _ (Λs.map_isDensityMatrix (Λs.map_isDensityMatrix hρdm))
    have h4 := htr_bounds _ (Λsi.map_isDensityMatrix (Λsi.map_isDensityMatrix hρdm))
    dsimp [Sψ]; linarith
  have hlam_bound : lamP + lamM ≤ δ / 2 := by
    by_cases hδ2 : δ < 2
    · have hprod : 2 - δ ≤ (1 - lamP - lamM) * Sψ := by linarith
      have h1ml_nn : 0 ≤ 1 - lamP - lamM := by linarith
      have hprod_le : (1 - lamP - lamM) * Sψ ≤ (1 - lamP - lamM) * 2 :=
        mul_le_mul_of_nonneg_left hSψ_le2 h1ml_nn
      linarith
    · linarith
  have hρψ_bound : 1 - 3 / 2 * δ ≤ (Cslib.Quantum.pureState ψ * ρ).trace.re := by
    have hMpρ : (Mp * ρ).trace.re =
        (1 - lamP - lamM) * (Cslib.Quantum.pureState ψ * ρ).trace.re + lamM := by
      rw [hMp_alt, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        model.state_isDensityMatrix.trace_eq_one]
      simp only [Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul, mul_one, Complex.ofReal_re]
    have hnn : 0 ≤ (Cslib.Quantum.pureState ψ * ρ).trace.re :=
      (Complex.nonneg_iff.mp
        ((Cslib.Quantum.posSemidef_pureState ψ).trace_mul_nonneg
          model.state_isDensityMatrix.posSemidef)).1
    have hle1 : (1 - lamP - lamM) * (Cslib.Quantum.pureState ψ * ρ).trace.re ≤
        (Cslib.Quantum.pureState ψ * ρ).trace.re := by nlinarith
    linarith
  have hMp_norm (ψ' ψp' : EuclideanSpace ℂ Bool) (hψ' : ‖ψ'‖ = 1) (hψp' : ‖ψp'‖ = 1)
      (hψo' : inner ℂ ψ' ψp' = 0)
      (hproj1 : Cslib.Quantum.pureState ψ' = Cslib.Quantum.pureState ψ)
      (hproj2 : Cslib.Quantum.pureState ψp' = Cslib.Quantum.pureState ψp) :
      ‖Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)
        (Mp - gaugeUnitary ψ' ψp' * projPlus * (gaugeUnitary ψ' ψp')ᴴ)‖ ≤ (5 / 2 : ℝ) * ε := by
    rw [gaugeUnitary_conj_projPlus, hproj1]
    have hdiff : Mp - Cslib.Quantum.pureState ψ =
        ((-lamP : ℝ) : ℂ) • Cslib.Quantum.pureState ψ' +
          (lamM : ℂ) • Cslib.Quantum.pureState ψp' := by
      rw [hMp_eq, hproj1, hproj2]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, lamP, lamM]
      push_cast; ring
    rw [hdiff, opNorm_qubit_hermitian_decomp hψ' hψp' hψo', abs_neg, abs_of_nonneg hlamP_nn,
      abs_of_nonneg hlamM_nn]
    have hmax : max lamP lamM ≤ lamP + lamM := max_le (by linarith) (by linarith)
    dsimp [δ] at hlam_bound
    linarith
  -- Step 2: Split on `δ ≤ 1/150` vs `δ > 1/150` (where `1 - 750 ε < 0 ≤ F_avg`).
  by_cases hδ_small : δ ≤ 1 / 150
  · have hSψ_lo : 2 - δ ≤ Sψ := by
      have hprod : 2 - δ ≤ (1 - lamP - lamM) * Sψ := by linarith
      have hSψ_pos : 0 < Sψ := by
        by_contra hle
        push Not at hle
        have : (1 - lamP - lamM) * Sψ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
        linarith
      have hle : (1 - lamP - lamM) * Sψ ≤ 1 * Sψ :=
        mul_le_mul_of_nonneg_right (by linarith) hSψ_pos.le
      linarith
    obtain ⟨ψ', ψp', hψ', hψp', hψo', hpψ, hpψp, hU, hfid_s, hfid_si⟩ :=
      selftest_S_gate_small_delta model.state_isDensityMatrix Λs Λsi hδ_nn hδ_small
        hψ hψp hψo hSψ_lo hρψ_bound
    refine ⟨gaugeUnitary ψ' ψp', hU, ?_, ?_, ?_, ?_⟩
    · dsimp [δ] at hfid_s; linarith
    · dsimp [δ] at hfid_si; linarith
    · rw [gaugeUnitary_conj_projPlus, hpψ, Matrix.trace_mul_comm]
      dsimp [δ] at hρψ_bound; linarith
    · exact hMp_norm ψ' ψp' hψ' hψp' hψo' hpψ hpψp
  · push Not at hδ_small
    let U := gaugeUnitary ψ ψp
    have hU : U ∈ Matrix.unitaryGroup Bool ℂ := gaugeUnitary_mem_unitaryGroup hψ hψp hψo
    refine ⟨U, hU, ?_, ?_, ?_, ?_⟩
    · have hnn := QuantumChannel.avgGateFidelity_nonneg (model.channel .s)
        (QuantumChannel.ofUnitary (U * sGate * Uᴴ) (unitaryGroup_conj hU sGate_mem_unitaryGroup))
      dsimp [δ] at hδ_small; linarith
    · have hnn := QuantumChannel.avgGateFidelity_nonneg (model.channel .sInv)
        (QuantumChannel.ofUnitary (U * sGateᴴ * Uᴴ)
          (unitaryGroup_conj hU (unitaryGroup_conjTranspose sGate_mem_unitaryGroup)))
      dsimp [δ] at hδ_small; linarith
    · rw [gaugeUnitary_conj_projPlus, Matrix.trace_mul_comm]
      dsimp [δ] at hρψ_bound; linarith
    · exact hMp_norm ψ ψp hψ hψp hψo rfl rfl

/-- **Theorem 3** (`th:selftest_S`, `main.tex:401-413`): Existential `O(ε)` formulation stating
that there is a universal constant `C > 0` such that every single-qubit quantum model passing
Protocol 1 on `sGateSequences` with probability at least `1 - ε` is `(C ε, C ε, 15/2 ε, 5/2 ε)`-
close to `sGateTargetModel` up to a unitary gauge `U ∈ U(2)`. -/
theorem selftest_S_gate :
    ∃ C > (0 : ℝ), ∀ (model : QuantumModel SGateLabel Outcome Bool) (ε : ℝ),
      1 - ε ≤ sGateSingleRoundPassProb model →
      ∃ (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ),
        1 - C * ε ≤ QuantumChannel.avgGateFidelity (model.channel .s)
          (QuantumChannel.ofUnitary (U * sGate * Uᴴ)
            (unitaryGroup_conj hU sGate_mem_unitaryGroup)) ∧
        1 - C * ε ≤ QuantumChannel.avgGateFidelity (model.channel .sInv)
          (QuantumChannel.ofUnitary (U * sGateᴴ * Uᴴ)
            (unitaryGroup_conj hU (unitaryGroup_conjTranspose sGate_mem_unitaryGroup))) ∧
        1 - (15 / 2 : ℝ) * ε ≤ (model.state * (U * projPlus * Uᴴ)).trace.re ∧
        ‖Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)
          (model.povm.effect .plus - U * projPlus * Uᴴ)‖ ≤ (5 / 2 : ℝ) * ε :=
  ⟨750, by norm_num, selftest_S_gate_explicit⟩

/-- Ideal (`ε = 0`) exact specialization of Theorem 3 (`main.tex:564`): passing Protocol 1 on
`sGateSequences` with probability `1` certifies exact unitary equivalence to `sGateTargetModel`
(in particular, `ImplementsCorrectly sGateTargetModel model` with `conj = false`). -/
theorem selftest_S_gate_ideal (model : QuantumModel SGateLabel Outcome Bool)
    (hpass : sGateSingleRoundPassProb model = 1) :
    ∃ (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ),
      model.channel .s = QuantumChannel.ofUnitary (U * sGate * Uᴴ)
        (unitaryGroup_conj hU sGate_mem_unitaryGroup) ∧
      model.channel .sInv = QuantumChannel.ofUnitary (U * sGateᴴ * Uᴴ)
        (unitaryGroup_conj hU (unitaryGroup_conjTranspose sGate_mem_unitaryGroup)) ∧
      model.state = U * projPlus * Uᴴ ∧
      model.povm.effect .plus = U * projPlus * Uᴴ ∧
      model.povm.effect .minus = U * projMinus * Uᴴ := by
  obtain ⟨U, hU, hf_s, hf_si, hρ, hM⟩ := selftest_S_gate_explicit model 0 (by linarith)
  simp only [mul_zero, sub_zero] at hf_s hf_si hρ hM
  have hfid_le1 (Λ : QuantumChannel Bool) {V : Matrix Bool Bool ℂ}
      (hV : V ∈ Matrix.unitaryGroup Bool ℂ) :
      QuantumChannel.avgGateFidelity Λ (QuantumChannel.ofUnitary V hV) ≤ 1 := by
    rw [QuantumChannel.avgGateFidelity_qubit, QuantumChannel.choiState_ofUnitary]
    have hnn := (Complex.nonneg_iff.mp
      (Λ.choiState_posSemidef.trace_mul_nonneg
        (posSemidef_one_sub_pureState (QuantumChannel.norm_choiVec_of_unitary hV)))).1
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Λ.choiState_isDensityMatrix.trace_eq_one,
      Complex.sub_re, Complex.one_re] at hnn
    linarith
  have hch_s : model.channel .s = QuantumChannel.ofUnitary (U * sGate * Uᴴ)
      (unitaryGroup_conj hU sGate_mem_unitaryGroup) :=
    (avgGateFidelity_ofUnitary_eq_one_iff _ _).mp (le_antisymm (hfid_le1 _ _) hf_s)
  have hch_si : model.channel .sInv = QuantumChannel.ofUnitary (U * sGateᴴ * Uᴴ)
      (unitaryGroup_conj hU (unitaryGroup_conjTranspose sGate_mem_unitaryGroup)) :=
    (avgGateFidelity_ofUnitary_eq_one_iff _ _).mp (le_antisymm (hfid_le1 _ _) hf_si)
  have hU_plus_eq : U * projPlus * Uᴴ = Cslib.Quantum.pureState (U.toEuclideanLin ketPlus) := by
    rw [projPlus_eq_pureState, ← Cslib.Quantum.densityConj_apply,
      Cslib.Quantum.densityConj_pureState]
  have hnorm_Uplus : ‖U.toEuclideanLin ketPlus‖ = 1 := by
    have hdm := (Cslib.Quantum.isDensityMatrix_pureState norm_ketPlus).conj_unitary hU
    rw [← projPlus_eq_pureState, hU_plus_eq] at hdm
    have htr := hdm.trace_eq_one
    rw [Cslib.Quantum.trace_pureState] at htr
    have hre := congrArg Complex.re htr
    simp only [Complex.ofReal_re, Complex.one_re] at hre
    nlinarith [norm_nonneg (U.toEuclideanLin ketPlus)]
  have hρ_le1 :
      (model.state * Cslib.Quantum.pureState (U.toEuclideanLin ketPlus)).trace.re ≤ 1 := by
    have hnn := (Complex.nonneg_iff.mp
      (model.state_isDensityMatrix.posSemidef.trace_mul_nonneg
        (posSemidef_one_sub_pureState hnorm_Uplus))).1
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, model.state_isDensityMatrix.trace_eq_one,
      Complex.sub_re, Complex.one_re] at hnn
    linarith
  have hρ_eq : model.state = U * projPlus * Uᴴ := by
    rw [hU_plus_eq]
    exact densityMatrix_eq_pureState_of_trace_eq_one model.state_isDensityMatrix hnorm_Uplus
      (le_antisymm hρ_le1 (by rwa [← hU_plus_eq]))
  have hMp_eq : model.povm.effect .plus = U * projPlus * Uᴴ := by
    have hnorm0 : ‖Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)
        (model.povm.effect .plus - U * projPlus * Uᴴ)‖ = 0 :=
      le_antisymm hM (norm_nonneg _)
    have hclm0 : Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)
        (model.povm.effect .plus - U * projPlus * Uᴴ) = 0 := norm_eq_zero.mp hnorm0
    have hmat0 : model.povm.effect .plus - U * projPlus * Uᴴ = 0 := by
      apply (Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)).injective
      rwa [map_zero]
    exact sub_eq_zero.mp hmat0
  have hMm_eq : model.povm.effect .minus = U * projMinus * Uᴴ := by
    have hsum := model.povm.sum_effect
    change ∑ a ∈ ({.plus, .minus} : Finset Outcome), model.povm.effect a = 1 at hsum
    rw [Finset.sum_pair (by decide), hMp_eq] at hsum
    have hU1 : U * Uᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
    have htarget_sum : U * projPlus * Uᴴ + U * projMinus * Uᴴ = 1 := by
      rw [← Matrix.add_mul, ← Matrix.mul_add, projPlus_add_projMinus, Matrix.mul_one, hU1]
    exact add_left_cancel (hsum.trans htarget_sum.symm)
  exact ⟨U, hU, hch_s, hch_si, hρ_eq, hMp_eq, hMm_eq⟩

/-- **Completeness of Protocol 1 for the S gate** (`main.tex:395, 451`): the target model
`(|+⟩⟨+|, (S, S†), (|+⟩⟨+|, |-⟩⟨-|))` passes a single repetition of Protocol 1 with
probability `1`. -/
theorem sGateTargetModel_passProb_eq_one :
    sGateSingleRoundPassProb sGateTargetModel.toQuantumModel = 1 := by
  have hS_sq : sGate * sGate = Cslib.Quantum.pauliZ := sGate_mul_sGate
  have hSi_sq : sGateᴴ * sGateᴴ = Cslib.Quantum.pauliZ := by
    rw [← Matrix.conjTranspose_mul, hS_sq, Cslib.Quantum.pauliZ_isHermitian.eq]
  have hS_Si : sGate * sGateᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp sGate_mem_unitaryGroup
  have hSi_S : sGateᴴ * sGate = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp sGate_mem_unitaryGroup
  have hZ_projPlus : Cslib.Quantum.pauliZ * projPlus * Cslib.Quantum.pauliZᴴ = projMinus := by
    ext a b
    cases a <;> cases b <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, projPlus_apply, projMinus_apply]
  have htr_pp : (projPlus * projPlus).trace.re = 1 := by
    rw [projPlus_eq_pureState, Cslib.Quantum.pureState_mul_self_of_norm_eq_one _ norm_ketPlus,
      ← projPlus_eq_pureState, isDensityMatrix_projPlus.trace_eq_one, Complex.one_re]
  have htr_mm : (projMinus * projMinus).trace.re = 1 := by
    rw [projMinus_eq_pureState, Cslib.Quantum.pureState_mul_self_of_norm_eq_one _ norm_ketMinus,
      ← projMinus_eq_pureState, isDensityMatrix_projMinus.trace_eq_one, Complex.one_re]
  have h0 : sGateTargetModel.toQuantumModel.outcomeProb [] .plus = 1 := by
    rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_nil]
    simpa using htr_pp
  have h1 : sGateTargetModel.toQuantumModel.outcomeProb [.s, .sInv] .plus = 1 := by
    rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_pair]
    simp only [UnitaryTargetModel.toQuantumModel_povm, UnitaryTargetModel.toQuantumModel_channel,
      UnitaryTargetModel.toQuantumModel_state, sGateTargetModel_povm, sGateTargetModel_gate_s,
      sGateTargetModel_gate_sInv, sGateTargetModel_state, pmPOVM_effect_plus,
      QuantumChannel.ofUnitary_apply, Matrix.conjTranspose_conjTranspose]
    have h : sGateᴴ * (sGate * projPlus * sGateᴴ) * sGate =
        (sGateᴴ * sGate) * projPlus * (sGateᴴ * sGate) := by simp only [Matrix.mul_assoc]
    rw [h, hSi_S, Matrix.one_mul, Matrix.mul_one]
    exact htr_pp
  have h2 : sGateTargetModel.toQuantumModel.outcomeProb [.sInv, .s] .plus = 1 := by
    rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_pair]
    simp only [UnitaryTargetModel.toQuantumModel_povm, UnitaryTargetModel.toQuantumModel_channel,
      UnitaryTargetModel.toQuantumModel_state, sGateTargetModel_povm, sGateTargetModel_gate_s,
      sGateTargetModel_gate_sInv, sGateTargetModel_state, pmPOVM_effect_plus,
      QuantumChannel.ofUnitary_apply, Matrix.conjTranspose_conjTranspose]
    have h : sGate * (sGateᴴ * projPlus * sGate) * sGateᴴ =
        (sGate * sGateᴴ) * projPlus * (sGate * sGateᴴ) := by simp only [Matrix.mul_assoc]
    rw [h, hS_Si, Matrix.one_mul, Matrix.mul_one]
    exact htr_pp
  have h3 : sGateTargetModel.toQuantumModel.outcomeProb [.s, .s] .minus = 1 := by
    rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_pair]
    simp only [UnitaryTargetModel.toQuantumModel_povm, UnitaryTargetModel.toQuantumModel_channel,
      UnitaryTargetModel.toQuantumModel_state, sGateTargetModel_povm, sGateTargetModel_gate_s,
      sGateTargetModel_state, pmPOVM_effect_minus, QuantumChannel.ofUnitary_apply]
    have h : sGate * (sGate * projPlus * sGateᴴ) * sGateᴴ =
        (sGate * sGate) * projPlus * (sGate * sGate)ᴴ := by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [h, hS_sq, hZ_projPlus]
    exact htr_mm
  have h4 : sGateTargetModel.toQuantumModel.outcomeProb [.sInv, .sInv] .minus = 1 := by
    rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_pair]
    simp only [UnitaryTargetModel.toQuantumModel_povm, UnitaryTargetModel.toQuantumModel_channel,
      UnitaryTargetModel.toQuantumModel_state, sGateTargetModel_povm, sGateTargetModel_gate_sInv,
      sGateTargetModel_state, pmPOVM_effect_minus, QuantumChannel.ofUnitary_apply]
    have h : sGateᴴ * (sGateᴴ * projPlus * sGateᴴᴴ) * sGateᴴᴴ =
        (sGateᴴ * sGateᴴ) * projPlus * (sGateᴴ * sGateᴴ)ᴴ := by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [h, hSi_sq, hZ_projPlus]
    exact htr_mm
  rw [sGateSingleRoundPassProb_eq, h0, h1, h2, h3, h4]
  norm_num

/-- A single-qubit quantum model is `ε`-close to `sGateTargetModel` if there exists `U ∈ U(2)`
achieving average gate fidelity `≥ 1 - ε` on `S` and `S†`, state fidelity `≥ 1 - ε`, and POVM
spectral distance `≤ ε` (`cor:sample_S`, `main.tex:446-466`). -/
def IsEpsCloseToSGateTarget (model : QuantumModel SGateLabel Outcome Bool) (ε : ℝ) : Prop :=
  ∃ (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ),
    1 - ε ≤ QuantumChannel.avgGateFidelity (model.channel .s)
      (QuantumChannel.ofUnitary (U * sGate * Uᴴ)
        (unitaryGroup_conj hU sGate_mem_unitaryGroup)) ∧
    1 - ε ≤ QuantumChannel.avgGateFidelity (model.channel .sInv)
      (QuantumChannel.ofUnitary (U * sGateᴴ * Uᴴ)
        (unitaryGroup_conj hU (unitaryGroup_conjTranspose sGate_mem_unitaryGroup))) ∧
    1 - ε ≤ (model.state * (U * projPlus * Uᴴ)).trace.re ∧
    ‖Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)
      (model.povm.effect .plus - U * projPlus * Uᴴ)‖ ≤ ε

theorem isEpsCloseToSGateTarget_iff (model : QuantumModel SGateLabel Outcome Bool) (ε : ℝ) :
    IsEpsCloseToSGateTarget model ε ↔
      ∃ (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ),
        1 - ε ≤ QuantumChannel.avgGateFidelity (model.channel .s)
          (QuantumChannel.ofUnitary (U * sGate * Uᴴ)
            (unitaryGroup_conj hU sGate_mem_unitaryGroup)) ∧
        1 - ε ≤ QuantumChannel.avgGateFidelity (model.channel .sInv)
          (QuantumChannel.ofUnitary (U * sGateᴴ * Uᴴ)
            (unitaryGroup_conj hU (unitaryGroup_conjTranspose sGate_mem_unitaryGroup))) ∧
        1 - ε ≤ (model.state * (U * projPlus * Uᴴ)).trace.re ∧
        ‖Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)
          (model.povm.effect .plus - U * projPlus * Uᴴ)‖ ≤ ε := by
  rfl

/-- **Corollary 4** (`cor:sample_S`, `main.tex:444-467`): Protocol 1 with uniform sampling over
`sGateSequences` is an `ε`-certification test for `sGateTargetModel` with completeness probability
`1` and sample complexity `N₀ = O(ε⁻¹) ln(δ⁻¹)` across `N` independent (not necessarily identical)
repetitions at confidence level `1 - δ`. -/
theorem sample_complexity_S_gate :
    ∃ C > (0 : ℝ),
      (∀ N : ℕ,
        protocolAcceptProb (fun _ : Fin N ↦ sGateTargetModel.toQuantumModel)
          sGateSequences sGateOutcome sGateUniformDist = 1) ∧
      (∀ (ε δ : ℝ), 0 < ε → 0 < δ → δ ≤ 1 →
        ∀ (N : ℕ), (C / ε) * Real.log δ⁻¹ ≤ (N : ℝ) →
          ∀ (models : Fin N → QuantumModel SGateLabel Outcome Bool),
            (∀ i : Fin N, ¬ IsEpsCloseToSGateTarget (models i) ε) →
            protocolAcceptProb models sGateSequences sGateOutcome sGateUniformDist ≤ δ) := by
  refine ⟨750, by norm_num, ?_, ?_⟩
  · intro N
    rw [protocolAcceptProb_const, ← sGateSingleRoundPassProb_eq_singleRound,
      sGateTargetModel_passProb_eq_one, one_pow]
  · intro ε δ hε hδ _hδ1 N hN models hfar
    have hstep (i : Fin N) :
        (models i).singleRoundPassProb sGateSequences sGateOutcome sGateUniformDist ≤
          Real.exp (-(ε / 750)) := by
      rw [← sGateSingleRoundPassProb_eq_singleRound]
      have hlt : sGateSingleRoundPassProb (models i) < 1 - ε / 750 := by
        by_contra hge
        push Not at hge
        obtain ⟨U, hU, h1, h2, h3, h4⟩ := selftest_S_gate_explicit (models i) (ε / 750) hge
        exact hfar i ⟨U, hU, by linarith, by linarith, by linarith, by linarith⟩
      have hexp := Real.add_one_le_exp (-(ε / 750))
      linarith
    have hprod_le :
        protocolAcceptProb models sGateSequences sGateOutcome sGateUniformDist ≤
          Real.exp (-(ε / 750)) ^ N := by
      rw [protocolAcceptProb_eq]
      calc
        ∏ i : Fin N, (models i).singleRoundPassProb sGateSequences sGateOutcome sGateUniformDist
            ≤ ∏ _i : Fin N, Real.exp (-(ε / 750)) :=
              Finset.prod_le_prod₀
                (fun i _ ↦ by
                  rw [← sGateSingleRoundPassProb_eq_singleRound]
                  exact sGateSingleRoundPassProb_nonneg (models i))
                (fun i _ ↦ hstep i)
        _ = Real.exp (-(ε / 750)) ^ N := by simp
    have hpow_le : Real.exp (-(ε / 750)) ^ N ≤ δ := by
      rw [← Real.exp_nat_mul]
      have harg : (N : ℝ) * -(ε / 750) ≤ Real.log δ := by
        have h1 : Real.log δ⁻¹ ≤ (N : ℝ) * (ε / 750) := by
          have hmul := mul_le_mul_of_nonneg_right hN (show (0 : ℝ) ≤ ε / 750 by positivity)
          have hlhs : (750 / ε) * Real.log δ⁻¹ * (ε / 750) = Real.log δ⁻¹ := by
            field_simp [ne_of_gt hε]
          linarith
        rw [Real.log_inv] at h1
        linarith
      calc
        Real.exp ((N : ℝ) * -(ε / 750)) ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr harg
        _ = δ := Real.exp_log hδ
    exact hprod_le.trans hpow_le

/-- i.i.d. specialization of Corollary 4 (`cor:sample_S`, `main.tex:458-466`) for `N` identical
copies of a single noisy quantum model. -/
theorem sample_complexity_S_gate_iid :
    ∃ C > (0 : ℝ), ∀ (ε δ : ℝ), 0 < ε → 0 < δ → δ ≤ 1 →
      ∀ (N : ℕ), (C / ε) * Real.log δ⁻¹ ≤ (N : ℝ) →
        ∀ (model : QuantumModel SGateLabel Outcome Bool),
          ¬ IsEpsCloseToSGateTarget model ε →
          sGateSingleRoundPassProb model ^ N ≤ δ := by
  obtain ⟨C, hC, _, hsound⟩ := sample_complexity_S_gate
  refine ⟨C, hC, fun ε δ hε hδ hδ1 N hN model hfar ↦ ?_⟩
  have h := hsound ε δ hε hδ hδ1 N hN (fun _ ↦ model) (fun _ ↦ hfar)
  rwa [protocolAcceptProb_const, ← sGateSingleRoundPassProb_eq_singleRound] at h

end SGateMainTheorems

end Papers.arxiv_2401_17006
