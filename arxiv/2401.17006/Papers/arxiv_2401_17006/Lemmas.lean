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

public import Papers.arxiv_2401_17006.Defs
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supporting lemmata and single-qubit spectral tools

This module formalizes Appendix B (*Supporting Lemmata*, `app:lemmata`, `main.tex:918-976`) of
Nöller, Miklin, Kliesch, and Gachechiladze (`arXiv:2401.17006`) together with reusable qubit
outer-product, spectral-decomposition, and rank-one density-matrix lemmas:

- **Lemma 6** (`horn_block_posSemidef_ineq`, `app:lemma_Horn`, `main.tex:922-940`):
  block positive-semidefinite Cauchy–Schwarz inequality without invertibility hypotheses.
- **Lemma 7** (`double_channel_purity`, `lemma:double_channel_purity`, `main.tex:945-954`):
  if `Λ (Λ (|ψ⟩⟨ψ|)) = |φ⟩⟨φ|` for a qubit channel `Λ`, then `Λ (|ψ⟩⟨ψ|)` is pure.
- **Lemma 8** (`unitarity_of_maps_onb_and_pure`, `app:lemma_unitarity`, `main.tex:956-976`):
  a qubit channel mapping an ONB to an ONB and a non-collinear pure state to a pure state is
  unitary.
- General finite-dimensional pure-state trace identities (`trace_pureState_mul`,
  `trace_mul_pureState`) and extremality (`densityMatrix_eq_pureState_of_trace_eq_one`),
  unitary fidelity characterization (`avgGateFidelity_ofUnitary_eq_one_iff`), qubit spectral
  decomposition (`exists_qubit_spectral_decomp`), and spectral norm formula
  (`opNorm_qubit_hermitian_decomp`).
-/

public section

namespace Papers.arxiv_2401_17006

open Matrix Finset
open scoped ComplexOrder

/-! ### Outer products `|u⟩⟨v|` and orthonormal bases in `ℂ^ι` -/

section OuterProduct

variable {ι : Type*}

/-- The outer product `|u⟩⟨v|` of two vectors in `EuclideanSpace ℂ ι`. -/
noncomputable def ketBra (u v : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.vecMulVec u.ofLp (star v.ofLp)

@[simp]
theorem ketBra_apply (u v : EuclideanSpace ℂ ι) (i j : ι) :
    ketBra u v i j = u.ofLp i * star (v.ofLp j) := by rfl

theorem ketBra_self (u : EuclideanSpace ℂ ι) :
    ketBra u u = Cslib.Quantum.pureState u := by
  ext i j
  simp [ketBra_apply, Cslib.Quantum.pureState_apply]

theorem ketBra_conjTranspose (u v : EuclideanSpace ℂ ι) :
    (ketBra u v)ᴴ = ketBra v u := by
  ext i j
  simp [Matrix.conjTranspose_apply, ketBra_apply, mul_comm]

theorem ketBra_smul_left (c : ℂ) (u v : EuclideanSpace ℂ ι) :
    ketBra (c • u) v = c • ketBra u v := by
  ext i j
  simp [ketBra_apply, mul_assoc]

theorem ketBra_smul_right (c : ℂ) (u v : EuclideanSpace ℂ ι) :
    ketBra u (c • v) = star c • ketBra u v := by
  ext i j
  simp [ketBra_apply]
  ring

theorem ketBra_add_left (u₁ u₂ v : EuclideanSpace ℂ ι) :
    ketBra (u₁ + u₂) v = ketBra u₁ v + ketBra u₂ v := by
  ext i j
  simp [ketBra_apply, add_mul]

theorem ketBra_add_right (u v₁ v₂ : EuclideanSpace ℂ ι) :
    ketBra u (v₁ + v₂) = ketBra u v₁ + ketBra u v₂ := by
  ext i j
  simp [ketBra_apply, mul_add]

theorem inner_eq_star_dotProduct [Fintype ι] (u v : EuclideanSpace ℂ ι) :
    inner ℂ u v = star u.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

theorem ketBra_mul_ketBra [Fintype ι] (u₁ v₁ u₂ v₂ : EuclideanSpace ℂ ι) :
    ketBra u₁ v₁ * ketBra u₂ v₂ = inner ℂ v₁ u₂ • ketBra u₁ v₂ := by
  ext i j
  simp only [Matrix.mul_apply, ketBra_apply, Matrix.smul_apply, smul_eq_mul,
    inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

theorem ketBra_mulVec [Fintype ι] (u v x : EuclideanSpace ℂ ι) :
    ketBra u v *ᵥ x.ofLp = (inner ℂ v x) • u.ofLp := by
  ext i
  simp only [Matrix.mulVec, dotProduct, ketBra_apply, Pi.smul_apply, smul_eq_mul,
    inner_eq_star_dotProduct, Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

theorem trace_mul_ketBra [Fintype ι] (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    (A * ketBra u v).trace = star v.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
  change (A * Matrix.vecMulVec u.ofLp (star v.ofLp)).trace = _
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

theorem trace_ketBra_mul [Fintype ι] (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    (ketBra u v * A).trace = star v.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
  rw [Matrix.trace_mul_comm, trace_mul_ketBra]

theorem trace_pureState_mul [Fintype ι] (A : Matrix ι ι ℂ) (u : EuclideanSpace ℂ ι) :
    (Cslib.Quantum.pureState u * A).trace = star u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
  rw [← ketBra_self, trace_ketBra_mul]

theorem trace_mul_pureState [Fintype ι] (A : Matrix ι ι ℂ) (u : EuclideanSpace ℂ ι) :
    (A * Cslib.Quantum.pureState u).trace = star u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
  rw [← ketBra_self, trace_mul_ketBra]

theorem trace_ketBra [Fintype ι] (u v : EuclideanSpace ℂ ι) :
    (ketBra u v).trace = inner ℂ v u := by
  classical
  have h := trace_mul_ketBra (1 : Matrix ι ι ℂ) u v
  simpa [Matrix.one_mul, Matrix.one_mulVec, inner_eq_star_dotProduct] using h

theorem trace_pureState_mul_pureState [Fintype ι] (u v : EuclideanSpace ℂ ι) :
    (Cslib.Quantum.pureState u * Cslib.Quantum.pureState v).trace =
      ((‖inner ℂ u v‖ ^ 2 : ℝ) : ℂ) := by
  rw [← ketBra_self u, ← ketBra_self v, ketBra_mul_ketBra, Matrix.trace_smul, trace_ketBra,
    smul_eq_mul, ← inner_conj_symm v u, Complex.mul_conj']
  norm_cast

theorem posSemidef_one_sub_pureState [Fintype ι] [DecidableEq ι] {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) :
    (1 - Cslib.Quantum.pureState ψ).PosSemidef := by
  have hH : (Cslib.Quantum.pureState ψ).IsHermitian :=
    (Cslib.Quantum.posSemidef_pureState ψ).isHermitian
  have hsq : Cslib.Quantum.pureState ψ * Cslib.Quantum.pureState ψ =
      Cslib.Quantum.pureState ψ :=
    Cslib.Quantum.pureState_mul_self_of_norm_eq_one ψ hψ
  have hfact : 1 - Cslib.Quantum.pureState ψ =
      (1 - Cslib.Quantum.pureState ψ)ᴴ * (1 - Cslib.Quantum.pureState ψ) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH.eq, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hsq]
    abel
  rw [hfact]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Extremality of pure states: in any finite dimension, a density matrix `ρ` having overlap `1`
with a normalized pure state `|ψ⟩⟨ψ|` must equal `|ψ⟩⟨ψ|`. -/
theorem densityMatrix_eq_pureState_of_trace_eq_one [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (htr : (ρ * Cslib.Quantum.pureState ψ).trace.re = 1) :
    ρ = Cslib.Quantum.pureState ψ := by
  classical
  have hP := Cslib.Quantum.posSemidef_pureState ψ
  have h1P := posSemidef_one_sub_pureState hψ
  have hprod_nonneg : 0 ≤ (ρ * (1 - Cslib.Quantum.pureState ψ)).trace :=
    hρ.posSemidef.trace_mul_nonneg h1P
  have hre : (ρ * (1 - Cslib.Quantum.pureState ψ)).trace.re = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hρ.trace_eq_one, Complex.sub_re,
      Complex.one_re, htr, sub_self]
  have him : (ρ * (1 - Cslib.Quantum.pureState ψ)).trace.im = 0 :=
    (Complex.nonneg_iff.mp hprod_nonneg).2.symm
  have htr0 : (ρ * (1 - Cslib.Quantum.pureState ψ)).trace = 0 := Complex.ext hre him
  have hmul0 : ρ * (1 - Cslib.Quantum.pureState ψ) = 0 :=
    (hρ.posSemidef.trace_mul_eq_zero_iff h1P).mp htr0
  have hright : ρ * Cslib.Quantum.pureState ψ = ρ := by
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hmul0
    exact hmul0.symm
  have hleft : Cslib.Quantum.pureState ψ * ρ = ρ := by
    have hconj := congrArg Matrix.conjTranspose hright
    rw [Matrix.conjTranspose_mul, hρ.posSemidef.isHermitian.eq, hP.isHermitian.eq] at hconj
    exact hconj
  have htr1 : (ρ * Cslib.Quantum.pureState ψ).trace = 1 := by
    rw [hright, hρ.trace_eq_one]
  calc
    ρ = Cslib.Quantum.pureState ψ * ρ := hleft.symm
    _ = Cslib.Quantum.pureState ψ * (ρ * Cslib.Quantum.pureState ψ) := by rw [hright]
    _ = ketBra ψ ψ * ρ * ketBra ψ ψ := by rw [ketBra_self, Matrix.mul_assoc]
    _ = (star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp)) • ketBra ψ ψ := by
      ext i j
      simp only [Matrix.mul_apply, ketBra_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
        Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    _ = (ρ * Cslib.Quantum.pureState ψ).trace • Cslib.Quantum.pureState ψ := by
      rw [trace_mul_pureState, ketBra_self]
    _ = Cslib.Quantum.pureState ψ := by rw [htr1, one_smul]

/-- A quantum channel achieves average gate fidelity `1` against a unitary channel if and only if
it equals that unitary channel. -/
theorem avgGateFidelity_ofUnitary_eq_one_iff [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Λ : QuantumChannel ι) {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    QuantumChannel.avgGateFidelity Λ (QuantumChannel.ofUnitary U hU) = 1 ↔
      Λ = QuantumChannel.ofUnitary U hU := by
  rw [QuantumChannel.avgGateFidelity_eq_one_iff_trace_choi_eq_one]
  constructor
  · intro htr
    rw [QuantumChannel.choiState_ofUnitary] at htr
    have hchoi : Λ.choiState = Cslib.Quantum.pureState (QuantumChannel.choiVec U) :=
      densityMatrix_eq_pureState_of_trace_eq_one Λ.choiState_isDensityMatrix
        (QuantumChannel.norm_choiVec_of_unitary hU) htr
    rw [← QuantumChannel.choiState_ofUnitary U hU] at hchoi
    exact QuantumChannel.choiState_injective hchoi
  · rintro rfl
    rw [QuantumChannel.choiState_ofUnitary,
      Cslib.Quantum.pureState_mul_self_of_norm_eq_one _
        (QuantumChannel.norm_choiVec_of_unitary hU),
      (Cslib.Quantum.isDensityMatrix_pureState
        (QuantumChannel.norm_choiVec_of_unitary hU)).trace_eq_one,
      Complex.one_re]

end OuterProduct

/-! ### Lemma 6 (`app:lemma_Horn`, `main.tex:922-940`) -/

section HornLemma

private theorem two_by_two_pos_ineq {a c : ℝ} {z : ℂ}
    (hform : ∀ α β : ℂ, 0 ≤ ‖α‖ ^ 2 * a + 2 * (star α * β * z).re + ‖β‖ ^ 2 * c) :
    ‖z‖ ^ 2 ≤ a * c := by
  have ha : 0 ≤ a := by
    have h := hform 1 0
    simpa using h
  have hc : 0 ≤ c := by
    have h := hform 0 1
    simpa using h
  by_cases ha0 : a = 0
  · subst ha0
    by_contra hlt
    push Not at hlt
    have hz_pos : 0 < ‖z‖ ^ 2 := by linarith
    let t : ℝ := (c + 1) / (2 * ‖z‖ ^ 2)
    have h := hform ((t : ℂ) * z) (-1)
    have hre : (star ((t : ℂ) * z) * (-1) * z).re = -t * ‖z‖ ^ 2 := by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]
      have hmul :
          (starRingEnd ℂ) z * (t : ℂ) * (-1) * z = (-(t : ℂ)) * (z * (starRingEnd ℂ) z) := by
        ring
      have hmul' :
          (t : ℂ) * (starRingEnd ℂ) z * (-1) * z = (-(t : ℂ)) * (z * (starRingEnd ℂ) z) := by
        rw [mul_comm (t : ℂ), hmul]
      rw [hmul', Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_neg,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    simp only [mul_zero, zero_add, hre, norm_neg, norm_one, one_pow, one_mul] at h
    have ht_eq : 2 * (-t * ‖z‖ ^ 2) = -(c + 1) := by
      dsimp only [t]
      have hz_ne : ‖z‖ ≠ 0 := by
        intro h0
        rw [h0] at hz_pos
        norm_num at hz_pos
      field_simp [hz_ne]
    linarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h := hform (-z) (a : ℂ)
    have hre : (star (-z) * (a : ℂ) * z).re = -a * ‖z‖ ^ 2 := by
      rw [star_neg, Complex.star_def]
      have hmul : -((starRingEnd ℂ) z) * (a : ℂ) * z = (-(a : ℂ)) * (z * (starRingEnd ℂ) z) := by
        ring
      rw [hmul, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_neg,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    simp only [norm_neg, hre, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    nlinarith

/-- **Lemma 6** (`app:lemma_Horn`, `main.tex:922-940`): For any positive semidefinite block matrix
`Γ = [[A, B], [Bᴴ, C]]` with `A, B, C ∈ ℂ^{n × n}` (without invertibility assumptions on `A` or
`C`), `‖⟨v | B | w⟩‖^2 ≤ Re ⟨v | A | v⟩ · Re ⟨w | C | w⟩` for all `v, w ∈ ℂ^n`. -/
theorem horn_block_posSemidef_ineq {n : Type*} [Fintype n]
    {A B C : Matrix n n ℂ}
    (hΓ : (Matrix.fromBlocks A B Bᴴ C).PosSemidef) (v w : n → ℂ) :
    ‖star v ⬝ᵥ (B *ᵥ w)‖ ^ 2 ≤
      (star v ⬝ᵥ (A *ᵥ v)).re * (star w ⬝ᵥ (C *ᵥ w)).re := by
  have hA : A.PosSemidef := by
    convert hΓ.submatrix Sum.inl using 1
    ext i j; rfl
  have hC : C.PosSemidef := by
    convert hΓ.submatrix Sum.inr using 1
    ext i j; rfl
  refine two_by_two_pos_ineq fun α β ↦ ?_
  let u : n ⊕ n → ℂ := Sum.elim (α • v) (β • w)
  have hu : 0 ≤ (star u ⬝ᵥ (Matrix.fromBlocks A B Bᴴ C *ᵥ u)).re :=
    (Complex.nonneg_iff.mp (hΓ.dotProduct_mulVec_nonneg u)).1
  have hmul : Matrix.fromBlocks A B Bᴴ C *ᵥ u =
      Sum.elim (A *ᵥ (α • v) + B *ᵥ (β • w)) (Bᴴ *ᵥ (α • v) + C *ᵥ (β • w)) := by
    simpa only [u, Sum.elim_comp_inl, Sum.elim_comp_inr] using
      Matrix.fromBlocks_mulVec A B Bᴴ C u
  have hstar_u : star u = Sum.elim (star α • star v) (star β • star w) := by
    ext x
    cases x <;> simp [u, Pi.star_apply]
  have hdot_elim (x₁ y₁ x₂ y₂ : n → ℂ) :
      Sum.elim x₁ x₂ ⬝ᵥ Sum.elim y₁ y₂ = x₁ ⬝ᵥ y₁ + x₂ ⬝ᵥ y₂ := by
    simp [dotProduct, Fintype.sum_sum_type]
  have hdot : star u ⬝ᵥ (Matrix.fromBlocks A B Bᴴ C *ᵥ u) =
      (star α * α) * (star v ⬝ᵥ (A *ᵥ v)) +
      (star α * β) * (star v ⬝ᵥ (B *ᵥ w)) +
      (star β * α) * (star w ⬝ᵥ (Bᴴ *ᵥ v)) +
      (star β * β) * (star w ⬝ᵥ (C *ᵥ w)) := by
    rw [hmul, hstar_u, hdot_elim]
    simp only [dotProduct_add, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    ring
  have hcross : star w ⬝ᵥ (Bᴴ *ᵥ v) = star (star v ⬝ᵥ (B *ᵥ w)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Finset.mul_sum,
      star_sum, star_mul', Pi.star_apply, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hquad_re :
      (star u ⬝ᵥ (Matrix.fromBlocks A B Bᴴ C *ᵥ u)).re =
        ‖α‖ ^ 2 * (star v ⬝ᵥ (A *ᵥ v)).re +
        2 * (star α * β * (star v ⬝ᵥ (B *ᵥ w))).re +
        ‖β‖ ^ 2 * (star w ⬝ᵥ (C *ᵥ w)).re := by
    rw [hdot, hcross]
    have hα : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; norm_cast
    have hβ : star β * β = ((‖β‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; norm_cast
    have hconj : star β * α * star (star v ⬝ᵥ (B *ᵥ w)) =
        star (star α * β * (star v ⬝ᵥ (B *ᵥ w))) := by
      simp only [star_mul', star_star]; ring
    rw [hα, hβ, hconj]
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re]
    ring
  linarith

/-- Any principal `2 × 2` minor of a positive semidefinite complex matrix satisfies
`‖M p q‖ ^ 2 ≤ (M p p).re * (M q q).re`. -/
theorem posSemidef_entry_norm_sq_le {n : Type*}
    {M : Matrix n n ℂ} (hM : M.PosSemidef) (p q : n) :
    ‖M p q‖ ^ 2 ≤ (M p p).re * (M q q).re := by
  let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ M p p
  let B : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ M p q
  let C : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ M q q
  have hΓ : (Matrix.fromBlocks A B Bᴴ C).PosSemidef := by
    have hsub := hM.submatrix (Sum.elim (fun _ : Fin 1 ↦ p) (fun _ : Fin 1 ↦ q))
    convert hsub using 1
    ext x y
    cases x <;> cases y
    · simp [A]
    · simp [B]
    · simp [B, Matrix.conjTranspose_apply, ← hM.isHermitian.apply p q]
    · simp [C]
  have hineq := horn_block_posSemidef_ineq hΓ (fun _ ↦ 1) (fun _ ↦ 1)
  simpa [A, B, C, dotProduct, Matrix.mulVec] using hineq

end HornLemma

/-! ### Qubit orthonormal bases, spectral decomposition, and spectral norm -/

section QubitSpectral

/-- Given any unit vector `u ∈ ℂ²`, constructs an explicit orthogonal unit vector `u⊥ ∈ ℂ²`. -/
theorem exists_orth_unit (u : EuclideanSpace ℂ Bool) (hu : ‖u‖ = 1) :
    ∃ u' : EuclideanSpace ℂ Bool, ‖u'‖ = 1 ∧ inner ℂ u u' = 0 := by
  let u' : EuclideanSpace ℂ Bool :=
    WithLp.toLp 2 fun b ↦ if b then star (u.ofLp false) else -star (u.ofLp true)
  refine ⟨u', ?_, ?_⟩
  · have hsq : ‖u'‖ ^ 2 = 1 := by
      have hu_sq : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool] at hu_sq ⊢
      simp only [u', ↓reduceIte, Bool.false_eq_true, norm_neg, norm_star]
      linarith
    nlinarith [norm_nonneg u']
  · rw [inner_eq_star_dotProduct, dotProduct, Fintype.sum_bool]
    simp only [u', Pi.star_apply, ↓reduceIte, Bool.false_eq_true]
    ring

/-- The completeness relation `|u₁⟩⟨u₁| + |u₂⟩⟨u₂| = 1` for any orthonormal basis `{u₁, u₂}`
of `ℂ²`. -/
theorem pureState_add_orth_eq_one {u₁ u₂ : EuclideanSpace ℂ Bool}
    (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1) (ho : inner ℂ u₁ u₂ = 0) :
    Cslib.Quantum.pureState u₁ + Cslib.Quantum.pureState u₂ = 1 := by
  let V : Matrix Bool Bool ℂ := Matrix.of fun i b ↦ if b then u₂.ofLp i else u₁.ofLp i
  have hVV : Vᴴ * V = 1 := by
    ext a b
    have hn1 : star u₁.ofLp ⬝ᵥ u₁.ofLp = 1 := by
      rw [← inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, h₁]; norm_num
    have hn2 : star u₂.ofLp ⬝ᵥ u₂.ofLp = 1 := by
      rw [← inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, h₂]; norm_num
    have ho12 : star u₁.ofLp ⬝ᵥ u₂.ofLp = 0 := by
      rw [← inner_eq_star_dotProduct, ho]
    have ho21 : star u₂.ofLp ⬝ᵥ u₁.ofLp = 0 := by
      rw [← inner_eq_star_dotProduct, ← inner_conj_symm, ho, map_zero]
    cases a <;> cases b
    · simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Fintype.sum_bool]
        using hn1
    · simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Fintype.sum_bool]
        using ho12
    · simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Fintype.sum_bool]
        using ho21
    · simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Fintype.sum_bool]
        using hn2
  have hV_unit : V ∈ Matrix.unitaryGroup Bool ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr (by simpa only [Matrix.star_eq_conjTranspose] using hVV)
  have hVV' : V * Vᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV_unit
  rw [← hVV']
  ext i j
  simp only [Matrix.add_apply, Cslib.Quantum.pureState_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_bool, V, Matrix.of_apply, ↓reduceIte,
    Bool.false_eq_true]
  ring

/-- Expansion of any vector `x ∈ ℂ²` in an orthonormal basis `{u₁, u₂}`:
`x = ⟨u₁ | x⟩ u₁ + ⟨u₂ | x⟩ u₂`. -/
theorem qubit_vector_expand {u₁ u₂ : EuclideanSpace ℂ Bool}
    (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1) (ho : inner ℂ u₁ u₂ = 0)
    (x : EuclideanSpace ℂ Bool) :
    x = inner ℂ u₁ x • u₁ + inner ℂ u₂ x • u₂ := by
  have hcomp := pureState_add_orth_eq_one h₁ h₂ ho
  ext i
  have hmul : (1 : Matrix Bool Bool ℂ) *ᵥ x.ofLp = x.ofLp := Matrix.one_mulVec x.ofLp
  rw [← hcomp, Matrix.add_mulVec, ← ketBra_self u₁, ← ketBra_self u₂,
    ketBra_mulVec, ketBra_mulVec] at hmul
  have hi := congrFun hmul i
  simpa only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply] using hi.symm

/-- Parseval identity for an orthonormal basis `{u₁, u₂}` of `ℂ²`. -/
theorem qubit_parseval {u₁ u₂ : EuclideanSpace ℂ Bool}
    (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1) (ho : inner ℂ u₁ u₂ = 0)
    (x : EuclideanSpace ℂ Bool) :
    ‖x‖ ^ 2 = ‖inner ℂ u₁ x‖ ^ 2 + ‖inner ℂ u₂ x‖ ^ 2 := by
  have hexp := qubit_vector_expand h₁ h₂ ho x
  have hinner : inner ℂ x x = ((‖inner ℂ u₁ x‖ ^ 2 + ‖inner ℂ u₂ x‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [hexp]
    have h11 : inner ℂ u₁ u₁ = 1 := by rw [inner_self_eq_norm_sq_to_K, h₁]; norm_num
    have h22 : inner ℂ u₂ u₂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h₂]; norm_num
    have ho' : inner ℂ u₂ u₁ = 0 := by rw [← inner_conj_symm, ho, map_zero]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      h11, h22, ho, ho', mul_one, mul_zero, add_zero, zero_add]
    rw [Complex.mul_conj', Complex.mul_conj']
    norm_cast
  rw [inner_self_eq_norm_sq_to_K] at hinner
  exact Complex.ofReal_injective (by simpa using hinner)

/-- Expansion of any `2 × 2` matrix `A` in the matrix-unit basis `{|uᵢ⟩⟨uⱼ|}` of an ONB
`{u₁, u₂}`. -/
theorem qubit_matrix_expand {u₁ u₂ : EuclideanSpace ℂ Bool}
    (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1) (ho : inner ℂ u₁ u₂ = 0)
    (A : Matrix Bool Bool ℂ) :
    A = (star u₁.ofLp ⬝ᵥ (A *ᵥ u₁.ofLp)) • ketBra u₁ u₁ +
        (star u₁.ofLp ⬝ᵥ (A *ᵥ u₂.ofLp)) • ketBra u₁ u₂ +
        (star u₂.ofLp ⬝ᵥ (A *ᵥ u₁.ofLp)) • ketBra u₂ u₁ +
        (star u₂.ofLp ⬝ᵥ (A *ᵥ u₂.ofLp)) • ketBra u₂ u₂ := by
  have hcomp := pureState_add_orth_eq_one h₁ h₂ ho
  have hblock (a b : EuclideanSpace ℂ Bool) :
      ketBra a a * A * ketBra b b = (star a.ofLp ⬝ᵥ (A *ᵥ b.ofLp)) • ketBra a b := by
    ext i j
    simp only [Matrix.mul_apply, ketBra_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
      Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  calc
    A = 1 * A * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (ketBra u₁ u₁ + ketBra u₂ u₂) * A * (ketBra u₁ u₁ + ketBra u₂ u₂) := by
      rw [ketBra_self, ketBra_self, hcomp]
    _ = ketBra u₁ u₁ * A * ketBra u₁ u₁ + ketBra u₁ u₁ * A * ketBra u₂ u₂ +
        ketBra u₂ u₂ * A * ketBra u₁ u₁ + ketBra u₂ u₂ * A * ketBra u₂ u₂ := by
      simp only [Matrix.add_mul, Matrix.mul_add]
      abel
    _ = _ := by rw [hblock, hblock, hblock, hblock]

/-- Spectral decomposition of any `2 × 2` Hermitian matrix `H` into ordered real eigenvalues
`μ₂ ≤ μ₁` and orthonormal eigenvectors `u₁, u₂`. -/
theorem exists_qubit_spectral_decomp {H : Matrix Bool Bool ℂ} (hH : H.IsHermitian) :
    ∃ (μ₁ μ₂ : ℝ) (u₁ u₂ : EuclideanSpace ℂ Bool),
      μ₂ ≤ μ₁ ∧ ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ inner ℂ u₁ u₂ = 0 ∧
        H = (μ₁ : ℂ) • Cslib.Quantum.pureState u₁ + (μ₂ : ℂ) • Cslib.Quantum.pureState u₂ := by
  let e := hH.eigenvectorBasis
  let μ := hH.eigenvalues
  have he0 : ‖e false‖ = 1 := e.orthonormal.1 false
  have he1 : ‖e true‖ = 1 := e.orthonormal.1 true
  have ho : inner ℂ (e false) (e true) = 0 := e.orthonormal.2 (by decide)
  have hdecomp : H = (μ false : ℂ) • Cslib.Quantum.pureState (e false) +
      (μ true : ℂ) • Cslib.Quantum.pureState (e true) := by
    have h00 : star (e false).ofLp ⬝ᵥ (H *ᵥ (e false).ofLp) = (μ false : ℂ) := by
      rw [hH.mulVec_eigenvectorBasis false, dotProduct_smul, ← inner_eq_star_dotProduct,
        inner_self_eq_norm_sq_to_K, he0]
      simp [μ]
    have h11 : star (e true).ofLp ⬝ᵥ (H *ᵥ (e true).ofLp) = (μ true : ℂ) := by
      rw [hH.mulVec_eigenvectorBasis true, dotProduct_smul, ← inner_eq_star_dotProduct,
        inner_self_eq_norm_sq_to_K, he1]
      simp [μ]
    have h01 : star (e false).ofLp ⬝ᵥ (H *ᵥ (e true).ofLp) = 0 := by
      rw [hH.mulVec_eigenvectorBasis true, dotProduct_smul, ← inner_eq_star_dotProduct, ho]
      simp
    have h10 : star (e true).ofLp ⬝ᵥ (H *ᵥ (e false).ofLp) = 0 := by
      have ho' : inner ℂ (e true) (e false) = 0 := by rw [← inner_conj_symm, ho, map_zero]
      rw [hH.mulVec_eigenvectorBasis false, dotProduct_smul, ← inner_eq_star_dotProduct, ho']
      simp
    have hexp := qubit_matrix_expand he0 he1 ho H
    rw [h00, h01, h10, h11, zero_smul, zero_smul, add_zero, add_zero,
      ketBra_self, ketBra_self] at hexp
    exact hexp
  by_cases hle : μ true ≤ μ false
  · exact ⟨μ false, μ true, e false, e true, hle, he0, he1, ho, hdecomp⟩
  · have hle' : μ false ≤ μ true := le_of_not_ge hle
    have ho' : inner ℂ (e true) (e false) = 0 := by rw [← inner_conj_symm, ho, map_zero]
    exact ⟨μ true, μ false, e true, e false, hle', he1, he0, ho', by rw [hdecomp, add_comm]⟩

/-- The spectral norm (`ℓ²` operator norm) of a `2 × 2` Hermitian matrix decomposed in an ONB is
the maximum absolute eigenvalue. -/
theorem opNorm_qubit_hermitian_decomp {u₁ u₂ : EuclideanSpace ℂ Bool}
    (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1) (ho : inner ℂ u₁ u₂ = 0)
    (α β : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)
      ((α : ℂ) • Cslib.Quantum.pureState u₁ + (β : ℂ) • Cslib.Quantum.pureState u₂)‖ =
      max |α| |β| := by
  let H : Matrix Bool Bool ℂ :=
    (α : ℂ) • Cslib.Quantum.pureState u₁ + (β : ℂ) • Cslib.Quantum.pureState u₂
  let T := Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) H
  have hact (x : EuclideanSpace ℂ Bool) :
      T x = ((α : ℂ) * inner ℂ u₁ x) • u₁ + ((β : ℂ) * inner ℂ u₂ x) • u₂ := by
    ext i
    simp only [T, Matrix.ofLp_toEuclideanCLM, H, Matrix.add_mulVec, Matrix.smul_mulVec,
      ← ketBra_self, ketBra_mulVec, Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  have hnorm_Tx (x : EuclideanSpace ℂ Bool) :
      ‖T x‖ ^ 2 = |α| ^ 2 * ‖inner ℂ u₁ x‖ ^ 2 + |β| ^ 2 * ‖inner ℂ u₂ x‖ ^ 2 := by
    rw [qubit_parseval h₁ h₂ ho (T x)]
    have h11 : inner ℂ u₁ u₁ = 1 := by rw [inner_self_eq_norm_sq_to_K, h₁]; norm_num
    have h22 : inner ℂ u₂ u₂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h₂]; norm_num
    have ho' : inner ℂ u₂ u₁ = 0 := by rw [← inner_conj_symm, ho, map_zero]
    rw [hact x]
    simp only [inner_add_right, inner_smul_right, h11, h22, ho, ho', mul_one, mul_zero,
      add_zero, zero_add, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  refine le_antisymm ?_ ?_
  · refine T.opNorm_le_bound (le_trans (abs_nonneg α) (le_max_left _ _)) fun x ↦ ?_
    have hsq : ‖T x‖ ^ 2 ≤ (max |α| |β| * ‖x‖) ^ 2 := by
      rw [hnorm_Tx, mul_pow, qubit_parseval h₁ h₂ ho x, mul_add]
      have hα : |α| ^ 2 ≤ (max |α| |β|) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg α, le_max_left |α| |β|]) (le_max_left _ _)
      have hβ : |β| ^ 2 ≤ (max |α| |β|) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg β, le_max_right |α| |β|]) (le_max_right _ _)
      nlinarith [sq_nonneg ‖inner ℂ u₁ x‖, sq_nonneg ‖inner ℂ u₂ x‖]
    have hrhs : 0 ≤ max |α| |β| * ‖x‖ :=
      mul_nonneg (le_trans (abs_nonneg α) (le_max_left _ _)) (norm_nonneg x)
    nlinarith [norm_nonneg (T x)]
  · refine max_le ?_ ?_
    · have h1 := T.le_opNorm u₁
      have hT1 : ‖T u₁‖ = |α| := by
        have hsq := hnorm_Tx u₁
        have h11 : inner ℂ u₁ u₁ = 1 := by rw [inner_self_eq_norm_sq_to_K, h₁]; norm_num
        have ho' : inner ℂ u₂ u₁ = 0 := by rw [← inner_conj_symm, ho, map_zero]
        rw [h11, ho'] at hsq
        simp only [norm_one, one_pow, mul_one, norm_zero, zero_pow two_ne_zero, mul_zero,
          add_zero] at hsq
        nlinarith [norm_nonneg (T u₁), abs_nonneg α]
      rw [hT1, h₁, mul_one] at h1
      exact h1
    · have h2 := T.le_opNorm u₂
      have hT2 : ‖T u₂‖ = |β| := by
        have hsq := hnorm_Tx u₂
        have h22 : inner ℂ u₂ u₂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h₂]; norm_num
        rw [ho, h22] at hsq
        simp only [norm_one, one_pow, mul_one, norm_zero, zero_pow two_ne_zero, mul_zero,
          zero_add] at hsq
        nlinarith [norm_nonneg (T u₂), abs_nonneg β]
      rw [hT2, h₂, mul_one] at h2
      exact h2

end QubitSpectral

/-! ### Lemma 7 (`lemma:double_channel_purity`, `main.tex:945-954`) -/

section DoubleChannelPurity

/-- **Lemma 7** (`lemma:double_channel_purity`, `main.tex:945-954`): Given a qubit channel `Λ`,
if `Λ (Λ (|ψ⟩⟨ψ|)) = |φ⟩⟨φ|` for unit vectors `ψ, φ ∈ ℂ²`, then `Λ (|ψ⟩⟨ψ|)` is a pure state. -/
theorem double_channel_purity (Λ : QuantumChannel Bool)
    {ψ φ : EuclideanSpace ℂ Bool} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (hdouble : Λ (Λ (Cslib.Quantum.pureState ψ)) = Cslib.Quantum.pureState φ) :
    ∃ θ : EuclideanSpace ℂ Bool, ‖θ‖ = 1 ∧ Λ (Cslib.Quantum.pureState ψ) =
      Cslib.Quantum.pureState θ := by
  have hσ_dm : Cslib.Quantum.IsDensityMatrix (Λ (Cslib.Quantum.pureState ψ)) :=
    Λ.map_isDensityMatrix (Cslib.Quantum.isDensityMatrix_pureState hψ)
  obtain ⟨l₁, l₂, θ, θp, hle, hθ, hθp, hθo, hdecomp⟩ :=
    exists_qubit_spectral_decomp hσ_dm.posSemidef.isHermitian
  have htr_sum : l₁ + l₂ = 1 := by
    have htr := congrArg (fun M : Matrix Bool Bool ℂ ↦ M.trace.re) hdecomp
    rw [hσ_dm.trace_eq_one, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      (Cslib.Quantum.isDensityMatrix_pureState hθ).trace_eq_one,
      (Cslib.Quantum.isDensityMatrix_pureState hθp).trace_eq_one] at htr
    simp only [Complex.one_re, Complex.add_re, smul_eq_mul, mul_one, Complex.ofReal_re] at htr
    linarith
  have hl₁_nn : 0 ≤ l₁ := by
    have h := (Complex.nonneg_iff.mp (hσ_dm.posSemidef.dotProduct_mulVec_nonneg θ.ofLp)).1
    rw [← trace_pureState_mul, hdecomp, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      trace_pureState_mul_pureState, trace_pureState_mul_pureState,
      inner_self_eq_norm_sq_to_K, hθ, hθo] at h
    simpa using h
  have hl₂_nn : 0 ≤ l₂ := by
    have h := (Complex.nonneg_iff.mp (hσ_dm.posSemidef.dotProduct_mulVec_nonneg θp.ofLp)).1
    have hθo' : inner ℂ θp θ = 0 := by rw [← inner_conj_symm, hθo, map_zero]
    rw [← trace_pureState_mul, hdecomp, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      trace_pureState_mul_pureState, trace_pureState_mul_pureState,
      inner_self_eq_norm_sq_to_K, hθp, hθo'] at h
    simpa using h
  by_cases hl₂0 : l₂ = 0
  · refine ⟨θ, hθ, ?_⟩
    have hl₁1 : l₁ = 1 := by linarith
    rw [hdecomp, hl₁1, hl₂0]
    simp
  · have hl₂_pos : 0 < l₂ := lt_of_le_of_ne hl₂_nn (Ne.symm hl₂0)
    have hl₁_pos : 0 < l₁ := lt_of_lt_of_le hl₂_pos hle
    have happly :
        (l₁ : ℂ) • Λ (Cslib.Quantum.pureState θ) +
          (l₂ : ℂ) • Λ (Cslib.Quantum.pureState θp) = Cslib.Quantum.pureState φ := by
      rw [← map_smul, ← map_smul, ← map_add, ← hdecomp, hdouble]
    obtain ⟨φp, hφp, hφo⟩ := exists_orth_unit φ hφ
    have hφ_comp := pureState_add_orth_eq_one hφ hφp hφo
    have hpair_zero (u : EuclideanSpace ℂ Bool) (hu : ‖u‖ = 1)
        (h0 : (Λ (Cslib.Quantum.pureState u) * Cslib.Quantum.pureState φp).trace.re = 0) :
        Λ (Cslib.Quantum.pureState u) = Cslib.Quantum.pureState φ := by
      have hdm := Λ.map_isDensityMatrix (Cslib.Quantum.isDensityMatrix_pureState hu)
      refine densityMatrix_eq_pureState_of_trace_eq_one hdm hφ ?_
      have hsum :
          (Λ (Cslib.Quantum.pureState u) * Cslib.Quantum.pureState φ).trace.re +
            (Λ (Cslib.Quantum.pureState u) * Cslib.Quantum.pureState φp).trace.re = 1 := by
        rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add, hφ_comp, Matrix.mul_one,
          hdm.trace_eq_one, Complex.one_re]
      linarith
    have hsum_orth :
        l₁ * (Λ (Cslib.Quantum.pureState θ) * Cslib.Quantum.pureState φp).trace.re +
          l₂ * (Λ (Cslib.Quantum.pureState θp) * Cslib.Quantum.pureState φp).trace.re = 0 := by
      have htr := congrArg
        (fun M : Matrix Bool Bool ℂ ↦ (M * Cslib.Quantum.pureState φp).trace.re) happly
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul, trace_pureState_mul_pureState, hφo] at htr
      simp only [Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul, norm_zero,
        zero_pow two_ne_zero, Complex.ofReal_zero, Complex.zero_re] at htr
      exact htr
    have ht1_nn : 0 ≤ (Λ (Cslib.Quantum.pureState θ) * Cslib.Quantum.pureState φp).trace.re :=
      (Complex.nonneg_iff.mp
        ((Λ.map_posSemidef (Cslib.Quantum.posSemidef_pureState θ)).trace_mul_nonneg
          (Cslib.Quantum.posSemidef_pureState φp))).1
    have ht2_nn : 0 ≤ (Λ (Cslib.Quantum.pureState θp) * Cslib.Quantum.pureState φp).trace.re :=
      (Complex.nonneg_iff.mp
        ((Λ.map_posSemidef (Cslib.Quantum.posSemidef_pureState θp)).trace_mul_nonneg
          (Cslib.Quantum.posSemidef_pureState φp))).1
    have ht1_zero : (Λ (Cslib.Quantum.pureState θ) * Cslib.Quantum.pureState φp).trace.re = 0 := by
      nlinarith
    have ht2_zero : (Λ (Cslib.Quantum.pureState θp) * Cslib.Quantum.pureState φp).trace.re = 0 := by
      nlinarith
    have hΛ1 : Λ (1 : Matrix Bool Bool ℂ) = (2 : ℂ) • Cslib.Quantum.pureState φ := by
      rw [← pureState_add_orth_eq_one hθ hθp hθo, map_add, hpair_zero θ hθ ht1_zero,
        hpair_zero θp hθp ht2_zero, two_smul]
    obtain ⟨ψp, hψp, hψo⟩ := exists_orth_unit ψ hψ
    have hsum_ψ : Λ (Cslib.Quantum.pureState ψ) + Λ (Cslib.Quantum.pureState ψp) =
        (2 : ℂ) • Cslib.Quantum.pureState φ := by
      rw [← map_add, pureState_add_orth_eq_one hψ hψp hψo, hΛ1]
    have htr_ψ :
        (Λ (Cslib.Quantum.pureState ψ) * Cslib.Quantum.pureState φp).trace.re +
          (Λ (Cslib.Quantum.pureState ψp) * Cslib.Quantum.pureState φp).trace.re = 0 := by
      have h := congrArg
        (fun M : Matrix Bool Bool ℂ ↦ (M * Cslib.Quantum.pureState φp).trace.re) hsum_ψ
      rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul,
        trace_pureState_mul_pureState, hφo] at h
      simp only [Complex.add_re, smul_eq_mul, norm_zero, zero_pow two_ne_zero,
        Complex.ofReal_zero, mul_zero, Complex.zero_re] at h
      exact h
    have hψ1_nn : 0 ≤ (Λ (Cslib.Quantum.pureState ψ) * Cslib.Quantum.pureState φp).trace.re :=
      (Complex.nonneg_iff.mp
        ((Λ.map_posSemidef (Cslib.Quantum.posSemidef_pureState ψ)).trace_mul_nonneg
          (Cslib.Quantum.posSemidef_pureState φp))).1
    have hψ2_nn : 0 ≤ (Λ (Cslib.Quantum.pureState ψp) * Cslib.Quantum.pureState φp).trace.re :=
      (Complex.nonneg_iff.mp
        ((Λ.map_posSemidef (Cslib.Quantum.posSemidef_pureState ψp)).trace_mul_nonneg
          (Cslib.Quantum.posSemidef_pureState φp))).1
    exact ⟨φ, hφ, hpair_zero ψ hψ (by linarith)⟩

end DoubleChannelPurity

/-! ### Lemma 8 (`app:lemma_unitarity`, `main.tex:956-976`) -/

section UnitarityLemma

/-- **Lemma 8** (`app:lemma_unitarity`, `main.tex:956-976`): A qubit channel `Λ` mapping an ONB
`{ψ, ψ⊥}` to an ONB `{φ, φ⊥}` and mapping some unit vector `χ` with `0 < |⟨χ | ψ⟩| < 1` to a pure
state is a unitary channel. -/
theorem unitarity_of_maps_onb_and_pure (Λ : QuantumChannel Bool)
    {ψ ψp φ φp χ θ : EuclideanSpace ℂ Bool}
    (hψ : ‖ψ‖ = 1) (hψp : ‖ψp‖ = 1) (hψo : inner ℂ ψ ψp = 0)
    (hφ : ‖φ‖ = 1) (hφp : ‖φp‖ = 1) (hφo : inner ℂ φ φp = 0)
    (hχ : ‖χ‖ = 1) (hθ : ‖θ‖ = 1)
    (h0 : 0 < ‖inner ℂ χ ψ‖) (h1 : ‖inner ℂ χ ψ‖ < 1)
    (hm1 : Λ (Cslib.Quantum.pureState ψ) = Cslib.Quantum.pureState φ)
    (hm2 : Λ (Cslib.Quantum.pureState ψp) = Cslib.Quantum.pureState φp)
    (hm3 : Λ (Cslib.Quantum.pureState χ) = Cslib.Quantum.pureState θ) :
    ∃ (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ),
      Λ = QuantumChannel.ofUnitary U hU := by
  -- Step 1: Apply complete positivity to `[[|ψ⟩⟨ψ|, |ψ⟩⟨ψ⊥|], [|ψ⊥⟩⟨ψ|, |ψ⊥⟩⟨ψ⊥|]] ≥ 0`.
  let v : Bool × Fin 2 → ℂ := fun p ↦ if p.2 = 0 then ψ.ofLp p.1 else ψp.ofLp p.1
  let M : Matrix (Bool × Fin 2) (Bool × Fin 2) ℂ := Matrix.vecMulVec v (star v)
  have hM : M.PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
  have hcp := Λ.completelyPositive 2 M hM
  let A : Matrix Bool Bool ℂ := Λ (ketBra ψ ψp)
  have hblock_psd :
      (Matrix.fromBlocks (Cslib.Quantum.pureState φ) A Aᴴ
        (Cslib.Quantum.pureState φp)).PosSemidef := by
    let e : Bool ⊕ Bool → Bool × Fin 2 := Sum.elim (fun i ↦ (i, 0)) (fun i ↦ (i, 1))
    have hsub := hcp.submatrix e
    convert hsub using 1
    ext x y
    have h00 : (Matrix.of fun i j : Bool ↦ M (i, 0) (j, 0)) = Cslib.Quantum.pureState ψ := by
      ext i j; simp [M, v, Matrix.vecMulVec_apply, Cslib.Quantum.pureState_apply]
    have h01 : (Matrix.of fun i j : Bool ↦ M (i, 0) (j, 1)) = ketBra ψ ψp := by
      ext i j; simp [M, v, Matrix.vecMulVec_apply, ketBra_apply]
    have h10 : (Matrix.of fun i j : Bool ↦ M (i, 1) (j, 0)) = (ketBra ψ ψp)ᴴ := by
      ext i j
      simp [M, v, Matrix.vecMulVec_apply, ketBra_apply, Matrix.conjTranspose_apply, mul_comm]
    have h11 : (Matrix.of fun i j : Bool ↦ M (i, 1) (j, 1)) = Cslib.Quantum.pureState ψp := by
      ext i j; simp [M, v, Matrix.vecMulVec_apply, Cslib.Quantum.pureState_apply]
    cases x <;> cases y
    · simp [e, h00, hm1]
    · simp [e, h01, A]
    · simp [e, h10, A, Λ.map_conjTranspose]
    · simp [e, h11, hm2]
  -- Step 2: Use Lemma 6 (`horn_block_posSemidef_ineq`) to show `Λ(|ψ⟩⟨ψ⊥|) = z |φ⟩⟨φ⊥|`.
  have hφo' : inner ℂ φp φ = 0 := by rw [← inner_conj_symm, hφo, map_zero]
  have hφ11 : star φ.ofLp ⬝ᵥ (Cslib.Quantum.pureState φ *ᵥ φ.ofLp) = 1 := by
    rw [← trace_pureState_mul, trace_pureState_mul_pureState, inner_self_eq_norm_sq_to_K, hφ]
    simp
  have hφp_orth : star φp.ofLp ⬝ᵥ (Cslib.Quantum.pureState φ *ᵥ φp.ofLp) = 0 := by
    rw [← trace_pureState_mul, trace_pureState_mul_pureState, hφo']
    simp
  have hφ_orth : star φ.ofLp ⬝ᵥ (Cslib.Quantum.pureState φp *ᵥ φ.ofLp) = 0 := by
    rw [← trace_pureState_mul, trace_pureState_mul_pureState, hφo]
    simp
  have hA00 : star φ.ofLp ⬝ᵥ (A *ᵥ φ.ofLp) = 0 := by
    have h := horn_block_posSemidef_ineq hblock_psd φ.ofLp φ.ofLp
    rw [hφ_orth, Complex.zero_re, mul_zero] at h
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (star φ.ofLp ⬝ᵥ (A *ᵥ φ.ofLp))])
  have hA10 : star φp.ofLp ⬝ᵥ (A *ᵥ φ.ofLp) = 0 := by
    have h := horn_block_posSemidef_ineq hblock_psd φp.ofLp φ.ofLp
    rw [hφp_orth, Complex.zero_re, zero_mul] at h
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (star φp.ofLp ⬝ᵥ (A *ᵥ φ.ofLp))])
  have hA11 : star φp.ofLp ⬝ᵥ (A *ᵥ φp.ofLp) = 0 := by
    have h := horn_block_posSemidef_ineq hblock_psd φp.ofLp φp.ofLp
    rw [hφp_orth, Complex.zero_re, zero_mul] at h
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (star φp.ofLp ⬝ᵥ (A *ᵥ φp.ofLp))])
  let z : ℂ := star φ.ofLp ⬝ᵥ (A *ᵥ φp.ofLp)
  have hA_eq : A = z • ketBra φ φp := by
    have hexp := qubit_matrix_expand hφ hφp hφo A
    rw [hA00, hA10, hA11] at hexp
    simpa [z] using hexp
  have hAdag_eq : Λ (ketBra ψp ψ) = star z • ketBra φp φ := by
    rw [← ketBra_conjTranspose ψ ψp, Λ.map_conjTranspose]
    change Aᴴ = _
    rw [hA_eq, Matrix.conjTranspose_smul, ketBra_conjTranspose]
  -- Step 3: Expand `Λ(|χ⟩⟨χ|)` and use purity `Tr((Λ(|χ⟩⟨χ|))²) = 1` to obtain `‖z‖ = 1`.
  let c₀ : ℂ := inner ℂ ψ χ
  let c₁ : ℂ := inner ℂ ψp χ
  have hχ_exp : χ = c₀ • ψ + c₁ • ψp := qubit_vector_expand hψ hψp hψo χ
  have hcsq : ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 = 1 := by
    have hp := qubit_parseval hψ hψp hψo χ
    rw [hχ, one_pow] at hp
    exact hp.symm
  have hc0_norm : ‖c₀‖ = ‖inner ℂ χ ψ‖ := by
    rw [← inner_conj_symm χ ψ, Complex.norm_conj]
  have hc0_pos : 0 < ‖c₀‖ ^ 2 := by rw [hc0_norm]; positivity
  have hc1_pos : 0 < ‖c₁‖ ^ 2 := by
    have hc0_lt : ‖c₀‖ ^ 2 < 1 := by rw [hc0_norm]; nlinarith [norm_nonneg (inner ℂ χ ψ)]
    linarith
  have hχ_proj :
      Cslib.Quantum.pureState χ =
        ((‖c₀‖ ^ 2 : ℝ) : ℂ) • Cslib.Quantum.pureState ψ +
        ((‖c₁‖ ^ 2 : ℝ) : ℂ) • Cslib.Quantum.pureState ψp +
        (c₀ * star c₁) • ketBra ψ ψp +
        (c₁ * star c₀) • ketBra ψp ψ := by
    rw [← ketBra_self, hχ_exp, ketBra_add_left, ketBra_add_right, ketBra_add_right,
      ketBra_smul_left, ketBra_smul_left, ketBra_smul_left, ketBra_smul_left,
      ketBra_smul_right, ketBra_smul_right, ketBra_smul_right, ketBra_smul_right,
      smul_smul, smul_smul, smul_smul, smul_smul, ketBra_self, ketBra_self]
    have hc00 : c₀ * star c₀ = ((‖c₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj']; norm_cast
    have hc11 : c₁ * star c₁ = ((‖c₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj']; norm_cast
    rw [hc00, hc11]
    abel
  let σ : Matrix Bool Bool ℂ := Λ (Cslib.Quantum.pureState χ)
  have hσ_eq :
      σ = ((‖c₀‖ ^ 2 : ℝ) : ℂ) • ketBra φ φ +
          ((‖c₁‖ ^ 2 : ℝ) : ℂ) • ketBra φp φp +
          (c₀ * star c₁ * z) • ketBra φ φp +
          (c₁ * star c₀ * star z) • ketBra φp φ := by
    change Λ (Cslib.Quantum.pureState χ) = _
    rw [hχ_proj, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      hm1, hm2, show Λ (ketBra ψ ψp) = z • ketBra φ φp from hA_eq, hAdag_eq,
      smul_smul, smul_smul, ketBra_self, ketBra_self]
  have hpurity1 : (σ * σ).trace = 1 := by
    change (Λ (Cslib.Quantum.pureState χ) * Λ (Cslib.Quantum.pureState χ)).trace = 1
    rw [hm3, Cslib.Quantum.pureState_mul_self_of_norm_eq_one θ hθ,
      (Cslib.Quantum.isDensityMatrix_pureState hθ).trace_eq_one]
  have h11 : inner ℂ φ φ = 1 := by rw [inner_self_eq_norm_sq_to_K, hφ]; norm_num
  have h22 : inner ℂ φp φp = 1 := by rw [inner_self_eq_norm_sq_to_K, hφp]; norm_num
  have hpurity2 : (σ * σ).trace.re =
      (‖c₀‖ ^ 2) ^ 2 + (‖c₁‖ ^ 2) ^ 2 + 2 * ‖c₀‖ ^ 2 * ‖c₁‖ ^ 2 * ‖z‖ ^ 2 := by
    have htr_prod (a b c d : EuclideanSpace ℂ Bool) :
        (ketBra a b * ketBra c d).trace = inner ℂ b c * inner ℂ d a := by
      rw [ketBra_mul_ketBra, Matrix.trace_smul, trace_ketBra, smul_eq_mul]
    rw [hσ_eq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htr_prod, h11, h22, hφo, hφo',
      mul_one, mul_zero, add_zero, zero_add]
    have hz_sq : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj']; norm_cast
    have hc0_sq : c₀ * star c₀ = ((‖c₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj']; norm_cast
    have hc1_sq : c₁ * star c₁ = ((‖c₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj']; norm_cast
    have hcross :
        (c₀ * star c₁ * z) * (c₁ * star c₀ * star z) =
          ((‖c₀‖ ^ 2 * ‖c₁‖ ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      calc
        (c₀ * star c₁ * z) * (c₁ * star c₀ * star z)
            = (c₀ * star c₀) * (c₁ * star c₁) * (z * star z) := by ring
        _ = _ := by rw [hc0_sq, hc1_sq, hz_sq]; push_cast; rfl
    have hcross' :
        (c₁ * star c₀ * star z) * (c₀ * star c₁ * z) =
          ((‖c₀‖ ^ 2 * ‖c₁‖ ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, hcross]
    rw [hcross, hcross']
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    ring
  have hz_norm : ‖z‖ = 1 := by
    have hre1 : (σ * σ).trace.re = 1 := by rw [hpurity1, Complex.one_re]
    rw [hpurity2] at hre1
    have hprod_pos : 0 < 2 * ‖c₀‖ ^ 2 * ‖c₁‖ ^ 2 := by positivity
    have hfact : 2 * ‖c₀‖ ^ 2 * ‖c₁‖ ^ 2 * (1 - ‖z‖ ^ 2) = 0 := by nlinarith [hcsq]
    have hsq : ‖z‖ ^ 2 = 1 := by nlinarith
    nlinarith [norm_nonneg z]
  -- Step 4: Construct the unitary `U = |φ⟩⟨ψ| + z* |φ⊥⟩⟨ψ⊥|` and verify `Λ = ofUnitary U`.
  let U : Matrix Bool Bool ℂ := ketBra φ ψ + star z • ketBra φp ψp
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hz_norm]; norm_num
  have hU_mem : U ∈ Matrix.unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hψ11 : inner ℂ ψ ψ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; norm_num
    have hψ22 : inner ℂ ψp ψp = 1 := by rw [inner_self_eq_norm_sq_to_K, hψp]; norm_num
    have hψo' : inner ℂ ψp ψ = 0 := by rw [← inner_conj_symm, hψo, map_zero]
    simp only [U, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, ketBra_conjTranspose,
      star_star, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      ketBra_mul_ketBra, hψ11, hψ22, hψo, hψo', zero_smul, smul_zero, one_smul, add_zero,
      zero_add, smul_smul, hzz, ketBra_self]
    exact pureState_add_orth_eq_one hφ hφp hφo
  refine ⟨U, hU_mem, ?_⟩
  have hψ11 : inner ℂ ψ ψ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; norm_num
  have hψ22 : inner ℂ ψp ψp = 1 := by rw [inner_self_eq_norm_sq_to_K, hψp]; norm_num
  have hψo' : inner ℂ ψp ψ = 0 := by rw [← inner_conj_symm, hψo, map_zero]
  have hUdag : Uᴴ = ketBra ψ φ + z • ketBra ψp φp := by
    simp [U, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, ketBra_conjTranspose]
  have h00 : U * ketBra ψ ψ * Uᴴ = Λ (ketBra ψ ψ) := by
    rw [hUdag]
    conv_rhs => rw [ketBra_self, hm1, ← ketBra_self]
    simp only [U, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      ketBra_mul_ketBra, hψ11, hψo, hψo', zero_smul, smul_zero, one_smul, add_zero]
  have h01 : U * ketBra ψ ψp * Uᴴ = Λ (ketBra ψ ψp) := by
    rw [hUdag]
    simp only [U, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      ketBra_mul_ketBra, hψ11, hψ22, hψo', zero_smul, smul_zero, one_smul, add_zero, zero_add]
    exact hA_eq.symm
  have h10 : U * ketBra ψp ψ * Uᴴ = Λ (ketBra ψp ψ) := by
    rw [hUdag]
    simp only [U, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      ketBra_mul_ketBra, hψ11, hψ22, hψo, zero_smul, smul_zero, one_smul, add_zero, zero_add]
    exact hAdag_eq.symm
  have h11' : U * ketBra ψp ψp * Uᴴ = Λ (ketBra ψp ψp) := by
    rw [hUdag]
    conv_rhs => rw [ketBra_self, hm2, ← ketBra_self]
    simp only [U, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      ketBra_mul_ketBra, hψ22, hψo, hψo', zero_smul, smul_zero, one_smul, zero_add,
      smul_smul, hzz]
  refine QuantumChannel.ext (LinearMap.ext fun X ↦ ?_)
  change Λ X = QuantumChannel.ofUnitary U hU_mem X
  rw [QuantumChannel.ofUnitary_apply]
  conv_lhs => rw [qubit_matrix_expand hψ hψp hψo X]
  conv_rhs => rw [qubit_matrix_expand hψ hψp hψo X]
  simp only [map_add, map_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    h00, h01, h10, h11']

end UnitarityLemma

end Papers.arxiv_2401_17006
