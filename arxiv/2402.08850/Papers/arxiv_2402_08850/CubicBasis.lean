module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard de Mathan, "Simultaneous
   Diophantine approximation with a divisibility condition", arXiv:2402.08850,
   https://arxiv.org/abs/2402.08850, DOI: https://doi.org/10.5802/jtnb.1303. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Papers.arxiv_2402_08850.Conditions

import Mathlib.NumberTheory.NumberField.Units.Regulator
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.NumberTheory.NumberField.Units.PrimeDegree

/-!
# Cubic Number Field Bases, Embeddings, and Unit Extraction

This module formalizes the algebraic number-theoretic foundations for cubic number fields from
Bernard de Mathan, *Simultaneous Diophantine approximation with a divisibility condition*
(`arXiv:2402.08850`, `main.tex`, Section 1 and Section 3):

1. **Cubic `ℚ`-bases, trace-dual bases, and trace-zero multipliers**: construction of the
   `ℚ`-basis `(1, α, β)` of a cubic field `E` from `ℚ`-linear independence, its dual basis under
   `Algebra.traceForm ℚ E`, and a positive real-embedded algebraic integer multiplier `γ ∈ 𝓞 E`
   with `γ α, γ β ∈ 𝓞 E`, `Tr_{E/ℚ}(γ) = Tr_{E/ℚ}(γ α) = 0`, and `Tr_{E/ℚ}(γ β) ≠ 0`.
2. **Simultaneous bad approximability**: proof that `(α, β)` satisfies `(Bad2)` under any real
   embedding `E →+* ℝ` whenever `(1, α, β)` is `ℚ`-linearly independent in a cubic field `E`.
3. **Infinite-place dichotomy and unit extraction**: signature classification of cubic fields
   with a real embedding into the unique-real-place case (`r₁ = 1, r₂ = 1`, unit rank `1`) and
   the totally real case (`r₁ = 3, r₂ = 0`, unit rank `2`), together with normalized unit and
   conjugate-embedding packages for both regimes.

## Main declarations

- **Cubic basis, trace dual, and trace-zero multiplier**:
  - `cubicBasisOfLinearIndependent`, `cubicBasisOfLinearIndependent_def`,
    `coe_cubicBasisOfLinearIndependent`, `cubicBasisOfLinearIndependent_zero`,
    `cubicBasisOfLinearIndependent_one`, and `cubicBasisOfLinearIndependent_two`.
  - `cubicTraceDualBasis`, `cubicTraceDualBasis_def`, `trace_cubicTraceDualBasis_mul`, and
    `exists_dualBasis_traceForm`.
  - `exists_cubic_trace_zero_multiplier`.
- **Simultaneous bad approximability of a cubic basis**:
  - `isSimultaneouslyBadlyApproximable_of_cubic_basis`.
- **Cubic embeddings and unit extraction**:
  - `cubic_nrRealPlaces_one_or_three`.
  - `exists_uniqueReal_cubic_unit_and_embedding`.
  - `exists_totallyReal_cubic_units_and_embeddings`.

## Source correspondence

- `main.tex`, Section 1 (lines 154–160) and Section 3
  (lines 326–383): trace-zero algebraic integer multiplier `(3.4)` (lines 326–330), simultaneous
  bad approximability `(Bad2)` of cubic bases (line 360), unique-real-embedding unit and complex
  conjugate setup (lines 333, 352–353), and totally real rank-`2` unit and regulator setup
  (lines 333, 367–373).

## Formalization Notes

None.
-/

public section

open Module NumberField NumberField.ComplexEmbedding NumberField.InfinitePlace NumberField.Units
open scoped nonZeroDivisors NumberField

namespace Papers.arxiv_2402_08850

/-! ### 1. Cubic `ℚ`-bases, trace-dual bases, and trace-zero multipliers -/

section CubicBasis

variable {E : Type*} [Field E] [NumberField E]

/-- The `ℚ`-basis `![1, α, β]` of a cubic number field `E` constructed from a `ℚ`-linearly
independent triple `(1, α, β)`. -/
noncomputable def cubicBasisOfLinearIndependent (hdeg : Module.finrank ℚ E = 3) {α β : E}
    (hbasis : LinearIndependent ℚ ![1, α, β]) : Basis (Fin 3) ℚ E :=
  basisOfLinearIndependentOfCardEqFinrank' ![1, α, β] hbasis (by simp [hdeg])

/-- Definitional equality for `cubicBasisOfLinearIndependent`. -/
theorem cubicBasisOfLinearIndependent_def (hdeg : Module.finrank ℚ E = 3) {α β : E}
    (hbasis : LinearIndependent ℚ ![1, α, β]) :
    cubicBasisOfLinearIndependent hdeg hbasis =
      basisOfLinearIndependentOfCardEqFinrank' ![1, α, β] hbasis (by simp [hdeg]) := by
  rfl

/-- Underlying function of `cubicBasisOfLinearIndependent`. -/
@[simp, grind =]
theorem coe_cubicBasisOfLinearIndependent (hdeg : Module.finrank ℚ E = 3) {α β : E}
    (hbasis : LinearIndependent ℚ ![1, α, β]) :
    ⇑(cubicBasisOfLinearIndependent hdeg hbasis) = ![1, α, β] := by
  simp [cubicBasisOfLinearIndependent_def]

/-- Zeroth vector `b 0 = 1` of `cubicBasisOfLinearIndependent`. -/
theorem cubicBasisOfLinearIndependent_zero (hdeg : Module.finrank ℚ E = 3) {α β : E}
    (hbasis : LinearIndependent ℚ ![1, α, β]) :
    cubicBasisOfLinearIndependent hdeg hbasis 0 = 1 := by
  simp

/-- First vector `b 1 = α` of `cubicBasisOfLinearIndependent`. -/
theorem cubicBasisOfLinearIndependent_one (hdeg : Module.finrank ℚ E = 3) {α β : E}
    (hbasis : LinearIndependent ℚ ![1, α, β]) :
    cubicBasisOfLinearIndependent hdeg hbasis 1 = α := by
  simp

/-- Second vector `b 2 = β` of `cubicBasisOfLinearIndependent`. -/
theorem cubicBasisOfLinearIndependent_two (hdeg : Module.finrank ℚ E = 3) {α β : E}
    (hbasis : LinearIndependent ℚ ![1, α, β]) :
    cubicBasisOfLinearIndependent hdeg hbasis 2 = β := by
  simp

/-- Dual `ℚ`-basis of `![1, α, β]` with respect to the nondegenerate bilinear trace form
`Algebra.traceForm ℚ E`. -/
noncomputable def cubicTraceDualBasis (hdeg : Module.finrank ℚ E = 3) {α β : E}
    (hbasis : LinearIndependent ℚ ![1, α, β]) : Basis (Fin 3) ℚ E :=
  (cubicBasisOfLinearIndependent hdeg hbasis).traceDual

/-- Definitional equality for `cubicTraceDualBasis`. -/
theorem cubicTraceDualBasis_def (hdeg : Module.finrank ℚ E = 3) {α β : E}
    (hbasis : LinearIndependent ℚ ![1, α, β]) :
    cubicTraceDualBasis hdeg hbasis = (cubicBasisOfLinearIndependent hdeg hbasis).traceDual := by
  rfl

/-- Trace biorthogonality of `cubicTraceDualBasis` against `![1, α, β]`. -/
@[simp, grind =]
theorem trace_cubicTraceDualBasis_mul (hdeg : Module.finrank ℚ E = 3) {α β : E}
    (hbasis : LinearIndependent ℚ ![1, α, β]) (i j : Fin 3) :
    Algebra.trace ℚ E (cubicTraceDualBasis hdeg hbasis i * ![1, α, β] j) =
      if i = j then 1 else 0 := by
  have h := (cubicBasisOfLinearIndependent hdeg hbasis).trace_traceDual_mul i j
  simpa [cubicTraceDualBasis_def, eq_comm] using h

/-- Existence of the dual family `w : Fin 3 → E` to `![1, α, β]` under the trace pairing
`(x, y) ↦ Tr_{E/ℚ}(x y)` on a cubic number field `E`. -/
theorem exists_dualBasis_traceForm (hdeg : Module.finrank ℚ E = 3) {α β : E}
    (hbasis : LinearIndependent ℚ ![1, α, β]) :
    ∃ w : Fin 3 → E, ∀ i j : Fin 3,
      Algebra.trace ℚ E (w i * ![1, α, β] j) = if i = j then 1 else 0 :=
  ⟨cubicTraceDualBasis hdeg hbasis, trace_cubicTraceDualBasis_mul hdeg hbasis⟩

/-- Every finite family `f : ι → E` in a number field admits a common positive natural multiplier
`Γ > 0` clearing all denominators into the ring of integers `𝓞 E`. -/
private lemma exists_pos_nat_mul_mem_ringOfIntegers {ι : Type*} [Finite ι] (f : ι → E) :
    ∃ Γ : ℕ, 0 < Γ ∧ ∀ i : ι, ∃ z : 𝓞 E, (z : E) = (Γ : E) * f i := by
  obtain ⟨⟨_, m, hm, rfl⟩, hb⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (Algebra.algebraMapSubmonoid (𝓞 E) ℤ⁰) f
  have hm_ne : m ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hm
  refine ⟨m.natAbs, Int.natAbs_pos.mpr hm_ne, fun i ↦ ?_⟩
  obtain ⟨y, hy⟩ := hb i
  have hy_eq : (y : E) = (m : E) * f i := by
    simpa [RingOfIntegers.coe_eq_algebraMap, Algebra.smul_def] using hy
  rcases Int.natAbs_eq m with hm_pos | hm_neg
  · refine ⟨y, ?_⟩
    have hm_cast : (m : E) = (m.natAbs : E) := by
      conv_lhs => rw [hm_pos]
      exact Int.cast_natCast _
    rw [hy_eq, hm_cast]
  · refine ⟨-y, ?_⟩
    have hm_cast : -(m : E) = (m.natAbs : E) := by
      conv_lhs => rw [hm_neg]
      simp
    calc
      ((-y : 𝓞 E) : E) = -(y : E) := by simp
      _ = -(m : E) * f i := by rw [hy_eq, neg_mul]
      _ = (m.natAbs : E) * f i := by rw [hm_cast]

end CubicBasis

section TraceZeroMultiplier

variable {E : Type*} [Field E] [NumberField E] [Algebra E ℝ]

/-- Given a `ℚ`-linearly independent triple `(1, α, β)` in a real-embedded cubic number field `E`,
there exist algebraic integers `γ, γα, γβ : 𝓞 E` with `0 < algebraMap E ℝ γ`, `γα = γ α`,
`γβ = γ β`, `Tr_{E/ℚ}(γ) = 0`, `Tr_{E/ℚ}(γα) = 0`, and `Tr_{E/ℚ}(γβ) ≠ 0`. -/
theorem exists_cubic_trace_zero_multiplier (hdeg : Module.finrank ℚ E = 3) {α β : E}
    (hbasis : LinearIndependent ℚ ![1, α, β]) :
    ∃ γ γα γβ : 𝓞 E,
      0 < algebraMap E ℝ (γ : E) ∧
      (γα : E) = (γ : E) * α ∧
      (γβ : E) = (γ : E) * β ∧
      Algebra.trace ℚ E (γ : E) = 0 ∧
      Algebra.trace ℚ E (γα : E) = 0 ∧
      Algebra.trace ℚ E (γβ : E) ≠ 0 := by
  let w₀ : E := cubicTraceDualBasis hdeg hbasis 2
  have htr0 : Algebra.trace ℚ E w₀ = 0 := by
    simpa [w₀] using trace_cubicTraceDualBasis_mul hdeg hbasis 2 0
  have htrα : Algebra.trace ℚ E (w₀ * α) = 0 := by
    simpa [w₀] using trace_cubicTraceDualBasis_mul hdeg hbasis 2 1
  have htrβ : Algebra.trace ℚ E (w₀ * β) = 1 := by
    simpa [w₀] using trace_cubicTraceDualBasis_mul hdeg hbasis 2 2
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    simp [h0] at htrβ
  obtain ⟨Γ, hΓ_pos, hz⟩ := exists_pos_nat_mul_mem_ringOfIntegers ![w₀, w₀ * α, w₀ * β]
  obtain ⟨z₀, hz₀⟩ := hz 0
  obtain ⟨z₁, hz₁⟩ := hz 1
  obtain ⟨z₂, hz₂⟩ := hz 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at hz₀ hz₁ hz₂
  have hΓQ_ne : (Γ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hΓ_pos.ne'
  have hz₀_ne : (z₀ : E) ≠ 0 := by
    rw [hz₀]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hΓ_pos.ne') hw₀_ne
  have hreal_ne : algebraMap E ℝ (z₀ : E) ≠ 0 :=
    (map_ne_zero_iff (algebraMap E ℝ) (algebraMap E ℝ).injective).mpr hz₀_ne
  have hz₀_smul : (z₀ : E) = (Γ : ℚ) • w₀ := by
    rw [hz₀, Rat.smul_def, Rat.cast_natCast]
  have hz₁_smul : (z₁ : E) = (Γ : ℚ) • (w₀ * α) := by
    rw [hz₁, Rat.smul_def, Rat.cast_natCast]
  have hz₂_smul : (z₂ : E) = (Γ : ℚ) • (w₀ * β) := by
    rw [hz₂, Rat.smul_def, Rat.cast_natCast]
  rcases lt_or_gt_of_ne hreal_ne with hneg | hpos
  · refine ⟨-z₀, -z₁, -z₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [RingOfIntegers.coe_eq_algebraMap] at hneg ⊢
      rw [map_neg, map_neg, Left.neg_pos_iff]
      exact hneg
    · simp only [RingOfIntegers.coe_eq_algebraMap] at hz₀ hz₁ ⊢
      rw [map_neg, map_neg, hz₀, hz₁]
      ring
    · simp only [RingOfIntegers.coe_eq_algebraMap] at hz₀ hz₂ ⊢
      rw [map_neg, map_neg, hz₀, hz₂]
      ring
    · rw [RingOfIntegers.coe_eq_algebraMap, map_neg, ← RingOfIntegers.coe_eq_algebraMap,
        hz₀_smul, map_neg, map_smul, htr0, smul_zero, neg_zero]
    · rw [RingOfIntegers.coe_eq_algebraMap, map_neg, ← RingOfIntegers.coe_eq_algebraMap,
        hz₁_smul, map_neg, map_smul, htrα, smul_zero, neg_zero]
    · rw [RingOfIntegers.coe_eq_algebraMap, map_neg, ← RingOfIntegers.coe_eq_algebraMap,
        hz₂_smul, map_neg, map_smul, htrβ, smul_eq_mul, mul_one, neg_ne_zero]
      exact hΓQ_ne
  · refine ⟨z₀, z₁, z₂, hpos, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hz₀, hz₁, mul_assoc]
    · rw [hz₀, hz₂, mul_assoc]
    · rw [hz₀_smul, map_smul, htr0, smul_zero]
    · rw [hz₁_smul, map_smul, htrα, smul_zero]
    · rw [hz₂_smul, map_smul, htrβ, smul_eq_mul, mul_one]
      exact hΓQ_ne

end TraceZeroMultiplier

/-! ### 2. Simultaneous bad approximability of a cubic basis -/

section CubicBadlyApproximable

variable {E : Type*} [Field E] [NumberField E]

/-- Enumeration of the three `ℚ`-embeddings `φ₀, φ₁, φ₂ : E →ₐ[ℚ] ℂ` of a real-embedded cubic
number field `E`, starting with the canonical real embedding `φ₀`. -/
private lemma exists_cubic_complexEmbeddings [Algebra E ℝ] (hdeg : Module.finrank ℚ E = 3) :
    let φ₀ : E →ₐ[ℚ] ℂ := (Complex.ofRealHom.comp (algebraMap E ℝ)).toRatAlgHom
    ∃ (φ₁ φ₂ : E →ₐ[ℚ] ℂ) (e : Fin 3 ≃ (E →ₐ[ℚ] ℂ)),
      e 0 = φ₀ ∧ e 1 = φ₁ ∧ e 2 = φ₂ ∧
      φ₀ ≠ φ₁ ∧ φ₀ ≠ φ₂ ∧ φ₁ ≠ φ₂ ∧
      (∀ x : E, (Algebra.trace ℚ E x : ℂ) = φ₀ x + φ₁ x + φ₂ x) ∧
      (∀ x : E, (Algebra.norm ℚ x : ℂ) = φ₀ x * φ₁ x * φ₂ x) := by
  classical
  intro φ₀
  have hcard3 : Fintype.card (E →ₐ[ℚ] ℂ) = 3 := by
    rw [AlgHom.card, hdeg]
  have hcard2 : Fintype.card {φ : E →ₐ[ℚ] ℂ // φ ≠ φ₀} = 2 := by
    simp [Fintype.card_subtype_compl, hcard3]
  let e₂ : Fin 2 ≃ {φ : E →ₐ[ℚ] ℂ // φ ≠ φ₀} := (Fintype.equivFinOfCardEq hcard2).symm
  let φ₁ : E →ₐ[ℚ] ℂ := (e₂ 0).1
  let φ₂ : E →ₐ[ℚ] ℂ := (e₂ 1).1
  have h01 : φ₀ ≠ φ₁ := (e₂ 0).2.symm
  have h02 : φ₀ ≠ φ₂ := (e₂ 1).2.symm
  have h12 : φ₁ ≠ φ₂ := fun h ↦ by
    have heq : e₂ 0 = e₂ 1 := Subtype.ext h
    exact Fin.zero_ne_one (e₂.injective heq)
  have hinj : Function.Injective ![φ₀, φ₁, φ₂] := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (h01 hij).elim
    · exact (h02 hij).elim
    · exact (h01 hij.symm).elim
    · rfl
    · exact (h12 hij).elim
    · exact (h02 hij.symm).elim
    · exact (h12 hij.symm).elim
    · rfl
  have hbij : Function.Bijective ![φ₀, φ₁, φ₂] :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [hcard3]⟩
  let e : Fin 3 ≃ (E →ₐ[ℚ] ℂ) := Equiv.ofBijective ![φ₀, φ₁, φ₂] hbij
  refine ⟨φ₁, φ₂, e, rfl, rfl, rfl, h01, h02, h12, fun x ↦ ?_, fun x ↦ ?_⟩
  · have htr := _root_.trace_eq_sum_embeddings ℂ (K := ℚ) (x := x)
    rw [eq_ratCast] at htr
    rw [htr, ← e.sum_comp (fun φ ↦ φ x), Fin.sum_univ_three]
    rfl
  · have hnm := Algebra.norm_eq_prod_embeddings ℚ ℂ x
    rw [eq_ratCast] at hnm
    rw [hnm, ← e.prod_comp (fun φ ↦ φ x), Fin.prod_univ_three]
    rfl

/-- Nonvanishing of the `2 × 2` difference determinant formed by `(1, α, β)` across the three
distinct complex embeddings of a cubic number field. -/
private lemma cubic_diff_det_ne_zero (hdeg : Module.finrank ℚ E = 3) {α β : E}
    (hbasis : LinearIndependent ℚ ![1, α, β]) {φ₀ φ₁ φ₂ : E →ₐ[ℚ] ℂ}
    (e : Fin 3 ≃ (E →ₐ[ℚ] ℂ)) (he0 : e 0 = φ₀) (he1 : e 1 = φ₁) (he2 : e 2 = φ₂) :
    (φ₀ α - φ₁ α) * (φ₀ β - φ₂ β) - (φ₀ α - φ₂ α) * (φ₀ β - φ₁ β) ≠ 0 := by
  let b : Basis (Fin 3) ℚ E := cubicBasisOfLinearIndependent hdeg hbasis
  let M : Matrix (Fin 3) (Fin 3) ℂ := Algebra.embeddingsMatrixReindex ℚ ℂ b e
  have hdet_tr_Q : ((Algebra.traceForm ℚ E).toMatrix b).det ≠ 0 :=
    det_traceForm_ne_zero b
  have hdet_tr_C : algebraMap ℚ ℂ (((Algebra.traceForm ℚ E).toMatrix b).det) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ ℂ).injective).mpr hdet_tr_Q
  have hmul : ((Algebra.traceMatrix ℚ b).map (algebraMap ℚ ℂ)).det = M.det * M.det := by
    rw [Algebra.traceMatrix_eq_embeddingsMatrixReindex_mul_trans ℚ ℂ b e, Matrix.det_mul,
      Matrix.det_transpose]
  have hmap_det : ((Algebra.traceMatrix ℚ b).map (algebraMap ℚ ℂ)).det =
      algebraMap ℚ ℂ (((Algebra.traceForm ℚ E).toMatrix b).det) := by
    rw [Algebra.traceMatrix_of_basis, ← RingHom.mapMatrix_apply, RingHom.map_det]
  have hM_det_ne : M.det ≠ 0 := by
    intro h0
    rw [hmap_det, h0, mul_zero] at hmul
    exact hdet_tr_C hmul
  have hM_eq : M.det = (φ₀ α - φ₁ α) * (φ₀ β - φ₂ β) - (φ₀ α - φ₂ α) * (φ₀ β - φ₁ β) := by
    rw [Matrix.det_fin_three]
    simp only [M, Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Equiv.refl_symm,
      Equiv.coe_refl, Matrix.submatrix_apply, id_eq, Equiv.symm_symm,
      Algebra.embeddingsMatrix_apply, b, coe_cubicBasisOfLinearIndependent, he0, he1, he2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, map_one]
    ring
  rwa [← hM_eq]

/-- If `(1, α, β)` is `ℚ`-linearly independent in a cubic number field `E` equipped with a real
embedding `[Algebra E ℝ]`, then `(algebraMap E ℝ α, algebraMap E ℝ β)` is simultaneously badly
approximable. -/
theorem isSimultaneouslyBadlyApproximable_of_cubic_basis [Algebra E ℝ]
    (hdeg : Module.finrank ℚ E = 3) {α β : E} (hbasis : LinearIndependent ℚ ![1, α, β]) :
    IsSimultaneouslyBadlyApproximable (algebraMap E ℝ α) (algebraMap E ℝ β) := by
  let φ₀ : E →ₐ[ℚ] ℂ := (Complex.ofRealHom.comp (algebraMap E ℝ)).toRatAlgHom
  obtain ⟨φ₁, φ₂, e, he0, he1, he2, -, -, -, htr_sum, hnm_prod⟩ :=
    exists_cubic_complexEmbeddings (E := E) hdeg
  have hφ₀_apply : ∀ x : E, φ₀ x = (algebraMap E ℝ x : ℂ) := fun _ ↦ rfl
  let Δ : ℂ := (φ₀ α - φ₁ α) * (φ₀ β - φ₂ β) - (φ₀ α - φ₂ α) * (φ₀ β - φ₁ β)
  have hΔ_ne : Δ ≠ 0 := cubic_diff_det_ne_zero hdeg hbasis e he0 he1 he2
  have hΔ_pos : 0 < ‖Δ‖ := norm_pos_iff.mpr hΔ_ne
  let w : Basis (Fin 3) ℚ E := cubicTraceDualBasis hdeg hbasis
  obtain ⟨Γ, hΓ_pos, hz⟩ := exists_pos_nat_mul_mem_ringOfIntegers (fun i : Fin 3 ↦ w i)
  choose z hz_eq using hz
  have hΓR_pos : (0 : ℝ) < Γ := Nat.cast_pos.mpr hΓ_pos
  let K_A : ℝ :=
    (‖φ₀ α - φ₁ α‖ + ‖φ₀ α - φ₂ α‖ + ‖φ₀ β - φ₁ β‖ + ‖φ₀ β - φ₂ β‖ + 1) / ‖Δ‖
  have hK_A_pos : 0 < K_A := by positivity
  let M₀ : ℝ := (Γ : ℝ) ^ 3 * (1 + 2 * K_A) * K_A ^ 2
  have hM₀_pos : 0 < M₀ := by positivity
  let C : ℝ := min 1 (1 / Real.sqrt M₀)
  rw [isSimultaneouslyBadlyApproximable_iff]
  refine ⟨C, lt_min zero_lt_one (by positivity), fun q r s hq ↦ ?_⟩
  set αR : ℝ := algebraMap E ℝ α
  set βR : ℝ := algebraMap E ℝ β
  set δ : ℝ := max |(q : ℝ) * αR - r| |(q : ℝ) * βR - s|
  have hδ_nonneg : 0 ≤ δ := le_max_of_le_left (abs_nonneg _)
  have hq_ge_one : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq_pos_R : (0 : ℝ) < q := zero_lt_one.trans_le hq_ge_one
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · calc
      C ≤ 1 := min_le_left _ _
      _ = 1 * 1 := (mul_one 1).symm
      _ ≤ (q : ℝ) ^ (1 / 2 : ℝ) * δ :=
          mul_le_mul (Real.one_le_rpow hq_ge_one (by positivity)) hδ1 zero_le_one (by positivity)
  · let θ : E := (q : ℚ) • w 0 + (r : ℚ) • w 1 + (s : ℚ) • w 2
    have htr_j : ∀ j : Fin 3, Algebra.trace ℚ E (θ * ![1, α, β] j) = ![q, r, s] j := by
      intro j
      simp only [θ, w, add_mul, smul_mul_assoc, map_add, map_smul,
        trace_cubicTraceDualBasis_mul, smul_eq_mul]
      fin_cases j <;> simp
    have htr_θ : Algebra.trace ℚ E θ = q := by
      simpa using htr_j 0
    have htr_θα : Algebra.trace ℚ E (θ * α) = r := by
      simpa using htr_j 1
    have htr_θβ : Algebra.trace ℚ E (θ * β) = s := by
      simpa using htr_j 2
    have hq_C : (q : ℂ) = φ₀ θ + φ₁ θ + φ₂ θ := by
      have h := htr_sum θ
      rwa [htr_θ, Rat.cast_intCast] at h
    have hr_C : (r : ℂ) = φ₀ θ * φ₀ α + φ₁ θ * φ₁ α + φ₂ θ * φ₂ α := by
      have h := htr_sum (θ * α)
      rwa [htr_θα, Rat.cast_intCast, map_mul, map_mul, map_mul] at h
    have hs_C : (s : ℂ) = φ₀ θ * φ₀ β + φ₁ θ * φ₁ β + φ₂ θ * φ₂ β := by
      have h := htr_sum (θ * β)
      rwa [htr_θβ, Rat.cast_intCast, map_mul, map_mul, map_mul] at h
    let u : ℂ := (q : ℂ) * φ₀ α - r
    let v : ℂ := (q : ℂ) * φ₀ β - s
    have hu_norm : ‖u‖ ≤ δ := by
      have hu_eq : u = (((q : ℝ) * αR - r : ℝ) : ℂ) := by
        simp [u, αR, hφ₀_apply]
      rw [hu_eq, Complex.norm_real, Real.norm_eq_abs]
      exact le_max_left _ _
    have hv_norm : ‖v‖ ≤ δ := by
      have hv_eq : v = (((q : ℝ) * βR - s : ℝ) : ℂ) := by
        simp [v, βR, hφ₀_apply]
      rw [hv_eq, Complex.norm_real, Real.norm_eq_abs]
      exact le_max_right _ _
    have hcramer1 : Δ * φ₁ θ = (φ₀ β - φ₂ β) * u - (φ₀ α - φ₂ α) * v := by
      simp only [Δ, u, v, hq_C, hr_C, hs_C]
      ring
    have hcramer2 : Δ * φ₂ θ = (φ₀ α - φ₁ α) * v - (φ₀ β - φ₁ β) * u := by
      simp only [Δ, u, v, hq_C, hr_C, hs_C]
      ring
    have hφ₁_bd : ‖φ₁ θ‖ ≤ K_A * δ := by
      have h1 : ‖Δ‖ * ‖φ₁ θ‖ ≤ (‖φ₀ β - φ₂ β‖ + ‖φ₀ α - φ₂ α‖) * δ := by
        calc
          ‖Δ‖ * ‖φ₁ θ‖ = ‖Δ * φ₁ θ‖ := (norm_mul _ _).symm
          _ = ‖(φ₀ β - φ₂ β) * u - (φ₀ α - φ₂ α) * v‖ := by rw [hcramer1]
          _ ≤ ‖(φ₀ β - φ₂ β) * u‖ + ‖(φ₀ α - φ₂ α) * v‖ := norm_sub_le _ _
          _ = ‖φ₀ β - φ₂ β‖ * ‖u‖ + ‖φ₀ α - φ₂ α‖ * ‖v‖ := by rw [norm_mul, norm_mul]
          _ ≤ ‖φ₀ β - φ₂ β‖ * δ + ‖φ₀ α - φ₂ α‖ * δ := by gcongr
          _ = (‖φ₀ β - φ₂ β‖ + ‖φ₀ α - φ₂ α‖) * δ := by ring
      have h2 : ‖φ₀ β - φ₂ β‖ + ‖φ₀ α - φ₂ α‖ ≤ K_A * ‖Δ‖ := by
        simp only [K_A, div_mul_cancel₀ _ hΔ_pos.ne']
        linarith [norm_nonneg (φ₀ α - φ₁ α), norm_nonneg (φ₀ β - φ₁ β)]
      have h3 : ‖Δ‖ * ‖φ₁ θ‖ ≤ ‖Δ‖ * (K_A * δ) := by nlinarith
      exact le_of_mul_le_mul_left h3 hΔ_pos
    have hφ₂_bd : ‖φ₂ θ‖ ≤ K_A * δ := by
      have h1 : ‖Δ‖ * ‖φ₂ θ‖ ≤ (‖φ₀ α - φ₁ α‖ + ‖φ₀ β - φ₁ β‖) * δ := by
        calc
          ‖Δ‖ * ‖φ₂ θ‖ = ‖Δ * φ₂ θ‖ := (norm_mul _ _).symm
          _ = ‖(φ₀ α - φ₁ α) * v - (φ₀ β - φ₁ β) * u‖ := by rw [hcramer2]
          _ ≤ ‖(φ₀ α - φ₁ α) * v‖ + ‖(φ₀ β - φ₁ β) * u‖ := norm_sub_le _ _
          _ = ‖φ₀ α - φ₁ α‖ * ‖v‖ + ‖φ₀ β - φ₁ β‖ * ‖u‖ := by rw [norm_mul, norm_mul]
          _ ≤ ‖φ₀ α - φ₁ α‖ * δ + ‖φ₀ β - φ₁ β‖ * δ := by gcongr
          _ = (‖φ₀ α - φ₁ α‖ + ‖φ₀ β - φ₁ β‖) * δ := by ring
      have h2 : ‖φ₀ α - φ₁ α‖ + ‖φ₀ β - φ₁ β‖ ≤ K_A * ‖Δ‖ := by
        simp only [K_A, div_mul_cancel₀ _ hΔ_pos.ne']
        linarith [norm_nonneg (φ₀ α - φ₂ α), norm_nonneg (φ₀ β - φ₂ β)]
      have h3 : ‖Δ‖ * ‖φ₂ θ‖ ≤ ‖Δ‖ * (K_A * δ) := by nlinarith
      exact le_of_mul_le_mul_left h3 hΔ_pos
    have hφ₀_bd : ‖φ₀ θ‖ ≤ (1 + 2 * K_A) * (q : ℝ) := by
      have hsub : φ₀ θ = (q : ℂ) - φ₁ θ - φ₂ θ := by
        linear_combination -hq_C
      have hq_norm : ‖(q : ℂ)‖ = (q : ℝ) := by
        have hqc : (q : ℂ) = ((q : ℝ) : ℂ) := by norm_cast
        rw [hqc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos_R]
      calc
        ‖φ₀ θ‖ = ‖(q : ℂ) - φ₁ θ - φ₂ θ‖ := by rw [hsub]
        _ ≤ ‖(q : ℂ) - φ₁ θ‖ + ‖φ₂ θ‖ := norm_sub_le _ _
        _ ≤ ‖(q : ℂ)‖ + ‖φ₁ θ‖ + ‖φ₂ θ‖ := by linarith [norm_sub_le (q : ℂ) (φ₁ θ)]
        _ = (q : ℝ) + ‖φ₁ θ‖ + ‖φ₂ θ‖ := by rw [hq_norm]
        _ ≤ (q : ℝ) + K_A * δ + K_A * δ := by linarith
        _ ≤ (q : ℝ) + K_A * 1 + K_A * 1 := by nlinarith [hδ1.le]
        _ ≤ (1 + 2 * K_A) * (q : ℝ) := by nlinarith
    let Θ : 𝓞 E := (q : 𝓞 E) * z 0 + (r : 𝓞 E) * z 1 + (s : 𝓞 E) * z 2
    have hΘ_coe : (Θ : E) = (Γ : E) * θ := by
      have hθ_mul : θ = (q : E) * w 0 + (r : E) * w 1 + (s : E) * w 2 := by
        simp [θ, Rat.smul_def]
      have hΘ_add : (Θ : E) = (q : E) * (z 0 : E) + (r : E) * (z 1 : E) + (s : E) * (z 2 : E) := by
        simp [Θ]
      rw [hΘ_add, hz_eq 0, hz_eq 1, hz_eq 2, hθ_mul]
      ring
    have hΘ_tr : Algebra.trace ℚ E (Θ : E) = (Γ : ℚ) * (q : ℚ) := by
      have hsmul : (Θ : E) = (Γ : ℚ) • θ := by
        rw [hΘ_coe, Rat.smul_def, Rat.cast_natCast]
      rw [hsmul, map_smul, htr_θ, smul_eq_mul]
    have hΘ_ne : Θ ≠ 0 := by
      intro h0
      rw [h0] at hΘ_tr
      simp only [map_zero] at hΘ_tr
      have hne : (Γ : ℚ) * (q : ℚ) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hΓ_pos.ne') (Int.cast_ne_zero.mpr hq.ne')
      exact hne hΘ_tr.symm
    have hnorm_ge_one : (1 : ℝ) ≤ |(Algebra.norm ℚ (Θ : E) : ℝ)| := by
      have hZ_ne : Algebra.norm ℤ Θ ≠ 0 := Algebra.norm_ne_zero_iff.mpr hΘ_ne
      have hZ_le : (1 : ℤ) ≤ |Algebra.norm ℤ Θ| := Int.one_le_abs hZ_ne
      have hQ_eq : (Algebra.norm ℤ Θ : ℚ) = Algebra.norm ℚ (Θ : E) := Algebra.coe_norm_int Θ
      have hR_eq : ((Algebra.norm ℤ Θ : ℤ) : ℝ) = (Algebra.norm ℚ (Θ : E) : ℝ) := by
        exact_mod_cast hQ_eq
      rw [← hR_eq, ← Int.cast_abs]
      exact_mod_cast hZ_le
    have hnorm_prod_R :
        |(Algebra.norm ℚ (Θ : E) : ℝ)| = (Γ : ℝ) ^ 3 * ‖φ₀ θ‖ * ‖φ₁ θ‖ * ‖φ₂ θ‖ := by
      have hC := congrArg (‖·‖) (hnm_prod (Θ : E))
      have hLHS : ‖(Algebra.norm ℚ (Θ : E) : ℂ)‖ = |(Algebra.norm ℚ (Θ : E) : ℝ)| := by
        rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
      have hΓ_norm : ∀ ψ : E →ₐ[ℚ] ℂ, ‖ψ (Θ : E)‖ = (Γ : ℝ) * ‖ψ θ‖ := fun ψ ↦ by
        rw [hΘ_coe, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      rw [hLHS, norm_mul, norm_mul, hΓ_norm φ₀, hΓ_norm φ₁, hΓ_norm φ₂] at hC
      linarith
    have hprod_ub : (1 : ℝ) ≤ M₀ * ((q : ℝ) * δ ^ 2) := by
      have h1 : (1 : ℝ) ≤ (Γ : ℝ) ^ 3 * ‖φ₀ θ‖ * ‖φ₁ θ‖ * ‖φ₂ θ‖ :=
        hnorm_prod_R ▸ hnorm_ge_one
      have h2 : ‖φ₀ θ‖ * ‖φ₁ θ‖ * ‖φ₂ θ‖ ≤
          ((1 + 2 * K_A) * (q : ℝ)) * (K_A * δ) * (K_A * δ) := by
        refine mul_le_mul (mul_le_mul hφ₀_bd hφ₁_bd (norm_nonneg _) (by positivity)) hφ₂_bd
          (norm_nonneg _) (by positivity)
      calc
        (1 : ℝ) ≤ (Γ : ℝ) ^ 3 * (‖φ₀ θ‖ * ‖φ₁ θ‖ * ‖φ₂ θ‖) := by linarith
        _ ≤ (Γ : ℝ) ^ 3 * (((1 + 2 * K_A) * (q : ℝ)) * (K_A * δ) * (K_A * δ)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = M₀ * ((q : ℝ) * δ ^ 2) := by simp only [M₀]; ring
    have hsq_lb : (1 / Real.sqrt M₀) ^ 2 ≤ ((q : ℝ) ^ (1 / 2 : ℝ) * δ) ^ 2 := by
      rw [← Real.sqrt_eq_rpow, div_pow, one_pow, Real.sq_sqrt hM₀_pos.le, mul_pow,
        Real.sq_sqrt hq_pos_R.le, div_le_iff₀' hM₀_pos]
      exact hprod_ub
    have hlb : 1 / Real.sqrt M₀ ≤ (q : ℝ) ^ (1 / 2 : ℝ) * δ := by
      have hnn : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * δ := by positivity
      nlinarith [Real.sqrt_pos.mpr hM₀_pos]
    exact (min_le_right _ _).trans hlb

end CubicBadlyApproximable

/-! ### 3. Cubic infinite-place dichotomy and unit/embedding extraction -/

section CubicUnitsAndEmbeddings

variable {E : Type*} [Field E] [NumberField E]

/-- Every cubic number field either has signature `(r₁, r₂) = (1, 1)` and unit rank `1`, or is
totally real with `r₁ = 3` real places and unit rank `2`. -/
theorem cubic_nrRealPlaces_one_or_three (hdeg : Module.finrank ℚ E = 3) :
    (NumberField.InfinitePlace.nrRealPlaces E = 1 ∧
      NumberField.InfinitePlace.nrComplexPlaces E = 1 ∧
      NumberField.Units.rank E = 1) ∨
    (NumberField.IsTotallyReal E ∧
      NumberField.InfinitePlace.nrRealPlaces E = 3 ∧
      NumberField.Units.rank E = 2) := by
  have hsum := card_add_two_mul_card_eq_rank E
  have hrk := NumberField.Units.rank_add_nrComplexPlaces_add_one E
  rw [hdeg] at hsum hrk
  have hcases : (nrRealPlaces E = 1 ∧ nrComplexPlaces E = 1) ∨
      (nrRealPlaces E = 3 ∧ nrComplexPlaces E = 0) := by
    omega
  rcases hcases with ⟨hr1, hr2⟩ | ⟨hr3, hr0⟩
  · exact Or.inl ⟨hr1, hr2, by omega⟩
  · exact Or.inr ⟨nrComplexPlaces_eq_zero_iff.mp hr0, hr3, by omega⟩

/-- In a cubic number field `E`, if `(1, α, β)` is `ℚ`-linearly independent, then `α` generates
`E` over `ℚ` because `[E : ℚ] = 3` is prime and `α ∉ ℚ`. -/
private lemma adjoin_eq_top_of_cubic_basis (hdeg : Module.finrank ℚ E = 3) {α β : E}
    (hbasis : LinearIndependent ℚ ![1, α, β]) :
    Algebra.adjoin ℚ {α} = ⊤ := by
  have hp : Nat.Prime (Module.finrank ℚ E) := hdeg ▸ Nat.prime_three
  have hnot_bot : IntermediateField.adjoin ℚ {α} ≠ ⊥ := by
    intro hbot
    have hmem : α ∈ (⊥ : IntermediateField ℚ E) :=
      hbot ▸ IntermediateField.mem_adjoin_simple_self ℚ α
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
    rw [eq_ratCast] at hq
    have hlin := Fintype.linearIndependent_iff.mp hbasis ![q, -1, 0] (by
      simp [Fin.sum_univ_three, Algebra.smul_def, ← hq])
    have h1 := hlin 1
    norm_num at h1
  have htop : IntermediateField.adjoin ℚ {α} = ⊤ :=
    ((IntermediateField.isSimpleOrder_of_finrank_prime ℚ E hp).eq_bot_or_eq_top _).resolve_left
      hnot_bot
  exact (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic fun x _ ↦
    Algebra.IsAlgebraic.isAlgebraic x).mp htop

/-- For any non-torsion unit `u : (𝓞 E)ˣ` of a real-embedded number field `E`, either `u ^ 2` or
`u ^ (-2)` has real image strictly greater than `1`, and this square has strictly positive image
under every real ring homomorphism `E →+* ℝ`. -/
private lemma exists_even_zpow_gt_one_of_notMem_torsion [Algebra E ℝ] {u : (𝓞 E)ˣ}
    (hu : u ∉ NumberField.Units.torsion E) :
    ∃ s : ℤ, (s = 2 ∨ s = -2) ∧
      1 < algebraMap E ℝ (((u ^ s : (𝓞 E)ˣ) : 𝓞 E) : E) ∧
      ∀ ρ : E →+* ℝ, 0 < ρ (((u ^ s : (𝓞 E)ˣ) : 𝓞 E) : E) := by
  have hu_ne_one : ((u : 𝓞 E) : E) ≠ 1 := by
    intro h1
    have hu1 : u = 1 := Units.ext (RingOfIntegers.ext h1)
    exact hu (hu1 ▸ Subgroup.one_mem _)
  have hu_ne_neg_one : ((u : 𝓞 E) : E) ≠ -1 := by
    intro h1
    have hu1 : u = -1 := Units.ext (RingOfIntegers.ext (by simpa using h1))
    exact hu (hu1 ▸ neg_one_mem_torsion)
  set x : ℝ := algebraMap E ℝ ((u : 𝓞 E) : E)
  have hx_ne_zero : x ≠ 0 :=
    (map_ne_zero_iff (algebraMap E ℝ) (algebraMap E ℝ).injective).mpr (Units.coe_ne_zero u)
  have hx_sq_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx_ne_zero
  have hx_sq_ne_one : x ^ 2 ≠ 1 := by
    rw [ne_eq, sq_eq_one_iff, not_or]
    refine ⟨fun hx1 ↦ hu_ne_one ((algebraMap E ℝ).injective (by simpa [x] using hx1)),
      fun hx1 ↦ hu_ne_neg_one ((algebraMap E ℝ).injective (by simpa [x] using hx1))⟩
  have hpos_sq : ∀ (v : (𝓞 E)ˣ) (ρ : E →+* ℝ), 0 < ρ (((v ^ (2 : ℤ) : (𝓞 E)ˣ) : 𝓞 E) : E) := by
    intro v ρ
    have hv_ne : ρ ((v : 𝓞 E) : E) ≠ 0 :=
      (map_ne_zero_iff ρ ρ.injective).mpr (Units.coe_ne_zero v)
    have hcoe : (((v ^ (2 : ℤ) : (𝓞 E)ˣ) : 𝓞 E) : E) = ((v : 𝓞 E) : E) ^ 2 := by
      simp
    rw [hcoe, map_pow]
    exact sq_pos_of_ne_zero hv_ne
  rcases lt_or_gt_of_ne hx_sq_ne_one with hlt | hgt
  · refine ⟨-2, Or.inr rfl, ?_, fun ρ ↦ ?_⟩
    · have hcoe : (((u ^ (-2 : ℤ) : (𝓞 E)ˣ) : 𝓞 E) : E) = (((u : 𝓞 E) : E) ^ 2)⁻¹ := by
        simp [zpow_neg]
      rw [hcoe, map_inv₀, map_pow]
      exact (one_lt_inv₀ hx_sq_pos).mpr hlt
    · have heq : (u ^ (-2 : ℤ) : (𝓞 E)ˣ) = (u⁻¹) ^ (2 : ℤ) := by
        rw [inv_zpow', zpow_neg]
      rw [heq]
      exact hpos_sq u⁻¹ ρ
  · refine ⟨2, Or.inl rfl, ?_, hpos_sq u⟩
    have hcoe : (((u ^ (2 : ℤ) : (𝓞 E)ˣ) : 𝓞 E) : E) = ((u : 𝓞 E) : E) ^ 2 := by
      simp
    rw [hcoe, map_pow]
    exact hgt

/-- In a cubic number field `E` with a unique real infinite place (`nrRealPlaces E = 1`), real
embedding `[Algebra E ℝ]`, and `ℚ`-linearly independent triple `(1, α, β)`, there exist a unit
`η : (𝓞 E)ˣ` and a non-real complex embedding `σ : E →ₐ[ℚ] ℂ` satisfying `1 < η_ℝ`,
`N_{E/ℚ}(η) = 1`, `Tr_{E/ℚ}(x) = x_ℝ + σ(x) + conj(σ(x))`, `η_ℝ ‖σ(η)‖² = 1`, and
`σ(α) ≠ α_ℝ`. -/
theorem exists_uniqueReal_cubic_unit_and_embedding [Algebra E ℝ] (hdeg : Module.finrank ℚ E = 3)
    (hr1 : NumberField.InfinitePlace.nrRealPlaces E = 1) {α β : E}
    (hbasis : LinearIndependent ℚ ![1, α, β]) :
    ∃ (η : (𝓞 E)ˣ) (σ : E →ₐ[ℚ] ℂ),
      1 < algebraMap E ℝ ((η : 𝓞 E) : E) ∧
      Algebra.norm ℚ ((η : 𝓞 E) : E) = 1 ∧
      σ ≠ (Complex.ofRealHom.comp (algebraMap E ℝ)).toRatAlgHom ∧
      ¬ NumberField.ComplexEmbedding.IsReal σ.toRingHom ∧
      (∀ x : E, (Algebra.trace ℚ E x : ℂ) = (algebraMap E ℝ x : ℂ) + σ x + star (σ x)) ∧
      algebraMap E ℝ ((η : 𝓞 E) : E) * ‖σ ((η : 𝓞 E) : E)‖ ^ 2 = 1 ∧
      σ α ≠ (algebraMap E ℝ α : ℂ) := by
  classical
  let φ₀ : E →ₐ[ℚ] ℂ := (Complex.ofRealHom.comp (algebraMap E ℝ)).toRatAlgHom
  have hφ₀_real : ComplexEmbedding.IsReal φ₀.toRingHom :=
    ComplexEmbedding.isReal_iff.mpr (RingHom.ext fun x ↦ Complex.conj_ofReal _)
  have hsub_real : Subsingleton {φ : E →+* ℂ // ComplexEmbedding.IsReal φ} := by
    apply Fintype.card_le_one_iff_subsingleton.mp
    rw [card_real_embeddings, hr1]
  obtain ⟨σ, φ₂, e, he0, he1, he2, h01, h02, h12, htr_sum, hnm_prod⟩ :=
    exists_cubic_complexEmbeddings (E := E) hdeg
  have hσ_ne : σ ≠ φ₀ := h01.symm
  have hσ_not_real : ¬ ComplexEmbedding.IsReal σ.toRingHom := by
    intro hreal
    have heq : (⟨σ.toRingHom, hreal⟩ : {φ : E →+* ℂ // ComplexEmbedding.IsReal φ}) =
        ⟨φ₀.toRingHom, hφ₀_real⟩ := Subsingleton.elim _ _
    have hring : σ.toRingHom = φ₀.toRingHom := congrArg Subtype.val heq
    exact hσ_ne (AlgHom.ext fun x ↦ RingHom.congr_fun hring x)
  let σ_bar : E →ₐ[ℚ] ℂ := (ComplexEmbedding.conjugate σ.toRingHom).toRatAlgHom
  have hσ_bar_ne_φ₀ : σ_bar ≠ φ₀ := by
    intro heq
    have hring : ComplexEmbedding.conjugate σ.toRingHom = φ₀.toRingHom :=
      RingHom.ext fun x ↦ AlgHom.congr_fun heq x
    have hreal_bar : ComplexEmbedding.IsReal (ComplexEmbedding.conjugate σ.toRingHom) := by
      rw [hring]
      exact hφ₀_real
    exact hσ_not_real (ComplexEmbedding.isReal_conjugate_iff.mp hreal_bar)
  have hσ_bar_ne_σ : σ_bar ≠ σ := by
    intro heq
    apply hσ_not_real
    rw [ComplexEmbedding.isReal_iff]
    exact congrArg AlgHom.toRingHom heq
  have hφ₂_eq : φ₂ = σ_bar := by
    obtain ⟨i, hi⟩ := e.surjective σ_bar
    fin_cases i
    · exact (hσ_bar_ne_φ₀ (he0 ▸ hi).symm).elim
    · exact (hσ_bar_ne_σ (he1 ▸ hi).symm).elim
    · exact (he2 ▸ hi)
  have htrace_eq : ∀ x : E,
      (Algebra.trace ℚ E x : ℂ) = (algebraMap E ℝ x : ℂ) + σ x + star (σ x) := by
    intro x
    rw [htr_sum x, hφ₂_eq]
    rfl
  have hnorm_eq : ∀ x : E, (Algebra.norm ℚ x : ℝ) = algebraMap E ℝ x * ‖σ x‖ ^ 2 := by
    intro x
    apply Complex.ofReal_injective
    have hC := hnm_prod x
    rw [hφ₂_eq] at hC
    have hconj : σ x * σ_bar x = ((‖σ x‖ ^ 2 : ℝ) : ℂ) := by
      change σ x * star (σ x) = ((‖σ x‖ ^ 2 : ℝ) : ℂ)
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc
      ((Algebra.norm ℚ x : ℝ) : ℂ) = (Algebra.norm ℚ x : ℂ) := Complex.ofReal_ratCast _
      _ = φ₀ x * (σ x * σ_bar x) := by rw [hC, mul_assoc]
      _ = (algebraMap E ℝ x : ℂ) * ((‖σ x‖ ^ 2 : ℝ) : ℂ) := by rw [hconj]; rfl
      _ = ((algebraMap E ℝ x * ‖σ x‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have hrk : NumberField.Units.rank E = 1 := by
    rcases cubic_nrRealPlaces_one_or_three hdeg with ⟨_, _, hrk1⟩ | ⟨_, hr3, _⟩
    · exact hrk1
    · omega
  let u₀ : (𝓞 E)ˣ := NumberField.Units.fundSystem E ⟨0, by omega⟩
  have hu₀_not_tors : u₀ ∉ NumberField.Units.torsion E :=
    NumberField.Units.fundSystem_notMem_torsion ⟨0, by omega⟩
  obtain ⟨s, -, hη_gt, -⟩ := exists_even_zpow_gt_one_of_notMem_torsion hu₀_not_tors
  let η : (𝓞 E)ˣ := u₀ ^ s
  have hη_norm_abs : |Algebra.norm ℚ ((η : 𝓞 E) : E)| = 1 := NumberField.Units.norm E η
  have hη_norm_pos : (0 : ℝ) ≤ (Algebra.norm ℚ ((η : 𝓞 E) : E) : ℝ) := by
    rw [hnorm_eq]
    have hpos : 0 < algebraMap E ℝ ((η : 𝓞 E) : E) := zero_lt_one.trans hη_gt
    positivity
  have hη_norm_one : Algebra.norm ℚ ((η : 𝓞 E) : E) = 1 := by
    rcases abs_cases (Algebra.norm ℚ ((η : 𝓞 E) : E)) with ⟨h1, _⟩ | ⟨h1, hneg⟩
    · exact h1.symm ▸ hη_norm_abs
    · exfalso
      have hneg_R : ((Algebra.norm ℚ ((η : 𝓞 E) : E) : ℚ) : ℝ) < 0 := by exact_mod_cast hneg
      linarith
  have hη_prod_one : algebraMap E ℝ ((η : 𝓞 E) : E) * ‖σ ((η : 𝓞 E) : E)‖ ^ 2 = 1 := by
    have h := hnorm_eq ((η : 𝓞 E) : E)
    rw [hη_norm_one, Rat.cast_one] at h
    exact h.symm
  have hσ_α_ne : σ α ≠ (algebraMap E ℝ α : ℂ) := by
    intro heq
    have hadj : Algebra.adjoin ℚ {α} = ⊤ := adjoin_eq_top_of_cubic_basis hdeg hbasis
    refine hσ_ne (AlgHom.ext_of_adjoin_eq_top hadj ?_)
    rintro y rfl
    exact heq
  exact ⟨η, σ, hη_gt, hη_norm_one, hσ_ne, hσ_not_real, htrace_eq, hη_prod_one, hσ_α_ne⟩

/-- In a totally real cubic number field `E` with real embedding `[Algebra E ℝ]`, there exist
units `ε₁, ε₂ : (𝓞 E)ˣ` and distinct non-identity real embeddings `σ₁, σ₂ : E →ₐ[ℚ] ℝ` giving
the trace and norm decompositions, satisfying `1 < (ε₁)_ℝ`, `1 < (ε₂)_ℝ`, strict positivity at
`σ₁` and `σ₂`, `σ₁(ε_k) ≠ σ₂(ε_k)`, and nonvanishing logarithmic determinant
`log (ε₁)_ℝ * log σ₁(ε₂) - log (ε₂)_ℝ * log σ₁(ε₁) ≠ 0`. -/
theorem exists_totallyReal_cubic_units_and_embeddings [Algebra E ℝ]
    (hdeg : Module.finrank ℚ E = 3) (htr : NumberField.IsTotallyReal E) :
    ∃ (ε₁ ε₂ : (𝓞 E)ˣ) (σ₁ σ₂ : E →ₐ[ℚ] ℝ),
      (∀ x : E, (Algebra.trace ℚ E x : ℝ) = algebraMap E ℝ x + σ₁ x + σ₂ x) ∧
      (∀ x : E, (Algebra.norm ℚ x : ℝ) = algebraMap E ℝ x * σ₁ x * σ₂ x) ∧
      1 < algebraMap E ℝ ((ε₁ : 𝓞 E) : E) ∧
      1 < algebraMap E ℝ ((ε₂ : 𝓞 E) : E) ∧
      0 < σ₁ ((ε₁ : 𝓞 E) : E) ∧
      0 < σ₂ ((ε₁ : 𝓞 E) : E) ∧
      0 < σ₁ ((ε₂ : 𝓞 E) : E) ∧
      0 < σ₂ ((ε₂ : 𝓞 E) : E) ∧
      σ₁ ((ε₁ : 𝓞 E) : E) ≠ σ₂ ((ε₁ : 𝓞 E) : E) ∧
      σ₁ ((ε₂ : 𝓞 E) : E) ≠ σ₂ ((ε₂ : 𝓞 E) : E) ∧
      Real.log (algebraMap E ℝ ((ε₁ : 𝓞 E) : E)) * Real.log (σ₁ ((ε₂ : 𝓞 E) : E)) -
        Real.log (algebraMap E ℝ ((ε₂ : 𝓞 E) : E)) * Real.log (σ₁ ((ε₁ : 𝓞 E) : E)) ≠ 0 := by
  classical
  have : NumberField.IsTotallyReal E := htr
  let φ₀ : E →ₐ[ℚ] ℂ := (Complex.ofRealHom.comp (algebraMap E ℝ)).toRatAlgHom
  obtain ⟨φ₁, φ₂, -, -, -, -, h01, h02, h12, htr_sum, hnm_prod⟩ :=
    exists_cubic_complexEmbeddings (E := E) hdeg
  have hφ₀_real : ComplexEmbedding.IsReal φ₀.toRingHom :=
    IsTotallyReal.complexEmbedding_isReal φ₀.toRingHom
  have hφ₁_real : ComplexEmbedding.IsReal φ₁.toRingHom :=
    IsTotallyReal.complexEmbedding_isReal φ₁.toRingHom
  have hφ₂_real : ComplexEmbedding.IsReal φ₂.toRingHom :=
    IsTotallyReal.complexEmbedding_isReal φ₂.toRingHom
  let σ₁ : E →ₐ[ℚ] ℝ := hφ₁_real.embedding.toRatAlgHom
  let σ₂ : E →ₐ[ℚ] ℝ := hφ₂_real.embedding.toRatAlgHom
  have hσ₁_coe : ∀ x : E, (σ₁ x : ℂ) = φ₁ x := fun x ↦ hφ₁_real.coe_embedding_apply x
  have hσ₂_coe : ∀ x : E, (σ₂ x : ℂ) = φ₂ x := fun x ↦ hφ₂_real.coe_embedding_apply x
  have hσ₁₂_ne : σ₁ ≠ σ₂ := fun heq ↦ h12 <| AlgHom.ext fun x ↦ by
    rw [← hσ₁_coe, ← hσ₂_coe, heq]
  have htrace_eq : ∀ x : E, (Algebra.trace ℚ E x : ℝ) = algebraMap E ℝ x + σ₁ x + σ₂ x := by
    intro x
    apply Complex.ofReal_injective
    calc
      ((Algebra.trace ℚ E x : ℝ) : ℂ) = (Algebra.trace ℚ E x : ℂ) := Complex.ofReal_ratCast _
      _ = φ₀ x + φ₁ x + φ₂ x := htr_sum x
      _ = (algebraMap E ℝ x : ℂ) + (σ₁ x : ℂ) + (σ₂ x : ℂ) := by rw [hσ₁_coe, hσ₂_coe]; rfl
      _ = ((algebraMap E ℝ x + σ₁ x + σ₂ x : ℝ) : ℂ) := by push_cast; rfl
  have hnorm_eq : ∀ x : E, (Algebra.norm ℚ x : ℝ) = algebraMap E ℝ x * σ₁ x * σ₂ x := by
    intro x
    apply Complex.ofReal_injective
    calc
      ((Algebra.norm ℚ x : ℝ) : ℂ) = (Algebra.norm ℚ x : ℂ) := Complex.ofReal_ratCast _
      _ = φ₀ x * φ₁ x * φ₂ x := hnm_prod x
      _ = (algebraMap E ℝ x : ℂ) * (σ₁ x : ℂ) * (σ₂ x : ℂ) := by rw [hσ₁_coe, hσ₂_coe]; rfl
      _ = ((algebraMap E ℝ x * σ₁ x * σ₂ x : ℝ) : ℂ) := by push_cast; rfl
  have hrk : NumberField.Units.rank E = 2 := by
    have h := NumberField.Units.rank_add_nrComplexPlaces_add_one E
    rw [hdeg, IsTotallyReal.nrComplexPlaces_eq_zero] at h
    omega
  let i₀ : Fin (NumberField.Units.rank E) := ⟨0, by omega⟩
  let i₁ : Fin (NumberField.Units.rank E) := ⟨1, by omega⟩
  let g₁ : (𝓞 E)ˣ := NumberField.Units.fundSystem E i₀
  let g₂ : (𝓞 E)ˣ := NumberField.Units.fundSystem E i₁
  obtain ⟨s₁, hs₁_cases, hε₁_gt, hε₁_pos⟩ :=
    exists_even_zpow_gt_one_of_notMem_torsion (NumberField.Units.fundSystem_notMem_torsion i₀)
  obtain ⟨s₂, hs₂_cases, hε₂_gt, hε₂_pos⟩ :=
    exists_even_zpow_gt_one_of_notMem_torsion (NumberField.Units.fundSystem_notMem_torsion i₁)
  let ε₁ : (𝓞 E)ˣ := g₁ ^ s₁
  let ε₂ : (𝓞 E)ˣ := g₂ ^ s₂
  have hnot_tors_of_gt_one : ∀ u : (𝓞 E)ˣ,
      1 < algebraMap E ℝ ((u : 𝓞 E) : E) → u ∉ NumberField.Units.torsion E := by
    intro u hu htors
    have hw := (NumberField.Units.mem_torsion E).mp htors (InfinitePlace.mk φ₀.toRingHom)
    rw [InfinitePlace.apply] at hw
    have hnorm : ‖φ₀.toRingHom ((u : 𝓞 E) : E)‖ = algebraMap E ℝ ((u : 𝓞 E) : E) := by
      change ‖(algebraMap E ℝ ((u : 𝓞 E) : E) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hu)]
    linarith
  have hp : Nat.Prime (Module.finrank ℚ E) := hdeg ▸ Nat.prime_three
  have hε₁_ne : σ₁ ((ε₁ : 𝓞 E) : E) ≠ σ₂ ((ε₁ : 𝓞 E) : E) := by
    intro heq
    have hadj := TauCeti.NumberField.Units.adjoin_eq_top_of_finrank_prime hp
      (hnot_tors_of_gt_one ε₁ hε₁_gt)
    refine hσ₁₂_ne (AlgHom.ext_of_adjoin_eq_top hadj ?_)
    rintro y rfl
    exact heq
  have hε₂_ne : σ₁ ((ε₂ : 𝓞 E) : E) ≠ σ₂ ((ε₂ : 𝓞 E) : E) := by
    intro heq
    have hadj := TauCeti.NumberField.Units.adjoin_eq_top_of_finrank_prime hp
      (hnot_tors_of_gt_one ε₂ hε₂_gt)
    refine hσ₁₂_ne (AlgHom.ext_of_adjoin_eq_top hadj ?_)
    rintro y rfl
    exact heq
  let w_id : InfinitePlace E := InfinitePlace.mk φ₀.toRingHom
  let w₁ : InfinitePlace E := InfinitePlace.mk φ₁.toRingHom
  let w₂ : InfinitePlace E := InfinitePlace.mk φ₂.toRingHom
  have hmk_ne : ∀ {ψ₁ ψ₂ : E →ₐ[ℚ] ℂ}, ComplexEmbedding.IsReal ψ₁.toRingHom → ψ₁ ≠ ψ₂ →
      InfinitePlace.mk ψ₁.toRingHom ≠ InfinitePlace.mk ψ₂.toRingHom := by
    intro ψ₁ ψ₂ hreal hne hmk
    rw [InfinitePlace.mk_eq_iff, ComplexEmbedding.isReal_iff.mp hreal, or_self] at hmk
    exact hne (AlgHom.ext fun x ↦ RingHom.congr_fun hmk x)
  have hw_id_ne : w_id ≠ w₂ := hmk_ne hφ₀_real h02
  have hw₁_ne : w₁ ≠ w₂ := hmk_ne hφ₁_real h12
  have hw_id_w₁ : w_id ≠ w₁ := hmk_ne hφ₀_real h01
  let v₀ : {w : InfinitePlace E // w ≠ w₂} := ⟨w_id, hw_id_ne⟩
  let v₁ : {w : InfinitePlace E // w ≠ w₂} := ⟨w₁, hw₁_ne⟩
  have hv_inj : Function.Injective ![v₀, v₁] := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hw_id_w₁ (congrArg Subtype.val hab)).elim
    · exact (hw_id_w₁ (congrArg Subtype.val hab).symm).elim
    · rfl
  have hcard_places : Fintype.card (InfinitePlace E) = 3 := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces, ← IsTotallyReal.finrank, hdeg,
      IsTotallyReal.nrComplexPlaces_eq_zero]
  have hcard_compl : Fintype.card {w : InfinitePlace E // w ≠ w₂} = 2 := by
    simp [Fintype.card_subtype_compl, hcard_places]
  let f : Fin 2 ≃ {w : InfinitePlace E // w ≠ w₂} :=
    Equiv.ofBijective ![v₀, v₁]
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hv_inj, by simp [hcard_compl]⟩)
  let e_reg : {w : InfinitePlace E // w ≠ w₂} ≃ Fin (NumberField.Units.rank E) :=
    f.symm.trans (finCongr hrk.symm)
  have hreg_ne : NumberField.Units.regulator E ≠ 0 := NumberField.Units.regulator_ne_zero E
  rw [NumberField.Units.regulator_eq_det E w₂ e_reg, ← Matrix.det_reindex_self f.symm] at hreg_ne
  have hf0 : e_reg (f 0) = i₀ := by
    ext
    simp [e_reg, i₀]
  have hf1 : e_reg (f 1) = i₁ := by
    ext
    simp [e_reg, i₁]
  have hdet2 : (Matrix.reindex f.symm f.symm
      (Matrix.of fun i w : {w : InfinitePlace E // w ≠ w₂} ↦
        (mult w.val : ℝ) * Real.log (w.val (NumberField.Units.fundSystem E (e_reg i) : E)))).det =
      Real.log (w_id (g₁ : E)) * Real.log (w₁ (g₂ : E)) -
        Real.log (w_id (g₂ : E)) * Real.log (w₁ (g₁ : E)) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, Matrix.of_apply,
      IsTotallyReal.mult_eq, Nat.cast_one, one_mul, hf0, hf1]
    have hv0_eq : (f 0).val = w_id := rfl
    have hv1_eq : (f 1).val = w₁ := rfl
    rw [hv0_eq, hv1_eq]
    ring
  rw [hdet2, abs_ne_zero] at hreg_ne
  have hlog_id : ∀ (u : (𝓞 E)ˣ) (s : ℤ), 0 < algebraMap E ℝ (((u ^ s : (𝓞 E)ˣ) : 𝓞 E) : E) →
      Real.log (algebraMap E ℝ (((u ^ s : (𝓞 E)ˣ) : 𝓞 E) : E)) =
        (s : ℝ) * Real.log (w_id (u : E)) := by
    intro u s hpos
    have hw_eq : w_id (((u ^ s : (𝓞 E)ˣ) : 𝓞 E) : E) =
        algebraMap E ℝ (((u ^ s : (𝓞 E)ˣ) : 𝓞 E) : E) := by
      change ‖(algebraMap E ℝ (((u ^ s : (𝓞 E)ˣ) : 𝓞 E) : E) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    have hpow : (((u ^ s : (𝓞 E)ˣ) : 𝓞 E) : E) = ((u : 𝓞 E) : E) ^ s :=
      NumberField.Units.coe_zpow u s
    rw [← hw_eq, hpow, map_zpow₀, Real.log_zpow]
  have hlog_σ₁ : ∀ (u : (𝓞 E)ˣ) (s : ℤ), 0 < σ₁ (((u ^ s : (𝓞 E)ˣ) : 𝓞 E) : E) →
      Real.log (σ₁ (((u ^ s : (𝓞 E)ˣ) : 𝓞 E) : E)) = (s : ℝ) * Real.log (w₁ (u : E)) := by
    intro u s hpos
    have hw_eq : w₁ (((u ^ s : (𝓞 E)ˣ) : 𝓞 E) : E) = σ₁ (((u ^ s : (𝓞 E)ˣ) : 𝓞 E) : E) := by
      rw [InfinitePlace.apply]
      change ‖φ₁ (((u ^ s : (𝓞 E)ˣ) : 𝓞 E) : E)‖ = _
      rw [← hσ₁_coe, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    have hpow : (((u ^ s : (𝓞 E)ˣ) : 𝓞 E) : E) = ((u : 𝓞 E) : E) ^ s :=
      NumberField.Units.coe_zpow u s
    rw [← hw_eq, hpow, map_zpow₀, Real.log_zpow]
  have hs₁_ne : (s₁ : ℝ) ≠ 0 := by
    rcases hs₁_cases with rfl | rfl <;> norm_num
  have hs₂_ne : (s₂ : ℝ) ≠ 0 := by
    rcases hs₂_cases with rfl | rfl <;> norm_num
  have hlog_det_ne :
      Real.log (algebraMap E ℝ ((ε₁ : 𝓞 E) : E)) * Real.log (σ₁ ((ε₂ : 𝓞 E) : E)) -
        Real.log (algebraMap E ℝ ((ε₂ : 𝓞 E) : E)) * Real.log (σ₁ ((ε₁ : 𝓞 E) : E)) ≠ 0 := by
    rw [hlog_id g₁ s₁ (zero_lt_one.trans hε₁_gt), hlog_id g₂ s₂ (zero_lt_one.trans hε₂_gt),
      hlog_σ₁ g₁ s₁ (hε₁_pos σ₁.toRingHom), hlog_σ₁ g₂ s₂ (hε₂_pos σ₁.toRingHom)]
    have hfactor :
        (s₁ : ℝ) * Real.log (w_id (g₁ : E)) * ((s₂ : ℝ) * Real.log (w₁ (g₂ : E))) -
          (s₂ : ℝ) * Real.log (w_id (g₂ : E)) * ((s₁ : ℝ) * Real.log (w₁ (g₁ : E))) =
        ((s₁ : ℝ) * (s₂ : ℝ)) *
          (Real.log (w_id (g₁ : E)) * Real.log (w₁ (g₂ : E)) -
            Real.log (w_id (g₂ : E)) * Real.log (w₁ (g₁ : E))) := by
      ring
    rw [hfactor]
    exact mul_ne_zero (mul_ne_zero hs₁_ne hs₂_ne) hreg_ne
  exact ⟨ε₁, ε₂, σ₁, σ₂, htrace_eq, hnorm_eq, hε₁_gt, hε₂_gt,
    hε₁_pos σ₁.toRingHom, hε₁_pos σ₂.toRingHom, hε₂_pos σ₁.toRingHom, hε₂_pos σ₂.toRingHom,
    hε₁_ne, hε₂_ne, hlog_det_ne⟩

end CubicUnitsAndEmbeddings

end Papers.arxiv_2402_08850
