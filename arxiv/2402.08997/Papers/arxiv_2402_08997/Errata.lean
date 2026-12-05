module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelilah Karara, Mohamed Rossafi,
   "K-biframes in Hilbert spaces", arXiv:2402.08997, https://arxiv.org/abs/2402.08997. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2402_08997.Defs

/-!
# Formalization Notes and Sharp Repairs (`arXiv:2402.08997`)

This module formalizes compiling counterexamples on genuine separable complex Hilbert spaces
(`EuclideanSpace ℂ (Fin 4)` and `EuclideanSpace ℂ (Fin 2)`) satisfying all standing hypotheses of
Abdelilah Karara and Mohamed Rossafi, *$K$-biframes in Hilbert spaces* (`arXiv:2402.08997`),
together with sharp repaired theorems for each genuine discrepancy in the compiled text:

1. **Example 3.3 (`ex33_not_isKBiframeWith_1_3`, `ex33_bounds_necessary`,
   `ex33_isKBiframeWith_sharp`)**: The finite-dimensional example on `ℂ⁴` is a `K`-biframe, but
   its claimed lower bound `A = 1` is false (`¬ IsKBiframeWith ex33K ex33X ex33Y 1 3`); any
   valid bounds `(A, B)` satisfy `A ≤ 1 / 3` and `3 ≤ B`, and `(1 / 3, 3)` is sharp.
2. **Proof of Theorem 3.8(1) and Corollary 3.9(1) (`thm3_8_proof_bound_counterexample`,
   `thm3_8_repaired_isKBiframeWith`)**: The qualitative statements hold, but the proof's
   intermediate inequality `‖(α₁ • K₁ + α₂ • K₂)† x‖^2 ≤ ‖α₁‖^2 * ‖K₁† x‖^2 + ‖α₂‖^2 *
   ‖K₂† x‖^2` and resulting lower bound `A * C / (C * ‖α₁‖^2 + A * ‖α₂‖^2)` fail on
   `EuclideanSpace ℂ (Fin 2)` (missing factor `1 / 2`, besides zero-divisor cases when
   `α₁ = α₂ = 0`). The sharp lower bound includes the factor `1 / 2` (capped by `min B D`).
3. **Theorem 3.15 (`thm3_15_counterexample`, `thm3_15_repaired_of_commute`)**: Without a
   commutativity/compatibility condition on the positive operator `T`, `(X + T X, Y + T Y)` and
   `(X + T^n X, Y + T^n Y)` (`n ≥ 1`) can fail to be `K`-biframes even for a Parseval
   `K`-biframe with `K ≠ 0` closed-range and `T` strictly positive (`IsStrictlyPositive T`), and
   the intermediate Loewner inequality `S ≤ (1 + T) ∘L S ∘L (1 + T)†` fails. Adding `Commute T K`
   yields a repaired theorem for all `n : ℕ`.
4. **Theorem 4.2 (`thm4_2_not_range_invariant`, `thm4_2_not_surjective_onto_range_biframe`,
   `thm4_2_repaired_equiv_image`, `thm4_2_repaired_compression_isUnit`)**: For closed-range `K`,
   `biframeCLM X Y` need neither preserve `K.range` nor map `K.range` onto `(biframeCLM X Y).range`.
   Rather, `biframeCLM X Y` is bounded below on `K.range`, hence induces a continuous linear
   equivalence `K.range ≃L[ℂ] S(K.range)` onto its closed image and an invertible compression
   `P_{K.range} ∘L S|_{K.range}` on `K.range`.
5. **Proof of Theorem 4.4 (`thm4_4_proof_step_counterexample`,
   `thm4_4_repaired_restricted_biframe`)**: In the proof of Theorem 4.4, for closed-range `T`
   with `T K = K T` and `x ∈ T.range`, the identity `K† x = (T⁺)† T† K† x` and the ambient
   bound `A * ‖(T⁺)†‖⁻¹ ^ 2 * ‖K† x‖ ^ 2 ≤ ∑' i, ⟪T (X i), x⟫ * ⟪x, T (Y i)⟫` can fail when `T`
   is not self-adjoint and `K† x ∉ T.range`. Replacing `K† x` by `(K|_{T.range})† x =
   P_{T.range}(K† x) = (T⁺)† T† K† x` repairs the proof and establishes that `(T X, T Y)` is a
   `K|_{T.range}`-biframe on `T.range`.

## Main declarations (`Papers.arxiv_2402_08997`)

* `ex33K`, `ex33X`, `ex33Y`, `ex33_not_isKBiframeWith_1_3`, `ex33_bounds_necessary`,
  `ex33_isKBiframeWith_sharp`.
* `thm3_8_proof_bound_counterexample`, `thm3_8_repaired_isKBiframeWith`.
* `thm3_15_counterexample`, `thm3_15_repaired_of_commute`.
* `thm4_2_not_range_invariant`, `thm4_2_not_surjective_onto_range_biframe`,
  `thm4_2_repaired_equiv_image`, `thm4_2_repaired_compression_isUnit`.
* `thm4_4_proof_step_counterexample`, `thm4_4_repaired_restricted_biframe`.

## Source correspondence (`arXiv:2402.08997`)

* Section 3, Example 3.3: `ex33_not_isKBiframeWith_1_3`, `ex33_bounds_necessary`,
  `ex33_isKBiframeWith_sharp`.
* Section 3, Proof of Theorem 3.8(1) (and Corollary 3.9(1)):
  `thm3_8_proof_bound_counterexample`, `thm3_8_repaired_isKBiframeWith`.
* Section 3, Theorem 3.15: `thm3_15_counterexample`, `thm3_15_repaired_of_commute`.
* Section 4, Theorem 4.2: `thm4_2_not_range_invariant`,
  `thm4_2_not_surjective_onto_range_biframe`, `thm4_2_repaired_equiv_image`,
  `thm4_2_repaired_compression_isUnit`.
* Section 4, Proof of Theorem 4.4: `thm4_4_proof_step_counterexample`,
  `thm4_4_repaired_restricted_biframe`.

## Formalization Notes

Every declaration in this module directly formalizes a source erratum counterexample or its sharp
repair.
-/

@[expose] public section

noncomputable section

open Complex ContinuousLinearMap Filter InnerProductSpace
open scoped ComplexOrder InnerProductSpace NNReal Topology

namespace Papers.arxiv_2402_08997

/-! ### Shared Helper Lemmas for Finite-Dimensional Counterexamples -/

section Helpers

private lemma complex_le_complex_of_real {a b : ℝ} : ((a : ℂ) ≤ (b : ℂ)) ↔ a ≤ b := by
  rw [Complex.le_def]
  simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]

private lemma mul_conj_eq_norm_sq {z : ℂ} :
    z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]

private lemma conj_mul_self_eq_norm_sq {z : ℂ} :
    (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_conj_eq_norm_sq]

private noncomputable def finTwoBasis (i : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (fun j : Fin 2 ↦ if j = i then (1 : ℂ) else 0)

private lemma finTwoBasis_apply (i j : Fin 2) :
    finTwoBasis i j = if j = i then 1 else 0 := rfl

private lemma norm_finTwoBasis (i : Fin 2) : ‖finTwoBasis i‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  fin_cases i <;> simp [finTwoBasis_apply]

private lemma inner_finTwoBasis_left (i : Fin 2) (x : EuclideanSpace ℂ (Fin 2)) :
    ⟪finTwoBasis i, x⟫_ℂ = x i := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, finTwoBasis_apply]
  fin_cases i <;> simp

private lemma inner_finTwoBasis_right (i : Fin 2) (x : EuclideanSpace ℂ (Fin 2)) :
    ⟪x, finTwoBasis i⟫_ℂ = (starRingEnd ℂ) (x i) := by
  rw [← inner_conj_symm, inner_finTwoBasis_left]

private noncomputable def finTwoProj0 :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

private lemma finTwoProj0_apply (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    finTwoProj0 x i = if i = 0 then x 0 else 0 := by
  fin_cases i <;> rfl

private lemma finTwoProj0_adjoint : finTwoProj0.adjoint = finTwoProj0 := by
  refine ((eq_adjoint_iff finTwoProj0 finTwoProj0).mpr fun x y ↦ ?_).symm
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, finTwoProj0_apply]
  simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, map_zero,
    zero_mul, add_zero, mul_zero]

private lemma norm_sq_finTwoProj0 (x : EuclideanSpace ℂ (Fin 2)) :
    ‖finTwoProj0 x‖ ^ 2 = ‖x 0‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [finTwoProj0_apply]

private noncomputable def finTwoBasisNat : ℕ → EuclideanSpace ℂ (Fin 2)
  | 0 => finTwoBasis 0
  | 1 => finTwoBasis 1
  | _ + 2 => 0

private lemma summable_finTwo_of_two {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (f : ℕ → α) (hf : ∀ n ≥ 2, f n = 0) :
    Summable f ∧ (∑' n, f n) = f 0 + f 1 := by
  have hzero : ∀ n ∉ Finset.range 2, f n = 0 := fun n hn ↦ by
    apply hf n
    simpa only [Finset.mem_range, not_lt] using hn
  have hsum : Summable f := summable_of_ne_finset_zero hzero
  have htsum : (∑' n, f n) = ∑ n ∈ Finset.range 2, f n := tsum_eq_sum hzero
  rw [htsum, Finset.sum_range_succ, Finset.sum_range_one]
  exact ⟨hsum, rfl⟩

private lemma summable_finTwo_of_one {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (f : ℕ → α) (hf : ∀ n ≥ 1, f n = 0) :
    Summable f ∧ (∑' n, f n) = f 0 := by
  have hzero : ∀ n ∉ Finset.range 1, f n = 0 := fun n hn ↦ by
    apply hf n
    simpa only [Finset.mem_range, not_lt] using hn
  have hsum : Summable f := summable_of_ne_finset_zero hzero
  have htsum : (∑' n, f n) = ∑ n ∈ Finset.range 1, f n := tsum_eq_sum hzero
  rw [htsum, Finset.sum_range_one]
  exact ⟨hsum, rfl⟩

end Helpers

/-! ### 1. Example 3.3 Counterexample and Sharp Bounds -/

section Example33

/-- Standard orthonormal basis vector `e_i` on `EuclideanSpace ℂ (Fin 4)`. -/
def ex33Basis (i : Fin 4) : EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 (fun j : Fin 4 ↦ if j = i then (1 : ℂ) else 0)

private lemma ex33Basis_apply (i j : Fin 4) :
    ex33Basis i j = if j = i then 1 else 0 := rfl

private lemma inner_ex33Basis_left (i : Fin 4) (x : EuclideanSpace ℂ (Fin 4)) :
    ⟪ex33Basis i, x⟫_ℂ = x i := by
  simp only [PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, ex33Basis_apply]
  fin_cases i <;> simp

private lemma inner_ex33Basis_right (i : Fin 4) (x : EuclideanSpace ℂ (Fin 4)) :
    ⟪x, ex33Basis i⟫_ℂ = (starRingEnd ℂ) (x i) := by
  rw [← inner_conj_symm, inner_ex33Basis_left]

/-- Finite-dimensional operator `K : ℂ⁴ →L[ℂ] ℂ⁴` acting on the standard basis by
`K e₀ = e₀`, `K e₁ = e₀`, `K e₂ = 2 e₁`, `K e₃ = 3 e₂`. -/
def ex33K : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0 + x 1, 2 * x 2, 3 * x 3, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }

private lemma ex33K_apply (x : EuclideanSpace ℂ (Fin 4)) (i : Fin 4) :
    ex33K x i = match i with
      | 0 => x 0 + x 1
      | 1 => 2 * x 2
      | 2 => 3 * x 3
      | 3 => 0 := by
  fin_cases i <;> rfl

/-- First witness sequence `X = {e₀, e₀, 2 e₁, 3 e₂}` on `EuclideanSpace ℂ (Fin 4)`. -/
def ex33X : Fin 4 → EuclideanSpace ℂ (Fin 4)
  | 0 => ex33Basis 0
  | 1 => ex33Basis 0
  | 2 => (2 : ℂ) • ex33Basis 1
  | 3 => (3 : ℂ) • ex33Basis 2

/-- Second witness sequence `Y = {e₀, e₀, e₁, e₂}` on `EuclideanSpace ℂ (Fin 4)`. -/
def ex33Y : Fin 4 → EuclideanSpace ℂ (Fin 4)
  | 0 => ex33Basis 0
  | 1 => ex33Basis 0
  | 2 => ex33Basis 1
  | 3 => ex33Basis 2

private lemma ex33K_adjoint_apply (x : EuclideanSpace ℂ (Fin 4)) (i : Fin 4) :
    ex33K.adjoint x i = match i with
      | 0 => x 0
      | 1 => x 0
      | 2 => 2 * x 1
      | 3 => 3 * x 2 := by
  let L : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ WithLp.toLp 2 ![z 0, z 0, 2 * z 1, 3 * z 2]
        map_add' := fun a b ↦ by ext j; fin_cases j <;> simp <;> ring
        map_smul' := fun c a ↦ by ext j; fin_cases j <;> simp <;> ring }
  have hL_apply : ∀ a : EuclideanSpace ℂ (Fin 4),
      L a 0 = a 0 ∧ L a 1 = a 0 ∧ L a 2 = 2 * a 1 ∧ L a 3 = 3 * a 2 :=
    fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩
  have hL : ex33K.adjoint = L := by
    refine ((eq_adjoint_iff L ex33K).mpr fun a b ↦ ?_).symm
    simp only [PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, ex33K_apply,
      (hL_apply a).1, (hL_apply a).2.1, (hL_apply a).2.2.1, (hL_apply a).2.2.2]
    simp only [map_mul, map_ofNat]
    ring
  rw [hL]
  fin_cases i <;> rfl

private lemma norm_sq_ex33K_adjoint (x : EuclideanSpace ℂ (Fin 4)) :
    ‖ex33K.adjoint x‖ ^ 2 = 2 * ‖x 0‖ ^ 2 + 4 * ‖x 1‖ ^ 2 + 9 * ‖x 2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [ex33K_adjoint_apply, norm_mul, norm_ofNat, mul_pow]
  ring

private lemma tsum_ex33_eq (x : EuclideanSpace ℂ (Fin 4)) :
    (∑' i : Fin 4, ⟪ex33X i, x⟫_ℂ * ⟪x, ex33Y i⟫_ℂ) =
      ((2 * ‖x 0‖ ^ 2 + 2 * ‖x 1‖ ^ 2 + 3 * ‖x 2‖ ^ 2 : ℝ) : ℂ) := by
  rw [tsum_fintype, Fin.sum_univ_four]
  simp only [ex33X, ex33Y, inner_smul_left, map_ofNat, inner_ex33Basis_left,
    inner_ex33Basis_right]
  have h0 : x 0 * (starRingEnd ℂ) (x 0) = ((‖x 0‖ ^ 2 : ℝ) : ℂ) := mul_conj_eq_norm_sq
  have h1 : x 1 * (starRingEnd ℂ) (x 1) = ((‖x 1‖ ^ 2 : ℝ) : ℂ) := mul_conj_eq_norm_sq
  have h2 : x 2 * (starRingEnd ℂ) (x 2) = ((‖x 2‖ ^ 2 : ℝ) : ℂ) := mul_conj_eq_norm_sq
  calc x 0 * (starRingEnd ℂ) (x 0) + x 0 * (starRingEnd ℂ) (x 0) +
        2 * x 1 * (starRingEnd ℂ) (x 1) + 3 * x 2 * (starRingEnd ℂ) (x 2)
      = 2 * (x 0 * (starRingEnd ℂ) (x 0)) + 2 * (x 1 * (starRingEnd ℂ) (x 1)) +
          3 * (x 2 * (starRingEnd ℂ) (x 2)) := by ring
    _ = ((2 * ‖x 0‖ ^ 2 + 2 * ‖x 1‖ ^ 2 + 3 * ‖x 2‖ ^ 2 : ℝ) : ℂ) := by
        rw [h0, h1, h2]; push_cast; ring

/-- Necessity of bounds on `ℂ⁴`: any valid `ex33K`-biframe bounds `(A, B)` for `(ex33X, ex33Y)`
satisfy `A ≤ 1 / 3` and `3 ≤ B`. -/
theorem ex33_bounds_necessary {A B : ℝ} (h : IsKBiframeWith ex33K ex33X ex33Y A B) :
    A ≤ 1 / 3 ∧ 3 ≤ B := by
  have hx := h.2.2 (ex33Basis 2)
  rw [tsum_ex33_eq, norm_sq_ex33K_adjoint] at hx
  have hnorm2 : ‖ex33Basis 2‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [ex33Basis_apply]
  have hcoord : ∀ j : Fin 4, ‖ex33Basis 2 j‖ ^ 2 = if j = 2 then 1 else 0 := fun j ↦ by
    fin_cases j <;> simp [ex33Basis_apply]
  have hlo : A * 9 ≤ 3 := by
    have h1 := complex_le_complex_of_real.mp hx.2.1
    simpa [hcoord] using h1
  have hhi : 3 ≤ B := by
    have h2 := complex_le_complex_of_real.mp hx.2.2
    simpa [hcoord, hnorm2] using h2
  exact ⟨by linarith, hhi⟩

/-- `(ex33X, ex33Y)` is *not* an `ex33K`-biframe with bounds `(1, 3)` (`A = 1` fails on the third
standard basis vector `ex33Basis 2`). -/
theorem ex33_not_isKBiframeWith_1_3 : ¬ IsKBiframeWith ex33K ex33X ex33Y 1 3 := fun h ↦ by
  have hle := (ex33_bounds_necessary h).1
  norm_num at hle

/-- Sharp bounds for `(ex33X, ex33Y)`: `(ex33X, ex33Y)` is an `ex33K`-biframe with sharp bounds
`(1 / 3, 3)`. -/
theorem ex33_isKBiframeWith_sharp : IsKBiframeWith ex33K ex33X ex33Y (1 / 3) 3 := by
  refine ⟨by norm_num, by norm_num, fun x ↦ ⟨Summable.of_finite, ?_, ?_⟩⟩
  · rw [tsum_ex33_eq, norm_sq_ex33K_adjoint, complex_le_complex_of_real]
    nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖, sq_nonneg ‖x 2‖]
  · rw [tsum_ex33_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, complex_le_complex_of_real]
    nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖, sq_nonneg ‖x 2‖, sq_nonneg ‖x 3‖]

end Example33

/-! ### 2. Proof of Theorem 3.8(1) Counterexample and Sharp Repair -/

section Theorem38

/-- Counterexample on the separable Hilbert space `EuclideanSpace ℂ (Fin 2)` with `ι = ℕ`:
there exist `K₁, K₂`, a `K₁`- and `K₂`-biframe `(X, Y)` with bounds `(A, B) = (C, D) = (1, 1)`,
scalars `α₁ = α₂ = 1`, and a vector `x` such that both the norm-squared inequality
`‖(α₁ • K₁ + α₂ • K₂)† x‖^2 ≤ ‖α₁‖^2 ‖K₁† x‖^2 + ‖α₂‖^2 ‖K₂† x‖^2` and the lower bound
`A * C / (C * ‖α₁‖^2 + A * ‖α₂‖^2)` fail. -/
theorem thm3_8_proof_bound_counterexample :
    ∃ (K₁ K₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (X Y : ℕ → EuclideanSpace ℂ (Fin 2)) (α₁ α₂ : ℂ) (A B C D : ℝ)
      (x : EuclideanSpace ℂ (Fin 2)),
      IsKBiframeWith K₁ X Y A B ∧ IsKBiframeWith K₂ X Y C D ∧
        ‖α₁‖ ^ 2 * ‖K₁.adjoint x‖ ^ 2 + ‖α₂‖ ^ 2 * ‖K₂.adjoint x‖ ^ 2 <
          ‖(α₁ • K₁ + α₂ • K₂).adjoint x‖ ^ 2 ∧
        ¬ IsKBiframeWith (α₁ • K₁ + α₂ • K₂) X Y
            (A * C / (C * ‖α₁‖ ^ 2 + A * ‖α₂‖ ^ 2)) (min B D) := by
  let I₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
  have hparseval : IsKBiframeWith I₂ finTwoBasisNat finTwoBasisNat 1 1 := by
    refine ⟨zero_lt_one, le_rfl, fun z ↦ ?_⟩
    have hsum := summable_finTwo_of_two
      (fun n ↦ ⟪finTwoBasisNat n, z⟫_ℂ * ⟪z, finTwoBasisNat n⟫_ℂ)
      fun n hn ↦ by
        rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
        simp [finTwoBasisNat]
    have htsum : (∑' n, ⟪finTwoBasisNat n, z⟫_ℂ * ⟪z, finTwoBasisNat n⟫_ℂ) =
        ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [hsum.2]
      simp only [finTwoBasisNat, inner_finTwoBasis_left, inner_finTwoBasis_right,
        mul_conj_eq_norm_sq]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      push_cast
      ring
    refine ⟨hsum.1, ?_, ?_⟩ <;> simp [I₂, htsum, ContinuousLinearMap.adjoint_one]
  refine ⟨I₂, I₂, finTwoBasisNat, finTwoBasisNat, 1, 1, 1, 1, 1, 1, finTwoBasis 0,
    hparseval, hparseval, ?_, ?_⟩
  · have hadj : ((1 : ℂ) • I₂ + (1 : ℂ) • I₂).adjoint = (2 : ℂ) • I₂ := by
      rw [one_smul, map_add, show I₂.adjoint = I₂ from ContinuousLinearMap.adjoint_one]
      apply ContinuousLinearMap.ext
      intro z
      have h21 : (2 : ℂ) = (1 : ℂ) + (1 : ℂ) := by norm_num
      rw [add_apply, smul_apply, h21, add_smul, one_smul]
    rw [hadj]
    have h2 : ‖((2 : ℂ) • I₂) (finTwoBasis 0)‖ ^ 2 = 4 := by
      rw [smul_apply, show I₂ (finTwoBasis 0) = finTwoBasis 0 from rfl,
        norm_smul, norm_ofNat, norm_finTwoBasis]
      norm_num
    rw [h2]
    simp only [I₂, ContinuousLinearMap.adjoint_one, one_apply_eq_self, norm_one, one_pow,
      one_mul, norm_finTwoBasis]
    norm_num
  · intro hkb
    have hx := (hkb.2.2 (finTwoBasis 0)).2.1
    have hsum := summable_finTwo_of_two
      (fun n ↦ ⟪finTwoBasisNat n, finTwoBasis 0⟫_ℂ * ⟪finTwoBasis 0, finTwoBasisNat n⟫_ℂ)
      fun n hn ↦ by
        rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
        simp [finTwoBasisNat]
    have htsum : (∑' n, ⟪finTwoBasisNat n, finTwoBasis 0⟫_ℂ * ⟪finTwoBasis 0, finTwoBasisNat n⟫_ℂ) =
        (1 : ℂ) := by
      rw [hsum.2]
      simp [finTwoBasisNat, inner_finTwoBasis_right, finTwoBasis_apply, norm_finTwoBasis]
    have hadj : ((1 : ℂ) • I₂ + (1 : ℂ) • I₂).adjoint (finTwoBasis 0) =
        (2 : ℂ) • finTwoBasis 0 := by
      simp only [I₂, one_smul, map_add, ContinuousLinearMap.adjoint_one,
        add_apply, one_apply_eq_self, two_smul]
    rw [htsum, hadj, norm_smul, norm_ofNat, norm_finTwoBasis, mul_one] at hx
    have hreal : (1 : ℝ) * 1 / (1 * ‖(1 : ℂ)‖ ^ 2 + 1 * ‖(1 : ℂ)‖ ^ 2) * (2 : ℝ) ^ 2 ≤ 1 := by
      simpa using complex_le_complex_of_real.mp hx
    norm_num at hreal

/-- Sharp linear-combination lower bound: if `(X, Y)` is a `K₁`-biframe with bounds `(A, B)` and
a `K₂`-biframe with bounds `(C, D)`, then for any scalars `α₁, α₂ : ℂ` (including `α₁ = α₂ = 0`),
`(X, Y)` is an `(α₁ • K₁ + α₂ • K₂)`-biframe with upper bound `min B D` and lower bound
`min (min B D) (A * C / (2 * (C * ‖α₁‖ ^ 2 + A * ‖α₂‖ ^ 2)))` when `α₁ ≠ 0 ∨ α₂ ≠ 0` (or
`min B D` when `α₁ = 0 ∧ α₂ = 0`). -/
theorem thm3_8_repaired_isKBiframeWith {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {K₁ K₂ : H →L[ℂ] H} {X Y : ι → H}
    {A B C D : ℝ} (α₁ α₂ : ℂ)
    (h₁ : IsKBiframeWith K₁ X Y A B) (h₂ : IsKBiframeWith K₂ X Y C D) :
    IsKBiframeWith (α₁ • K₁ + α₂ • K₂) X Y
      (if α₁ = 0 ∧ α₂ = 0 then min B D
       else min (min B D) (A * C / (2 * (C * ‖α₁‖ ^ 2 + A * ‖α₂‖ ^ 2))))
      (min B D) := by
  have hA : 0 < A := h₁.1
  have hC : 0 < C := h₂.1
  have hBD : 0 < min B D := lt_min (h₁.1.trans_le h₁.2.1) (h₂.1.trans_le h₂.2.1)
  have hupper : ∀ x : H, ∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ ≤ ((min B D * ‖x‖ ^ 2 : ℝ) : ℂ) :=
    fun x ↦ by
      rcases min_choice B D with hmin | hmin <;> rw [hmin]
      · exact (h₁.2.2 x).2.2
      · exact (h₂.2.2 x).2.2
  split_ifs with h0
  · refine ⟨hBD, le_rfl, fun x ↦ ⟨(h₁.2.2 x).1, ?_, hupper x⟩⟩
    rw [h0.1, h0.2, zero_smul, zero_smul, add_zero, map_zero, zero_apply]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Complex.ofReal_zero]
    have hnonneg : (0 : ℂ) ≤ ((A * ‖K₁.adjoint x‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast mul_nonneg hA.le (sq_nonneg _)
    exact hnonneg.trans (h₁.2.2 x).2.1
  · have hsum_pos : 0 < C * ‖α₁‖ ^ 2 + A * ‖α₂‖ ^ 2 := by
      rcases not_and_or.mp h0 with hne₁ | hne₂
      · have hpos₁ : 0 < C * ‖α₁‖ ^ 2 := mul_pos hC (sq_pos_of_pos (norm_pos_iff.mpr hne₁))
        linarith [mul_nonneg hA.le (sq_nonneg ‖α₂‖)]
      · have hpos₂ : 0 < A * ‖α₂‖ ^ 2 := mul_pos hA (sq_pos_of_pos (norm_pos_iff.mpr hne₂))
        linarith [mul_nonneg hC.le (sq_nonneg ‖α₁‖)]
    have hpos_den : 0 < 2 * (C * ‖α₁‖ ^ 2 + A * ‖α₂‖ ^ 2) := by linarith
    have hpos_lo : 0 < A * C / (2 * (C * ‖α₁‖ ^ 2 + A * ‖α₂‖ ^ 2)) :=
      div_pos (mul_pos hA hC) hpos_den
    refine ⟨lt_min hBD hpos_lo, min_le_left _ _, fun x ↦ ⟨(h₁.2.2 x).1, ?_, hupper x⟩⟩
    have hnorm : ‖(α₁ • K₁ + α₂ • K₂).adjoint x‖ ^ 2 ≤
        2 * (‖α₁‖ ^ 2 * ‖K₁.adjoint x‖ ^ 2 + ‖α₂‖ ^ 2 * ‖K₂.adjoint x‖ ^ 2) := by
      rw [map_add, map_smulₛₗ, map_smulₛₗ, add_apply, smul_apply, smul_apply]
      have htri : ‖(starRingEnd ℂ) α₁ • K₁.adjoint x + (starRingEnd ℂ) α₂ • K₂.adjoint x‖ ≤
          ‖α₁‖ * ‖K₁.adjoint x‖ + ‖α₂‖ * ‖K₂.adjoint x‖ := by
        refine (norm_add_le _ _).trans ?_
        simp only [norm_smul, Complex.norm_conj, le_refl]
      have hsq : ‖(starRingEnd ℂ) α₁ • K₁.adjoint x + (starRingEnd ℂ) α₂ • K₂.adjoint x‖ ^ 2 ≤
          (‖α₁‖ * ‖K₁.adjoint x‖ + ‖α₂‖ * ‖K₂.adjoint x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have halg : (‖α₁‖ * ‖K₁.adjoint x‖ + ‖α₂‖ * ‖K₂.adjoint x‖) ^ 2 ≤
          2 * (‖α₁‖ ^ 2 * ‖K₁.adjoint x‖ ^ 2 + ‖α₂‖ ^ 2 * ‖K₂.adjoint x‖ ^ 2) := by
        nlinarith [sq_nonneg (‖α₁‖ * ‖K₁.adjoint x‖ - ‖α₂‖ * ‖K₂.adjoint x‖)]
      exact hsq.trans halg
    have hreal_sum : ∃ S : ℝ, (∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ) = (S : ℂ) ∧
        A * ‖K₁.adjoint x‖ ^ 2 ≤ S ∧ C * ‖K₂.adjoint x‖ ^ 2 ≤ S := by
      have h0S : (0 : ℂ) ≤ ∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ :=
        (show (0 : ℂ) ≤ ((A * ‖K₁.adjoint x‖ ^ 2 : ℝ) : ℂ) from by
          exact_mod_cast mul_nonneg hA.le (sq_nonneg _)).trans (h₁.2.2 x).2.1
      have him : (∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ).im = 0 := (Complex.le_def.mp h0S).2.symm
      refine ⟨(∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ).re, Complex.ext rfl (by simp [him]), ?_, ?_⟩
      · have hle₁ := (h₁.2.2 x).2.1
        rw [Complex.le_def, Complex.ofReal_re] at hle₁
        exact hle₁.1
      · have hle₂ := (h₂.2.2 x).2.1
        rw [Complex.le_def, Complex.ofReal_re] at hle₂
        exact hle₂.1
    obtain ⟨S, hS_eq, hS₁, hS₂⟩ := hreal_sum
    rw [hS_eq, complex_le_complex_of_real]
    have hK₁ : ‖K₁.adjoint x‖ ^ 2 ≤ S / A := (le_div_iff₀' hA).mpr hS₁
    have hK₂ : ‖K₂.adjoint x‖ ^ 2 ≤ S / C := (le_div_iff₀' hC).mpr hS₂
    have hcombined : ‖(α₁ • K₁ + α₂ • K₂).adjoint x‖ ^ 2 ≤
        2 * (C * ‖α₁‖ ^ 2 + A * ‖α₂‖ ^ 2) / (A * C) * S := by
      calc ‖(α₁ • K₁ + α₂ • K₂).adjoint x‖ ^ 2
          ≤ 2 * (‖α₁‖ ^ 2 * ‖K₁.adjoint x‖ ^ 2 + ‖α₂‖ ^ 2 * ‖K₂.adjoint x‖ ^ 2) := hnorm
        _ ≤ 2 * (‖α₁‖ ^ 2 * (S / A) + ‖α₂‖ ^ 2 * (S / C)) := by gcongr
        _ = 2 * (C * ‖α₁‖ ^ 2 + A * ‖α₂‖ ^ 2) / (A * C) * S := by
            have hAne : A ≠ 0 := hA.ne'
            have hCne : C ≠ 0 := hC.ne'
            field_simp [hAne, hCne]
    have hmin_le : min (min B D) (A * C / (2 * (C * ‖α₁‖ ^ 2 + A * ‖α₂‖ ^ 2))) ≤
        A * C / (2 * (C * ‖α₁‖ ^ 2 + A * ‖α₂‖ ^ 2)) := min_le_right _ _
    have hscaled : A * C / (2 * (C * ‖α₁‖ ^ 2 + A * ‖α₂‖ ^ 2)) *
        ‖(α₁ • K₁ + α₂ • K₂).adjoint x‖ ^ 2 ≤ S := by
      calc A * C / (2 * (C * ‖α₁‖ ^ 2 + A * ‖α₂‖ ^ 2)) *
            ‖(α₁ • K₁ + α₂ • K₂).adjoint x‖ ^ 2
          ≤ A * C / (2 * (C * ‖α₁‖ ^ 2 + A * ‖α₂‖ ^ 2)) *
              (2 * (C * ‖α₁‖ ^ 2 + A * ‖α₂‖ ^ 2) / (A * C) * S) := by
              gcongr
        _ = S := by
              have hAne : A ≠ 0 := hA.ne'
              have hCne : C ≠ 0 := hC.ne'
              have hdenne : 2 * (C * ‖α₁‖ ^ 2 + A * ‖α₂‖ ^ 2) ≠ 0 := hpos_den.ne'
              have hsumne : C * ‖α₁‖ ^ 2 + A * ‖α₂‖ ^ 2 ≠ 0 := hsum_pos.ne'
              field_simp [hAne, hCne, hdenne, hsumne]
    exact (mul_le_mul_of_nonneg_right hmin_le (sq_nonneg _)).trans hscaled

end Theorem38

/-! ### 3. Theorem 3.15 Counterexample and Sharp Repair -/

section Theorem315

private noncomputable def finTwoRankOneW : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![1, 2]

private lemma finTwoRankOneW_apply (i : Fin 2) :
    finTwoRankOneW i = if i = 0 then 1 else 2 := by
  fin_cases i <;> rfl

private noncomputable def finTwoPerturbOp :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ x + ⟪finTwoRankOneW, x⟫_ℂ • finTwoRankOneW
      map_add' := fun x y ↦ by rw [inner_add_right, add_smul]; abel
      map_smul' := fun c x ↦ by
        rw [inner_smul_right, smul_add, smul_smul, RingHom.id_apply] }

private lemma finTwoPerturbOp_apply (x : EuclideanSpace ℂ (Fin 2)) :
    finTwoPerturbOp x = x + ⟪finTwoRankOneW, x⟫_ℂ • finTwoRankOneW := rfl

private lemma finTwoPerturbOp_coord (x : EuclideanSpace ℂ (Fin 2)) :
    finTwoPerturbOp x 0 = 2 * x 0 + 2 * x 1 ∧
      finTwoPerturbOp x 1 = 2 * x 0 + 5 * x 1 := by
  have hinner : ⟪finTwoRankOneW, x⟫_ℂ = x 0 + 2 * x 1 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, finTwoRankOneW_apply]
    simp only [Fin.isValue, ↓reduceIte, map_one, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, map_ofNat]
    ring
  simp only [finTwoPerturbOp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    finTwoRankOneW_apply, hinner]
  constructor <;> simp <;> ring

private lemma finTwoPerturbOp_adjoint : finTwoPerturbOp.adjoint = finTwoPerturbOp := by
  refine ((eq_adjoint_iff finTwoPerturbOp finTwoPerturbOp).mpr fun x y ↦ ?_).symm
  simp only [finTwoPerturbOp_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_conj_symm]
  ring

private lemma finTwoPerturbOp_inner_self (x : EuclideanSpace ℂ (Fin 2)) :
    ⟪finTwoPerturbOp x, x⟫_ℂ = ((‖x‖ ^ 2 + ‖⟪finTwoRankOneW, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  have hinner_sq : (starRingEnd ℂ) ⟪finTwoRankOneW, x⟫_ℂ * ⟪finTwoRankOneW, x⟫_ℂ =
      ((‖⟪finTwoRankOneW, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := conj_mul_self_eq_norm_sq
  rw [finTwoPerturbOp_apply, inner_add_left, inner_smul_left, inner_self_eq_norm_sq_to_K,
    hinner_sq]
  push_cast
  rfl

private lemma finTwoPerturbOp_isPositive : finTwoPerturbOp.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  rw [finTwoPerturbOp_inner_self x]
  refine ⟨rfl, add_nonneg (sq_nonneg _) (sq_nonneg _)⟩

private lemma finTwoPerturbOp_isStrictlyPositive : IsStrictlyPositive finTwoPerturbOp := by
  refine ContinuousLinearMap.isStrictlyPositive_of_lowerFormBoundOn
    finTwoPerturbOp_isPositive.isSelfAdjoint zero_lt_one ?_
  rw [ContinuousLinearMap.lowerFormBoundOn_iff]
  intro x _
  rw [finTwoPerturbOp_inner_self x, RCLike.re_to_complex, Complex.ofReal_re, one_mul]
  exact le_add_of_nonneg_right (sq_nonneg _)

private noncomputable def finTwoE0Nat : ℕ → EuclideanSpace ℂ (Fin 2)
  | 0 => finTwoBasis 0
  | _ + 1 => 0

private lemma thm3_15_pow_real_coords (n : ℕ) (hn : 1 ≤ n) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (finTwoPerturbOp ^ n) (finTwoBasis 0) 0 = (a : ℂ) ∧
      (finTwoPerturbOp ^ n) (finTwoBasis 0) 1 = (b : ℂ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨2, 2, by norm_num, by norm_num, ?_, ?_⟩
    · simp [pow_one, (finTwoPerturbOp_coord (finTwoBasis 0)).1, finTwoBasis_apply]
    · simp [pow_one, (finTwoPerturbOp_coord (finTwoBasis 0)).2, finTwoBasis_apply]
  | succ k hk ih =>
    obtain ⟨a, b, ha, hb, h0, h1⟩ := ih
    refine ⟨2 * a + 2 * b, 2 * a + 5 * b, by linarith, by linarith, ?_, ?_⟩
    · have hpow : (finTwoPerturbOp ^ (k + 1)) (finTwoBasis 0) =
          finTwoPerturbOp ((finTwoPerturbOp ^ k) (finTwoBasis 0)) := by
        rw [pow_succ', mul_apply_eq_comp]
      rw [hpow, (finTwoPerturbOp_coord _).1, h0, h1]
      push_cast; ring
    · have hpow : (finTwoPerturbOp ^ (k + 1)) (finTwoBasis 0) =
          finTwoPerturbOp ((finTwoPerturbOp ^ k) (finTwoBasis 0)) := by
        rw [pow_succ', mul_apply_eq_comp]
      rw [hpow, (finTwoPerturbOp_coord _).2, h0, h1]
      push_cast; ring

/-- Counterexample to positive-operator perturbations without commutativity: there exist a
closed-range nonzero operator `K`, a Parseval `K`-biframe `(X, Y)` on `EuclideanSpace ℂ (Fin 2)`
with `ι = ℕ`, and a strictly positive operator `T` (`T.IsPositive` and `IsStrictlyPositive T`)
such that `(X + T X, Y + T Y)` is *not* a `K`-biframe, `(X + T^n X, Y + T^n Y)` fails to be a
`K`-biframe for every `n ≥ 1`, and `biframeCLM X Y ≤ (1 + T) ∘L biframeCLM X Y ∘L (1 + T)†`
fails. -/
theorem thm3_15_counterexample :
    ∃ (K T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (X Y : ℕ → EuclideanSpace ℂ (Fin 2)),
      IsParsevalKBiframe K X Y ∧ K ≠ 0 ∧
        IsClosed (K.range : Set (EuclideanSpace ℂ (Fin 2))) ∧
        T.IsPositive ∧ IsStrictlyPositive T ∧
        ¬ IsKBiframe K (fun i ↦ X i + T (X i)) (fun i ↦ Y i + T (Y i)) ∧
        (∀ n : ℕ, 1 ≤ n →
          ¬ IsKBiframe K (fun i ↦ X i + (T ^ n) (X i)) (fun i ↦ Y i + (T ^ n) (Y i))) ∧
        ¬ (biframeCLM X Y ≤ (1 + T) ∘L biframeCLM X Y ∘L (1 + T).adjoint) := by
  let K := finTwoProj0
  let T := finTwoPerturbOp
  let X := finTwoE0Nat
  have hparseval : IsParsevalKBiframe K X X := by
    refine ⟨zero_lt_one, fun z ↦ ?_⟩
    have hsum := summable_finTwo_of_one
      (fun i ↦ ⟪X i, z⟫_ℂ * ⟪z, X i⟫_ℂ)
      fun i hi ↦ by
        rcases Nat.exists_eq_add_of_le' hi with ⟨k, rfl⟩
        simp [X, finTwoE0Nat]
    refine ⟨hsum.1, ?_⟩
    rw [hsum.2]
    simp only [X, finTwoE0Nat, inner_finTwoBasis_left, inner_finTwoBasis_right,
      mul_conj_eq_norm_sq, one_mul, K, finTwoProj0_adjoint, norm_sq_finTwoProj0]
  have hKne : K ≠ 0 := fun h0 ↦ by
    have hv := congrArg
      (fun f : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ f (finTwoBasis 0) 0) h0
    simp [K, finTwoProj0_apply, finTwoBasis_apply] at hv
  have hKclosed : IsClosed (K.range : Set (EuclideanSpace ℂ (Fin 2))) :=
    Submodule.isClosed_of_finiteDimensional _
  have hpow_fail : ∀ n : ℕ, 1 ≤ n →
      ¬ IsKBiframe K (fun i ↦ X i + (T ^ n) (X i)) (fun i ↦ X i + (T ^ n) (X i)) := by
    intro n hn ⟨A, _, hkb⟩
    obtain ⟨a, b, _, hb, h0, h1⟩ := thm3_15_pow_real_coords n hn
    let x : EuclideanSpace ℂ (Fin 2) :=
      (b : ℂ) • finTwoBasis 0 - ((1 + a : ℝ) : ℂ) • finTwoBasis 1
    have hx0 : x 0 = (b : ℂ) := by simp [x, finTwoBasis_apply]
    have hx1 : x 1 = -((1 + a : ℝ) : ℂ) := by simp [x, finTwoBasis_apply]
    have hinner0 : ⟪finTwoBasis 0 + (T ^ n) (finTwoBasis 0), x⟫_ℂ = 0 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, PiLp.add_apply,
        finTwoBasis_apply, hx0, hx1]
      rw [h0, h1]
      simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, zero_add]
      simp only [map_add, map_one, Complex.conj_ofReal]
      push_cast
      ring
    have hsum := summable_finTwo_of_one
      (fun i ↦ ⟪X i + (T ^ n) (X i), x⟫_ℂ * ⟪x, X i + (T ^ n) (X i)⟫_ℂ)
      fun i hi ↦ by
        rcases Nat.exists_eq_add_of_le' hi with ⟨k, rfl⟩
        simp [X, finTwoE0Nat]
    have htsum0 : (∑' i, ⟪X i + (T ^ n) (X i), x⟫_ℂ * ⟪x, X i + (T ^ n) (X i)⟫_ℂ) = 0 := by
      rw [hsum.2]
      simp [X, finTwoE0Nat, hinner0]
    have hKx : ‖K.adjoint x‖ ^ 2 = b ^ 2 := by
      rw [finTwoProj0_adjoint, norm_sq_finTwoProj0, hx0, Complex.norm_real,
        Real.norm_of_nonneg hb.le]
    have hle := (hkb.2.2 x).2.1
    rw [htsum0, Complex.le_def, Complex.ofReal_re, Complex.zero_re] at hle
    have hle_real : A * ‖K.adjoint x‖ ^ 2 ≤ 0 := hle.1
    rw [hKx] at hle_real
    nlinarith [hkb.1, sq_pos_of_pos hb]
  have h1_fail : ¬ IsKBiframe K (fun i ↦ X i + T (X i)) (fun i ↦ X i + T (X i)) := by
    simpa [pow_one] using hpow_fail 1 le_rfl
  have hloewner_fail : ¬ (biframeCLM X X ≤ (1 + T) ∘L biframeCLM X X ∘L (1 + T).adjoint) := by
    intro hle
    have hupper : IsUpperBiframeWith X X (max 1 (1 * ‖K‖ ^ 2)) :=
      hparseval.isKBiframeWith.isUpperBiframeWith
    have hS : biframeCLM X X = K := by
      ext z i
      rw [biframeCLM_apply_eq_tsum hupper z]
      have hsum := summable_finTwo_of_one (fun k ↦ ⟪X k, z⟫_ℂ • X k) fun k hk ↦ by
        rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
        simp [X, finTwoE0Nat]
      rw [hsum.2]
      fin_cases i <;> simp [X, finTwoE0Nat, K, finTwoProj0_apply, inner_finTwoBasis_left,
        finTwoBasis_apply]
    let x : EuclideanSpace ℂ (Fin 2) := (2 : ℂ) • finTwoBasis 0 - (3 : ℂ) • finTwoBasis 1
    have hdiff := (ContinuousLinearMap.le_def.mp hle).2 x
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub,
      sub_nonneg, hS] at hdiff
    have h1Tx : (1 + T).adjoint x = (1 + T) x := by
      simp [map_add, ContinuousLinearMap.adjoint_one, T, finTwoPerturbOp_adjoint]
    have hx0 : x 0 = 2 := by simp [x, finTwoBasis_apply]
    have hx1 : x 1 = -3 := by simp [x, finTwoBasis_apply]
    have hLHS : RCLike.re ⟪K x, x⟫_ℂ = 4 := by
      have hKx : K x = (2 : ℂ) • finTwoBasis 0 := by
        ext i; fin_cases i <;> simp [K, finTwoProj0_apply, hx0, finTwoBasis_apply]
      rw [hKx, inner_smul_left, inner_finTwoBasis_left, hx0]
      norm_num
    have hK1Tx : K ((1 + T).adjoint x) = 0 := by
      rw [h1Tx]
      ext i
      have hcoord0 : ((1 + T) x) 0 = 0 := by
        simp only [add_apply, one_apply_eq_self, PiLp.add_apply, T,
          (finTwoPerturbOp_coord x).1, hx0, hx1]
        ring
      fin_cases i
      · change finTwoProj0 ((1 + T) x) 0 = 0
        rw [finTwoProj0_apply]
        simpa only [↓reduceIte] using hcoord0
      · change finTwoProj0 ((1 + T) x) 1 = 0
        rw [finTwoProj0_apply]
        simp only [Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
    have hRHS : RCLike.re ⟪((1 + T) ∘L K ∘L (1 + T).adjoint) x, x⟫_ℂ = 0 := by
      have h0 : ((1 + T) ∘L K ∘L (1 + T).adjoint) x = 0 := by
        simp only [comp_apply, hK1Tx, map_zero]
      rw [h0, inner_zero_left, map_zero]
    rw [hLHS, hRHS] at hdiff
    norm_num at hdiff
  exact ⟨K, T, X, X, hparseval, hKne, hKclosed, finTwoPerturbOp_isPositive,
    finTwoPerturbOp_isStrictlyPositive, h1_fail, hpow_fail, hloewner_fail⟩

private lemma isPositive_pow_of_isPositive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : T.IsPositive) (n : ℕ) : (T ^ n).IsPositive := by
  have hsa : IsSelfAdjoint T := hT.isSelfAdjoint
  rw [ContinuousLinearMap.isPositive_iff_complex] at hT ⊢
  intro x
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hmsa : (T ^ m).adjoint = T ^ m := (hsa.pow m).adjoint_eq
    have hpow : T ^ (2 * m) = (T ^ m).adjoint ∘L (T ^ m) := by
      rw [hmsa, ← ContinuousLinearMap.mul_def, ← pow_add, two_mul]
    rw [hpow, comp_apply, adjoint_inner_left, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      RCLike.ofReal_re]
    exact ⟨rfl, sq_nonneg _⟩
  · have hmsa : (T ^ m).adjoint = T ^ m := (hsa.pow m).adjoint_eq
    have hpow : T ^ (2 * m + 1) = (T ^ m).adjoint ∘L T ∘L (T ^ m) := by
      rw [hmsa, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def]
      rw [two_mul, pow_add, pow_add, pow_one, mul_assoc]
      congr 1
      exact (pow_succ T m).symm.trans (pow_succ' T m)
    rw [hpow, comp_apply, comp_apply, adjoint_inner_left]
    exact hT ((T ^ m) x)

/-- Repaired positive-operator perturbation: if `(X, Y)` is a `K`-biframe with bounds `(A, B)`
and `T : H →L[ℂ] H` is a positive operator (`T.IsPositive`) commuting with `K` (`Commute T K`),
then for every `n : ℕ`, `(X + T^n X, Y + T^n Y)` is a `K`-biframe with bounds
`(A, max B (B * ‖1 + T ^ n‖ ^ 2))`. -/
theorem thm3_15_repaired_of_commute {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {K T : H →L[ℂ] H} {X Y : ι → H}
    {A B : ℝ} (hkb : IsKBiframeWith K X Y A B) (hT : T.IsPositive) (hcomm : Commute T K)
    (n : ℕ) :
    IsKBiframeWith K (fun i ↦ X i + (T ^ n) (X i)) (fun i ↦ Y i + (T ^ n) (Y i))
      A (max B (B * ‖(1 : H →L[ℂ] H) + T ^ n‖ ^ 2)) := by
  have hTn_pos : (T ^ n).IsPositive := isPositive_pow_of_isPositive hT n
  have hTn_pos_c := hTn_pos
  rw [ContinuousLinearMap.isPositive_iff_complex] at hTn_pos_c
  have hTn_sa : (T ^ n).adjoint = T ^ n := hTn_pos.isSelfAdjoint.adjoint_eq
  have hcomm_n : Commute (T ^ n) K := hcomm.pow_left n
  have hcomm_adj : (1 + T ^ n).adjoint ∘L K.adjoint = K.adjoint ∘L (1 + T ^ n).adjoint := by
    have heq : (1 + T ^ n) ∘L K = K ∘L (1 + T ^ n) := by
      ext z
      simp only [comp_apply, add_apply, one_apply_eq_self, map_add]
      rw [show (T ^ n) (K z) = K ((T ^ n) z) from DFunLike.congr_fun hcomm_n.eq z]
    have hadj := congrArg ContinuousLinearMap.adjoint heq
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp] at hadj
    exact hadj.symm
  have hnorm_add : ∀ y : H, ‖y‖ ^ 2 ≤ ‖(1 + T ^ n) y‖ ^ 2 := fun y ↦ by
    set r : ℝ := RCLike.re ⟪(T ^ n) y, y⟫_ℂ
    have hre : 0 ≤ r := (hTn_pos_c y).2
    have him : ⟪(T ^ n) y, y⟫_ℂ = (r : ℂ) := (hTn_pos_c y).1.symm
    have hconj : ⟪y, (T ^ n) y⟫_ℂ = (starRingEnd ℂ) ⟪(T ^ n) y, y⟫_ℂ :=
      (inner_conj_symm y ((T ^ n) y)).symm
    have him' : (starRingEnd ℂ) ⟪(T ^ n) y, y⟫_ℂ = (r : ℂ) := by
      rw [him, Complex.conj_ofReal]
    have hadd_conj : ⟪y, (T ^ n) y⟫_ℂ + ⟪(T ^ n) y, y⟫_ℂ = 2 * (r : ℂ) := by
      calc ⟪y, (T ^ n) y⟫_ℂ + ⟪(T ^ n) y, y⟫_ℂ
          = (r : ℂ) + (r : ℂ) := by rw [hconj, him', him]
        _ = 2 * (r : ℂ) := by ring
    have hexpand_c : ⟪(1 + T ^ n) y, (1 + T ^ n) y⟫_ℂ =
        ⟪y, y⟫_ℂ + 2 * (r : ℂ) + ⟪(T ^ n) y, (T ^ n) y⟫_ℂ := by
      rw [add_apply, one_apply_eq_self, inner_add_left, inner_add_right, inner_add_right]
      calc ⟪y, y⟫_ℂ + ⟪y, (T ^ n) y⟫_ℂ + (⟪(T ^ n) y, y⟫_ℂ + ⟪(T ^ n) y, (T ^ n) y⟫_ℂ)
          = ⟪y, y⟫_ℂ + (⟪y, (T ^ n) y⟫_ℂ + ⟪(T ^ n) y, y⟫_ℂ) + ⟪(T ^ n) y, (T ^ n) y⟫_ℂ := by
              ring
        _ = ⟪y, y⟫_ℂ + 2 * (r : ℂ) + ⟪(T ^ n) y, (T ^ n) y⟫_ℂ := by
              rw [hadd_conj]
    have hnorm_c : ∀ z : H, (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := fun z ↦ by
      change RCLike.re ⟪z, z⟫_ℂ = ‖z‖ ^ 2
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have hre_eq := congrArg Complex.re hexpand_c
    simp only [Complex.add_re, hnorm_c] at hre_eq
    have hre2 : (2 * (r : ℂ)).re = 2 * r := by norm_cast
    rw [hre2] at hre_eq
    linarith [hre_eq, sq_nonneg ‖(T ^ n) y‖]
  refine ⟨hkb.1, hkb.2.1.trans (le_max_left _ _), fun x ↦ ?_⟩
  set U : H →L[ℂ] H := 1 + T ^ n
  have hUadj : U.adjoint = U := by
    simp only [U, map_add, ContinuousLinearMap.adjoint_one, hTn_sa]
  have hrew : (fun i ↦ ⟪X i + (T ^ n) (X i), x⟫_ℂ * ⟪x, Y i + (T ^ n) (Y i)⟫_ℂ) =
      fun i ↦ ⟪X i, U.adjoint x⟫_ℂ * ⟪U.adjoint x, Y i⟫_ℂ := by
    ext i
    have hX : X i + (T ^ n) (X i) = U (X i) := rfl
    have hY : Y i + (T ^ n) (Y i) = U (Y i) := rfl
    rw [hX, hY, ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_left]
  rw [hrew]
  refine ⟨(hkb.2.2 (U.adjoint x)).1, ?_, ?_⟩
  · have hKeq : K.adjoint (U.adjoint x) = U (K.adjoint x) := by
      have h0 := DFunLike.congr_fun hcomm_adj x
      rw [comp_apply, comp_apply] at h0
      rw [← h0, hUadj]
    have hKnorm : ‖K.adjoint x‖ ^ 2 ≤ ‖K.adjoint (U.adjoint x)‖ ^ 2 := by
      rw [hKeq]
      exact hnorm_add (K.adjoint x)
    have hmul : A * ‖K.adjoint x‖ ^ 2 ≤ A * ‖K.adjoint (U.adjoint x)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hKnorm hkb.1.le
    exact (complex_le_complex_of_real.mpr hmul).trans (hkb.2.2 (U.adjoint x)).2.1
  · have hhi := (hkb.2.2 (U.adjoint x)).2.2
    have hnormU : ‖U.adjoint x‖ ≤ ‖U‖ * ‖x‖ := by
      simpa only [LinearIsometryEquiv.norm_map] using U.adjoint.le_opNorm x
    have hB0 : 0 ≤ B := (hkb.1.trans_le hkb.2.1).le
    have hsqU : B * ‖U.adjoint x‖ ^ 2 ≤ max B (B * ‖U‖ ^ 2) * ‖x‖ ^ 2 := by
      have h1 : B * ‖U.adjoint x‖ ^ 2 ≤ B * (‖U‖ * ‖x‖) ^ 2 := by gcongr
      have h2 : B * (‖U‖ * ‖x‖) ^ 2 = (B * ‖U‖ ^ 2) * ‖x‖ ^ 2 := by ring
      have h3 : (B * ‖U‖ ^ 2) * ‖x‖ ^ 2 ≤ max B (B * ‖U‖ ^ 2) * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      exact h1.trans (h2 ▸ h3)
    exact hhi.trans (by exact_mod_cast hsqU)

end Theorem315

/-! ### 4. Theorem 4.2 Counterexamples and Sharp Repairs -/

section Theorem42

private noncomputable def finTwoSkewedNat : ℕ → EuclideanSpace ℂ (Fin 2)
  | 0 => finTwoBasis 0 + finTwoBasis 1
  | 1 => finTwoBasis 1
  | _ + 2 => 0

/-- Counterexample showing `K.range` need not be invariant under `biframeCLM X Y`: even when `K`
has closed range and `(X, Y)` is both an ordinary biframe and a `K`-biframe, `biframeCLM X Y`
need not preserve `K.range`. -/
theorem thm4_2_not_range_invariant :
    ∃ (K : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (X Y : ℕ → EuclideanSpace ℂ (Fin 2)),
      IsClosed (K.range : Set (EuclideanSpace ℂ (Fin 2))) ∧
        IsBiframe X Y ∧ IsKBiframe K X Y ∧
        ¬ (∀ x ∈ K.range, biframeCLM X Y x ∈ K.range) := by
  let K := finTwoProj0
  let X := finTwoSkewedNat
  have hKclosed : IsClosed (K.range : Set (EuclideanSpace ℂ (Fin 2))) :=
    Submodule.isClosed_of_finiteDimensional _
  have hsum_fn : ∀ z : EuclideanSpace ℂ (Fin 2),
      Summable (fun i ↦ ⟪X i, z⟫_ℂ * ⟪z, X i⟫_ℂ) ∧
        (∑' i, ⟪X i, z⟫_ℂ * ⟪z, X i⟫_ℂ) =
          ((‖z 0 + z 1‖ ^ 2 + ‖z 1‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    have hsum := summable_finTwo_of_two
      (fun i ↦ ⟪X i, z⟫_ℂ * ⟪z, X i⟫_ℂ)
      fun i hi ↦ by
        rcases Nat.exists_eq_add_of_le' hi with ⟨k, rfl⟩
        simp [X, finTwoSkewedNat]
    refine ⟨hsum.1, ?_⟩
    rw [hsum.2]
    simp only [X, finTwoSkewedNat, inner_add_left, inner_add_right, inner_finTwoBasis_left,
      inner_finTwoBasis_right]
    rw [show (z 0 + z 1) * ((starRingEnd ℂ) (z 0) + (starRingEnd ℂ) (z 1)) =
        ((‖z 0 + z 1‖ ^ 2 : ℝ) : ℂ) by rw [← map_add]; exact mul_conj_eq_norm_sq]
    rw [mul_conj_eq_norm_sq]
    push_cast
    ring
  have hbounds : ∀ z : EuclideanSpace ℂ (Fin 2),
      (1 / 3 : ℝ) * ‖z‖ ^ 2 ≤ ‖z 0 + z 1‖ ^ 2 + ‖z 1‖ ^ 2 ∧
        ‖z 0 + z 1‖ ^ 2 + ‖z 1‖ ^ 2 ≤ 3 * ‖z‖ ^ 2 := fun z ↦ by
    have hnorm : ‖z‖ ^ 2 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have htri : ‖z 0 + z 1‖ ≤ ‖z 0‖ + ‖z 1‖ := norm_add_le _ _
    have htri' : ‖z 0‖ ≤ ‖z 0 + z 1‖ + ‖z 1‖ := by
      simpa [add_sub_cancel_right] using norm_sub_le (z 0 + z 1) (z 1)
    have hsq1 : ‖z 0 + z 1‖ ^ 2 ≤ 2 * ‖z 0‖ ^ 2 + 2 * ‖z 1‖ ^ 2 := by
      have hsq : ‖z 0 + z 1‖ ^ 2 ≤ (‖z 0‖ + ‖z 1‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖z 0‖ - ‖z 1‖)]
    have hsq2 : ‖z 0‖ ^ 2 ≤ ‖z 0 + z 1‖ ^ 2 + 2 * ‖z 0 + z 1‖ * ‖z 1‖ + ‖z 1‖ ^ 2 := by
      have hsq : ‖z 0‖ ^ 2 ≤ (‖z 0 + z 1‖ + ‖z 1‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri' 2
      linarith
    have hcross : 2 * ‖z 0 + z 1‖ * ‖z 1‖ ≤ 2 * ‖z 0 + z 1‖ ^ 2 + ‖z 1‖ ^ 2 / 2 := by
      nlinarith [sq_nonneg (2 * ‖z 0 + z 1‖ - ‖z 1‖)]
    constructor
    · rw [hnorm]
      nlinarith [sq_nonneg ‖z 0 + z 1‖, sq_nonneg ‖z 1‖]
    · rw [hnorm]
      nlinarith [sq_nonneg ‖z 0‖, sq_nonneg ‖z 1‖]
  have hBiframe : IsBiframe X X := by
    refine ⟨1 / 3, 3, by norm_num, by norm_num, fun z ↦ ⟨(hsum_fn z).1, ?_, ?_⟩⟩
    · rw [(hsum_fn z).2, ContinuousLinearMap.adjoint_one, one_apply_eq_self,
        complex_le_complex_of_real]
      exact (hbounds z).1
    · rw [(hsum_fn z).2, complex_le_complex_of_real]
      exact (hbounds z).2
  have hKbiframeWith : IsKBiframeWith K X X (1 / 3) 3 := by
    refine ⟨by norm_num, by norm_num, fun z ↦ ⟨(hsum_fn z).1, ?_, ?_⟩⟩
    · rw [(hsum_fn z).2, complex_le_complex_of_real, finTwoProj0_adjoint, norm_sq_finTwoProj0]
      have hnorm : ‖z 0‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        exact le_add_of_nonneg_right (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left hnorm (by norm_num)).trans (hbounds z).1
    · rw [(hsum_fn z).2, complex_le_complex_of_real]
      exact (hbounds z).2
  have hKbiframe : IsKBiframe K X X := hKbiframeWith.isKBiframe
  refine ⟨K, X, X, hKclosed, hBiframe, hKbiframe, fun hinv ↦ ?_⟩
  have he0_mem : finTwoBasis 0 ∈ K.range := ⟨finTwoBasis 0, by
    ext i; fin_cases i <;> simp [K, finTwoProj0_apply, finTwoBasis_apply]⟩
  have hSe0_mem := hinv (finTwoBasis 0) he0_mem
  obtain ⟨w, hw⟩ := hSe0_mem
  have hupper : IsUpperBiframeWith X X 3 := hKbiframeWith.isUpperBiframeWith
  have hSe0_eq : biframeCLM X X (finTwoBasis 0) = finTwoBasis 0 + finTwoBasis 1 := by
    rw [biframeCLM_apply_eq_tsum hupper]
    have hsum := summable_finTwo_of_two (fun i ↦ ⟪X i, finTwoBasis 0⟫_ℂ • X i) fun i hi ↦ by
      rcases Nat.exists_eq_add_of_le' hi with ⟨k, rfl⟩
      simp [X, finTwoSkewedNat]
    rw [hsum.2]
    simp [X, finTwoSkewedNat, inner_add_left, inner_finTwoBasis_left, finTwoBasis_apply,
      norm_finTwoBasis]
  have hcoord1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hw
  rw [ContinuousLinearMap.coe_coe] at hcoord1
  rw [hSe0_eq] at hcoord1
  simp [K, finTwoProj0_apply, finTwoBasis_apply] at hcoord1

/-- Counterexample showing `biframeCLM X Y '' K.range` need not equal `(biframeCLM X Y).range`:
even when `K` has closed range and `(X, Y)` is a `K`-biframe with `K.range` invariant under
`biframeCLM X Y`, the restriction of `biframeCLM X Y` to `K.range` need not be surjective onto
`(biframeCLM X Y).range`. -/
theorem thm4_2_not_surjective_onto_range_biframe :
    ∃ (K : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (X Y : ℕ → EuclideanSpace ℂ (Fin 2)),
      IsClosed (K.range : Set (EuclideanSpace ℂ (Fin 2))) ∧
        IsKBiframe K X Y ∧
        ¬ (((biframeCLM X Y).range : Set (EuclideanSpace ℂ (Fin 2))) ⊆
          biframeCLM X Y '' (K.range : Set (EuclideanSpace ℂ (Fin 2)))) := by
  let K := finTwoProj0
  let X := finTwoBasisNat
  have hKclosed : IsClosed (K.range : Set (EuclideanSpace ℂ (Fin 2))) :=
    Submodule.isClosed_of_finiteDimensional _
  have hsum_fn : ∀ z : EuclideanSpace ℂ (Fin 2),
      Summable (fun i ↦ ⟪X i, z⟫_ℂ * ⟪z, X i⟫_ℂ) ∧
        (∑' i, ⟪X i, z⟫_ℂ * ⟪z, X i⟫_ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    have hsum := summable_finTwo_of_two
      (fun i ↦ ⟪X i, z⟫_ℂ * ⟪z, X i⟫_ℂ)
      fun i hi ↦ by
        rcases Nat.exists_eq_add_of_le' hi with ⟨k, rfl⟩
        simp [X, finTwoBasisNat]
    refine ⟨hsum.1, ?_⟩
    rw [hsum.2]
    simp only [X, finTwoBasisNat, inner_finTwoBasis_left, inner_finTwoBasis_right]
    rw [mul_conj_eq_norm_sq, mul_conj_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    push_cast
    ring
  have hKbiframeWith : IsKBiframeWith K X X 1 1 := by
    refine ⟨zero_lt_one, le_rfl, fun z ↦ ⟨(hsum_fn z).1, ?_, ?_⟩⟩
    · rw [(hsum_fn z).2, one_mul, complex_le_complex_of_real, finTwoProj0_adjoint,
        norm_sq_finTwoProj0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [(hsum_fn z).2, one_mul, complex_le_complex_of_real]
  have hKbiframe : IsKBiframe K X X := hKbiframeWith.isKBiframe
  have hupper : IsUpperBiframeWith X X 1 := hKbiframeWith.isUpperBiframeWith
  have hS_one : biframeCLM X X = 1 := by
    ext z i
    rw [biframeCLM_apply_eq_tsum hupper]
    have hsum := summable_finTwo_of_two (fun k ↦ ⟪X k, z⟫_ℂ • X k) fun k hk ↦ by
      rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
      simp [X, finTwoBasisNat]
    rw [hsum.2]
    fin_cases i <;> simp [X, finTwoBasisNat, inner_finTwoBasis_left, finTwoBasis_apply]
  refine ⟨K, X, X, hKclosed, hKbiframe, fun hsub ↦ ?_⟩
  have he1_mem : finTwoBasis 1 ∈ ((biframeCLM X X).range : Set (EuclideanSpace ℂ (Fin 2))) := by
    refine ⟨finTwoBasis 1, ?_⟩
    simp [hS_one]
  obtain ⟨u, hu_range, hu_eq⟩ := hsub he1_mem
  obtain ⟨w, hw⟩ := hu_range
  rw [hS_one, one_apply_eq_self] at hu_eq
  rw [hu_eq] at hw
  have hcoord1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hw
  simp [K, finTwoProj0_apply, finTwoBasis_apply] at hcoord1

/-- Coercivity on `K.range` and continuous linear equivalence onto the closed image: for any
closed-range operator `K` and `(A, B)`-`K`-biframe `(X, Y)`, the restriction of `biframeCLM X Y`
to `K.range` is bounded below (`∃ c > 0, ∀ x ∈ K.range, c * ‖x‖ ≤ ‖S x‖` and
`c * ‖x‖^2 ≤ Re ⟪S x, x⟫`), hence induces a continuous linear equivalence
`K.range ≃L[ℂ] (biframeCLM X Y ∘L K.range.subtypeL).range` onto its own closed image. -/
theorem thm4_2_repaired_equiv_image {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {K : H →L[ℂ] H}
    (hK : IsClosed (K.range : Set H)) {X Y : ι → H} {A B : ℝ}
    (hkb : IsKBiframeWith K X Y A B) :
    (∃ c : ℝ, 0 < c ∧
      (∀ x ∈ K.range, c * ‖x‖ ^ 2 ≤ (⟪biframeCLM X Y x, x⟫_ℂ).re) ∧
      (∀ x ∈ K.range, c * ‖x‖ ≤ ‖biframeCLM X Y x‖ ∧ ‖biframeCLM X Y x‖ ≤ B * ‖x‖)) ∧
      Nonempty (↥K.range ≃L[ℂ] ↥((biframeCLM X Y).comp K.range.subtypeL).range) := by
  have : CompleteSpace ↥K.range := hK.completeSpace_coe
  have hupper : IsUpperBiframeWith X Y B := hkb.isUpperBiframeWith
  let S : H →L[ℂ] H := biframeCLM X Y
  have hnorm_S : ‖S‖ ≤ B := opNorm_biframeCLM_le hupper
  let P : H →L[ℂ] H := K.moorePenrose hK
  have hnorm_le_P : ∀ x ∈ K.range, ‖x‖ ^ 2 ≤ ‖P‖ * ‖x‖ * ‖K.adjoint x‖ := fun x hx ↦ by
    have hK_eq : K (P x) = x := K.apply_moorePenrose_of_mem_range hK hx
    have hnorm_c : ‖x‖ ^ 2 = (⟪x, x⟫_ℂ).re := by
      change ‖x‖ ^ 2 = RCLike.re ⟪x, x⟫_ℂ
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    calc ‖x‖ ^ 2 = (⟪x, x⟫_ℂ).re := hnorm_c
      _ = (⟪K (P x), x⟫_ℂ).re := by rw [hK_eq]
      _ = (⟪P x, K.adjoint x⟫_ℂ).re := by rw [adjoint_inner_right]
      _ ≤ ‖⟪P x, K.adjoint x⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖P x‖ * ‖K.adjoint x‖ := norm_inner_le_norm _ _
      _ ≤ (‖P‖ * ‖x‖) * ‖K.adjoint x‖ := by gcongr; exact P.le_opNorm x
      _ = ‖P‖ * ‖x‖ * ‖K.adjoint x‖ := by ring
  have hcoercive : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K.range, c * ‖x‖ ^ 2 ≤ (⟪S x, x⟫_ℂ).re := by
    by_cases hP : ‖P‖ = 0
    · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
      have hx_norm := hnorm_le_P x hx
      rw [hP, zero_mul, zero_mul] at hx_norm
      have hx0 : x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hx_norm (sq_nonneg _)))
      simp [hx0]
    · have hPpos : 0 < ‖P‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hP)
      refine ⟨A / ‖P‖ ^ 2, div_pos hkb.1 (sq_pos_of_pos hPpos), fun x hx ↦ ?_⟩
      have hx_le := hnorm_le_P x hx
      have hx_norm : ‖x‖ ≤ ‖P‖ * ‖K.adjoint x‖ := by
        by_cases hx0 : x = 0
        · simp [hx0]
        · exact le_of_mul_le_mul_right (by nlinarith [hx_le]) (norm_pos_iff.mpr hx0)
      have hx_sq : ‖x‖ ^ 2 ≤ ‖P‖ ^ 2 * ‖K.adjoint x‖ ^ 2 := by
        have h1 : ‖x‖ ^ 2 ≤ (‖P‖ * ‖K.adjoint x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hx_norm 2
        simpa [mul_pow] using h1
      have hK_sq : ‖x‖ ^ 2 / ‖P‖ ^ 2 ≤ ‖K.adjoint x‖ ^ 2 :=
        (div_le_iff₀' (sq_pos_of_pos hPpos)).mpr hx_sq
      have hS_low := (hkb.2.2 x).2.1
      rw [← inner_biframeCLM_left hupper x, Complex.le_def, Complex.ofReal_re] at hS_low
      have hS_re : A * ‖K.adjoint x‖ ^ 2 ≤ (⟪S x, x⟫_ℂ).re := by
        simpa [S] using hS_low.1
      calc A / ‖P‖ ^ 2 * ‖x‖ ^ 2
          = A * (‖x‖ ^ 2 / ‖P‖ ^ 2) := by ring
        _ ≤ A * ‖K.adjoint x‖ ^ 2 := mul_le_mul_of_nonneg_left hK_sq hkb.1.le
        _ ≤ (⟪S x, x⟫_ℂ).re := hS_re
  obtain ⟨c, hc, hlow⟩ := hcoercive
  have hnorm_bounds : ∀ x ∈ K.range, c * ‖x‖ ≤ ‖S x‖ ∧ ‖S x‖ ≤ B * ‖x‖ := fun x hx ↦ by
    refine ⟨?_, ?_⟩
    · by_cases hx0 : x = 0
      · simp [hx0]
      · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have h1 : c * ‖x‖ * ‖x‖ ≤ ‖S x‖ * ‖x‖ := by
          calc c * ‖x‖ * ‖x‖ = c * ‖x‖ ^ 2 := by ring
            _ ≤ (⟪S x, x⟫_ℂ).re := hlow x hx
            _ ≤ ‖⟪S x, x⟫_ℂ‖ := Complex.re_le_norm _
            _ ≤ ‖S x‖ * ‖x‖ := norm_inner_le_norm _ _
        exact le_of_mul_le_mul_right h1 hpos
    · exact (S.le_opNorm x).trans (mul_le_mul_of_nonneg_right hnorm_S (norm_nonneg _))
  refine ⟨⟨c, hc, hlow, hnorm_bounds⟩, ?_⟩
  let S_res : ↥K.range →L[ℂ] H := S.comp K.range.subtypeL
  have hanti : AntilipschitzWith (⟨c⁻¹, inv_nonneg.mpr hc.le⟩ : ℝ≥0) S_res := by
    refine AddMonoidHomClass.antilipschitz_of_bound S_res fun x ↦ ?_
    have hnorm := (hnorm_bounds x.1 x.2).1
    calc ‖(x : H)‖ = c⁻¹ * (c * ‖(x : H)‖) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * ‖S_res x‖ := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hc.le)
  have hclosed_im : IsClosed (S_res.range : Set H) :=
    hanti.isClosed_range S_res.uniformContinuous
  have : CompleteSpace ↥S_res.range := hclosed_im.completeSpace_coe
  let e : ↥K.range ≃L[ℂ] ↥S_res.range := by
    have hinj : Function.Injective S_res.rangeRestrict := fun a b hab ↦
      hanti.injective (congrArg Subtype.val hab)
    have hsurj : Function.Surjective S_res.rangeRestrict := fun ⟨_, ⟨a, rfl⟩⟩ ↦ ⟨a, rfl⟩
    exact ContinuousLinearEquiv.ofBijective S_res.rangeRestrict
      (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  exact ⟨e⟩

/-- Invertibility of the compression onto `K.range`: for any closed-range operator `K` and
`(A, B)`-`K`-biframe `(X, Y)`, the compressed operator
`P_{K.range} ∘L biframeCLM X Y|_{K.range} : K.range →L[ℂ] K.range` is strictly positive and
invertible (`IsUnit`). -/
theorem thm4_2_repaired_compression_isUnit {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {K : H →L[ℂ] H}
    (hK : IsClosed (K.range : Set H)) {X Y : ι → H} {A B : ℝ}
    (hkb : IsKBiframeWith K X Y A B) :
    let _inst : CompleteSpace ↥K.range := hK.completeSpace_coe
    let compOp : ↥K.range →L[ℂ] ↥K.range :=
      K.range.orthogonalProjectionOnto.comp ((biframeCLM X Y).comp K.range.subtypeL)
    IsStrictlyPositive compOp ∧ IsUnit compOp := by
  intro _inst compOp
  obtain ⟨⟨c, hc, hlow, _⟩, _⟩ := thm4_2_repaired_equiv_image hK hkb
  have hSsa : IsSelfAdjoint (biframeCLM X Y) := isSelfAdjoint_biframeCLM X Y
  have hproj_inner : ∀ (u : H) (y : ↥K.range),
      ⟪K.range.orthogonalProjectionOnto u, y⟫_ℂ = ⟪u, (y : H)⟫_ℂ := fun u y ↦ by
    rw [Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply]
    have hsym := K.range.starProjection_isSymmetric u (y : H)
    change ⟪K.range.starProjection u, (y : H)⟫_ℂ = ⟪u, K.range.starProjection (y : H)⟫_ℂ at hsym
    rwa [Submodule.starProjection_eq_self_iff.mpr y.2] at hsym
  have hcomp_sa : IsSelfAdjoint compOp := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪K.range.orthogonalProjectionOnto (biframeCLM X Y (x : H)), y⟫_ℂ =
      ⟪x, K.range.orthogonalProjectionOnto (biframeCLM X Y (y : H))⟫_ℂ
    rw [hproj_inner, ← inner_conj_symm x _, hproj_inner, inner_conj_symm]
    exact hSsa.isSymmetric (x : H) (y : H)
  have hcomp_lo : compOp.LowerFormBoundOn ⊤ c := by
    rw [ContinuousLinearMap.lowerFormBoundOn_iff]
    intro x _
    change c * ‖(x : H)‖ ^ 2 ≤
      (⟪K.range.orthogonalProjectionOnto (biframeCLM X Y (x : H)), x⟫_ℂ).re
    rw [hproj_inner]
    exact hlow x.1 x.2
  have hsp : IsStrictlyPositive compOp :=
    ContinuousLinearMap.isStrictlyPositive_of_lowerFormBoundOn hcomp_sa hc hcomp_lo
  exact ⟨hsp, hsp.isUnit⟩

end Theorem42

/-! ### 5. Proof of Theorem 4.4 Counterexample and Sharp Repair -/

section Theorem44

private noncomputable def finTwoShearT :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0 + x 1, 0]
      map_add' := fun x y ↦ by
        ext i
        fin_cases i
        · simp; ring
        · simp
      map_smul' := fun c x ↦ by
        ext i
        fin_cases i
        · simp; ring
        · simp }

private lemma finTwoShearT_apply (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    finTwoShearT x i = if i = 0 then x 0 + x 1 else 0 := by
  fin_cases i <;> rfl

private noncomputable def finTwoSkewK :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 1, -x 1]
      map_add' := fun x y ↦ by
        ext i
        fin_cases i
        · simp
        · simp; ring
      map_smul' := fun c x ↦ by
        ext i
        fin_cases i
        · simp
        · simp }

private lemma finTwoSkewK_apply (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    finTwoSkewK x i = if i = 0 then x 1 else -x 1 := by
  fin_cases i <;> rfl

private lemma finTwoSkewK_adjoint_apply (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    finTwoSkewK.adjoint x i = if i = 0 then 0 else x 0 - x 1 := by
  let L : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ WithLp.toLp 2 ![0, z 0 - z 1]
        map_add' := fun a b ↦ by
          ext j
          fin_cases j
          · simp
          · simp; ring
        map_smul' := fun c a ↦ by
          ext j
          fin_cases j
          · simp
          · simp; ring }
  have hL_apply : ∀ a : EuclideanSpace ℂ (Fin 2), L a 0 = 0 ∧ L a 1 = a 0 - a 1 :=
    fun _ ↦ ⟨rfl, rfl⟩
  have hL : finTwoSkewK.adjoint = L := by
    refine ((eq_adjoint_iff L finTwoSkewK).mpr fun a b ↦ ?_).symm
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, finTwoSkewK_apply,
      (hL_apply a).1, (hL_apply a).2]
    simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, map_zero,
      mul_zero, zero_add, map_sub]
    ring
  rw [hL]
  fin_cases i <;> rfl

private noncomputable def finTwoE0SubE1Nat : ℕ → EuclideanSpace ℂ (Fin 2)
  | 0 => finTwoBasis 0 - finTwoBasis 1
  | _ + 1 => 0

/-- Counterexample to the unprojected adjoint step on `T.range`: on `EuclideanSpace ℂ (Fin 2)`
with `ι = ℕ`, there exist closed-range `T`, commuting `K` (`Commute T K`), a `K`-biframe
`(X, Y)` with bounds `(1, 2)`, and `x ∈ T.range` such that
`(T.moorePenrose hT).adjoint (T.adjoint (K.adjoint x)) ≠ K.adjoint x`,
`‖(T.moorePenrose hT).adjoint‖ ≠ 0`, and the lower bound using `‖K.adjoint x‖` strictly exceeds
`∑' i, ⟪T (X i), x⟫_ℂ * ⟪x, T (Y i)⟫_ℂ` (`0 < A * ‖(T⁺)†‖⁻¹ ^ 2 * ‖K† x‖ ^ 2`). -/
theorem thm4_4_proof_step_counterexample :
    ∃ (T K : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (hT : IsClosed (T.range : Set (EuclideanSpace ℂ (Fin 2))))
      (X Y : ℕ → EuclideanSpace ℂ (Fin 2)) (A B : ℝ) (x : EuclideanSpace ℂ (Fin 2)),
      Commute T K ∧ IsKBiframeWith K X Y A B ∧ x ∈ T.range ∧
        (T.moorePenrose hT).adjoint (T.adjoint (K.adjoint x)) ≠ K.adjoint x ∧
        ‖(T.moorePenrose hT).adjoint‖ ≠ 0 ∧
        ¬ (((A * ‖(T.moorePenrose hT).adjoint‖⁻¹ ^ 2 * ‖K.adjoint x‖ ^ 2 : ℝ) : ℂ) ≤
          ∑' i : ℕ, ⟪T (X i), x⟫_ℂ * ⟪x, T (Y i)⟫_ℂ) := by
  let T := finTwoShearT
  let K := finTwoSkewK
  let X := finTwoE0SubE1Nat
  have hT : IsClosed (T.range : Set (EuclideanSpace ℂ (Fin 2))) :=
    Submodule.isClosed_of_finiteDimensional _
  have : CompleteSpace ↥T.range := hT.completeSpace_coe
  have hcomm : Commute T K := by
    change T * K = K * T
    ext z i
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, comp_apply, comp_apply]
    fin_cases i
    · change finTwoShearT (finTwoSkewK z) 0 = finTwoSkewK (finTwoShearT z) 0
      simp [finTwoShearT_apply, finTwoSkewK_apply]
    · change finTwoShearT (finTwoSkewK z) 1 = finTwoSkewK (finTwoShearT z) 1
      simp [finTwoShearT_apply, finTwoSkewK_apply]
  have hkb : IsKBiframeWith K X X 1 2 := by
    refine ⟨zero_lt_one, by norm_num, fun z ↦ ?_⟩
    have hsum := summable_finTwo_of_one
      (fun i ↦ ⟪X i, z⟫_ℂ * ⟪z, X i⟫_ℂ)
      fun i hi ↦ by
        rcases Nat.exists_eq_add_of_le' hi with ⟨k, rfl⟩
        simp [X, finTwoE0SubE1Nat]
    have htsum : (∑' i, ⟪X i, z⟫_ℂ * ⟪z, X i⟫_ℂ) = ((‖z 0 - z 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [hsum.2]
      simp only [X, finTwoE0SubE1Nat, inner_sub_left, inner_sub_right, inner_finTwoBasis_left,
        inner_finTwoBasis_right]
      rw [← map_sub, mul_conj_eq_norm_sq]
    have hKadj : ‖K.adjoint z‖ ^ 2 = ‖z 0 - z 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [K, finTwoSkewK_adjoint_apply]
    have hupper_r : ‖z 0 - z 1‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have htri : ‖z 0 - z 1‖ ≤ ‖z 0‖ + ‖z 1‖ := by
        simpa using norm_sub_le (z 0) (z 1)
      have hsq : ‖z 0 - z 1‖ ^ 2 ≤ (‖z 0‖ + ‖z 1‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖z 0‖ - ‖z 1‖)]
    refine ⟨hsum.1, ?_, ?_⟩
    · rw [htsum, one_mul, hKadj]
    · rw [htsum, complex_le_complex_of_real]
      exact hupper_r
  have he0_mem : finTwoBasis 0 ∈ T.range := ⟨finTwoBasis 0, by
    ext i; fin_cases i <;> simp [T, finTwoShearT_apply, finTwoBasis_apply]⟩
  have hKadj_e0 : K.adjoint (finTwoBasis 0) = finTwoBasis 1 := by
    ext i; fin_cases i <;> simp [K, finTwoSkewK_adjoint_apply, finTwoBasis_apply]
  have hproj_sa : T.range.starProjection.adjoint = T.range.starProjection :=
    ((eq_adjoint_iff T.range.starProjection T.range.starProjection).mpr
      T.range.starProjection_isSymmetric).symm
  have hcomp_adj : (T.moorePenrose hT).adjoint.comp T.adjoint = T.range.starProjection := by
    rw [← ContinuousLinearMap.adjoint_comp, T.comp_moorePenrose_eq_starProjection_range hT,
      hproj_sa]
  have he1_orth : finTwoBasis 1 ∈ T.rangeᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u ⟨v, hv⟩
    rw [← hv]
    have hv1 : (T v) 1 = 0 := by
      change finTwoShearT v 1 = 0
      rw [finTwoShearT_apply]
      simp
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, finTwoBasis_apply]
    simp [hv1]
  have hproj_e1 : (T.moorePenrose hT).adjoint (T.adjoint (K.adjoint (finTwoBasis 0))) = 0 := by
    have heq := DFunLike.congr_fun hcomp_adj (K.adjoint (finTwoBasis 0))
    rw [comp_apply] at heq
    rw [heq, hKadj_e0, ← T.apply_moorePenrose_eq_starProjection hT,
      T.moorePenrose_apply_of_mem_orthogonal_range hT he1_orth, map_zero]
  have hne_K : (T.moorePenrose hT).adjoint (T.adjoint (K.adjoint (finTwoBasis 0))) ≠
      K.adjoint (finTwoBasis 0) := by
    rw [hproj_e1, hKadj_e0]
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h0
    simp [finTwoBasis_apply] at h1
  have hPnorm : ‖(T.moorePenrose hT).adjoint‖ ≠ 0 := by
    intro h0
    rw [LinearIsometryEquiv.norm_map, norm_eq_zero] at h0
    have hTe0 := T.apply_moorePenrose_of_mem_range hT he0_mem
    rw [h0, zero_apply, map_zero] at hTe0
    have h01 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hTe0
    simp [finTwoBasis_apply] at h01
  have hTX_zero : ∀ i : ℕ, T (X i) = 0 := fun i ↦ by
    cases i with
    | zero =>
      ext j; fin_cases j <;> simp [T, X, finTwoE0SubE1Nat, finTwoShearT_apply, finTwoBasis_apply]
    | succ k => simp [X, finTwoE0SubE1Nat]
  have hsum_zero : (∑' i : ℕ, ⟪T (X i), finTwoBasis 0⟫_ℂ * ⟪finTwoBasis 0, T (X i)⟫_ℂ) = 0 := by
    simp [hTX_zero]
  have hKadj_norm : ‖K.adjoint (finTwoBasis 0)‖ ^ 2 = 1 := by
    rw [hKadj_e0, norm_finTwoBasis, one_pow]
  have hpos_bound : 0 < 1 * ‖(T.moorePenrose hT).adjoint‖⁻¹ ^ 2 *
      ‖K.adjoint (finTwoBasis 0)‖ ^ 2 := by
    rw [hKadj_norm, one_mul, mul_one]
    exact sq_pos_of_pos (inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hPnorm)))
  refine ⟨T, K, hT, X, X, 1, 2, finTwoBasis 0, hcomm, hkb, he0_mem, hne_K, hPnorm, ?_⟩
  rw [hsum_zero]
  intro hle
  rw [← Complex.ofReal_zero, complex_le_complex_of_real] at hle
  linarith

/-- Restriction of `K : H →L[ℂ] H` to `T.range` when `Commute T K`. -/
def errataRestrictRangeCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K T : H →L[ℂ] H) (hcomm : Commute T K) :
    ↥T.range →L[ℂ] ↥T.range :=
  (K.comp T.range.subtypeL).codRestrict T.range fun z ↦ by
    obtain ⟨w, hw⟩ := z.2
    refine ⟨K w, ?_⟩
    rw [comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype]
    have hTw : T w = (z : H) := hw
    change T (K w) = K (z : H)
    rw [← hTw]
    exact (show T (K w) = K (T w) from DFunLike.congr_fun hcomm.eq w)

/-- Pointwise action of `errataRestrictRangeCLM`: restricting `K` to `T.range` preserves ambient
evaluation. -/
@[simp, grind =]
theorem errataRestrictRangeCLM_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K T : H →L[ℂ] H) (hcomm : Commute T K) (z : ↥T.range) :
    (errataRestrictRangeCLM K T hcomm z : H) = K (z : H) := rfl

/-- Sharp repair of the adjoint step and restricted `K`-biframe property on `T.range`: if
`T : H →L[ℂ] H` has closed range `hT` and commutes with `K` (`Commute T K`), then `K` restricts
to `K_res := errataRestrictRangeCLM K T hcomm` on `↥T.range` satisfying the projected identity
`(K_res.adjoint x : H) = (T.moorePenrose hT).adjoint (T.adjoint (K.adjoint (x : H)))`, and any
`(A, B)`-`K`-biframe `(X, Y)` pushes forward to a `K_res`-biframe `(T X, T Y)` on `↥T.range`
(with bounds `(1, 1)` when `T = 0`, and `(A * ‖(T.moorePenrose hT).adjoint‖⁻¹ ^ 2, B * ‖T‖ ^ 2)`
when `T ≠ 0`). -/
theorem thm4_4_repaired_restricted_biframe {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {K T : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hcomm : Commute T K) {X Y : ι → H} {A B : ℝ}
    (hkb : IsKBiframeWith K X Y A B) :
    let _inst : CompleteSpace ↥T.range := hT.completeSpace_coe
    let K_res := errataRestrictRangeCLM K T hcomm
    (∀ x : ↥T.range,
      (K_res.adjoint x : H) = (T.moorePenrose hT).adjoint (T.adjoint (K.adjoint (x : H)))) ∧
    (∃ A' B' : ℝ,
      IsKBiframeWith K_res (fun i ↦ (⟨T (X i), ⟨X i, rfl⟩⟩ : ↥T.range))
        (fun i ↦ (⟨T (Y i), ⟨Y i, rfl⟩⟩ : ↥T.range)) A' B') := by
  intro _inst K_res
  have hproj_sa : T.range.starProjection.adjoint = T.range.starProjection :=
    ((eq_adjoint_iff T.range.starProjection T.range.starProjection).mpr
      T.range.starProjection_isSymmetric).symm
  have hadj_id : ∀ x : ↥T.range,
      (K_res.adjoint x : H) = (T.moorePenrose hT).adjoint (T.adjoint (K.adjoint (x : H))) := by
    intro x
    have hcomp_adj : (T.moorePenrose hT).adjoint.comp T.adjoint = T.range.starProjection := by
      rw [← ContinuousLinearMap.adjoint_comp, T.comp_moorePenrose_eq_starProjection_range hT,
        hproj_sa]
    have hproj_eq : (T.moorePenrose hT).adjoint (T.adjoint (K.adjoint (x : H))) =
        T.range.starProjection (K.adjoint (x : H)) := by
      simpa only [comp_apply] using DFunLike.congr_fun hcomp_adj (K.adjoint (x : H))
    rw [hproj_eq]
    have hsub_eq : K_res.adjoint x = T.range.orthogonalProjectionOnto (K.adjoint (x : H)) := by
      refine ext_inner_right ℂ fun y ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, Submodule.coe_inner]
      have hK_app : (K_res y : H) = K (y : H) := rfl
      rw [hK_app]
      have hKadj : ⟪(x : H), K (y : H)⟫_ℂ = ⟪K.adjoint (x : H), (y : H)⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left K (y : H) (x : H)).symm
      rw [hKadj, Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply]
      have hsym := T.range.starProjection_isSymmetric (K.adjoint (x : H)) (y : H)
      change ⟪T.range.starProjection (K.adjoint (x : H)), (y : H)⟫_ℂ =
          ⟪K.adjoint (x : H), T.range.starProjection (y : H)⟫_ℂ at hsym
      rw [Submodule.starProjection_eq_self_iff.mpr y.2] at hsym
      exact hsym.symm
    rw [hsub_eq, Submodule.coe_orthogonalProjectionOnto_apply]
  refine ⟨hadj_id, ?_⟩
  let TX : ι → ↥T.range := fun i ↦ ⟨T (X i), ⟨X i, rfl⟩⟩
  let TY : ι → ↥T.range := fun i ↦ ⟨T (Y i), ⟨Y i, rfl⟩⟩
  by_cases hT0 : T = 0
  · refine ⟨1, 1, zero_lt_one, le_rfl, fun x ↦ ?_⟩
    have hx0 : x = 0 := Subtype.ext (by
      obtain ⟨w, hw⟩ := x.2
      simp [← hw, hT0])
    subst hx0
    simp only [map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Complex.ofReal_zero, inner_zero_right]
    exact ⟨by simpa only [zero_mul] using summable_zero, by simp, by simp⟩
  · have hPne : ‖(T.moorePenrose hT).adjoint‖ ≠ 0 := by
      intro h0
      rw [LinearIsometryEquiv.norm_map, norm_eq_zero] at h0
      have hpen := (T.isMoorePenroseInverse_moorePenrose hT).comp_comp_self
      have heq : T = 0 := by
        ext z
        have hz : T (T.moorePenrose hT (T z)) = T z := by
          simpa [LinearMap.comp_apply] using DFunLike.congr_fun hpen z
        rw [h0, zero_apply, map_zero] at hz
        exact hz.symm
      exact hT0 heq
    have hPpos : 0 < ‖(T.moorePenrose hT).adjoint‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hPne)
    have hTpos : 0 < ‖T‖ := norm_pos_iff.mpr hT0
    have hPT_ge : 1 ≤ ‖T‖ * ‖(T.moorePenrose hT).adjoint‖ := by
      have hpen := (T.isMoorePenroseInverse_moorePenrose hT).comp_comp_self
      have hT_eq : T = T.comp ((T.moorePenrose hT).comp T) := by
        ext z
        have hz : T (T.moorePenrose hT (T z)) = T z := by
          simpa [LinearMap.comp_apply] using DFunLike.congr_fun hpen z
        exact hz.symm
      have hnorm_le : ‖T‖ ≤ ‖T‖ * (‖T.moorePenrose hT‖ * ‖T‖) := by
        calc ‖T‖ = ‖T.comp ((T.moorePenrose hT).comp T)‖ := by rw [← hT_eq]
          _ ≤ ‖T‖ * ‖(T.moorePenrose hT).comp T‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖T‖ * (‖T.moorePenrose hT‖ * ‖T‖) := by
              gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      have h1 : 1 ≤ ‖T‖ * ‖T.moorePenrose hT‖ := by
        have hmul : ‖T‖ * 1 ≤ ‖T‖ * (‖T‖ * ‖T.moorePenrose hT‖) := by
          simpa only [mul_one, mul_comm (‖T.moorePenrose hT‖) ‖T‖] using hnorm_le
        exact le_of_mul_le_mul_left hmul hTpos
      simpa only [LinearIsometryEquiv.norm_map] using h1
    have hPinv_le : ‖(T.moorePenrose hT).adjoint‖⁻¹ ≤ ‖T‖ :=
      (inv_le_iff_one_le_mul₀ hPpos).mpr hPT_ge
    have hPinv_sq : ‖(T.moorePenrose hT).adjoint‖⁻¹ ^ 2 ≤ ‖T‖ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hPpos.le) hPinv_le 2
    have hA'pos : 0 < A * ‖(T.moorePenrose hT).adjoint‖⁻¹ ^ 2 :=
      mul_pos hkb.1 (sq_pos_of_pos (inv_pos.mpr hPpos))
    have hA'leB' : A * ‖(T.moorePenrose hT).adjoint‖⁻¹ ^ 2 ≤ B * ‖T‖ ^ 2 :=
      mul_le_mul hkb.2.1 hPinv_sq (sq_nonneg _) (hkb.1.trans_le hkb.2.1).le
    refine ⟨A * ‖(T.moorePenrose hT).adjoint‖⁻¹ ^ 2, B * ‖T‖ ^ 2, hA'pos, hA'leB', fun x ↦ ?_⟩
    have hrew : (fun i ↦ ⟪TX i, x⟫_ℂ * ⟪x, TY i⟫_ℂ) =
        fun i ↦ ⟪X i, T.adjoint (x : H)⟫_ℂ * ⟪T.adjoint (x : H), Y i⟫_ℂ := by
      ext i
      have hTXi : (TX i : H) = T (X i) := rfl
      have hTYi : (TY i : H) = T (Y i) := rfl
      rw [Submodule.coe_inner, Submodule.coe_inner, hTXi, hTYi,
        ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_left]
    rw [hrew]
    refine ⟨(hkb.2.2 (T.adjoint (x : H))).1, ?_, ?_⟩
    · have hKadj_bound : ‖K_res.adjoint x‖ ≤
          ‖(T.moorePenrose hT).adjoint‖ * ‖T.adjoint (K.adjoint (x : H))‖ := by
        change ‖(K_res.adjoint x : H)‖ ≤ _
        rw [hadj_id x]
        exact (T.moorePenrose hT).adjoint.le_opNorm _
      have hinv_bound : ‖(T.moorePenrose hT).adjoint‖⁻¹ * ‖K_res.adjoint x‖ ≤
          ‖T.adjoint (K.adjoint (x : H))‖ := by
        rw [inv_mul_le_iff₀ hPpos]
        exact hKadj_bound
      have hsq_bound : ‖(T.moorePenrose hT).adjoint‖⁻¹ ^ 2 * ‖K_res.adjoint x‖ ^ 2 ≤
          ‖T.adjoint (K.adjoint (x : H))‖ ^ 2 := by
        have hsq := pow_le_pow_left₀
          (mul_nonneg (inv_nonneg.mpr hPpos.le) (norm_nonneg _)) hinv_bound 2
        simpa [mul_pow] using hsq
      have hcomm_adj : K.adjoint (T.adjoint (x : H)) = T.adjoint (K.adjoint (x : H)) := by
        have hcom : (T.comp K).adjoint = (K.comp T).adjoint :=
          congrArg ContinuousLinearMap.adjoint (show T.comp K = K.comp T from hcomm.eq)
        rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp] at hcom
        have hpt := DFunLike.congr_fun hcom (x : H)
        rw [comp_apply, comp_apply] at hpt
        exact hpt
      have hmul : A * ‖(T.moorePenrose hT).adjoint‖⁻¹ ^ 2 * ‖K_res.adjoint x‖ ^ 2 ≤
          A * ‖K.adjoint (T.adjoint (x : H))‖ ^ 2 := by
        rw [hcomm_adj, mul_assoc]
        exact mul_le_mul_of_nonneg_left hsq_bound hkb.1.le
      exact (complex_le_complex_of_real.mpr hmul).trans (hkb.2.2 (T.adjoint (x : H))).2.1
    · have hhi := (hkb.2.2 (T.adjoint (x : H))).2.2
      have hnormT : ‖T.adjoint (x : H)‖ ≤ ‖T‖ * ‖(x : H)‖ := by
        simpa only [LinearIsometryEquiv.norm_map] using T.adjoint.le_opNorm (x : H)
      have hB0 : 0 ≤ B := (hkb.1.trans_le hkb.2.1).le
      have hsq : B * ‖T.adjoint (x : H)‖ ^ 2 ≤ B * ‖T‖ ^ 2 * ‖x‖ ^ 2 := by
        have h1 : B * ‖T.adjoint (x : H)‖ ^ 2 ≤ B * (‖T‖ * ‖(x : H)‖) ^ 2 := by gcongr
        have h2 : B * (‖T‖ * ‖(x : H)‖) ^ 2 = B * ‖T‖ ^ 2 * ‖x‖ ^ 2 := by
          change B * (‖T‖ * ‖(x : H)‖) ^ 2 = B * ‖T‖ ^ 2 * ‖(x : H)‖ ^ 2
          ring
        exact h1.trans_eq h2
      exact hhi.trans (complex_le_complex_of_real.mpr hsq)

end Theorem44

end Papers.arxiv_2402_08997

end
