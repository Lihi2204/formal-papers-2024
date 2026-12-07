module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Burlachenko, Peter Richtárik,
   "Unlocking FedNL: Self-Contained Compute-Optimized Implementation", arXiv:2410.08760 (v2),
   https://arxiv.org/abs/2410.08760. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Compression.Contractive
public import PaperLib.Optimization.Compression.RandK
public import PaperLib.Optimization.Compression.Unbiased
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# RandSeqK: Cache-Aware Sequential Unbiased Compression

Formalization of `RandSeqK` and the independence-free marginal compression analysis from
Burlachenko and Richtárik (*"Unlocking FedNL: Self-Contained Compute-Optimized Implementation"*,
`arXiv:2410.08760v2`, Section 8 and Appendix C): `RandK` marginal probability, symmetric Frobenius
basis orthogonality, marginal-only unbiasedness and variance `δ⁻¹ - 1` on `SymMat d` and
`EuclideanSpace ℝ ι`, cache-aware cyclic `RandSeqK` compressors, contractive scaling, positive
witness, and sharpness counterexamples.

## Main declarations

- `randK_mem_prob`, `randK_mem_prob_upperTriangle`.
- `SymMat`, `inner_symmetricBasis_eq_zero`, `norm_sq_symmetricBasis_diag`,
  `norm_sq_symmetricBasis_offDiag`, `symMat_norm_sq_eq_sum`, `symMat_norm_sq_eq_diag_add_offDiag`.
- `symmMaskApply`, `integral_symmMaskApply`, `symmMaskApply_unbiased_iff`,
  `integral_norm_symmMaskApply_sub_sq`, `isUnbiasedCompressor_symmMaskApply`.
- `vectorMaskApply`, `integral_vectorMaskApply`, `integral_norm_vectorMaskApply_sub_sq`,
  `isUnbiasedCompressor_vectorMaskApply`.
- `randSeqKWindow`, `card_randSeqKWindow`, `card_filter_mem_randSeqKWindow`, `randSeqKPMF`,
  `randSeqKMeasure`, `randSeqKIndicator`, `randSeqK_marginal_prob`, `randSeqKApply`,
  `isUnbiasedCompressor_randSeqKApply`, `isContractiveCompressor_unscaled_randSeqKApply`,
  `randSeqKSymm`, `isUnbiasedCompressor_randSeqKSymm`,
  `isContractiveCompressor_unscaled_randSeqKSymm`, `exists_nontrivial_randSeqK_witness`,
  `not_isUnbiasedCompressor_randSeqKApply_of_lt`, `not_isUnbiasedCompressor_randSeqKSymm_of_lt`.

## Source correspondence

Anchored to `fednl-in-practice.tex` (`arXiv:2410.08760v2`):
Section 8 and Appendix C (RandK analysis, Observations 1–2, degrees of freedom, and RandSeqK).
See `README.md` (`Formalization Notes`) for the minor index-count notation remark in Appendix C.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2410_08760

/-! ### RandK marginal inclusion probability -/

section RandKMarginal

private lemma card_filter_mem_powersetCard {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk_pos : 1 ≤ k) (j : ι) :
    ((Finset.univ.powersetCard k).filter (fun S : Finset ι ↦ j ∈ S)).card =
      Nat.choose (Fintype.card ι - 1) (k - 1) := by
  have hfilt : (Finset.univ.powersetCard k).filter (fun S : Finset ι ↦ j ∈ S) =
      (Finset.univ.powersetCard k).filter ({j} ⊆ ·) := by
    ext S; simp [Finset.singleton_subset_iff]
  rw [hfilt, Finset.card_filter_powersetCard_subset {j} Finset.univ k (Finset.subset_univ _)
    (by simpa using hk_pos), Finset.card_univ, Finset.card_singleton]

private lemma choose_pred_div_choose_eq {d k : ℕ} (hk_pos : 1 ≤ k) (hk : k ≤ d) :
    (Nat.choose (d - 1) (k - 1) : ℝ) / (Nat.choose d k : ℝ) = (k : ℝ) / (d : ℝ) := by
  have h := Nat.add_one_mul_choose_eq (d - 1) (k - 1)
  rw [Nat.sub_add_cancel (hk_pos.trans hk), Nat.sub_add_cancel hk_pos] at h
  have hcast : (d : ℝ) * (Nat.choose (d - 1) (k - 1) : ℝ) = (Nat.choose d k : ℝ) * k := by
    exact_mod_cast h
  exact (div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')
    (Nat.cast_ne_zero.mpr (by omega))).mpr (by linarith)

private lemma card_upperTriangle_cast (d : ℕ) :
    (Fintype.card (TauCeti.upperTriangle d) : ℝ) = (d : ℝ) * ((d : ℝ) + 1) / 2 := by
  rw [TauCeti.card_upperTriangle, Nat.cast_div (Nat.even_mul_succ_self d).two_dvd (by norm_num)]
  push_cast; rfl

private lemma real_eq_integral_ite {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ)
    {p : Ξ → Prop} [DecidablePred p] (hp : MeasurableSet {ξ | p ξ}) :
    μ.real {ξ | p ξ} = ∫ ξ, (if p ξ then (1 : ℝ) else 0) ∂μ := by
  rw [show (fun ξ ↦ if p ξ then (1 : ℝ) else 0) = {ξ | p ξ}.indicator (fun _ ↦ 1) from by
    ext ξ; simp [Set.indicator_apply], integral_indicator hp, setIntegral_const, smul_eq_mul,
    mul_one]

/-- Marginal inclusion probability under `Optimization.randKMeasure` is `k / card ι`. -/
theorem randK_mem_prob {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk_pos : 1 ≤ k) (hk : k ≤ Fintype.card ι) (j : ι) :
    (Optimization.randKMeasure ι hk).real {S : Finset ι | j ∈ S} =
      (k : ℝ) / (Fintype.card ι : ℝ) := by
  rw [real_eq_integral_ite _ .of_discrete, Optimization.integral_randKMeasure hk, smul_eq_mul,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_filter_mem_powersetCard hk_pos j, ← div_eq_inv_mul, choose_pred_div_choose_eq hk_pos hk]

/-- Marginal inclusion probability on `TauCeti.upperTriangle d` is `k / (d * (d + 1) / 2)`. -/
theorem randK_mem_prob_upperTriangle {d k : ℕ} (hk_pos : 1 ≤ k)
    (hk : k ≤ Fintype.card (TauCeti.upperTriangle d)) (e : TauCeti.upperTriangle d) :
    (Optimization.randKMeasure (TauCeti.upperTriangle d) hk).real {S | e ∈ S} =
      (k : ℝ) / ((d : ℝ) * ((d : ℝ) + 1) / 2) := by
  rw [randK_mem_prob hk_pos hk e, card_upperTriangle_cast]

end RandKMarginal

/-! ### Symmetric matrix Frobenius basis orthogonality and decomposition -/

section SymmetricBasis

/-- Canonical carrier for $d \times d$ real symmetric matrices with the Frobenius norm. -/
abbrev SymMat (d : ℕ) := selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)

private lemma inner_symmetricBasis_left {d : ℕ} (e : TauCeti.upperTriangle d) (B : SymMat d) :
    ⟪TauCeti.symmetricBasis d e, B⟫_ℝ =
      (if e.1.1 = e.1.2 then (1 : ℝ) else 2) * (B : Matrix (Fin d) (Fin d) ℝ) e.1.1 e.1.2 := by
  rw [selfAdjoint.inner_eq_trace_mul, Matrix.trace_mul_comm]; obtain ⟨⟨i, j⟩, hij⟩ := e
  by_cases h_eq : i = j
  · subst h_eq; rw [TauCeti.coe_symmetricBasis_diag d i, Matrix.trace_single_mul]; simp
  · rw [TauCeti.coe_symmetricBasis_offDiag d hij h_eq, Matrix.add_mul, Matrix.trace_add,
      Matrix.trace_single_mul, Matrix.trace_single_mul, selfAdjoint.coe_apply_comm B j i]
    simp only [h_eq, ↓reduceIte]; ring

/-- Distinct elements of `TauCeti.symmetricBasis d` are orthogonal under the Frobenius pairing. -/
theorem inner_symmetricBasis_eq_zero {d : ℕ} {e₁ e₂ : TauCeti.upperTriangle d} (hne : e₁ ≠ e₂) :
    ⟪TauCeti.symmetricBasis d e₁, TauCeti.symmetricBasis d e₂⟫_ℝ = 0 := by
  rw [inner_symmetricBasis_left, TauCeti.coe_symmetricBasis_apply_of_le d e₂ e₁.2]
  simp [hne.symm]

/-- Squared Frobenius norm of `TauCeti.symmetricBasis d e`: `1` on diagonal, `2` off-diagonal. -/
theorem norm_sq_symmetricBasis_eq_ite {d : ℕ} (e : TauCeti.upperTriangle d) :
    ‖TauCeti.symmetricBasis d e‖ ^ 2 = if e.1.1 = e.1.2 then 1 else 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_symmetricBasis_left,
    TauCeti.coe_symmetricBasis_apply_of_le d e e.2]; simp

/-- Diagonal elements of `TauCeti.symmetricBasis d` have squared Frobenius norm `1`. -/
theorem norm_sq_symmetricBasis_diag {d : ℕ} (i : Fin d) :
    ‖TauCeti.symmetricBasis d ⟨(i, i), le_rfl⟩‖ ^ 2 = 1 := by simp [norm_sq_symmetricBasis_eq_ite]

/-- Strictly upper-triangular elements of `TauCeti.symmetricBasis d` have squared norm `2`. -/
theorem norm_sq_symmetricBasis_offDiag {d : ℕ} {i j : Fin d} (hij : i < j) :
    ‖TauCeti.symmetricBasis d ⟨(i, j), hij.le⟩‖ ^ 2 = 2 := by
  simp [norm_sq_symmetricBasis_eq_ite, hij.ne]

/-- Expansion of a real symmetric matrix in `TauCeti.symmetricBasis d`. -/
theorem symMat_eq_sum_symmetricBasis {d : ℕ} (M : SymMat d) :
    M = ∑ e : TauCeti.upperTriangle d,
      ((M : Matrix (Fin d) (Fin d) ℝ) e.1.1 e.1.2) • TauCeti.symmetricBasis d e := by
  simpa [TauCeti.symmetricBasis_repr] using ((TauCeti.symmetricBasis d).sum_repr M).symm

/-- Pythagorean squared-norm identity for a linear combination of `TauCeti.symmetricBasis d`. -/
theorem symMat_norm_sq_sum_basis {d : ℕ} (f : TauCeti.upperTriangle d → ℝ) :
    ‖∑ e : TauCeti.upperTriangle d, f e • TauCeti.symmetricBasis d e‖ ^ 2 =
      ∑ e : TauCeti.upperTriangle d, ‖TauCeti.symmetricBasis d e‖ ^ 2 * (f e) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [inner_sum, Finset.sum_eq_single e]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  · intro e' _ he'
    rw [real_inner_smul_left, real_inner_smul_right, inner_symmetricBasis_eq_zero he'.symm]; ring
  · exact fun he ↦ absurd (Finset.mem_univ e) he

/-- Basis-weighted Frobenius squared-norm decomposition of a symmetric matrix `M`. -/
theorem symMat_norm_sq_eq_sum {d : ℕ} (M : SymMat d) :
    ‖M‖ ^ 2 = ∑ e : TauCeti.upperTriangle d,
      ‖TauCeti.symmetricBasis d e‖ ^ 2 * ((M : Matrix (Fin d) (Fin d) ℝ) e.1.1 e.1.2) ^ 2 := by
  conv_lhs => rw [symMat_eq_sum_symmetricBasis M]
  exact symMat_norm_sq_sum_basis fun e ↦ (M : Matrix (Fin d) (Fin d) ℝ) e.1.1 e.1.2

/-- Diagonal-plus-off-diagonal Frobenius squared-norm decomposition of a symmetric matrix `M`. -/
theorem symMat_norm_sq_eq_diag_add_offDiag {d : ℕ} (M : SymMat d) :
    ‖M‖ ^ 2 = ∑ i : Fin d, ((M : Matrix (Fin d) (Fin d) ℝ) i i) ^ 2 +
      2 * ∑ e ∈ Finset.univ.filter (fun e : TauCeti.upperTriangle d ↦ e.1.1 < e.1.2),
        ((M : Matrix (Fin d) (Fin d) ℝ) e.1.1 e.1.2) ^ 2 := by
  rw [symMat_norm_sq_eq_sum]; simp_rw [norm_sq_symmetricBasis_eq_ite]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun e : TauCeti.upperTriangle d ↦ e.1.1 = e.1.2)]
  congr 1
  · refine Finset.sum_bij (fun e _ ↦ e.1.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun e₁ h₁ e₂ h₂ h ↦ Subtype.ext (Prod.ext h (by
        rw [← (Finset.mem_filter.mp h₁).2, h, (Finset.mem_filter.mp h₂).2])))
      (fun i _ ↦ ⟨⟨(i, i), le_rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun e he ↦ by simp [(Finset.mem_filter.mp he).2])
  · have hfilt : (Finset.univ.filter fun e : TauCeti.upperTriangle d ↦ ¬ e.1.1 = e.1.2) =
        Finset.univ.filter fun e : TauCeti.upperTriangle d ↦ e.1.1 < e.1.2 := by
      ext e; simp [lt_iff_le_and_ne, e.2]
    rw [hfilt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e he ↦ by simp [(Finset.mem_filter.mp he).2.ne]

end SymmetricBasis

/-! ### Independence-free marginal-only mask compression -/

section MaskCompression

private lemma integrable_ite_bool_zero {Ξ E : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] {b : Ξ → Bool}
    (hb : MeasurableSet {ξ | b ξ = true}) (x : E) :
    Integrable (fun ξ ↦ if b ξ then x else 0) μ := by
  rw [show (fun ξ ↦ if b ξ then x else 0) = {ξ | b ξ = true}.indicator (fun _ ↦ x) from by
    ext ξ; by_cases h : b ξ = true <;> simp [h]]
  exact (integrableOn_const (hs := measure_ne_top μ _)).integrable_indicator hb

private lemma integral_ite_bool_zero {Ξ E : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {b : Ξ → Bool} (hb : MeasurableSet {ξ | b ξ = true}) (x : E) :
    ∫ ξ, (if b ξ then x else 0) ∂μ = μ.real {ξ | b ξ = true} • x := by
  rw [show (fun ξ ↦ if b ξ then x else 0) = {ξ | b ξ = true}.indicator (fun _ ↦ x) from by
    ext ξ; by_cases h : b ξ = true <;> simp [h], integral_indicator hb, setIntegral_const]

private lemma integral_sum_ite_sq {Ξ α : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}
    [IsProbabilityMeasure μ] [Fintype α] {δ : ℝ} (hδ : 0 < δ) {Z : Ξ → α → Bool}
    (hZ : ∀ a, MeasurableSet {ξ | Z ξ a = true}) (hp : ∀ a, μ.real {ξ | Z ξ a = true} = δ)
    (w : α → ℝ) : ∫ ξ, ∑ a : α, (if Z ξ a then (δ⁻¹ - 1) ^ 2 * w a else w a) ∂μ =
      (δ⁻¹ - 1) * ∑ a : α, w a := by
  have hfun : ∀ a : α, (fun ξ ↦ if Z ξ a then (δ⁻¹ - 1) ^ 2 * w a else w a) =
      fun ξ ↦ w a + if Z ξ a then ((δ⁻¹ - 1) ^ 2 - 1) * w a else 0 := fun a ↦ by
    ext ξ; by_cases h : Z ξ a = true <;> simp [h]; ring
  rw [integral_finsetSum _ fun a _ ↦
    (hfun a).symm ▸ (integrable_const _).add (integrable_ite_bool_zero (hZ a) _)]
  have hterm (a : α) :
      ∫ ξ, (if Z ξ a then (δ⁻¹ - 1) ^ 2 * w a else w a) ∂μ = (δ⁻¹ - 1) * w a := by
    rw [hfun a, integral_add (integrable_const _) (integrable_ite_bool_zero (hZ a) _),
      integral_const, probReal_univ, one_smul, integral_ite_bool_zero (hZ a), hp a, smul_eq_mul]
    have hne : δ ≠ 0 := hδ.ne'; field_simp [hne]; ring
  simp_rw [hterm, ← Finset.mul_sum]

/-- Scaled upper-triangular mask compression operator on `SymMat d`. -/
noncomputable def symmMaskApply {Ξ : Type*} (d : ℕ) (C : ℝ)
    (Z : Ξ → TauCeti.upperTriangle d → Bool) (ξ : Ξ) (M : SymMat d) : SymMat d :=
  C • ∑ e : TauCeti.upperTriangle d,
    (if Z ξ e then (M : Matrix (Fin d) (Fin d) ℝ) e.1.1 e.1.2 else 0) •
      TauCeti.symmetricBasis d e

/-- Definitional unfolding of `symmMaskApply`. -/
theorem symmMaskApply_def {Ξ : Type*} (d : ℕ) (C : ℝ)
    (Z : Ξ → TauCeti.upperTriangle d → Bool) (ξ : Ξ) (M : SymMat d) :
    symmMaskApply d C Z ξ M = C • ∑ e : TauCeti.upperTriangle d,
      (if Z ξ e then (M : Matrix (Fin d) (Fin d) ℝ) e.1.1 e.1.2 else 0) •
        TauCeti.symmetricBasis d e := by rfl

/-- Upper-triangular matrix entries of `symmMaskApply`. -/
@[simp, grind =]
theorem coe_symmMaskApply_of_le {Ξ : Type*} (d : ℕ) (C : ℝ)
    (Z : Ξ → TauCeti.upperTriangle d → Bool) (ξ : Ξ) (M : SymMat d) {i j : Fin d}
    (hij : i ≤ j) : ((symmMaskApply d C Z ξ M : Matrix (Fin d) (Fin d) ℝ) i j) =
      C * if Z ξ ⟨(i, j), hij⟩ then (M : Matrix (Fin d) (Fin d) ℝ) i j else 0 := by
  rw [symmMaskApply_def, SetLike.val_smul, Submodule.coe_sum, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul]; congr 1; rw [Finset.sum_eq_single ⟨(i, j), hij⟩]
  · rw [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul,
      TauCeti.coe_symmetricBasis_apply_of_le d ⟨(i, j), hij⟩ hij]; simp
  · intro e _ he; rw [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul,
      TauCeti.coe_symmetricBasis_apply_of_le d e hij]; simp [he]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Square-integrability of `ξ ↦ symmMaskApply d C Z ξ M` on any finite measure space. -/
theorem memLp_symmMaskApply {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ} [IsFiniteMeasure μ]
    (d : ℕ) (C : ℝ) {Z : Ξ → TauCeti.upperTriangle d → Bool}
    (hZ_meas : ∀ e, MeasurableSet {ξ | Z ξ e = true}) (M : SymMat d) :
    MemLp (fun ξ ↦ symmMaskApply d C Z ξ M) 2 μ := by
  have hsm : StronglyMeasurable fun ξ ↦ symmMaskApply d C Z ξ M := by
    simp_rw [symmMaskApply_def]
    refine (Finset.stronglyMeasurable_fun_sum Finset.univ fun e _ ↦ ?_).const_smul C
    exact (Measurable.ite (hZ_meas e) measurable_const measurable_const
      ).stronglyMeasurable.smul_const _
  refine MemLp.of_bound hsm.aestronglyMeasurable (‖C‖ * ∑ e : TauCeti.upperTriangle d,
      ‖(M : Matrix (Fin d) (Fin d) ℝ) e.1.1 e.1.2‖ * ‖TauCeti.symmetricBasis d e‖)
    (ae_of_all _ fun ξ ↦ ?_)
  rw [symmMaskApply_def, norm_smul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_))
    (norm_nonneg C)
  rw [norm_smul]; exact mul_le_mul_of_nonneg_right (by split_ifs <;> simp) (norm_nonneg _)

/-- Expectation of `symmMaskApply` depends only on constant marginals `δ`. -/
theorem integral_symmMaskApply {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}
    [IsProbabilityMeasure μ] {d : ℕ} (C δ : ℝ) {Z : Ξ → TauCeti.upperTriangle d → Bool}
    (hZ_meas : ∀ e, MeasurableSet {ξ | Z ξ e = true})
    (hZ_prob : ∀ e, μ.real {ξ | Z ξ e = true} = δ) (M : SymMat d) :
    ∫ ξ, symmMaskApply d C Z ξ M ∂μ = (C * δ) • M := by
  simp_rw [symmMaskApply_def, ite_smul, zero_smul]
  rw [integral_smul, integral_finsetSum _ fun e _ ↦ integrable_ite_bool_zero (hZ_meas e) _]
  have hterm (e : TauCeti.upperTriangle d) :
      ∫ ξ, (if Z ξ e then ((M : Matrix (Fin d) (Fin d) ℝ) e.1.1 e.1.2) •
        TauCeti.symmetricBasis d e else 0) ∂μ =
      δ • (((M : Matrix (Fin d) (Fin d) ℝ) e.1.1 e.1.2) • TauCeti.symmetricBasis d e) := by
    rw [integral_ite_bool_zero (hZ_meas e), hZ_prob e]
  simp_rw [hterm, ← Finset.smul_sum, smul_smul, ← symMat_eq_sum_symmetricBasis M]

/-- For `1 ≤ d`, `C = δ⁻¹` is the unique unbiased scaling for `symmMaskApply`. -/
theorem symmMaskApply_unbiased_iff {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}
    [IsProbabilityMeasure μ] {d : ℕ} (hd : 1 ≤ d) (C : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {Z : Ξ → TauCeti.upperTriangle d → Bool} (hZ_meas : ∀ e, MeasurableSet {ξ | Z ξ e = true})
    (hZ_prob : ∀ e, μ.real {ξ | Z ξ e = true} = δ) :
    (∀ M : SymMat d, ∫ ξ, symmMaskApply d C Z ξ M ∂μ = M) ↔ C = δ⁻¹ := by
  refine ⟨fun hunb ↦ ?_, fun hC M ↦ ?_⟩
  · let M₀ : SymMat d := TauCeti.symmetricBasis d ⟨(⟨0, hd⟩, ⟨0, hd⟩), le_rfl⟩
    have hM₀_ne : M₀ ≠ 0 := fun h0 ↦ by
      have hn := norm_sq_symmetricBasis_diag (d := d) ⟨0, hd⟩
      rw [show TauCeti.symmetricBasis d ⟨(⟨0, hd⟩, ⟨0, hd⟩), le_rfl⟩ = M₀ from rfl, h0,
        norm_zero] at hn
      norm_num at hn
    have heq := hunb M₀; rw [integral_symmMaskApply C δ hZ_meas hZ_prob M₀] at heq
    have hsub : (C * δ - 1) • M₀ = 0 := by rw [sub_smul, one_smul, heq, sub_self]
    exact eq_inv_of_mul_eq_one_left (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hM₀_ne))
  · rw [hC, integral_symmMaskApply δ⁻¹ δ hZ_meas hZ_prob M, inv_mul_cancel₀ hδ.ne', one_smul]

/-- Independence-free exact second-moment error identity for `symmMaskApply` with `C = δ⁻¹`. -/
theorem integral_norm_symmMaskApply_sub_sq {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}
    [IsProbabilityMeasure μ] {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {Z : Ξ → TauCeti.upperTriangle d → Bool} (hZ_meas : ∀ e, MeasurableSet {ξ | Z ξ e = true})
    (hZ_prob : ∀ e, μ.real {ξ | Z ξ e = true} = δ) (M : SymMat d) :
    ∫ ξ, ‖symmMaskApply d δ⁻¹ Z ξ M - M‖ ^ 2 ∂μ = (δ⁻¹ - 1) * ‖M‖ ^ 2 := by
  have hexpand : ∀ ξ : Ξ, ‖symmMaskApply d δ⁻¹ Z ξ M - M‖ ^ 2 = ∑ e : TauCeti.upperTriangle d,
      if Z ξ e then (δ⁻¹ - 1) ^ 2 * (‖TauCeti.symmetricBasis d e‖ ^ 2 *
        ((M : Matrix (Fin d) (Fin d) ℝ) e.1.1 e.1.2) ^ 2) else ‖TauCeti.symmetricBasis d e‖ ^ 2 *
          ((M : Matrix (Fin d) (Fin d) ℝ) e.1.1 e.1.2) ^ 2 := fun ξ ↦ by
    have hdiff : symmMaskApply d δ⁻¹ Z ξ M - M = ∑ e : TauCeti.upperTriangle d,
        ((if Z ξ e then δ⁻¹ - 1 else -1) *
          (M : Matrix (Fin d) (Fin d) ℝ) e.1.1 e.1.2) • TauCeti.symmetricBasis d e := by
      rw [symmMaskApply_def, Finset.smul_sum]
      conv_lhs => rhs; rw [symMat_eq_sum_symmetricBasis M]
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [smul_smul, ← sub_smul]; congr 1; split_ifs <;> ring
    rw [hdiff, symMat_norm_sq_sum_basis]
    refine Finset.sum_congr rfl fun e _ ↦ ?_; cases Z ξ e <;> simp [mul_pow]; ring
  simp_rw [hexpand]; rw [integral_sum_ite_sq hδ hZ_meas hZ_prob, ← symMat_norm_sq_eq_sum M]

/-- Any measurable mask on `TauCeti.upperTriangle d` with constant marginal `δ > 0` yields an
`Optimization.IsUnbiasedCompressor` on `SymMat d` with variance `δ⁻¹ - 1`. -/
theorem isUnbiasedCompressor_symmMaskApply {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}
    [IsProbabilityMeasure μ] {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {Z : Ξ → TauCeti.upperTriangle d → Bool} (hZ_meas : ∀ e, MeasurableSet {ξ | Z ξ e = true})
    (hZ_prob : ∀ e, μ.real {ξ | Z ξ e = true} = δ) :
    Optimization.IsUnbiasedCompressor (symmMaskApply d δ⁻¹ Z) μ (δ⁻¹ - 1) := by
  rw [Optimization.isUnbiasedCompressor_iff]
  refine ⟨fun M ↦ memLp_symmMaskApply d δ⁻¹ hZ_meas M, fun M ↦ ?_, fun M ↦ ?_⟩
  · rw [integral_symmMaskApply δ⁻¹ δ hZ_meas hZ_prob M, inv_mul_cancel₀ hδ.ne', one_smul]
  · rw [integral_norm_symmMaskApply_sub_sq hδ hZ_meas hZ_prob M]

/-- Scaled coordinate mask compression operator on `EuclideanSpace ℝ ι`. -/
noncomputable def vectorMaskApply {Ξ ι : Type*} (C : ℝ) (Z : Ξ → ι → Bool)
    (ξ : Ξ) (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun j ↦ if Z ξ j then C * u j else 0

/-- Definitional unfolding of `vectorMaskApply`. -/
theorem vectorMaskApply_def {Ξ ι : Type*} (C : ℝ) (Z : Ξ → ι → Bool) (ξ : Ξ)
    (u : EuclideanSpace ℝ ι) : vectorMaskApply C Z ξ u =
    WithLp.toLp 2 fun j ↦ if Z ξ j then C * u j else 0 := by rfl

/-- Coordinatewise evaluation of `vectorMaskApply`. -/
@[simp, grind =]
theorem vectorMaskApply_apply {Ξ ι : Type*} (C : ℝ) (Z : Ξ → ι → Bool) (ξ : Ξ)
    (u : EuclideanSpace ℝ ι) (j : ι) :
    vectorMaskApply C Z ξ u j = if Z ξ j then C * u j else 0 := by rfl

/-- Square-integrability of `ξ ↦ vectorMaskApply C Z ξ u` on any finite measure space. -/
theorem memLp_vectorMaskApply {Ξ ι : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}
    [IsFiniteMeasure μ] [Fintype ι] (C : ℝ) {Z : Ξ → ι → Bool}
    (hZ_meas : ∀ j, MeasurableSet {ξ | Z ξ j = true}) (u : EuclideanSpace ℝ ι) :
    MemLp (fun ξ ↦ vectorMaskApply C Z ξ u) 2 μ := by
  have hmeas : Measurable fun ξ ↦ (fun j ↦ if Z ξ j then C * u j else 0) :=
    measurable_pi_iff.mpr fun j ↦ Measurable.ite (hZ_meas j) measurable_const measurable_const
  have hsm : StronglyMeasurable fun ξ ↦ vectorMaskApply C Z ξ u :=
    ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp hmeas).stronglyMeasurable
  refine MemLp.of_bound hsm.aestronglyMeasurable (‖C‖ * ‖u‖) (ae_of_all _ fun ξ ↦ ?_)
  have hsq : ‖vectorMaskApply C Z ξ u‖ ^ 2 ≤ (‖C‖ * ‖u‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_; rw [vectorMaskApply_apply]
    by_cases h : Z ξ j = true
    · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h), mul_pow, Real.norm_eq_abs, sq_abs]
    · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp), zero_pow (by decide)]; positivity
  exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hsq

/-- Expectation of `vectorMaskApply` depends only on constant coordinate marginals `δ`. -/
theorem integral_vectorMaskApply {Ξ ι : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}
    [IsProbabilityMeasure μ] [Fintype ι] (C δ : ℝ) {Z : Ξ → ι → Bool}
    (hZ_meas : ∀ j, MeasurableSet {ξ | Z ξ j = true})
    (hZ_prob : ∀ j, μ.real {ξ | Z ξ j = true} = δ) (u : EuclideanSpace ℝ ι) :
    ∫ ξ, vectorMaskApply C Z ξ u ∂μ = (C * δ) • u := by
  ext j
  let evalCLM : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    ⟨PiLp.projₗ 2 (𝕜 := ℝ) (β := fun _ : ι ↦ ℝ) j, PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j⟩
  change evalCLM (∫ ξ, vectorMaskApply C Z ξ u ∂μ) = ((C * δ) • u) j
  rw [← evalCLM.integral_comp_comm ((memLp_vectorMaskApply C hZ_meas u).integrable one_le_two)]
  change ∫ ξ, vectorMaskApply C Z ξ u j ∂μ = _; simp_rw [vectorMaskApply_apply]
  rw [integral_ite_bool_zero (hZ_meas j), hZ_prob j, smul_eq_mul, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Independence-free exact second-moment error identity for `vectorMaskApply` with `C = δ⁻¹`. -/
theorem integral_norm_vectorMaskApply_sub_sq {Ξ ι : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}
    [IsProbabilityMeasure μ] [Fintype ι] {δ : ℝ} (hδ : 0 < δ) {Z : Ξ → ι → Bool}
    (hZ_meas : ∀ j, MeasurableSet {ξ | Z ξ j = true})
    (hZ_prob : ∀ j, μ.real {ξ | Z ξ j = true} = δ) (u : EuclideanSpace ℝ ι) :
    ∫ ξ, ‖vectorMaskApply δ⁻¹ Z ξ u - u‖ ^ 2 ∂μ = (δ⁻¹ - 1) * ‖u‖ ^ 2 := by
  have hexpand : ∀ ξ : Ξ, ‖vectorMaskApply δ⁻¹ Z ξ u - u‖ ^ 2 =
      ∑ j : ι, if Z ξ j then (δ⁻¹ - 1) ^ 2 * (u j) ^ 2 else (u j) ^ 2 := fun ξ ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.sub_apply, vectorMaskApply_apply]; cases Z ξ j <;> simp; ring
  simp_rw [hexpand]; rw [integral_sum_ite_sq hδ hZ_meas hZ_prob, ← EuclideanSpace.real_norm_sq_eq]

/-- Any measurable mask on `EuclideanSpace ℝ ι` with constant marginal `δ > 0` yields an
`Optimization.IsUnbiasedCompressor` with variance `δ⁻¹ - 1`. -/
theorem isUnbiasedCompressor_vectorMaskApply {Ξ ι : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}
    [IsProbabilityMeasure μ] [Fintype ι] {δ : ℝ} (hδ : 0 < δ) {Z : Ξ → ι → Bool}
    (hZ_meas : ∀ j, MeasurableSet {ξ | Z ξ j = true})
    (hZ_prob : ∀ j, μ.real {ξ | Z ξ j = true} = δ) :
    Optimization.IsUnbiasedCompressor (vectorMaskApply δ⁻¹ Z) μ (δ⁻¹ - 1) := by
  rw [Optimization.isUnbiasedCompressor_iff]
  refine ⟨fun u ↦ memLp_vectorMaskApply δ⁻¹ hZ_meas u, fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [integral_vectorMaskApply δ⁻¹ δ hZ_meas hZ_prob u, inv_mul_cancel₀ hδ.ne', one_smul]
  · rw [integral_norm_vectorMaskApply_sub_sq hδ hZ_meas hZ_prob u]

end MaskCompression

/-! ### Cache-aware RandSeqK windows, distribution, and compression properties -/

section RandSeqK

/-- Cyclic contiguous window `{s, (s + 1) % w, ..., (s + k - 1) % w}` in `Fin w`. -/
def randSeqKWindow (w k : ℕ) (s : Fin w) : Finset (Fin w) :=
  (Finset.range k).image fun r ↦ ⟨(s.val + r) % w, Nat.mod_lt _ s.pos⟩

/-- Definitional unfolding of `randSeqKWindow`. -/
theorem randSeqKWindow_def (w k : ℕ) (s : Fin w) : randSeqKWindow w k s =
    (Finset.range k).image fun r ↦ ⟨(s.val + r) % w, Nat.mod_lt _ s.pos⟩ := by rfl

/-- Membership characterization for `randSeqKWindow`. -/
theorem mem_randSeqKWindow {w k : ℕ} (s idx : Fin w) :
    idx ∈ randSeqKWindow w k s ↔ ∃ r < k, (s.val + r) % w = idx.val := by
  rw [randSeqKWindow_def, Finset.mem_image]
  exact ⟨fun ⟨r, hr, h⟩ ↦ ⟨r, Finset.mem_range.mp hr, congr_arg Fin.val h⟩,
    fun ⟨r, hr, h⟩ ↦ ⟨r, Finset.mem_range.mpr hr, Fin.ext h⟩⟩

private lemma add_mod_injOn {w s r₁ r₂ : ℕ} (hs : s < w) (hr₁ : r₁ < w) (hr₂ : r₂ < w)
    (h : (s + r₁) % w = (s + r₂) % w) : r₁ = r₂ := by
  have hmod : ∀ r < w, (s + r) % w = if s + r < w then s + r else s + r - w := fun r hr ↦ by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hmod r₁ hr₁, hmod r₂ hr₂] at h; split_ifs at h <;> omega

/-- Every cyclic window of length `k ≤ w` has cardinality `k`. -/
theorem card_randSeqKWindow {w k : ℕ} (hk : k ≤ w) (s : Fin w) :
    (randSeqKWindow w k s).card = k := by
  rw [randSeqKWindow_def, Finset.card_image_of_injOn, Finset.card_range]
  exact fun r₁ hr₁ r₂ hr₂ h ↦ add_mod_injOn s.isLt ((Finset.mem_range.mp hr₁).trans_le hk)
    ((Finset.mem_range.mp hr₂).trans_le hk) (congr_arg Fin.val h)

/-- Each index `idx : Fin w` belongs to exactly `k` cyclic windows when `k ≤ w`. -/
theorem card_filter_mem_randSeqKWindow {w k : ℕ} (hk : k ≤ w) (idx : Fin w) :
    (Finset.univ.filter fun s : Fin w ↦ idx ∈ randSeqKWindow w k s).card = k := by
  let f : ℕ → Fin w := fun r ↦ ⟨(idx.val + (w - r)) % w, Nat.mod_lt _ idx.pos⟩
  have hf_add : ∀ r < k, ((f r).val + r) % w = idx.val := fun r hr ↦ by
    rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel (hr.trans_le hk).le, Nat.add_mod_right,
      Nat.mod_eq_of_lt idx.isLt]
  have h_eq : (Finset.univ.filter fun s : Fin w ↦ idx ∈ randSeqKWindow w k s) =
      (Finset.range k).image f := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_randSeqKWindow,
      Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨r, hr, hmod⟩ ↦ ⟨r, hr, Fin.ext ?_⟩, fun ⟨r, hr, hs⟩ ↦ ⟨r, hr, hs ▸ hf_add r hr⟩⟩
    change (idx.val + (w - r)) % w = s.val
    rw [← hmod, Nat.mod_add_mod, add_assoc, Nat.add_sub_of_le (hr.trans_le hk).le,
      Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
  rw [h_eq, Finset.card_image_of_injOn, Finset.card_range]
  intro r₁ hr₁ r₂ hr₂ hfr
  have h₁ := Finset.mem_range.mp hr₁; have h₂ := Finset.mem_range.mp hr₂
  exact add_mod_injOn (f r₁).isLt (h₁.trans_le hk) (h₂.trans_le hk)
    (by rw [hf_add r₁ h₁, hfr, hf_add r₂ h₂])

/-- Uniform PMF over the cyclic start index `s : Fin (Fintype.card ι)`. -/
noncomputable def randSeqKPMF (ι : Type*) [Fintype ι] [Nonempty ι] :
    PMF (Fin (Fintype.card ι)) :=
  PMF.ofFintype (fun _ ↦ (Fintype.card ι : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
      (ENNReal.natCast_ne_top _))

/-- Pointwise mass evaluation of `randSeqKPMF`. -/
@[simp, grind =]
theorem randSeqKPMF_apply (ι : Type*) [Fintype ι] [Nonempty ι] (s : Fin (Fintype.card ι)) :
    randSeqKPMF ι s = (Fintype.card ι : ℝ≥0∞)⁻¹ := by rfl

/-- Uniform probability measure over the cyclic start index `s : Fin (Fintype.card ι)`. -/
noncomputable def randSeqKMeasure (ι : Type*) [Fintype ι] [Nonempty ι] :
    Measure (Fin (Fintype.card ι)) := (randSeqKPMF ι).toMeasure

/-- Definitional unfolding of `randSeqKMeasure`. -/
theorem randSeqKMeasure_def (ι : Type*) [Fintype ι] [Nonempty ι] :
    randSeqKMeasure ι = (randSeqKPMF ι).toMeasure := by rfl

/-- `randSeqKMeasure ι` is a probability measure. -/
instance instIsProbabilityMeasureRandSeqKMeasure (ι : Type*) [Fintype ι] [Nonempty ι] :
    IsProbabilityMeasure (randSeqKMeasure ι) := by
  rw [randSeqKMeasure_def]; exact PMF.toMeasure.isProbabilityMeasure _

/-- Integration against `randSeqKMeasure ι` averages over all start indices. -/
theorem integral_randSeqKMeasure {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : Fin (Fintype.card ι) → E) :
    ∫ s, f s ∂(randSeqKMeasure ι) =
      ((Fintype.card ι : ℝ))⁻¹ • ∑ s : Fin (Fintype.card ι), f s := by
  rw [randSeqKMeasure_def, PMF.integral_eq_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [randSeqKPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Boolean inclusion indicator for `RandSeqK` under coordinate ordering `σ`. -/
def randSeqKIndicator (ι : Type*) [Fintype ι] (σ : ι ≃ Fin (Fintype.card ι))
    (k : ℕ) (s : Fin (Fintype.card ι)) (j : ι) : Bool :=
  decide (σ j ∈ randSeqKWindow (Fintype.card ι) k s)

/-- Definitional unfolding of `randSeqKIndicator`. -/
theorem randSeqKIndicator_def (ι : Type*) [Fintype ι] (σ : ι ≃ Fin (Fintype.card ι))
    (k : ℕ) (s : Fin (Fintype.card ι)) (j : ι) : randSeqKIndicator ι σ k s j =
    decide (σ j ∈ randSeqKWindow (Fintype.card ι) k s) := by rfl

/-- Characterization of when `randSeqKIndicator` evaluates to `true`. -/
@[simp, grind =]
theorem randSeqKIndicator_eq_true_iff {ι : Type*} [Fintype ι] (σ : ι ≃ Fin (Fintype.card ι))
    (k : ℕ) (s : Fin (Fintype.card ι)) (j : ι) :
    randSeqKIndicator ι σ k s j = true ↔ σ j ∈ randSeqKWindow (Fintype.card ι) k s := by
  rw [randSeqKIndicator_def, decide_eq_true_eq]

/-- Every selection event of `randSeqKIndicator` is measurable. -/
theorem measurableSet_randSeqKIndicator {ι : Type*} [Fintype ι] (σ : ι ≃ Fin (Fintype.card ι))
    (k : ℕ) (j : ι) :
    MeasurableSet {s : Fin (Fintype.card ι) | randSeqKIndicator ι σ k s j = true} := .of_discrete

/-- Marginal selection probability of every coordinate under `randSeqKMeasure` is `k / card ι`. -/
theorem randSeqK_marginal_prob {ι : Type*} [Fintype ι] [Nonempty ι]
    (σ : ι ≃ Fin (Fintype.card ι)) {k : ℕ} (hk : k ≤ Fintype.card ι) (j : ι) :
    (randSeqKMeasure ι).real {s : Fin (Fintype.card ι) | randSeqKIndicator ι σ k s j = true} =
      (k : ℝ) / (Fintype.card ι : ℝ) := by
  rw [real_eq_integral_ite _ (measurableSet_randSeqKIndicator σ k j), integral_randSeqKMeasure,
    smul_eq_mul, ← Finset.sum_filter]; simp_rw [randSeqKIndicator_eq_true_iff]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_mem_randSeqKWindow hk (σ j),
    ← div_eq_inv_mul]

/-- Any positive dimension `1 ≤ d` yields a nonempty upper-triangular index type. -/
theorem nonempty_upperTriangle {d : ℕ} (hd : 1 ≤ d) : Nonempty (TauCeti.upperTriangle d) :=
  ⟨⟨(⟨0, hd⟩, ⟨0, hd⟩), le_rfl⟩⟩

private lemma card_upperTri_ge {d k : ℕ} (hk : k ≤ d * (d + 1) / 2) :
    k ≤ Fintype.card (TauCeti.upperTriangle d) := by simpa [TauCeti.card_upperTriangle] using hk

private lemma randSeqK_delta_pos {ι : Type*} [Fintype ι] [Nonempty ι] {k : ℕ} (hk_pos : 1 ≤ k) :
    0 < (k : ℝ) / (Fintype.card ι : ℝ) :=
  div_pos (Nat.cast_pos.mpr hk_pos) (Nat.cast_pos.mpr Fintype.card_pos)

/-- Marginal selection probability for `RandSeqK` on `TauCeti.upperTriangle d`. -/
theorem randSeqK_marginal_prob_upperTriangle {d k : ℕ} [Nonempty (TauCeti.upperTriangle d)]
    (σ : TauCeti.upperTriangle d ≃ Fin (Fintype.card (TauCeti.upperTriangle d)))
    (hk : k ≤ d * (d + 1) / 2) (e : TauCeti.upperTriangle d) :
    (randSeqKMeasure (TauCeti.upperTriangle d)).real
        {s | randSeqKIndicator (TauCeti.upperTriangle d) σ k s e = true} =
      (k : ℝ) / ((d : ℝ) * ((d : ℝ) + 1) / 2) := by
  rw [randSeqK_marginal_prob σ (card_upperTri_ge hk) e, card_upperTriangle_cast]

/-- RandSeqK coordinate sparsification operator on `EuclideanSpace ℝ ι`. -/
noncomputable def randSeqKApply (ι : Type*) [Fintype ι] (σ : ι ≃ Fin (Fintype.card ι))
    (k : ℕ) (s : Fin (Fintype.card ι)) (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  vectorMaskApply ((Fintype.card ι : ℝ) / (k : ℝ)) (randSeqKIndicator ι σ k) s u

/-- Definitional unfolding of `randSeqKApply`. -/
theorem randSeqKApply_def (ι : Type*) [Fintype ι] (σ : ι ≃ Fin (Fintype.card ι)) (k : ℕ)
    (s : Fin (Fintype.card ι)) (u : EuclideanSpace ℝ ι) : randSeqKApply ι σ k s u =
    vectorMaskApply ((Fintype.card ι : ℝ) / (k : ℝ)) (randSeqKIndicator ι σ k) s u := by rfl

/-- Coordinatewise evaluation of `randSeqKApply`. -/
@[simp, grind =]
theorem randSeqKApply_apply {ι : Type*} [Fintype ι] (σ : ι ≃ Fin (Fintype.card ι))
    (k : ℕ) (s : Fin (Fintype.card ι)) (u : EuclideanSpace ℝ ι) (j : ι) :
    randSeqKApply ι σ k s u j = if σ j ∈ randSeqKWindow (Fintype.card ι) k s then
      ((Fintype.card ι : ℝ) / (k : ℝ)) * u j else 0 := by
  rw [randSeqKApply_def, vectorMaskApply_apply]; simp

private lemma randSeqKApply_eq_mask {ι : Type*} [Fintype ι] (σ : ι ≃ Fin (Fintype.card ι))
    (k : ℕ) : randSeqKApply ι σ k =
      vectorMaskApply ((k : ℝ) / (Fintype.card ι : ℝ))⁻¹ (randSeqKIndicator ι σ k) := by
  funext s u; rw [randSeqKApply_def, inv_div]

/-- `randSeqKApply` is an `Optimization.IsUnbiasedCompressor` with variance `card ι / k - 1`. -/
theorem isUnbiasedCompressor_randSeqKApply {ι : Type*} [Fintype ι] [Nonempty ι]
    (σ : ι ≃ Fin (Fintype.card ι)) {k : ℕ} (hk_pos : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    Optimization.IsUnbiasedCompressor (randSeqKApply ι σ k) (randSeqKMeasure ι)
      ((Fintype.card ι : ℝ) / (k : ℝ) - 1) := by
  rw [randSeqKApply_eq_mask]; simpa only [inv_div] using isUnbiasedCompressor_vectorMaskApply
    (μ := randSeqKMeasure ι) (randSeqK_delta_pos hk_pos) (measurableSet_randSeqKIndicator σ k)
    (fun j ↦ randSeqK_marginal_prob σ hk j)

/-- Unbiasedness of `randSeqKApply` on `EuclideanSpace ℝ ι` for `1 ≤ k ≤ Fintype.card ι`. -/
theorem integral_randSeqKApply {ι : Type*} [Fintype ι] [Nonempty ι]
    (σ : ι ≃ Fin (Fintype.card ι)) {k : ℕ} (hk_pos : 1 ≤ k) (hk : k ≤ Fintype.card ι)
    (u : EuclideanSpace ℝ ι) : ∫ s, randSeqKApply ι σ k s u ∂(randSeqKMeasure ι) = u :=
  (isUnbiasedCompressor_randSeqKApply σ hk_pos hk).integral_eq u

/-- Exact relative variance of `randSeqKApply`: `(card ι / k - 1) * ‖u‖ ^ 2`. -/
theorem integral_norm_randSeqKApply_sub_sq {ι : Type*} [Fintype ι] [Nonempty ι]
    (σ : ι ≃ Fin (Fintype.card ι)) {k : ℕ} (hk_pos : 1 ≤ k) (hk : k ≤ Fintype.card ι)
    (u : EuclideanSpace ℝ ι) : ∫ s, ‖randSeqKApply ι σ k s u - u‖ ^ 2 ∂(randSeqKMeasure ι) =
      ((Fintype.card ι : ℝ) / (k : ℝ) - 1) * ‖u‖ ^ 2 := by
  rw [randSeqKApply_eq_mask, integral_norm_vectorMaskApply_sub_sq (randSeqK_delta_pos hk_pos)
    (measurableSet_randSeqKIndicator σ k) (fun j ↦ randSeqK_marginal_prob σ hk j) u, inv_div]

/-- Scaling `randSeqKApply` by `k / card ι` yields a stochastic contractive compressor. -/
theorem isContractiveCompressor_unscaled_randSeqKApply {ι : Type*} [Fintype ι] [Nonempty ι]
    (σ : ι ≃ Fin (Fintype.card ι)) {k : ℕ} (hk_pos : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    Optimization.IsContractiveCompressor
      (fun s u ↦ ((k : ℝ) / (Fintype.card ι : ℝ)) • randSeqKApply ι σ k s u)
      (randSeqKMeasure ι) ((k : ℝ) / (Fintype.card ι : ℝ)) := by
  simpa only [sub_add_cancel, inv_div] using
    (isUnbiasedCompressor_randSeqKApply σ hk_pos hk).isContractiveCompressor_smul
      (sub_nonneg.mpr ((one_le_div (Nat.cast_pos.mpr hk_pos)).mpr (by exact_mod_cast hk)))

/-- RandSeqK upper-triangular sparsification operator on `SymMat d`. -/
noncomputable def randSeqKSymm (d : ℕ)
    (σ : TauCeti.upperTriangle d ≃ Fin (Fintype.card (TauCeti.upperTriangle d)))
    (k : ℕ) (s : Fin (Fintype.card (TauCeti.upperTriangle d))) (M : SymMat d) : SymMat d :=
  symmMaskApply d ((Fintype.card (TauCeti.upperTriangle d) : ℝ) / (k : ℝ))
    (randSeqKIndicator (TauCeti.upperTriangle d) σ k) s M

/-- Definitional unfolding of `randSeqKSymm`. -/
theorem randSeqKSymm_def (d : ℕ)
    (σ : TauCeti.upperTriangle d ≃ Fin (Fintype.card (TauCeti.upperTriangle d)))
    (k : ℕ) (s : Fin (Fintype.card (TauCeti.upperTriangle d))) (M : SymMat d) :
    randSeqKSymm d σ k s M = symmMaskApply d ((Fintype.card (TauCeti.upperTriangle d) : ℝ) /
      (k : ℝ)) (randSeqKIndicator (TauCeti.upperTriangle d) σ k) s M := by rfl

/-- Matrix entries of `randSeqKSymm` on or above the diagonal. -/
@[simp, grind =]
theorem coe_randSeqKSymm_of_le (d : ℕ)
    (σ : TauCeti.upperTriangle d ≃ Fin (Fintype.card (TauCeti.upperTriangle d)))
    (k : ℕ) (s : Fin (Fintype.card (TauCeti.upperTriangle d))) (M : SymMat d) {i j : Fin d}
    (hij : i ≤ j) : ((randSeqKSymm d σ k s M : Matrix (Fin d) (Fin d) ℝ) i j) =
      ((Fintype.card (TauCeti.upperTriangle d) : ℝ) / (k : ℝ)) *
        if σ ⟨(i, j), hij⟩ ∈ randSeqKWindow (Fintype.card (TauCeti.upperTriangle d)) k s then
          (M : Matrix (Fin d) (Fin d) ℝ) i j else 0 := by
  rw [randSeqKSymm_def, coe_symmMaskApply_of_le _ _ _ _ _ hij]; simp

private lemma randSeqKSymm_eq_mask {d k : ℕ}
    (σ : TauCeti.upperTriangle d ≃ Fin (Fintype.card (TauCeti.upperTriangle d))) :
    randSeqKSymm d σ k =
      symmMaskApply d ((k : ℝ) / (Fintype.card (TauCeti.upperTriangle d) : ℝ))⁻¹
        (randSeqKIndicator (TauCeti.upperTriangle d) σ k) := by
  funext s M; rw [randSeqKSymm_def, inv_div]

/-- `randSeqKSymm` is an `Optimization.IsUnbiasedCompressor` on `SymMat d`. -/
theorem isUnbiasedCompressor_randSeqKSymm {d k : ℕ} [Nonempty (TauCeti.upperTriangle d)]
    (σ : TauCeti.upperTriangle d ≃ Fin (Fintype.card (TauCeti.upperTriangle d)))
    (hk_pos : 1 ≤ k) (hk : k ≤ d * (d + 1) / 2) :
    Optimization.IsUnbiasedCompressor (randSeqKSymm d σ k)
      (randSeqKMeasure (TauCeti.upperTriangle d))
      (((d : ℝ) * ((d : ℝ) + 1) / 2) / (k : ℝ) - 1) := by
  rw [randSeqKSymm_eq_mask]; simpa only [inv_div, card_upperTriangle_cast] using
    isUnbiasedCompressor_symmMaskApply (μ := randSeqKMeasure (TauCeti.upperTriangle d))
      (randSeqK_delta_pos hk_pos) (measurableSet_randSeqKIndicator σ k)
      (fun e ↦ randSeqK_marginal_prob σ (card_upperTri_ge hk) e)

/-- Unbiasedness of `randSeqKSymm` on `SymMat d` for `1 ≤ k ≤ d * (d + 1) / 2`. -/
theorem integral_randSeqKSymm {d k : ℕ} [Nonempty (TauCeti.upperTriangle d)]
    (σ : TauCeti.upperTriangle d ≃ Fin (Fintype.card (TauCeti.upperTriangle d)))
    (hk_pos : 1 ≤ k) (hk : k ≤ d * (d + 1) / 2) (M : SymMat d) :
    ∫ s, randSeqKSymm d σ k s M ∂(randSeqKMeasure (TauCeti.upperTriangle d)) = M :=
  (isUnbiasedCompressor_randSeqKSymm σ hk_pos hk).integral_eq M

/-- Exact Frobenius variance of `randSeqKSymm` on `SymMat d`. -/
theorem integral_norm_randSeqKSymm_sub_sq {d k : ℕ} [Nonempty (TauCeti.upperTriangle d)]
    (σ : TauCeti.upperTriangle d ≃ Fin (Fintype.card (TauCeti.upperTriangle d)))
    (hk_pos : 1 ≤ k) (hk : k ≤ d * (d + 1) / 2) (M : SymMat d) :
    ∫ s, ‖randSeqKSymm d σ k s M - M‖ ^ 2 ∂(randSeqKMeasure (TauCeti.upperTriangle d)) =
      (((d : ℝ) * ((d : ℝ) + 1) / 2) / (k : ℝ) - 1) * ‖M‖ ^ 2 := by
  rw [randSeqKSymm_eq_mask, integral_norm_symmMaskApply_sub_sq (randSeqK_delta_pos hk_pos)
    (measurableSet_randSeqKIndicator σ k)
    (fun e ↦ randSeqK_marginal_prob σ (card_upperTri_ge hk) e) M, inv_div,
    card_upperTriangle_cast]

/-- Scaling `randSeqKSymm` by `k / (d * (d + 1) / 2)` yields a contractive compressor. -/
theorem isContractiveCompressor_unscaled_randSeqKSymm {d k : ℕ}
    [Nonempty (TauCeti.upperTriangle d)]
    (σ : TauCeti.upperTriangle d ≃ Fin (Fintype.card (TauCeti.upperTriangle d)))
    (hk_pos : 1 ≤ k) (hk : k ≤ d * (d + 1) / 2) :
    Optimization.IsContractiveCompressor
      (fun s M ↦ ((k : ℝ) / ((d : ℝ) * ((d : ℝ) + 1) / 2)) • randSeqKSymm d σ k s M)
      (randSeqKMeasure (TauCeti.upperTriangle d))
      ((k : ℝ) / ((d : ℝ) * ((d : ℝ) + 1) / 2)) := by
  simpa only [sub_add_cancel, inv_div] using
    (isUnbiasedCompressor_randSeqKSymm σ hk_pos hk).isContractiveCompressor_smul
      (sub_nonneg.mpr ((one_le_div (Nat.cast_pos.mpr hk_pos)).mpr (by
        rw [← card_upperTriangle_cast]; exact_mod_cast card_upperTri_ge hk)))

end RandSeqK

/-! ### Positive witness and sharpness counterexamples -/

section Witnesses

/-- Nontrivial positive witness on `SymMat 3` (`w = 6`, `k = 2`, variance `2`): `randSeqKSymm`
matches `Optimization.randKApply` in variance while exhibiting correlated cyclic selections. -/
theorem exists_nontrivial_randSeqK_witness :
    ∃ (d k : ℕ) (_ : Nonempty (TauCeti.upperTriangle d))
      (σ : TauCeti.upperTriangle d ≃ Fin (Fintype.card (TauCeti.upperTriangle d)))
      (M : SymMat d) (e₁ e₂ : TauCeti.upperTriangle d),
      d = 3 ∧ k = 2 ∧ Fintype.card (TauCeti.upperTriangle d) = 6 ∧ M ≠ 0 ∧
        Optimization.IsUnbiasedCompressor (randSeqKSymm d σ k)
          (randSeqKMeasure (TauCeti.upperTriangle d)) 2 ∧
        (∫ s, ‖randSeqKSymm d σ k s M - M‖ ^ 2 ∂(randSeqKMeasure (TauCeti.upperTriangle d)) =
          2 * ‖M‖ ^ 2) ∧
        (∀ s : Fin (Fintype.card (TauCeti.upperTriangle d)),
          ¬ (randSeqKIndicator (TauCeti.upperTriangle d) σ k s e₁ = true ∧
             randSeqKIndicator (TauCeti.upperTriangle d) σ k s e₂ = true)) ∧
        (∃ hk : k ≤ Fintype.card (TauCeti.upperTriangle d),
          Optimization.IsUnbiasedCompressor
            (Optimization.randKApply (TauCeti.upperTriangle d) k)
            (Optimization.randKMeasure (TauCeti.upperTriangle d) hk) 2) := by
  let _ : Nonempty (TauCeti.upperTriangle 3) := nonempty_upperTriangle (by decide)
  let σ := Fintype.equivFin (TauCeti.upperTriangle 3)
  let hcard : Fintype.card (TauCeti.upperTriangle 3) = 6 := by rw [TauCeti.card_upperTriangle]
  let M : SymMat 3 := TauCeti.symmetricBasis 3 ⟨(0, 0), le_rfl⟩
  have hM_ne : M ≠ 0 := fun h0 ↦ by
    have hn := norm_sq_symmetricBasis_diag (d := 3) 0
    rw [show TauCeti.symmetricBasis 3 ⟨(0, 0), le_rfl⟩ = M from rfl, h0, norm_zero] at hn
    norm_num at hn
  let e₁ : TauCeti.upperTriangle 3 := σ.symm ⟨0, by rw [hcard]; decide⟩
  let e₂ : TauCeti.upperTriangle 3 := σ.symm ⟨3, by rw [hcard]; decide⟩
  have hk_le : 2 ≤ 3 * (3 + 1) / 2 := by decide
  have hk_card : 2 ≤ Fintype.card (TauCeti.upperTriangle 3) := by rw [hcard]; decide
  have hα : (((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) + 1) / 2) / ((2 : ℕ) : ℝ) - 1 = 2 := by norm_num
  have hα' : (Fintype.card (TauCeti.upperTriangle 3) : ℝ) / ((2 : ℕ) : ℝ) - 1 = 2 := by
    rw [hcard]; norm_num
  have hdisj : ∀ s : Fin (Fintype.card (TauCeti.upperTriangle 3)),
      ¬ (randSeqKIndicator (TauCeti.upperTriangle 3) σ 2 s e₁ = true ∧
         randSeqKIndicator (TauCeti.upperTriangle 3) σ 2 s e₂ = true) := by
    intro s ⟨h1, h2⟩; rw [randSeqKIndicator_eq_true_iff, mem_randSeqKWindow] at h1 h2
    obtain ⟨r₁, hr₁, hm₁⟩ := h1; obtain ⟨r₂, hr₂, hm₂⟩ := h2
    have hm₁' : (s.val + r₁) % 6 = 0 := by simpa [e₁, hcard] using hm₁
    have hm₂' : (s.val + r₂) % 6 = 3 := by simpa [e₂, hcard] using hm₂
    have hs : s.val < 6 := hcard ▸ s.isLt; omega
  exact ⟨3, 2, inferInstance, σ, M, e₁, e₂, rfl, rfl, hcard, hM_ne,
    by rw [← hα]; exact isUnbiasedCompressor_randSeqKSymm σ (by decide) hk_le,
    by rw [integral_norm_randSeqKSymm_sub_sq σ (by decide) hk_le M, hα], hdisj,
    ⟨hk_card, by rw [← hα']; exact Optimization.isUnbiasedCompressor_randK (by decide) hk_card⟩⟩

/-- Variance sharpness for `randSeqKApply`: fails when `α < card ι / k - 1`. -/
theorem not_isUnbiasedCompressor_randSeqKApply_of_lt {ι : Type*} [Fintype ι] [Nonempty ι]
    (σ : ι ≃ Fin (Fintype.card ι)) {k : ℕ} (hk_pos : 1 ≤ k) (hk : k ≤ Fintype.card ι)
    {α : ℝ} (hα : α < (Fintype.card ι : ℝ) / (k : ℝ) - 1) :
    ¬ Optimization.IsUnbiasedCompressor (randSeqKApply ι σ k) (randSeqKMeasure ι) α := by
  intro hC
  classical
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  let u : EuclideanSpace ℝ ι := EuclideanSpace.single j₀ 1
  have hle := hC.integral_norm_sub_sq_le u
  rw [integral_norm_randSeqKApply_sub_sq σ hk_pos hk] at hle
  linarith [mul_lt_mul_of_pos_right hα (show 0 < ‖u‖ ^ 2 by simp [u])]

/-- Variance sharpness for `randSeqKSymm`: fails for `α < (d * (d + 1) / 2) / k - 1`. -/
theorem not_isUnbiasedCompressor_randSeqKSymm_of_lt {d k : ℕ} [Nonempty (TauCeti.upperTriangle d)]
    (σ : TauCeti.upperTriangle d ≃ Fin (Fintype.card (TauCeti.upperTriangle d)))
    (hk_pos : 1 ≤ k) (hk : k ≤ d * (d + 1) / 2)
    {α : ℝ} (hα : α < ((d : ℝ) * ((d : ℝ) + 1) / 2) / (k : ℝ) - 1) :
    ¬ Optimization.IsUnbiasedCompressor (randSeqKSymm d σ k)
      (randSeqKMeasure (TauCeti.upperTriangle d)) α := by
  intro hC; obtain ⟨e₀⟩ := ‹Nonempty (TauCeti.upperTriangle d)›
  let M : SymMat d := TauCeti.symmetricBasis d e₀
  have hnorm_pos : 0 < ‖M‖ ^ 2 := by rw [norm_sq_symmetricBasis_eq_ite]; split_ifs <;> norm_num
  have hle := hC.integral_norm_sub_sq_le M
  rw [integral_norm_randSeqKSymm_sub_sq σ hk_pos hk] at hle
  linarith [mul_lt_mul_of_pos_right hα hnorm_pos]

end Witnesses

end Papers.arxiv_2410_08760
