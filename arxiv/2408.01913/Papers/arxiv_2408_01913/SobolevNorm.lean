module

public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Sobolev Norms and Operator Estimates on `ℓ²(ℤ^d)`

Canonical `ℓ²(ℤ^d; ℂ)` operator framework and Sobolev-type norm estimates for long-range lattice
operators.

## Main declarations

- **Lattice `ℓ²` carriers and operators**: `L2Lattice`, `L2Op`, `deltaBasis`, `opEntry`,
  `restrictOp`, `restrictSub`, `rowRestrict`, `InBlockOp`, `latticeBox`, `latticeSetBox`,
  `ofKernel`, `compProd`.
- **Sobolev norms**: `sobolevNorm` ($\|\mathcal{M}\|_\alpha$), `vecSobolevNorm` ($\|\psi\|_\alpha$),
  `opNorm_le_sobolevNorm_zero` (`ENNReal.ofReal ‖M‖ ≤ sobolevNorm 0 M`), and `sobolevNorm_tsum_le`.
- **Tame property**: `tameConst`, `sum_rpow_le_tameConst_mul_sum_rpow`, `sobolevNorm_listProd_le`,
  `sobolevNorm_comp_le`, `sobolevNorm_zero_comp_le`, `sobolevNorm_pow_le`.
- **Smoothing property & rows estimate**: `sobolevNorm_le_of_vanish_le`,
  `sobolevNorm_le_of_vanish_lt`, `sobolevNorm_le_of_vanish_ge`, `sobolevNorm_le_of_vanish_gt`,
  `rowsConst`, `rowsConst_lt_top`, `sobolevNorm_le_rowsConst_mul_iSup`.
- **Left inverse & perturbation argument**: `IsLeftInverse`, `pertConst`, `pertConst_lt_top`,
  `one_add_inv_sobolevNorm_le`, `perturbation_leftInverse`.
- **Off-diagonal decay**: `sum_opEntry_le_of_dist_ge`, `sum_opEntry_restrictSub_le_of_diam`.

## Source correspondence

Corresponds to `ShiWen-manuscript.tex` (`arXiv:2408.01913v1`), Section 2 (notation), Section 3
(`\label{Sob}`: Lemma `\label{tp}`, Lemma `\label{spl}`, rows estimate `\eqref{re}`, definition of
left inverse, Lemma `\label{pa}`, off-diagonal decay `\eqref{oddgf}`), and Appendix Lemma
`\label{ee}`.

## Formalization notes

In `ShiWen-manuscript.tex` (`arXiv:2408.01913v1`), the proof of Lemma `\label{pa}` (lines 534 and
544–545) applies the tame inequality to the `2i`-fold product `(-N P)^i` without the multiplicity
factor `i` from the `2i`-term sum. Including the factor `i` in `pertConst` restores the estimate
for all `α ≥ 0` (`perturbation_leftInverse`, `pertConst_lt_top`).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

/-! ### 1. Lattice `ℓ²(ℤ^d)`, Basis, Matrix Entries, Restrictions, and Boxes -/

/-- The Hilbert space `ℓ²(ℤ^d; ℂ)` over the integer lattice `Fin d → ℤ`. -/
abbrev L2Lattice (d : ℕ) := lp (fun _ : Fin d → ℤ ↦ ℂ) 2

/-- Bounded `ℂ`-linear operators on `ℓ²(ℤ^d; ℂ)`. -/
abbrev L2Op (d : ℕ) := L2Lattice d →L[ℂ] L2Lattice d

section BasicOp
variable {d : ℕ}

/-- Standard orthonormal basis vector `δ_n` of `ℓ²(ℤ^d; ℂ)` supported at `n : Fin d → ℤ`. -/
def deltaBasis (n : Fin d → ℤ) : L2Lattice d := lp.single 2 n 1
lemma deltaBasis_def (n : Fin d → ℤ) : deltaBasis n = lp.single 2 n 1 := by rfl
@[simp, grind =] lemma deltaBasis_apply (n m : Fin d → ℤ) :
    deltaBasis n m = if m = n then 1 else 0 := by
  rw [deltaBasis_def, lp.single_apply, Pi.single_apply]
@[simp] lemma norm_deltaBasis (n : Fin d → ℤ) : ‖deltaBasis n‖ = 1 := by
  rw [deltaBasis_def, lp.norm_single (by norm_num), norm_one]
@[simp] lemma inner_deltaBasis_left (m : Fin d → ℤ) (u : L2Lattice d) :
    ⟪deltaBasis m, u⟫_ℂ = u m := by rw [lp.inner_eq_tsum, tsum_eq_single m] <;> simp +contextual

/-- Matrix entry `M(m, n) = ⟪δ_m, M δ_n⟫` of a bounded linear operator on `ℓ²(ℤ^d; ℂ)`. -/
def opEntry (M : L2Op d) (m n : Fin d → ℤ) : ℂ := ⟪deltaBasis m, M (deltaBasis n)⟫_ℂ
lemma opEntry_def (M : L2Op d) (m n : Fin d → ℤ) :
    opEntry M m n = ⟪deltaBasis m, M (deltaBasis n)⟫_ℂ := by rfl

/-- Evaluation formula `opEntry M m n = M (deltaBasis n) m`. -/
theorem opEntry_eq_apply (M : L2Op d) (m n : Fin d → ℤ) : opEntry M m n = M (deltaBasis n) m := by
  rw [opEntry_def, inner_deltaBasis_left]

@[simp, grind =] lemma opEntry_add (M N : L2Op d) (m n : Fin d → ℤ) :
    opEntry (M + N) m n = opEntry M m n + opEntry N m n := by simp [opEntry_eq_apply]
@[simp, grind =] lemma opEntry_smul (c : ℂ) (M : L2Op d) (m n : Fin d → ℤ) :
    opEntry (c • M) m n = c * opEntry M m n := by simp [opEntry_eq_apply]
@[simp, grind =] lemma opEntry_neg (M : L2Op d) (m n : Fin d → ℤ) :
    opEntry (-M) m n = -opEntry M m n := by simp [opEntry_eq_apply]
@[simp, grind =] lemma opEntry_sub (M N : L2Op d) (m n : Fin d → ℤ) :
    opEntry (M - N) m n = opEntry M m n - opEntry N m n := by simp [opEntry_eq_apply]
@[simp, grind =] lemma opEntry_zero (m n : Fin d → ℤ) : opEntry (0 : L2Op d) m n = 0 := by
  simp [opEntry_eq_apply]
@[simp, grind =] lemma opEntry_id (m n : Fin d → ℤ) :
    opEntry (ContinuousLinearMap.id ℂ (L2Lattice d)) m n = if m = n then 1 else 0 := by
  simp [opEntry_eq_apply]

/-- Matrix entries are bounded in modulus by the operator norm. -/
theorem norm_opEntry_le_opNorm (M : L2Op d) (m n : Fin d → ℤ) : ‖opEntry M m n‖ ≤ ‖M‖ := by
  calc ‖opEntry M m n‖ ≤ ‖deltaBasis m‖ * ‖M (deltaBasis n)‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (‖M‖ * ‖deltaBasis n‖) := by rw [norm_deltaBasis]; gcongr; exact M.le_opNorm _
    _ = ‖M‖ := by rw [norm_deltaBasis, mul_one, one_mul]

/-- Series expansion `HasSum (fun k ↦ opEntry M m k * u k) (M u m)`. -/
theorem hasSum_opEntry_mul (M : L2Op d) (u : L2Lattice d) (m : Fin d → ℤ) :
    HasSum (fun k ↦ opEntry M m k * u k) (M u m) := by
  have h1 : HasSum (fun k ↦ u k • deltaBasis k) u :=
    (lp.hasSum_single (E := fun _ : Fin d → ℤ ↦ ℂ) (p := 2) ENNReal.ofNat_ne_top u).congr_fun
      fun k ↦ by ext j; simp [deltaBasis_apply, lp.single_apply, Pi.single_apply]
  have h2 := (h1.map M.toLinearMap.toAddMonoidHom M.continuous).map
    (innerSL ℂ (deltaBasis m)).toLinearMap.toAddMonoidHom (innerSL ℂ (deltaBasis m)).continuous
  change HasSum (fun k ↦ ⟪deltaBasis m, M (u k • deltaBasis k)⟫_ℂ) ⟪deltaBasis m, M u⟫_ℂ at h2
  rw [inner_deltaBasis_left] at h2
  rwa [show (fun k ↦ ⟪deltaBasis m, M (u k • deltaBasis k)⟫_ℂ) = fun k ↦ opEntry M m k * u k from
    funext fun k ↦ by rw [map_smul, inner_smul_right, mul_comm, opEntry_def]] at h2

/-- Pointwise evaluation `(M u) m = ∑' k, opEntry M m k * u k`. -/
theorem apply_eq_tsum_opEntry (M : L2Op d) (u : L2Lattice d) (m : Fin d → ℤ) :
    M u m = ∑' k, opEntry M m k * u k := (hasSum_opEntry_mul M u m).tsum_eq.symm
/-- Two bounded operators on `ℓ²(ℤ^d; ℂ)` with identical matrix entries are equal. -/
theorem ext_opEntry {M N : L2Op d} (h : ∀ m n, opEntry M m n = opEntry N m n) : M = N := by
  ext u m; rw [apply_eq_tsum_opEntry M, apply_eq_tsum_opEntry N]
  exact tsum_congr fun k ↦ by rw [h m k]
/-- Absolute summability of `k ↦ ‖opEntry M m k‖ * ‖opEntry N k n‖`. -/
theorem summable_opEntry_mul_opEntry (M N : L2Op d) (m n : Fin d → ℤ) :
    Summable fun k ↦ ‖opEntry M m k‖ * ‖opEntry N k n‖ := by
  have hsq (u : L2Lattice d) : Summable fun i ↦ ‖u i‖ ^ 2 :=
    (u.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr fun _ ↦ by simp
  have hM : Summable fun k ↦ ‖opEntry M m k‖ ^ 2 :=
    (hsq (M.adjoint (deltaBasis m))).congr fun k ↦ by
      rw [opEntry_def, ← ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm,
        inner_deltaBasis_left, Complex.norm_conj]
  have hN : Summable fun k ↦ ‖opEntry N k n‖ ^ 2 :=
    (hsq (N (deltaBasis n))).congr fun k ↦ by rw [opEntry_eq_apply]
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ by nlinarith [sq_nonneg (‖opEntry M m k‖ - ‖opEntry N k n‖)])
    ((hM.add hN).mul_left (1 / 2 : ℝ))
/-- Matrix multiplication formula for composition of bounded operators on `ℓ²(ℤ^d; ℂ)`. -/
theorem opEntry_comp (M N : L2Op d) (m n : Fin d → ℤ) :
    opEntry (M ∘L N) m n = ∑' k, opEntry M m k * opEntry N k n := by
  rw [opEntry_eq_apply, ContinuousLinearMap.comp_apply, apply_eq_tsum_opEntry]
  exact tsum_congr fun k ↦ by rw [← opEntry_eq_apply]

/-- Extended-norm triangle inequality for matrix multiplication entries. -/
theorem enorm_opEntry_comp_le (M N : L2Op d) (m n : Fin d → ℤ) :
    (‖opEntry (M ∘L N) m n‖₊ : ℝ≥0∞) ≤
      ∑' k, (‖opEntry M m k‖₊ : ℝ≥0∞) * (‖opEntry N k n‖₊ : ℝ≥0∞) := by
  rw [opEntry_comp]; have hs := summable_opEntry_mul_opEntry M N m n
  have hle : ‖∑' k, opEntry M m k * opEntry N k n‖ ≤ ∑' k, ‖opEntry M m k‖ * ‖opEntry N k n‖ := by
    simpa only [norm_mul] using norm_tsum_le_tsum_norm (hs.congr fun k ↦ (norm_mul _ _).symm)
  calc (‖∑' k, opEntry M m k * opEntry N k n‖₊ : ℝ≥0∞)
      ≤ ENNReal.ofReal (∑' k, ‖opEntry M m k‖ * ‖opEntry N k n‖) :=
        ENNReal.ofReal_coe_nnreal.symm.trans_le (ENNReal.ofReal_le_ofReal hle)
    _ = ∑' k, (‖opEntry M m k‖₊ : ℝ≥0∞) * (‖opEntry N k n‖₊ : ℝ≥0∞) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]
        exact tsum_congr fun _ ↦ by
          rw [ENNReal.ofReal_mul (norm_nonneg _), ← coe_nnNorm, ← coe_nnNorm,
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

private def indicatorSeq (Λ : Set (Fin d → ℤ)) : lp (fun _ : Fin d → ℤ ↦ ℂ) ⊤ :=
  ⟨Set.indicator Λ 1, memℓp_infty ⟨1, by
    rintro _ ⟨k, rfl⟩; by_cases hk : k ∈ Λ <;> simp [Set.indicator, hk]⟩⟩

/-- Restriction projection `R_Λ` acting pointwise as the indicator of `Λ ⊆ ℤ^d`. -/
def restrictOp (Λ : Set (Fin d → ℤ)) : L2Op d := lp.diagonalCLM (p := 2) (indicatorSeq Λ)
@[simp, grind =] lemma restrictOp_apply (Λ : Set (Fin d → ℤ)) (u : L2Lattice d) (k : Fin d → ℤ) :
    restrictOp Λ u k = Set.indicator Λ u k := by
  rw [restrictOp, lp.diagonalCLM_apply]; by_cases hk : k ∈ Λ <;> simp [indicatorSeq, hk]
@[simp] lemma restrictOp_comp_self (Λ : Set (Fin d → ℤ)) :
    restrictOp Λ ∘L restrictOp Λ = restrictOp Λ := by ext u k; by_cases hk : k ∈ Λ <;> simp [hk]
lemma restrictOp_comp_of_subset {Λ₁ Λ₂ : Set (Fin d → ℤ)} (h : Λ₁ ⊆ Λ₂) :
    restrictOp Λ₁ ∘L restrictOp Λ₂ = restrictOp Λ₁ := by
  ext u k; by_cases hk : k ∈ Λ₁ <;> simp [hk, fun h1 ↦ h h1]
lemma restrictOp_comp_of_subset_right {Λ₁ Λ₂ : Set (Fin d → ℤ)} (h : Λ₁ ⊆ Λ₂) :
    restrictOp Λ₂ ∘L restrictOp Λ₁ = restrictOp Λ₁ := by
  ext u k; by_cases hk : k ∈ Λ₁ <;> simp [hk, fun h1 ↦ h h1]
lemma restrictOp_comp_disjoint {Λ₁ Λ₂ : Set (Fin d → ℤ)} (h : Disjoint Λ₁ Λ₂) :
    restrictOp Λ₁ ∘L restrictOp Λ₂ = 0 := by
  ext u k; by_cases hk : k ∈ Λ₁ <;> simp [hk, fun h1 ↦ Set.disjoint_left.mp h h1]
lemma restrictOp_union_of_disjoint {Λ₁ Λ₂ : Set (Fin d → ℤ)} (h : Disjoint Λ₁ Λ₂) :
    restrictOp (Λ₁ ∪ Λ₂) = restrictOp Λ₁ + restrictOp Λ₂ := by
  ext u k; by_cases hk1 : k ∈ Λ₁
  · simp [hk1, Set.disjoint_left.mp h hk1]
  · by_cases hk2 : k ∈ Λ₂ <;> simp [hk1, hk2]
@[simp] lemma restrictOp_univ :
    restrictOp (Set.univ : Set (Fin d → ℤ)) = ContinuousLinearMap.id ℂ (L2Lattice d) := by
  ext u k; simp
@[simp] lemma restrictOp_empty : restrictOp (∅ : Set (Fin d → ℤ)) = 0 := by ext u k; simp

/-- The restriction operator `R_Λ` is a contraction (`‖R_Λ‖ ≤ 1`). -/
theorem norm_restrictOp_le_one (Λ : Set (Fin d → ℤ)) : ‖restrictOp Λ‖ ≤ 1 := by
  rw [restrictOp, lp.norm_diagonalCLM]
  exact lp.norm_le_of_forall_le zero_le_one fun k ↦ by
    by_cases hk : k ∈ Λ <;> simp [indicatorSeq, Set.indicator, hk]

lemma opEntry_restrictOp (Λ : Set (Fin d → ℤ)) (m n : Fin d → ℤ) :
    opEntry (restrictOp Λ) m n = Set.indicator Λ (fun x ↦ if x = n then (1 : ℂ) else 0) m := by
  rw [opEntry_eq_apply, restrictOp_apply]; by_cases hm : m ∈ Λ <;> simp [Set.indicator, hm]
lemma opEntry_restrictOp_comp (Λ : Set (Fin d → ℤ)) (M : L2Op d) (m n : Fin d → ℤ) :
    opEntry (restrictOp Λ ∘L M) m n = Set.indicator Λ (fun x ↦ opEntry M x n) m := by
  rw [opEntry_eq_apply, ContinuousLinearMap.comp_apply, restrictOp_apply]
  by_cases hm : m ∈ Λ <;> simp [Set.indicator, hm, opEntry_eq_apply]
lemma opEntry_comp_restrictOp (M : L2Op d) (Λ : Set (Fin d → ℤ)) (m n : Fin d → ℤ) :
    opEntry (M ∘L restrictOp Λ) m n = Set.indicator Λ (fun y ↦ opEntry M m y) n := by
  classical
  rw [opEntry_eq_apply, ContinuousLinearMap.comp_apply]
  have hdn : restrictOp Λ (deltaBasis n) = if n ∈ Λ then deltaBasis n else 0 := by
    ext k; by_cases hkn : k = n
    · subst hkn; by_cases hn : k ∈ Λ <;> simp [hn]
    · by_cases hn : n ∈ Λ <;> by_cases hk : k ∈ Λ <;> simp [hn, hk, hkn]
  rw [hdn]; by_cases hn : n ∈ Λ <;> simp [hn, opEntry_eq_apply]

/-- Sub-block restriction `M_Λ = R_Λ ∘ M ∘ R_Λ` of a bounded operator on `ℓ²(ℤ^d; ℂ)`. -/
def restrictSub (M : L2Op d) (Λ : Set (Fin d → ℤ)) : L2Op d := restrictOp Λ ∘L M ∘L restrictOp Λ
lemma restrictSub_def (M : L2Op d) (Λ : Set (Fin d → ℤ)) :
    restrictSub M Λ = restrictOp Λ ∘L M ∘L restrictOp Λ := by rfl
lemma opEntry_restrictSub (M : L2Op d) (Λ : Set (Fin d → ℤ)) (m n : Fin d → ℤ) :
    opEntry (restrictSub M Λ) m n =
      Set.indicator Λ (fun x ↦ Set.indicator Λ (opEntry M x) n) m := by
  rw [restrictSub_def, opEntry_restrictOp_comp]
  by_cases hm : m ∈ Λ <;> simp [hm, opEntry_comp_restrictOp]
/-- Single-row restriction `M^{{k}} = R_{{k}} ∘ M` retaining only row `k`. -/
def rowRestrict (M : L2Op d) (k : Fin d → ℤ) : L2Op d := restrictOp {k} ∘L M
lemma rowRestrict_def (M : L2Op d) (k : Fin d → ℤ) : rowRestrict M k = restrictOp {k} ∘L M := by rfl
@[simp, grind =] lemma opEntry_rowRestrict (M : L2Op d) (k m n : Fin d → ℤ) :
    opEntry (rowRestrict M k) m n = if m = k then opEntry M k n else 0 := by
  rw [rowRestrict_def, opEntry_restrictOp_comp]; by_cases hmk : m = k
  · subst hmk; simp
  · simp [hmk]
/-- Block operator class `M ∈ M_C^B`, meaning `R_B ∘ M ∘ R_C = M`. -/
def InBlockOp (B C : Set (Fin d → ℤ)) (M : L2Op d) : Prop := restrictOp B ∘L M ∘L restrictOp C = M
lemma inBlockOp_def (B C : Set (Fin d → ℤ)) (M : L2Op d) :
    InBlockOp B C M = (restrictOp B ∘L M ∘L restrictOp C = M) := by rfl
@[simp, grind =] lemma inBlockOp_iff {B C : Set (Fin d → ℤ)} {M : L2Op d} :
    InBlockOp B C M ↔ restrictOp B ∘L M ∘L restrictOp C = M := Iff.rfl
lemma inBlockOp_comp_restrictOp_left {B C : Set (Fin d → ℤ)} {M : L2Op d}
    (h : InBlockOp B C M) : restrictOp B ∘L M = M := by
  conv_lhs => rw [← h]; rw [← ContinuousLinearMap.comp_assoc, restrictOp_comp_self, h]
lemma inBlockOp_comp_restrictOp_right {B C : Set (Fin d → ℤ)} {M : L2Op d}
    (h : InBlockOp B C M) : M ∘L restrictOp C = M := by
  conv_lhs => rw [← h]
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, restrictOp_comp_self, h]
/-- Matrix-entry characterization of `InBlockOp B C M`. -/
theorem inBlockOp_iff_opEntry {B C : Set (Fin d → ℤ)} {M : L2Op d} :
    InBlockOp B C M ↔ ∀ m n, (m ∉ B ∨ n ∉ C) → opEntry M m n = 0 := by
  refine ⟨fun h m n hmn ↦ ?_, fun h ↦ ext_opEntry fun m n ↦ ?_⟩
  · rw [← h, opEntry_restrictOp_comp]
    rcases hmn with hm | hn
    · exact Set.indicator_of_notMem hm _
    · by_cases hm : m ∈ B <;> simp [hm, hn, opEntry_comp_restrictOp]
  · rw [opEntry_restrictOp_comp]
    by_cases hm : m ∈ B
    · by_cases hn : n ∈ C <;> simp [hm, hn, opEntry_comp_restrictOp, h m n]
    · simp [hm, h m n (Or.inl hm)]
lemma inBlockOp_add {B C : Set (Fin d → ℤ)} {M N : L2Op d}
    (hM : InBlockOp B C M) (hN : InBlockOp B C N) : InBlockOp B C (M + N) := by
  rw [inBlockOp_iff, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hM, hN]
lemma inBlockOp_neg {B C : Set (Fin d → ℤ)} {M : L2Op d} (hM : InBlockOp B C M) :
    InBlockOp B C (-M) := by
  rw [inBlockOp_iff, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, hM]
lemma inBlockOp_comp {B D C : Set (Fin d → ℤ)} {M N : L2Op d}
    (hM : InBlockOp B D M) (hN : InBlockOp D C N) : InBlockOp B C (M ∘L N) := by
  rw [inBlockOp_iff, ContinuousLinearMap.comp_assoc, inBlockOp_comp_restrictOp_right hN,
    ← ContinuousLinearMap.comp_assoc, inBlockOp_comp_restrictOp_left hM]
lemma inBlockOp_restrictOp (B : Set (Fin d → ℤ)) : InBlockOp B B (restrictOp B) := by
  rw [inBlockOp_iff, restrictOp_comp_self, restrictOp_comp_self]
lemma inBlockOp_restrictSub (M : L2Op d) (Λ : Set (Fin d → ℤ)) :
    InBlockOp Λ Λ (restrictSub M Λ) := by
  simp only [inBlockOp_iff, restrictSub_def, ContinuousLinearMap.comp_assoc, restrictOp_comp_self]
  rw [← ContinuousLinearMap.comp_assoc, restrictOp_comp_self]
lemma inBlockOp_of_hasSum {ι : Type*} {B C : Set (Fin d → ℤ)} {F : ι → L2Op d} {S : L2Op d}
    (hS : HasSum F S) (hF : ∀ i, InBlockOp B C (F i)) : InBlockOp B C S := by
  have h1 := (hS.mul_right (restrictOp C)).mul_left (restrictOp B)
  have hEq : (fun i ↦ restrictOp B * (F i * restrictOp C)) = F := funext fun i ↦ hF i
  rw [hEq] at h1; exact h1.unique hS
/-- Centered integer lattice box `Λ_L(c) = {k ∈ ℤ^d : ‖k - c‖ ≤ L}` in the `ℓ^∞` norm. -/
def latticeBox (L : ℝ) (c : Fin d → ℝ) : Set (Fin d → ℤ) := {k | ‖(fun i ↦ (k i : ℝ)) - c‖ ≤ L}
lemma latticeBox_def (L : ℝ) (c : Fin d → ℝ) :
    latticeBox L c = {k | ‖(fun i ↦ (k i : ℝ)) - c‖ ≤ L} := by rfl
@[simp, grind =] lemma mem_latticeBox_iff {L : ℝ} {c : Fin d → ℝ} {k : Fin d → ℤ} :
    k ∈ latticeBox L c ↔ ‖(fun i ↦ (k i : ℝ)) - c‖ ≤ L := Iff.rfl
/-- Lattice neighborhood `Λ_L(S) = {k ∈ ℤ^d : ∃ s ∈ S, ‖k - s‖ ≤ L}` around `S ⊆ ℝ^d`. -/
def latticeSetBox (L : ℝ) (S : Set (Fin d → ℝ)) : Set (Fin d → ℤ) :=
  {k | ∃ s ∈ S, ‖(fun i ↦ (k i : ℝ)) - s‖ ≤ L}
lemma latticeSetBox_def (L : ℝ) (S : Set (Fin d → ℝ)) :
    latticeSetBox L S = {k | ∃ s ∈ S, ‖(fun i ↦ (k i : ℝ)) - s‖ ≤ L} := by rfl
@[grind =] lemma mem_latticeSetBox_iff {L : ℝ} {S : Set (Fin d → ℝ)} {k : Fin d → ℤ} :
    k ∈ latticeSetBox L S ↔ ∃ s ∈ S, ‖(fun i ↦ (k i : ℝ)) - s‖ ≤ L := Iff.rfl
/-- Every lattice box `latticeBox L c` is finite. -/
theorem finite_latticeBox (L : ℝ) (c : Fin d → ℝ) : (latticeBox L c).Finite := by
  refine (Fintype.piFinset fun i : Fin d ↦
    Finset.Icc (Int.floor (c i - L)) (Int.ceil (c i + L))).finite_toSet.subset fun k hk ↦ ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
  have hi : |(k i : ℝ) - c i| ≤ L := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm ((fun j ↦ (k j : ℝ)) - c) i).trans hk
  exact ⟨Int.floor_le_iff.mpr (by linarith [(abs_le.mp hi).1]),
    Int.le_ceil_iff.mpr (by linarith [(abs_le.mp hi).2])⟩
end BasicOp

/-! ### 2. Sobolev Norms, Diagonal Decomposition `ofKernel`, and Schur Bound -/

section SobolevDef
variable {d : ℕ}

private def diagSup (M : L2Op d) (k : Fin d → ℤ) : ℝ≥0∞ :=
  ⨆ l : Fin d → ℤ, (‖opEntry M (k + l) l‖₊ : ℝ≥0∞)

/-- Operator Sobolev norm `‖M‖_α = ∑' k, (⨆ l, ‖M(k + l, l)‖) * (1 + ‖k‖)^α` on `L2Op d`. -/
def sobolevNorm (α : ℝ) (M : L2Op d) : ℝ≥0∞ :=
  ∑' k : Fin d → ℤ, (⨆ l : Fin d → ℤ, (‖opEntry M (k + l) l‖₊ : ℝ≥0∞)) *
    ENNReal.ofReal ((1 + ‖k‖) ^ α)
lemma sobolevNorm_def (α : ℝ) (M : L2Op d) :
    sobolevNorm α M = ∑' k : Fin d → ℤ, (⨆ l : Fin d → ℤ, (‖opEntry M (k + l) l‖₊ : ℝ≥0∞)) *
      ENNReal.ofReal ((1 + ‖k‖) ^ α) := by rfl

private lemma one_add_norm_pos (k : Fin d → ℤ) : 0 < 1 + ‖k‖ := by linarith [norm_nonneg k]
private lemma one_le_one_add_norm (k : Fin d → ℤ) : 1 ≤ 1 + ‖k‖ := by linarith [norm_nonneg k]

@[simp] lemma sobolevNorm_zero_op (α : ℝ) : sobolevNorm α (0 : L2Op d) = 0 := by
  simp [sobolevNorm_def]
@[simp] lemma sobolevNorm_id (α : ℝ) :
    sobolevNorm α (ContinuousLinearMap.id ℂ (L2Lattice d)) = 1 := by
  rw [sobolevNorm_def, tsum_eq_single (0 : Fin d → ℤ)]
  · simp
  · intro k hk
    rw [le_antisymm (iSup_le fun l ↦ by
      simp [opEntry_id, show k + l ≠ l from fun h ↦ hk (by simpa using h)]) zero_le, zero_mul]

/-- Any restriction operator has Sobolev norm at most `1`. -/
theorem sobolevNorm_restrictOp_le_one (α : ℝ) (Λ : Set (Fin d → ℤ)) :
    sobolevNorm α (restrictOp Λ) ≤ 1 := by
  rw [sobolevNorm_def, tsum_eq_single (0 : Fin d → ℤ)]
  · simp only [zero_add, norm_zero, add_zero, Real.one_rpow, ENNReal.ofReal_one, mul_one]
    exact iSup_le fun l ↦ by by_cases hl : l ∈ Λ <;> simp [opEntry_restrictOp, hl]
  · intro k hk
    rw [le_antisymm (iSup_le fun l ↦ by
      have hne : k + l ≠ l := fun h ↦ hk (by simpa using h)
      by_cases hl : k + l ∈ Λ <;> simp [opEntry_restrictOp, hl, hne]) zero_le, zero_mul]

/-- Subadditivity of `sobolevNorm`. -/
theorem sobolevNorm_add_le (α : ℝ) (M N : L2Op d) :
    sobolevNorm α (M + N) ≤ sobolevNorm α M + sobolevNorm α N := by
  rw [sobolevNorm_def, sobolevNorm_def, sobolevNorm_def, ← tsum_add]
  refine tsum_le_tsum fun k ↦ ?_; rw [← add_mul]; gcongr; refine iSup_le fun l ↦ ?_
  calc (‖opEntry (M + N) (k + l) l‖₊ : ℝ≥0∞)
      ≤ (‖opEntry M (k + l) l‖₊ : ℝ≥0∞) + (‖opEntry N (k + l) l‖₊ : ℝ≥0∞) := by
        rw [opEntry_add]; exact_mod_cast nnNorm_add_le _ _
    _ ≤ _ := add_le_add (le_iSup (fun j ↦ (‖opEntry M (k + j) j‖₊ : ℝ≥0∞)) l)
          (le_iSup (fun j ↦ (‖opEntry N (k + j) j‖₊ : ℝ≥0∞)) l)
/-- Homogeneity of `sobolevNorm` under scalar multiplication. -/
theorem sobolevNorm_smul (α : ℝ) (c : ℂ) (M : L2Op d) :
    sobolevNorm α (c • M) = (‖c‖₊ : ℝ≥0∞) * sobolevNorm α M := by
  by_cases hc : c = 0
  · subst hc; simp
  rw [sobolevNorm_def, sobolevNorm_def, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k ↦ ?_; rw [← mul_assoc]; congr 1; rw [ENNReal.mul_iSup]
  exact iSup_congr fun l ↦ by rw [opEntry_smul, nnNorm_mul, ENNReal.coe_mul]
@[simp] lemma sobolevNorm_neg (α : ℝ) (M : L2Op d) : sobolevNorm α (-M) = sobolevNorm α M := by
  simpa using sobolevNorm_smul α (-1 : ℂ) M
/-- Monotonicity of `sobolevNorm` in the exponent `α`. -/
theorem sobolevNorm_mono {α' α : ℝ} (h : α' ≤ α) (M : L2Op d) :
    sobolevNorm α' M ≤ sobolevNorm α M :=
  tsum_le_tsum fun k ↦ by gcongr; exact one_le_one_add_norm k
/-- Sub-block restriction does not increase `sobolevNorm`. -/
theorem sobolevNorm_restrictSub_le (α : ℝ) (M : L2Op d) (Λ : Set (Fin d → ℤ)) :
    sobolevNorm α (restrictSub M Λ) ≤ sobolevNorm α M := tsum_le_tsum fun k ↦ by
  gcongr with l; by_cases h1 : k + l ∈ Λ <;> by_cases h2 : l ∈ Λ <;>
    simp [opEntry_restrictSub, h1, h2]
/-- Single-row restriction does not increase `sobolevNorm`. -/
theorem sobolevNorm_rowRestrict_le (α : ℝ) (M : L2Op d) (k : Fin d → ℤ) :
    sobolevNorm α (rowRestrict M k) ≤ sobolevNorm α M := tsum_le_tsum fun m ↦ by
  gcongr with l; by_cases hml : m + l = k <;> simp [opEntry_rowRestrict, hml]
/-- Individual matrix-entry bound from `sobolevNorm α M`. -/
theorem opEntry_norm_le_sobolevNorm (α : ℝ) (M : L2Op d) (m n : Fin d → ℤ) :
    (‖opEntry M m n‖₊ : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖m - n‖) ^ α) ≤ sobolevNorm α M := by
  have h1 : (‖opEntry M m n‖₊ : ℝ≥0∞) ≤ ⨆ l, (‖opEntry M ((m - n) + l) l‖₊ : ℝ≥0∞) := by
    simpa only [sub_add_cancel] using le_iSup (fun l ↦ (‖opEntry M ((m - n) + l) l‖₊ : ℝ≥0∞)) n
  exact (mul_le_mul' h1 le_rfl).trans (le_tsum (fun k ↦ (⨆ l, (‖opEntry M (k + l) l‖₊ : ℝ≥0∞)) *
    ENNReal.ofReal ((1 + ‖k‖) ^ α)) (m - n))
/-- Vanishing of `sobolevNorm α M` characterizes the zero operator. -/
theorem sobolevNorm_eq_zero_iff (α : ℝ) (M : L2Op d) : sobolevNorm α M = 0 ↔ M = 0 := by
  refine ⟨fun h ↦ ext_opEntry fun m n ↦ ?_, fun h ↦ h ▸ sobolevNorm_zero_op α⟩
  have hle := opEntry_norm_le_sobolevNorm α M m n; rw [h, nonpos_iff_eq_zero, mul_eq_zero] at hle
  rcases hle with hm | hw
  · simpa using hm
  · exact absurd hw (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (one_add_norm_pos _) α)).ne'

/-- Countable subadditivity of `sobolevNorm` for operator-norm-convergent series. -/
theorem sobolevNorm_tsum_le {ι : Type*} (α : ℝ) {F : ι → L2Op d} {S : L2Op d}
    (hS : HasSum F S) : sobolevNorm α S ≤ ∑' i, sobolevNorm α (F i) := by
  have hentry (m n : Fin d → ℤ) :
      (‖opEntry S m n‖₊ : ℝ≥0∞) ≤ ∑' i, (‖opEntry (F i) m n‖₊ : ℝ≥0∞) := by
    let φ : L2Op d →L[ℂ] ℂ :=
      (innerSL ℂ (deltaBasis m)).comp (ContinuousLinearMap.apply ℂ (L2Lattice d) (deltaBasis n))
    have hφ : HasSum (fun i ↦ opEntry (F i) m n) (opEntry S m n) :=
      hS.map φ.toLinearMap.toAddMonoidHom φ.continuous
    by_cases htop : ∑' i, (‖opEntry (F i) m n‖₊ : ℝ≥0∞) = ⊤
    · rw [htop]; exact le_top
    have hs := NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp htop)
    calc (‖opEntry S m n‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (∑' i, ‖opEntry (F i) m n‖) :=
          ENNReal.ofReal_coe_nnreal.symm.trans_le
            (ENNReal.ofReal_le_ofReal (hφ.tsum_eq ▸ norm_tsum_le_tsum_norm hs))
      _ = ∑' i, (‖opEntry (F i) m n‖₊ : ℝ≥0∞) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs]
          exact tsum_congr fun _ ↦ by simp only [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  calc sobolevNorm α S ≤ ∑' k, (∑' i, diagSup (F i) k) * ENNReal.ofReal ((1 + ‖k‖) ^ α) :=
        tsum_le_tsum fun k ↦ by
          gcongr; refine iSup_le fun l ↦ (hentry (k + l) l).trans (tsum_le_tsum fun i ↦ ?_)
          exact le_iSup (fun j ↦ (‖opEntry (F i) (k + j) j‖₊ : ℝ≥0∞)) l
    _ = ∑' k, ∑' i, diagSup (F i) k * ENNReal.ofReal ((1 + ‖k‖) ^ α) :=
        tsum_congr fun _ ↦ ENNReal.tsum_mul_right.symm
    _ = ∑' i, sobolevNorm α (F i) := tsum_comm

private lemma shiftVec_mem (k : Fin d → ℤ) (u : L2Lattice d) : Memℓp (fun m ↦ u (m - k)) 2 := by
  simpa only [Set.indicator_univ, Function.comp_def] using (lp.memℓp u).indicator_comp
    (s := Set.univ) (g := fun m : Fin d → ℤ ↦ m - k) sub_left_injective.injOn
private def shiftOpL2 (k : Fin d → ℤ) : L2Op d := LinearMap.mkContinuous
  { toFun := fun u ↦ ⟨fun m ↦ u (m - k), shiftVec_mem k u⟩
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  1 fun u ↦ by
    rw [one_mul]
    exact lp.norm_le_of_forall_eq_indicator_comp (f := u)
      (f' := ⟨fun m ↦ u (m - k), shiftVec_mem k u⟩)
      (s := Set.univ) (g := fun m : Fin d → ℤ ↦ m - k) sub_left_injective.injOn fun _ ↦ by simp
private def diagShiftOp (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) : L2Op d := by
  classical
  exact if h : Memℓp (fun m ↦ A m (m - k)) ⊤ then
    lp.diagonalCLM (p := 2) ⟨fun m ↦ A m (m - k), h⟩ ∘L shiftOpL2 k else 0
private lemma diagShiftOp_props {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} {k : Fin d → ℤ}
    (hk : (⨆ l : Fin d → ℤ, (‖A (k + l) l‖₊ : ℝ≥0∞)) < ⊤) :
    ‖diagShiftOp A k‖ ≤ (⨆ l : Fin d → ℤ, (‖A (k + l) l‖₊ : ℝ≥0∞)).toReal ∧
      ∀ m n, opEntry (diagShiftOp A k) m n = if m - n = k then A m n else 0 := by
  classical
  let c : ℝ := (⨆ l : Fin d → ℤ, (‖A (k + l) l‖₊ : ℝ≥0∞)).toReal
  have hbound (m : Fin d → ℤ) : ‖A m (m - k)‖ ≤ c := by
    simpa [c] using ENNReal.toReal_mono hk.ne (show (‖A m (m - k)‖₊ : ℝ≥0∞) ≤ _ by
      simpa only [add_sub_cancel] using le_iSup (fun l ↦ (‖A (k + l) l‖₊ : ℝ≥0∞)) (m - k))
  have hmem : Memℓp (fun m ↦ A m (m - k)) ⊤ := memℓp_infty ⟨c, by rintro _ ⟨m, rfl⟩; exact hbound m⟩
  have hEq : diagShiftOp A k = lp.diagonalCLM (p := 2) ⟨fun m ↦ A m (m - k), hmem⟩ ∘L shiftOpL2 k :=
    dite_eq_left_of_eq_true (eq_true hmem)
  refine ⟨?_, fun m n ↦ ?_⟩
  · rw [hEq]; refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_; rw [lp.norm_diagonalCLM]
    exact (mul_le_mul (lp.norm_le_of_forall_le ENNReal.toReal_nonneg hbound)
      (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg _)
      ENNReal.toReal_nonneg).trans_eq (mul_one c)
  · rw [opEntry_eq_apply, hEq, ContinuousLinearMap.comp_apply, lp.diagonalCLM_apply]
    change A m (m - k) * deltaBasis n (m - k) = _; rw [deltaBasis_apply]
    by_cases hmk : m - n = k
    · simp [hmk, show m - k = n by rw [← hmk, sub_sub_cancel]]
    · simp [hmk, show m - k ≠ n from fun h ↦ hmk (by rw [← h, sub_sub_cancel])]

/-- Bounded operator on `ℓ²(ℤ^d; ℂ)` with matrix kernel `A`, constructed via its diagonal-shift
expansion `∑' k, diagShiftOp A k` (totalized to `0` when the `0`-Sobolev norm is infinite). -/
def ofKernel (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) : L2Op d := ∑' k : Fin d → ℤ, diagShiftOp A k
/-- Matrix entries of `ofKernel A` recover `A` whenever `A` has finite `0`-Sobolev norm. -/
theorem opEntry_ofKernel {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hA : (∑' k : Fin d → ℤ, ⨆ l : Fin d → ℤ, (‖A (k + l) l‖₊ : ℝ≥0∞)) < ⊤)
    (m n : Fin d → ℤ) : opEntry (ofKernel A) m n = A m n := by
  have hc (k) : (⨆ l, (‖A (k + l) l‖₊ : ℝ≥0∞)) < ⊤ :=
    lt_of_le_of_lt (le_tsum (fun j ↦ ⨆ l, (‖A (j + l) l‖₊ : ℝ≥0∞)) k) hA
  have hsum : Summable (diagShiftOp A) :=
    Summable.of_norm_bounded (ENNReal.summable_toReal hA.ne) fun k ↦ (diagShiftOp_props (hc k)).1
  let φ : L2Op d →L[ℂ] ℂ :=
    (innerSL ℂ (deltaBasis m)).comp (ContinuousLinearMap.apply ℂ (L2Lattice d) (deltaBasis n))
  have hEq : opEntry (ofKernel A) m n = ∑' k, opEntry (diagShiftOp A k) m n :=
    (hsum.hasSum.map φ.toLinearMap.toAddMonoidHom φ.continuous).tsum_eq.symm
  rw [hEq, tsum_eq_single (m - n)]
  · simp [(diagShiftOp_props (hc (m - n))).2 m n]
  · intro k hk; simp [(diagShiftOp_props (hc k)).2 m n, hk.symm]
/-- Coordinate action `(ofKernel A u) m = ∑' n, A m n * u n` whenever `A` has finite `0`-Sobolev
norm. -/
theorem ofKernel_apply {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hA : (∑' k : Fin d → ℤ, ⨆ l : Fin d → ℤ, (‖A (k + l) l‖₊ : ℝ≥0∞)) < ⊤)
    (u : L2Lattice d) (m : Fin d → ℤ) : ofKernel A u m = ∑' n, A m n * u n := by
  rw [apply_eq_tsum_opEntry]; exact tsum_congr fun n ↦ by rw [opEntry_ofKernel hA]
/-- Sobolev norm of `ofKernel A` equals the weighted sum of diagonal suprema of `A`. -/
theorem sobolevNorm_ofKernel {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hA : (∑' k : Fin d → ℤ, ⨆ l : Fin d → ℤ, (‖A (k + l) l‖₊ : ℝ≥0∞)) < ⊤) (α : ℝ) :
    sobolevNorm α (ofKernel A) =
      ∑' k : Fin d → ℤ, (⨆ l : Fin d → ℤ, (‖A (k + l) l‖₊ : ℝ≥0∞)) *
        ENNReal.ofReal ((1 + ‖k‖) ^ α) :=
  tsum_congr fun _ ↦ by congr 1; exact iSup_congr fun _ ↦ by rw [opEntry_ofKernel hA]
/-- Schur's test bound: the operator norm of `M` is bounded by its `0`-Sobolev norm. -/
theorem opNorm_le_sobolevNorm_zero (M : L2Op d) : ENNReal.ofReal ‖M‖ ≤ sobolevNorm 0 M := by
  by_cases htop : sobolevNorm 0 M = ⊤
  · rw [htop]; exact le_top
  have h0 : sobolevNorm 0 M = ∑' k, ⨆ l, (‖opEntry M (k + l) l‖₊ : ℝ≥0∞) := by
    simp [sobolevNorm_def]
  have hlt : (∑' k, ⨆ l, (‖opEntry M (k + l) l‖₊ : ℝ≥0∞)) < ⊤ := h0 ▸ lt_top_iff_ne_top.mpr htop
  have hc_lt (k) : (⨆ l, (‖opEntry M (k + l) l‖₊ : ℝ≥0∞)) < ⊤ :=
    lt_of_le_of_lt (le_tsum (fun j ↦ ⨆ l, (‖opEntry M (j + l) l‖₊ : ℝ≥0∞)) k) hlt
  have hEq : ofKernel (opEntry M) = M := ext_opEntry fun m n ↦ opEntry_ofKernel hlt m n
  have hsum_norm : Summable fun k ↦ ‖diagShiftOp (opEntry M) k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ (diagShiftOp_props (hc_lt k)).1) (ENNReal.summable_toReal hlt.ne)
  have hle : ‖M‖ ≤ (∑' k, ⨆ l, (‖opEntry M (k + l) l‖₊ : ℝ≥0∞)).toReal :=
    calc ‖M‖ = ‖ofKernel (opEntry M)‖ := congrArg norm hEq.symm
      _ ≤ ∑' k, ‖diagShiftOp (opEntry M) k‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k, (⨆ l, (‖opEntry M (k + l) l‖₊ : ℝ≥0∞)).toReal :=
          hsum_norm.tsum_le_tsum
            (fun k ↦ (diagShiftOp_props (hc_lt k)).1) (ENNReal.summable_toReal hlt.ne)
      _ = _ := (ENNReal.tsum_toReal_eq fun k ↦ (hc_lt k).ne).symm
  rw [h0, ← ENNReal.ofReal_toReal hlt.ne]; exact ENNReal.ofReal_le_ofReal hle
/-- Vector Sobolev norm `‖ψ‖_α = ∑' k, ‖ψ k‖ * (1 + ‖k‖)^α` for `ψ : (Fin d → ℤ) → ℂ`. -/
def vecSobolevNorm (α : ℝ) (ψ : (Fin d → ℤ) → ℂ) : ℝ≥0∞ :=
  ∑' k : Fin d → ℤ, (‖ψ k‖₊ : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖k‖) ^ α)
lemma vecSobolevNorm_def (α : ℝ) (ψ : (Fin d → ℤ) → ℂ) :
    vecSobolevNorm α ψ = ∑' k : Fin d → ℤ, (‖ψ k‖₊ : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖k‖) ^ α) := by
  rfl
@[simp] lemma vecSobolevNorm_zero (α : ℝ) : vecSobolevNorm α (0 : (Fin d → ℤ) → ℂ) = 0 := by
  simp [vecSobolevNorm_def]
lemma vecSobolevNorm_add_le (α : ℝ) (ψ φ : (Fin d → ℤ) → ℂ) :
    vecSobolevNorm α (ψ + φ) ≤ vecSobolevNorm α ψ + vecSobolevNorm α φ := by
  rw [vecSobolevNorm_def, vecSobolevNorm_def, vecSobolevNorm_def, ← tsum_add]
  refine tsum_le_tsum fun k ↦ ?_; rw [← add_mul]; gcongr
  simpa only [Pi.add_apply, ← ENNReal.coe_add] using
    ENNReal.coe_le_coe.mpr (nnNorm_add_le (ψ k) (φ k))
lemma vecSobolevNorm_smul (α : ℝ) (c : ℂ) (ψ : (Fin d → ℤ) → ℂ) :
    vecSobolevNorm α (c • ψ) = (‖c‖₊ : ℝ≥0∞) * vecSobolevNorm α ψ := by
  rw [vecSobolevNorm_def, vecSobolevNorm_def, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun k ↦ by
    rw [Pi.smul_apply, smul_eq_mul, nnNorm_mul, ENNReal.coe_mul, mul_assoc]
@[simp] lemma vecSobolevNorm_neg (α : ℝ) (ψ : (Fin d → ℤ) → ℂ) :
    vecSobolevNorm α (-ψ) = vecSobolevNorm α ψ := by simpa using vecSobolevNorm_smul α (-1 : ℂ) ψ
lemma vecSobolevNorm_mono {α' α : ℝ} (h : α' ≤ α) (ψ : (Fin d → ℤ) → ℂ) :
    vecSobolevNorm α' ψ ≤ vecSobolevNorm α ψ :=
  tsum_le_tsum fun k ↦ by gcongr; exact one_le_one_add_norm k
end SobolevDef

/-! ### 3. Tame Constant, Appendix Lemma `ee`, and Tame Property (`tp`) -/

section Tame

/-- Tame constant `K(n, α) = n ^ max 0 (α - 1)`. -/
def tameConst (n : ℕ) (α : ℝ) : ℝ := (n : ℝ) ^ max (0 : ℝ) (α - 1)
lemma tameConst_def (n : ℕ) (α : ℝ) : tameConst n α = (n : ℝ) ^ max (0 : ℝ) (α - 1) := by rfl
lemma one_le_tameConst {n : ℕ} (hn : 1 ≤ n) (α : ℝ) : 1 ≤ tameConst n α :=
  Real.one_le_rpow (by exact_mod_cast hn) (le_max_left 0 (α - 1))
lemma tameConst_pos {n : ℕ} (hn : 1 ≤ n) (α : ℝ) : 0 < tameConst n α :=
  lt_of_lt_of_le zero_lt_one (one_le_tameConst hn α)
lemma tameConst_of_le_one (n : ℕ) {α : ℝ} (hα : α ≤ 1) : tameConst n α = 1 := by
  rw [tameConst_def, max_eq_left (sub_nonpos.mpr hα), Real.rpow_zero]
lemma tameConst_of_one_le (n : ℕ) {α : ℝ} (hα : 1 ≤ α) : tameConst n α = (n : ℝ) ^ (α - 1) := by
  rw [tameConst_def, max_eq_right (sub_nonneg.mpr hα)]
lemma tameConst_mul (m n : ℕ) (α : ℝ) : tameConst (m * n) α = tameConst m α * tameConst n α := by
  rw [tameConst_def, tameConst_def, tameConst_def, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]

/-- Elementary power-sum inequality (Appendix Lemma `\label{ee}`): for `n ≥ 1`, `α ≥ 0`, and
nonnegative `x : Fin n → ℝ`, `(∑ i, x i) ^ α ≤ tameConst n α * ∑ i, (x i) ^ α`. -/
theorem sum_rpow_le_tameConst_mul_sum_rpow {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 ≤ α)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ i : Fin n, x i) ^ α ≤ tameConst n α * ∑ i : Fin n, (x i) ^ α := by
  by_cases hα1 : α ≤ 1
  · rw [tameConst_of_le_one n hα1, one_mul]
    have hfin : ∀ s : Finset (Fin n), s.Nonempty → (∑ i ∈ s, x i) ^ α ≤ ∑ i ∈ s, (x i) ^ α := by
      intro s hs; induction s using Finset.cons_induction with
      | empty => exact absurd hs Finset.not_nonempty_empty
      | cons a s ha ih =>
        by_cases hse : s = ∅
        · subst hse; simp
        · rw [Finset.sum_cons, Finset.sum_cons]
          exact (Real.rpow_add_le_add_rpow (hx a) (Finset.sum_nonneg fun i _ ↦ hx i) hα hα1).trans
            (by gcongr; exact ih (Finset.nonempty_iff_ne_empty.mpr hse))
    exact hfin Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  · push Not at hα1; rw [tameConst_of_one_le n hα1.le]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
    have hmean : (∑ i : Fin n, ((n : ℝ)⁻¹) * x i) ^ α ≤ ∑ i : Fin n, ((n : ℝ)⁻¹) * (x i) ^ α := by
      simpa only [smul_eq_mul] using (convexOn_rpow hα1.le).map_sum_le
        (t := Finset.univ) (w := fun _ : Fin n ↦ (n : ℝ)⁻¹) (p := x)
        (fun _ _ ↦ inv_nonneg.mpr hn_pos.le) (by simp [hn_pos.ne']) (fun i _ ↦ hx i)
    calc (∑ i : Fin n, x i) ^ α = (n : ℝ) ^ α * (∑ i : Fin n, (n : ℝ)⁻¹ * x i) ^ α := by
          rw [← Finset.mul_sum, Real.mul_rpow (inv_nonneg.mpr hn_pos.le)
            (Finset.sum_nonneg fun i _ ↦ hx i), ← mul_assoc, ← Real.mul_rpow hn_pos.le
            (inv_nonneg.mpr hn_pos.le), mul_inv_cancel₀ hn_pos.ne', Real.one_rpow, one_mul]
      _ ≤ (n : ℝ) ^ α * ∑ i : Fin n, (n : ℝ)⁻¹ * (x i) ^ α := by gcongr
      _ = (n : ℝ) ^ (α - 1) * ∑ i : Fin n, (x i) ^ α := by
          rw [← Finset.mul_sum, ← mul_assoc, Real.rpow_sub hn_pos, Real.rpow_one, div_eq_mul_inv]

/-- Ordered composition product `M 0 ∘L M 1 ∘L ⋯ ∘L M (n - 1)` of a finite family of operators. -/
def compProd {d n : ℕ} (M : Fin n → L2Op d) : L2Op d := (List.ofFn M).prod
lemma compProd_def {d n : ℕ} (M : Fin n → L2Op d) : compProd M = (List.ofFn M).prod := by rfl
@[simp] lemma compProd_zero {d : ℕ} (M : Fin 0 → L2Op d) :
    compProd M = ContinuousLinearMap.id ℂ (L2Lattice d) := by rw [compProd_def]; rfl
@[simp] lemma compProd_one {d : ℕ} (M : Fin 1 → L2Op d) : compProd M = M 0 := by simp [compProd_def]
lemma compProd_succ {d n : ℕ} (M : Fin (n + 1) → L2Op d) :
    compProd M = M 0 ∘L compProd (fun i : Fin n ↦ M i.succ) := by
  simp [compProd_def, List.ofFn_succ, ContinuousLinearMap.mul_def]
lemma compProd_two {d : ℕ} (M₁ M₂ : L2Op d) : compProd ![M₁, M₂] = M₁ ∘L M₂ := by
  rw [compProd_succ, compProd_one]; rfl
lemma compProd_const {d : ℕ} (M : L2Op d) (n : ℕ) : compProd (fun _ : Fin n ↦ M) = M ^ n := by
  rw [compProd_def, List.ofFn_const, List.prod_replicate]

private def finConsEquiv {ι : Type*} (n : ℕ) : ι × (Fin n → ι) ≃ (Fin (n + 1) → ι) where
  toFun p := Fin.cons (α := fun _ ↦ ι) p.1 p.2
  invFun v := (v 0, Fin.tail v)
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
  right_inv _ := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
private lemma tsum_diagSup_compProd_mul_le {d : ℕ} :
    ∀ {n : ℕ}, 1 ≤ n → ∀ (M : Fin n → L2Op d) (w : (Fin d → ℤ) → ℝ≥0∞),
      ∑' k : Fin d → ℤ, diagSup (compProd M) k * w k ≤
        ∑' v : Fin n → Fin d → ℤ, (∏ i : Fin n, diagSup (M i) (v i)) * w (∑ i, v i)
  | 0, hn, _, _ => absurd hn (by omega)
  | 1, _, M, w => by
      rw [compProd_one, ← (Equiv.funUnique (Fin 1) (Fin d → ℤ)).symm.tsum_eq]
      exact le_of_eq (tsum_congr fun _ ↦ by simp)
  | n + 2, _, M, w => by
      let M' : Fin (n + 1) → L2Op d := fun i ↦ M i.succ
      have ih := tsum_diagSup_compProd_mul_le (n := n + 1) (Nat.succ_pos n) M'
      have hcomp (k : Fin d → ℤ) : diagSup (M 0 ∘L compProd M') k ≤
          ∑' k₂, diagSup (M 0) (k - k₂) * diagSup (compProd M') k₂ := by
        refine iSup_le fun l ↦ (enorm_opEntry_comp_le _ _ (k + l) l).trans ?_
        rw [← (Equiv.addRight l).tsum_eq]; refine tsum_le_tsum fun k₂ ↦ ?_
        change (‖opEntry (M 0) (k + l) (k₂ + l)‖₊ : ℝ≥0∞) *
          (‖opEntry (compProd M') (k₂ + l) l‖₊ : ℝ≥0∞) ≤ _
        rw [show k + l = (k - k₂) + (k₂ + l) by abel]
        exact mul_le_mul' (le_iSup (fun j ↦ (‖opEntry (M 0) ((k - k₂) + j) j‖₊ : ℝ≥0∞)) (k₂ + l))
          (le_iSup (fun j ↦ (‖opEntry (compProd M') (k₂ + j) j‖₊ : ℝ≥0∞)) l)
      calc ∑' k, diagSup (compProd M) k * w k
          ≤ ∑' k, (∑' k₂, diagSup (M 0) (k - k₂) * diagSup (compProd M') k₂) * w k :=
            tsum_le_tsum fun k ↦ by rw [compProd_succ]; gcongr; exact hcomp k
        _ = ∑' k₂, ∑' k, diagSup (M 0) (k - k₂) * diagSup (compProd M') k₂ * w k := by
            rw [← tsum_comm]; exact tsum_congr fun _ ↦ ENNReal.tsum_mul_right.symm
        _ = ∑' k₂, ∑' k₁, diagSup (M 0) k₁ * diagSup (compProd M') k₂ * w (k₁ + k₂) :=
            tsum_congr fun k₂ ↦ by
              rw [← (Equiv.addRight k₂).tsum_eq]; exact tsum_congr fun k₁ ↦ by simp
        _ = ∑' k₁, diagSup (M 0) k₁ * ∑' k₂, diagSup (compProd M') k₂ * w (k₁ + k₂) := by
            rw [tsum_comm]; exact tsum_congr fun _ ↦ by
              rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun _ ↦ mul_assoc _ _ _
        _ ≤ ∑' k₁, diagSup (M 0) k₁ * ∑' v' : Fin (n + 1) → Fin d → ℤ,
              (∏ i : Fin (n + 1), diagSup (M' i) (v' i)) * w (k₁ + ∑ i, v' i) :=
            tsum_le_tsum fun k₁ ↦ by gcongr; exact ih (fun k₂ ↦ w (k₁ + k₂))
        _ = ∑' v : Fin (n + 2) → Fin d → ℤ,
              (∏ i : Fin (n + 2), diagSup (M i) (v i)) * w (∑ i, v i) := by
            rw [← (finConsEquiv (n + 1)).tsum_eq, tsum_prod']
            refine tsum_congr fun k₁ ↦ ?_; rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun v' ↦ by
              simp only [finConsEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.sum_univ_succ,
                Fin.cons_zero, Fin.cons_succ, M', mul_assoc]
private lemma ennreal_tsum_pi_prod {ι : Type*} : ∀ {n : ℕ} (f : Fin n → ι → ℝ≥0∞),
    ∑' v : Fin n → ι, ∏ i : Fin n, f i (v i) = ∏ i : Fin n, ∑' k : ι, f i k
  | 0, _ => by simp
  | n + 1, f => by
      rw [← (finConsEquiv n).tsum_eq, show (fun p : ι × (Fin n → ι) ↦
        ∏ i : Fin (n + 1), f i (finConsEquiv n p i)) = fun p ↦ f 0 p.1 * ∏ i : Fin n,
          f i.succ (p.2 i) from funext fun ⟨a, u⟩ ↦ Fin.prod_univ_succ
            fun i ↦ f i (Fin.cons (α := fun _ ↦ ι) a u i), tsum_prod', Fin.prod_univ_succ]
      simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
        ennreal_tsum_pi_prod (fun i ↦ f i.succ)]
/-- Tame property (Lemma `\label{tp}`): for `n ≥ 1`, `α ≥ 0`, and `M : Fin n → L2Op d`,
`sobolevNorm α (compProd M)` is bounded by `tameConst n α` times the sum of products where one
factor carries `sobolevNorm α` and the remaining factors carry `sobolevNorm 0`. -/
theorem sobolevNorm_listProd_le {d n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 ≤ α) (M : Fin n → L2Op d) :
    sobolevNorm α (compProd M) ≤ ENNReal.ofReal (tameConst n α) *
      ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, sobolevNorm 0 (M j)) * sobolevNorm α (M i) := by
  let w : (Fin d → ℤ) → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((1 + ‖k‖) ^ α)
  have hw_le (v : Fin n → Fin d → ℤ) :
      w (∑ i, v i) ≤ ENNReal.ofReal (tameConst n α) * ∑ i : Fin n, w (v i) := by
    have hnorm : 1 + ‖∑ i : Fin n, v i‖ ≤ ∑ i : Fin n, (1 + ‖v i‖) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 := norm_sum_le (Finset.univ : Finset (Fin n)) v
      rw [Finset.sum_add_distrib]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]; linarith
    calc w (∑ i, v i) ≤ ENNReal.ofReal (tameConst n α * ∑ i : Fin n, (1 + ‖v i‖) ^ α) :=
          ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (one_add_norm_pos _).le hnorm hα).trans
            (sum_rpow_le_tameConst_mul_sum_rpow hn hα (fun i ↦ 1 + ‖v i‖)
              fun i ↦ (one_add_norm_pos _).le))
      _ = ENNReal.ofReal (tameConst n α) * ∑ i : Fin n, w (v i) := by
          rw [ENNReal.ofReal_mul (tameConst_pos hn α).le,
            ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Real.rpow_nonneg (one_add_norm_pos _).le α]
  have h0 (j : Fin n) : sobolevNorm 0 (M j) = ∑' k, diagSup (M j) k := by
    simp [sobolevNorm_def, diagSup]
  calc sobolevNorm α (compProd M)
      ≤ ∑' v : Fin n → Fin d → ℤ, (∏ j : Fin n, diagSup (M j) (v j)) * w (∑ i, v i) :=
        tsum_diagSup_compProd_mul_le hn M w
    _ ≤ ∑' v : Fin n → Fin d → ℤ, (∏ j : Fin n, diagSup (M j) (v j)) *
          (ENNReal.ofReal (tameConst n α) * ∑ i : Fin n, w (v i)) :=
        tsum_le_tsum fun v ↦ by gcongr; exact hw_le v
    _ = ENNReal.ofReal (tameConst n α) *
          ∑ i : Fin n, ∑' v : Fin n → Fin d → ℤ, (∏ j : Fin n, diagSup (M j) (v j)) * w (v i) := by
        rw [← Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable), ← ENNReal.tsum_mul_left]
        exact tsum_congr fun v ↦ by rw [mul_left_comm, Finset.mul_sum]
    _ = ENNReal.ofReal (tameConst n α) *
          ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, sobolevNorm 0 (M j)) * sobolevNorm α (M i) := by
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        let f : Fin n → (Fin d → ℤ) → ℝ≥0∞ :=
          fun j k ↦ if j = i then diagSup (M i) k * w k else diagSup (M j) k
        have hterm (v : Fin n → Fin d → ℤ) :
            (∏ j : Fin n, diagSup (M j) (v j)) * w (v i) = ∏ j : Fin n, f j (v j) := by
          rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
            ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
          exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun j hj ↦ by
            simp [f, (Finset.mem_erase.mp hj).1]) (by simp [f])
        simp_rw [hterm]
        rw [ennreal_tsum_pi_prod f, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
        exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun j hj ↦ by
          simp [f, (Finset.mem_erase.mp hj).1, h0 j]) (by simp [f, sobolevNorm_def, diagSup, w])

/-- Two-factor tame inequality for operator composition. -/
theorem sobolevNorm_comp_le {d : ℕ} {α : ℝ} (hα : 0 ≤ α) (M₁ M₂ : L2Op d) :
    sobolevNorm α (M₁ ∘L M₂) ≤ ENNReal.ofReal (tameConst 2 α) *
      (sobolevNorm 0 M₂ * sobolevNorm α M₁ + sobolevNorm 0 M₁ * sobolevNorm α M₂) := by
  have h := sobolevNorm_listProd_le (n := 2) (by omega) hα ![M₁, M₂]
  rw [compProd_two] at h; refine h.trans_eq ?_; congr 1; rw [Fin.sum_univ_two]
  have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp [h0, h1]
/-- Submultiplicativity of the `0`-Sobolev norm. -/
theorem sobolevNorm_zero_comp_le {d : ℕ} (M₁ M₂ : L2Op d) :
    sobolevNorm 0 (M₁ ∘L M₂) ≤ sobolevNorm 0 M₁ * sobolevNorm 0 M₂ := by
  have h2 := tsum_diagSup_compProd_mul_le (n := 2) (by omega) ![M₁, M₂] (fun _ ↦ 1)
  rw [compProd_two] at h2; simp only [mul_one] at h2
  have hmul : ∑' k : Fin d → ℤ, diagSup (M₁ ∘L M₂) k ≤
      (∑' k : Fin d → ℤ, diagSup M₁ k) * (∑' k : Fin d → ℤ, diagSup M₂ k) := h2.trans_eq (by
    rw [ennreal_tsum_pi_prod (fun i k ↦ diagSup (![M₁, M₂] i) k), Fin.prod_univ_two]; rfl)
  simpa [sobolevNorm_def, diagSup] using hmul
/-- Tame power bound for `M ^ n` with `n ≥ 1` and `α ≥ 0`. -/
theorem sobolevNorm_pow_le {d n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 ≤ α) (M : L2Op d) :
    sobolevNorm α (M ^ n) ≤ ENNReal.ofReal (tameConst n α) * (n : ℝ≥0∞) *
      (sobolevNorm 0 M) ^ (n - 1) * sobolevNorm α M := by
  have h := sobolevNorm_listProd_le hn hα (fun _ : Fin n ↦ M)
  rw [compProd_const] at h; refine h.trans_eq ?_
  have hcard (i : Fin n) : ((Finset.univ : Finset (Fin n)).erase i).card = n - 1 := by simp
  simp only [Finset.prod_const, hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]; ring
/-- Submultiplicativity of the `0`-Sobolev norm for positive powers `M ^ n`. -/
theorem sobolevNorm_zero_pow_le {d : ℕ} (M : L2Op d) :
    ∀ {n : ℕ}, 1 ≤ n → sobolevNorm 0 (M ^ n) ≤ (sobolevNorm 0 M) ^ n
  | 0, hn => absurd hn (by omega)
  | 1, _ => by simp
  | n + 2, _ => by
      rw [pow_succ' M (n + 1), pow_succ' (sobolevNorm 0 M) (n + 1), ContinuousLinearMap.mul_def]
      exact (sobolevNorm_zero_comp_le M (M ^ (n + 1))).trans
        (by gcongr; exact sobolevNorm_zero_pow_le M (Nat.succ_pos n))
end Tame

/-! ### 4. Smoothing Property (`spl`) and Rows Estimate (`re`) -/

section SmoothingAndRows
variable {d : ℕ}
private lemma sobolevNorm_le_of_vanish_aux {α₁ α₂ c : ℝ} (hc : 0 ≤ c) {M : L2Op d}
    (h : ∀ k : Fin d → ℤ, (∀ l, opEntry M (k + l) l = 0) ∨
      (1 + ‖k‖) ^ α₁ ≤ c * (1 + ‖k‖) ^ α₂) :
    sobolevNorm α₁ M ≤ ENNReal.ofReal c * sobolevNorm α₂ M := by
  rw [sobolevNorm_def, sobolevNorm_def, ← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun k ↦ ?_
  rcases h k with h0 | hle
  · have hz : (⨆ l : Fin d → ℤ, (‖opEntry M (k + l) l‖₊ : ℝ≥0∞)) = 0 :=
      le_antisymm (iSup_le fun l ↦ by simp [h0 l]) zero_le
    rw [hz, zero_mul, zero_mul, mul_zero]
  · rw [mul_left_comm, ← ENNReal.ofReal_mul hc]; gcongr
/-- Strict smoothing property (off-diagonal decay gain): if `opEntry M k k' = 0` whenever
`‖k - k'‖ < N`, then `‖M‖_{α'} ≤ (1 + N)^{-(α - α')} ‖M‖_α`. -/
theorem sobolevNorm_le_of_vanish_lt {α' α N : ℝ} (hα : α' ≤ α) (hN : 0 ≤ N) {M : L2Op d}
    (hvan : ∀ k k', ‖k - k'‖ < N → opEntry M k k' = 0) :
    sobolevNorm α' M ≤ ENNReal.ofReal ((1 + N) ^ (-(α - α'))) * sobolevNorm α M := by
  refine sobolevNorm_le_of_vanish_aux (Real.rpow_nonneg (by linarith) _) fun k ↦ ?_
  by_cases hk : ‖k‖ < N
  · exact Or.inl fun l ↦ hvan (k + l) l (by simpa only [add_sub_cancel_right] using hk)
  · right; push Not at hk; have hposN : 0 < 1 + N := by linarith
    have hposk : 0 < 1 + ‖k‖ := one_add_norm_pos k
    have h2 : (1 + ‖k‖) ^ (-(α - α')) ≤ (1 + N) ^ (-(α - α')) := by
      rw [Real.rpow_neg hposk.le, Real.rpow_neg hposN.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hposN _)
        (Real.rpow_le_rpow hposN.le (by linarith) (sub_nonneg.mpr hα))
    calc (1 + ‖k‖) ^ α' = (1 + ‖k‖) ^ (-(α - α')) * (1 + ‖k‖) ^ α := by
          rw [← Real.rpow_add hposk]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hposk.le α)
/-- Smoothing property `\eqref{smo1}` (Lemma `\label{spl}`): if `opEntry M k k' = 0` whenever
`‖k - k'‖ ≤ N`, then `‖M‖_{α'} ≤ (1 + N)^{-(α - α')} ‖M‖_α`. -/
theorem sobolevNorm_le_of_vanish_le {α' α N : ℝ} (hα : α' ≤ α) (hN : 0 ≤ N) {M : L2Op d}
    (hvan : ∀ k k', ‖k - k'‖ ≤ N → opEntry M k k' = 0) :
    sobolevNorm α' M ≤ ENNReal.ofReal ((1 + N) ^ (-(α - α'))) * sobolevNorm α M :=
  sobolevNorm_le_of_vanish_lt hα hN fun k k' hlt ↦ hvan k k' hlt.le
/-- Strict smoothing property (band-limited norm comparison): if `opEntry M k k' = 0` whenever
`N < ‖k - k'‖`, then `‖M‖_α ≤ (1 + N)^{α - α'} ‖M‖_{α'}`. -/
theorem sobolevNorm_le_of_vanish_gt {α' α N : ℝ} (hα : α' ≤ α) (hN : 0 ≤ N) {M : L2Op d}
    (hvan : ∀ k k', N < ‖k - k'‖ → opEntry M k k' = 0) :
    sobolevNorm α M ≤ ENNReal.ofReal ((1 + N) ^ (α - α')) * sobolevNorm α' M := by
  refine sobolevNorm_le_of_vanish_aux (Real.rpow_nonneg (by linarith) _) fun k ↦ ?_
  by_cases hk : N < ‖k‖
  · exact Or.inl fun l ↦ hvan (k + l) l (by simpa only [add_sub_cancel_right] using hk)
  · right; push Not at hk; have hposk : 0 < 1 + ‖k‖ := one_add_norm_pos k
    have h1 := Real.rpow_le_rpow hposk.le (by linarith : 1 + ‖k‖ ≤ 1 + N) (sub_nonneg.mpr hα)
    calc (1 + ‖k‖) ^ α = (1 + ‖k‖) ^ (α - α') * (1 + ‖k‖) ^ α' := by
          rw [← Real.rpow_add hposk]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hposk.le α')
/-- Smoothing property `\eqref{smo2}` (Lemma `\label{spl}`): if `opEntry M k k' = 0` whenever
`N ≤ ‖k - k'‖`, then `‖M‖_α ≤ (1 + N)^{α - α'} ‖M‖_{α'}`. -/
theorem sobolevNorm_le_of_vanish_ge {α' α N : ℝ} (hα : α' ≤ α) (hN : 0 ≤ N) {M : L2Op d}
    (hvan : ∀ k k', N ≤ ‖k - k'‖ → opEntry M k k' = 0) :
    sobolevNorm α M ≤ ENNReal.ofReal ((1 + N) ^ (α - α')) * sobolevNorm α' M :=
  sobolevNorm_le_of_vanish_gt hα hN fun k k' hgt ↦ hvan k k' hgt.le
/-- Lattice summation constant `B_1(α₀) = ∑' k : Fin d → ℤ, (1 + ‖k‖) ^ (-α₀)`. -/
def rowsConst (d : ℕ) (α₀ : ℝ) : ℝ≥0∞ := ∑' k : Fin d → ℤ, ENNReal.ofReal ((1 + ‖k‖) ^ (-α₀))
lemma rowsConst_def (d : ℕ) (α₀ : ℝ) :
    rowsConst d α₀ = ∑' k : Fin d → ℤ, ENNReal.ofReal ((1 + ‖k‖) ^ (-α₀)) := by rfl
/-- Finiteness of the lattice summation constant `rowsConst d α₀` whenever `d < α₀`. -/
theorem rowsConst_lt_top (d : ℕ) {α₀ : ℝ} (hα₀ : (d : ℝ) < α₀) : rowsConst d α₀ < ⊤ := by
  by_cases hd : d = 0
  · subst hd; rw [rowsConst_def, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have h1d_sum : Summable fun m : ℤ ↦ ((1 + |(m : ℝ)|) ^ (α₀ / d))⁻¹ := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hs : Summable fun n : ℕ ↦ ((1 + (n : ℝ)) ^ (α₀ / d))⁻¹ :=
      ((Real.summable_nat_rpow_inv.mpr ((one_lt_div hd_pos).mpr hα₀)).comp_injective
        Nat.succ_injective).congr fun n ↦ by simp [Nat.cast_add, add_comm]
    exact ⟨hs.congr fun _ ↦ by simp, hs.congr fun _ ↦ by simp⟩
  have h1d : (∑' m : ℤ, ENNReal.ofReal (((1 + |(m : ℝ)|) ^ (α₀ / d))⁻¹)) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h1d_sum]
    exact ENNReal.ofReal_lt_top
  have hdom (k : Fin d → ℤ) : ENNReal.ofReal ((1 + ‖k‖) ^ (-α₀)) ≤
      ∏ i : Fin d, ENNReal.ofReal (((1 + |(k i : ℝ)|) ^ (α₀ / d))⁻¹) := by
    have hα_pos : 0 < α₀ := lt_trans hd_pos hα₀
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity]; refine ENNReal.ofReal_le_ofReal ?_
    calc (1 + ‖k‖) ^ (-α₀) = ∏ _i : Fin d, ((1 + ‖k‖) ^ (α₀ / d))⁻¹ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, ← Real.rpow_natCast,
            ← Real.rpow_mul (one_add_norm_pos k).le, div_mul_cancel₀ α₀ hd_pos.ne',
            Real.rpow_neg (one_add_norm_pos k).le]
      _ ≤ ∏ i : Fin d, ((1 + |(k i : ℝ)|) ^ (α₀ / d))⁻¹ := by
          gcongr with i
          linarith [show |(k i : ℝ)| ≤ ‖k‖ by
            simpa only [Int.norm_eq_abs, Int.cast_abs] using norm_le_pi_norm k i]
  calc rowsConst d α₀ ≤ ∑' k : Fin d → ℤ,
        ∏ i : Fin d, ENNReal.ofReal (((1 + |(k i : ℝ)|) ^ (α₀ / d))⁻¹) := tsum_le_tsum hdom
    _ = ∏ _i : Fin d, ∑' m : ℤ, ENNReal.ofReal (((1 + |(m : ℝ)|) ^ (α₀ / d))⁻¹) :=
        ennreal_tsum_pi_prod fun (_ : Fin d) (m : ℤ) ↦
          ENNReal.ofReal (((1 + |(m : ℝ)|) ^ (α₀ / d))⁻¹)
    _ < ⊤ := ENNReal.prod_lt_top fun _ _ ↦ h1d

/-- Rows estimate `\eqref{re}`: for any block operator `M ∈ M_C^B`,
`‖M‖_α ≤ B_1(α₀) * ⨆ k ∈ B, ‖M^{{k}}‖_{α + α₀}`. -/
theorem sobolevNorm_le_rowsConst_mul_iSup {B C : Set (Fin d → ℤ)} {M : L2Op d}
    (hM : InBlockOp B C M) (α α₀ : ℝ) :
    sobolevNorm α M ≤ rowsConst d α₀ * ⨆ k ∈ B, sobolevNorm (α + α₀) (rowRestrict M k) := by
  rw [sobolevNorm_def, rowsConst_def, ← ENNReal.tsum_mul_right]; refine tsum_le_tsum fun l ↦ ?_
  have hpos : 0 < 1 + ‖l‖ := one_add_norm_pos l; rw [ENNReal.iSup_mul]; refine iSup_le fun m ↦ ?_
  by_cases hlm : l + m ∈ B
  · have hw : ENNReal.ofReal ((1 + ‖l‖) ^ α) =
        ENNReal.ofReal ((1 + ‖l‖) ^ (α + α₀)) * ENNReal.ofReal ((1 + ‖l‖) ^ (-α₀)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _), ← Real.rpow_add hpos]; congr 2; ring
    have hentry : (‖opEntry M (l + m) m‖₊ : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖l‖) ^ (α + α₀)) ≤
        sobolevNorm (α + α₀) (rowRestrict M (l + m)) := by
      simpa [opEntry_rowRestrict] using
        opEntry_norm_le_sobolevNorm (α + α₀) (rowRestrict M (l + m)) (l + m) m
    rw [hw, ← mul_assoc, mul_comm _ (ENNReal.ofReal ((1 + ‖l‖) ^ (-α₀)))]
    gcongr; exact hentry.trans (le_biSup (fun k ↦ sobolevNorm (α + α₀) (rowRestrict M k)) hlm)
  · simp [(inBlockOp_iff_opEntry.mp hM) (l + m) m (Or.inl hlm)]
end SmoothingAndRows

/-! ### 5. Left Inverse and Perturbation Argument (`pa`) -/

section Perturbation
variable {d : ℕ}
/-- `N` is a left inverse of `M` relative to blocks `(B, C)`: `M ∈ M_B^C`, `N ∈ M_C^B`, and
`N ∘L M = R_B`. -/
def IsLeftInverse (B C : Set (Fin d → ℤ)) (M N : L2Op d) : Prop :=
  InBlockOp C B M ∧ InBlockOp B C N ∧ N ∘L M = restrictOp B
lemma isLeftInverse_def (B C : Set (Fin d → ℤ)) (M N : L2Op d) :
    IsLeftInverse B C M N = (InBlockOp C B M ∧ InBlockOp B C N ∧ N ∘L M = restrictOp B) := by rfl
@[grind =] lemma isLeftInverse_iff {B C : Set (Fin d → ℤ)} {M N : L2Op d} :
    IsLeftInverse B C M N ↔ InBlockOp C B M ∧ InBlockOp B C N ∧ N ∘L M = restrictOp B := Iff.rfl
/-- Perturbation constant
`pertConst α = K(2, α) * (3 + ∑' i, (i + 1) * K(2 * (i + 1), α) / 2 ^ i)`. -/
def pertConst (α : ℝ) : ℝ≥0∞ := ENNReal.ofReal (tameConst 2 α) *
  (3 + ∑' i : ℕ, ENNReal.ofReal (((i + 1 : ℕ) : ℝ) * tameConst (2 * (i + 1)) α / 2 ^ i))
lemma pertConst_def (α : ℝ) : pertConst α = ENNReal.ofReal (tameConst 2 α) *
    (3 + ∑' i : ℕ, ENNReal.ofReal (((i + 1 : ℕ) : ℝ) * tameConst (2 * (i + 1)) α / 2 ^ i)) := by
  rfl
/-- Finiteness of `pertConst α` for every `α : ℝ`. -/
theorem pertConst_lt_top (α : ℝ) : pertConst α < ⊤ := by
  rw [pertConst_def]; let p : ℝ := max (0 : ℝ) (α - 1); let m : ℕ := Nat.ceil (p + 1)
  have hpm : p + 1 ≤ (m : ℝ) := Nat.le_ceil (p + 1)
  have hs_dom : Summable fun i : ℕ ↦ (2 : ℝ) * ((i + 1 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ (i + 1) := by
    simpa [mul_assoc] using ((summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) m
      (r := (1 / 2 : ℝ)) (by norm_num)).comp_injective Nat.succ_injective).mul_left (2 : ℝ)
  have hbase : Summable fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) * tameConst (i + 1) α / 2 ^ i := by
    refine Summable.of_nonneg_of_le (fun i ↦ div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (tameConst_pos (Nat.succ_pos i) α).le) (pow_nonneg zero_le_two i)) (fun i ↦ ?_) hs_dom
    have hi_pos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos i)
    have hpow : ((i + 1 : ℕ) : ℝ) * tameConst (i + 1) α ≤ ((i + 1 : ℕ) : ℝ) ^ m := by
      rw [tameConst_def, ← Real.rpow_natCast]
      calc ((i + 1 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) ^ p
          = ((i + 1 : ℕ) : ℝ) ^ (1 + p) := by rw [Real.rpow_add hi_pos 1 p, Real.rpow_one]
        _ ≤ ((i + 1 : ℕ) : ℝ) ^ (m : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos i) (by linarith)
    calc ((i + 1 : ℕ) : ℝ) * tameConst (i + 1) α / 2 ^ i ≤ ((i + 1 : ℕ) : ℝ) ^ m / 2 ^ i :=
          div_le_div_of_nonneg_right hpow (pow_nonneg zero_le_two i)
      _ = 2 * ((i + 1 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ (i + 1) := by
          rw [pow_succ, one_div, inv_pow]; ring
  have hs : Summable fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) * tameConst (2 * (i + 1)) α / 2 ^ i :=
    (hbase.mul_left (tameConst 2 α)).congr fun i ↦ by rw [tameConst_mul]; ring
  have hsum_lt :
      (∑' i : ℕ, ENNReal.ofReal (((i + 1 : ℕ) : ℝ) * tameConst (2 * (i + 1)) α / 2 ^ i)) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (tameConst_pos (by omega) α).le) (pow_nonneg zero_le_two i)) hs]; exact ENNReal.ofReal_lt_top
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofNat_lt_top, hsum_lt⟩)
/-- Neumann series inverse on a block `B`: if `K ∈ M_B^B` satisfies `‖K‖_0 ≤ 1/2`, then
`R_B + K` is two-sided invertible in `M_B^B` with explicit `0`-norm and `α`-norm bounds. -/
theorem one_add_inv_sobolevNorm_le {B : Set (Fin d → ℤ)} {K : L2Op d}
    (hK : InBlockOp B B K) (hK0 : sobolevNorm 0 K ≤ ENNReal.ofReal (1 / 2)) :
    ∃ S : L2Op d, InBlockOp B B S ∧ S ∘L (restrictOp B + K) = restrictOp B ∧
      (restrictOp B + K) ∘L S = restrictOp B ∧ sobolevNorm 0 S ≤ 2 ∧
      ∀ α ≥ 0, sobolevNorm α S ≤
        1 + (∑' i : ℕ, ENNReal.ofReal (((i + 1 : ℕ) : ℝ) * tameConst (i + 1) α / 2 ^ i)) *
          sobolevNorm α K := by
  have hKnorm : ‖K‖ ≤ 1 / 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp ((opNorm_le_sobolevNorm_zero K).trans hK0)
  have hsum : Summable fun i : ℕ ↦ (-K) ^ (i + 1) :=
    Summable.of_norm_bounded (g := fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1))
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective)
      fun i ↦ (norm_pow_le' (-K) (Nat.succ_pos i)).trans
        (by rw [norm_neg]; exact pow_le_pow_left₀ (norm_nonneg K) hKnorm (i + 1))
  let T : L2Op d := ∑' i : ℕ, (-K) ^ (i + 1); let S : L2Op d := restrictOp B + T
  have hT : HasSum (fun i : ℕ ↦ (-K) ^ (i + 1)) T := hsum.hasSum
  have hT_block : InBlockOp B B T := inBlockOp_of_hasSum hT fun i ↦ by
    induction i with
    | zero => simpa using inBlockOp_neg hK
    | succ i ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def]; exact inBlockOp_comp (inBlockOp_neg hK) ih
  have hT_shift : HasSum (fun i : ℕ ↦ (-K) ^ (i + 2)) (T - (-K)) := by
    simpa only [Finset.sum_range_one, zero_add, pow_one, Nat.add_assoc] using
      (hasSum_nat_add_iff' (f := fun i : ℕ ↦ (-K) ^ (i + 1)) 1).mpr hT
  have hTK : T ∘L K = -(T + K) := by
    have h1 := hT.mul_right (-K)
    rw [show (fun i : ℕ ↦ (-K) ^ (i + 1) * (-K)) = fun i ↦ (-K) ^ (i + 2) from
      funext fun i ↦ (pow_succ (-K) (i + 1)).symm] at h1
    have hneg : T ∘L (-K) = T + K := by
      change T * (-K) = T + K; rw [h1.unique hT_shift, sub_neg_eq_add]
    rw [← hneg, ContinuousLinearMap.comp_neg, neg_neg]
  have hKT : K ∘L T = -(T + K) := by
    have h1 := hT.mul_left (-K)
    rw [show (fun i : ℕ ↦ (-K) * (-K) ^ (i + 1)) = fun i ↦ (-K) ^ (i + 2) from
      funext fun i ↦ (pow_succ' (-K) (i + 1)).symm] at h1
    have hneg : (-K) ∘L T = T + K := by
      change (-K) * T = T + K; rw [h1.unique hT_shift, sub_neg_eq_add]
    rw [← hneg, ContinuousLinearMap.neg_comp, neg_neg]
  have hneg_pow (α : ℝ) (i : ℕ) : sobolevNorm α ((-K) ^ (i + 1)) = sobolevNorm α (K ^ (i + 1)) := by
    rw [← neg_one_smul ℂ K, smul_pow, sobolevNorm_smul]; simp
  refine ⟨S, inBlockOp_add (inBlockOp_restrictOp B) hT_block, ?_, ?_, ?_, ?_⟩
  · dsimp only [S]; rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.comp_add, restrictOp_comp_self, inBlockOp_comp_restrictOp_left hK,
      inBlockOp_comp_restrictOp_right hT_block, hTK]; abel
  · dsimp only [S]; rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.add_comp, restrictOp_comp_self, inBlockOp_comp_restrictOp_left hT_block,
      inBlockOp_comp_restrictOp_right hK, hKT]; abel
  · have hgeo : ∑' i : ℕ, (ENNReal.ofReal (1 / 2)) ^ (i + 1) = 1 := by
      have hhalf : ENNReal.ofReal (1 / 2) = (2 : ℝ≥0∞)⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := ENNReal.sub_eq_of_eq_add
        (ENNReal.inv_ne_top.mpr two_ne_zero) (by simpa using (ENNReal.add_halves (1 : ℝ≥0∞)).symm)
      simp_rw [hhalf, pow_succ']; rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hsub, inv_inv,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
    calc sobolevNorm 0 S ≤ 1 + ∑' i : ℕ, sobolevNorm 0 ((-K) ^ (i + 1)) :=
          (sobolevNorm_add_le 0 _ _).trans
            (add_le_add (sobolevNorm_restrictOp_le_one 0 B) (sobolevNorm_tsum_le 0 hT))
      _ ≤ 1 + ∑' i : ℕ, (ENNReal.ofReal (1 / 2)) ^ (i + 1) := by
          gcongr with i; rw [hneg_pow]
          exact (sobolevNorm_zero_pow_le K (Nat.succ_pos i)).trans (by gcongr)
      _ = 2 := by rw [hgeo]; norm_num
  · intro α hα
    calc sobolevNorm α S ≤ 1 + ∑' i : ℕ, sobolevNorm α ((-K) ^ (i + 1)) :=
          (sobolevNorm_add_le α _ _).trans
            (add_le_add (sobolevNorm_restrictOp_le_one α B) (sobolevNorm_tsum_le α hT))
      _ ≤ 1 + ∑' i : ℕ, ENNReal.ofReal (((i + 1 : ℕ) : ℝ) * tameConst (i + 1) α / 2 ^ i) *
            sobolevNorm α K := by
          gcongr with i; rw [hneg_pow]
          have hpow : sobolevNorm α (K ^ (i + 1)) ≤ ENNReal.ofReal (tameConst (i + 1) α) *
              ((i + 1 : ℕ) : ℝ≥0∞) * (sobolevNorm 0 K) ^ i * sobolevNorm α K := by
            simpa only [Nat.succ_sub_one] using
              sobolevNorm_pow_le (n := i + 1) (Nat.succ_pos i) hα K
          refine hpow.trans ?_
          calc ENNReal.ofReal (tameConst (i + 1) α) * ((i + 1 : ℕ) : ℝ≥0∞) *
                (sobolevNorm 0 K) ^ i * sobolevNorm α K
              ≤ ENNReal.ofReal (tameConst (i + 1) α) * ((i + 1 : ℕ) : ℝ≥0∞) *
                (ENNReal.ofReal (1 / 2)) ^ i * sobolevNorm α K := by gcongr
            _ = _ := by
                congr 1; rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by norm_num),
                  ← ENNReal.ofReal_mul (tameConst_pos (Nat.succ_pos i) α).le, ← ENNReal.ofReal_mul
                    (mul_nonneg (tameConst_pos (Nat.succ_pos i) α).le (Nat.cast_nonneg _))]
                congr 1; rw [one_div, inv_pow, div_eq_mul_inv]; ring
      _ = _ := by rw [ENNReal.tsum_mul_right]
/-- Perturbation argument (Lemma `\label{pa}`): if `M ∈ M_B^C` has left inverse `N ∈ M_C^B` and
`P ∈ M_B^C` satisfies `‖N‖_0 * ‖P‖_0 ≤ 1/2`, then `M + P` has a left inverse `N_P ∈ M_C^B`
satisfying `‖N_P‖_0 ≤ 2 * ‖N‖_0` and
`‖N_P‖_α ≤ pertConst α * (‖N‖_α + ‖N‖_0 ^ 2 * ‖P‖_α)` for all `α ≥ 0`. -/
theorem perturbation_leftInverse {B C : Set (Fin d → ℤ)} {M N P : L2Op d}
    (hMN : IsLeftInverse B C M N) (hP : InBlockOp C B P)
    (hNP0 : sobolevNorm 0 N * sobolevNorm 0 P ≤ ENNReal.ofReal (1 / 2)) :
    ∃ N_P : L2Op d, IsLeftInverse B C (M + P) N_P ∧ sobolevNorm 0 N_P ≤ 2 * sobolevNorm 0 N ∧
      ∀ α ≥ 0, sobolevNorm α N_P ≤
        pertConst α * (sobolevNorm α N + (sobolevNorm 0 N) ^ 2 * sobolevNorm α P) := by
  rcases hMN with ⟨hM_block, hN_block, hNM⟩
  obtain ⟨S, hS_block, hS_left, _, hS0, hSα⟩ :=
    one_add_inv_sobolevNorm_le (inBlockOp_comp hN_block hP)
      ((sobolevNorm_zero_comp_le N P).trans hNP0)
  refine ⟨S ∘L N, ⟨inBlockOp_add hM_block hP, inBlockOp_comp hS_block hN_block, ?_⟩,
    (sobolevNorm_zero_comp_le S N).trans (by gcongr), fun α hα ↦ ?_⟩
  · rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_add, hNM, hS_left]
  let C₁ : ℝ≥0∞ := ∑' i : ℕ, ENNReal.ofReal (((i + 1 : ℕ) : ℝ) * tameConst (i + 1) α / 2 ^ i)
  have hC₁_mul : ENNReal.ofReal (tameConst 2 α) * C₁ =
      ∑' i : ℕ, ENNReal.ofReal (((i + 1 : ℕ) : ℝ) * tameConst (2 * (i + 1)) α / 2 ^ i) := by
    dsimp only [C₁]; rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun i ↦ by
      rw [← ENNReal.ofReal_mul (tameConst_pos (by omega) α).le]; congr 1; rw [tameConst_mul]; ring
  have hNP0_le_one : sobolevNorm 0 N * sobolevNorm 0 P ≤ 1 :=
    hNP0.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
  have hN0_le : sobolevNorm 0 N ≤ sobolevNorm α N := sobolevNorm_mono hα N
  have hKα := sobolevNorm_comp_le hα N P; have hSα' := hSα α hα
  have hinner : sobolevNorm 0 N * sobolevNorm α S + sobolevNorm 0 S * sobolevNorm α N ≤
      (3 + ENNReal.ofReal (tameConst 2 α) * C₁) *
        (sobolevNorm α N + (sobolevNorm 0 N) ^ 2 * sobolevNorm α P) :=
    calc sobolevNorm 0 N * sobolevNorm α S + sobolevNorm 0 S * sobolevNorm α N
        ≤ sobolevNorm 0 N * (1 + C₁ * sobolevNorm α (N ∘L P)) + 2 * sobolevNorm α N := by gcongr
      _ ≤ sobolevNorm 0 N * (1 + C₁ * (ENNReal.ofReal (tameConst 2 α) *
            (sobolevNorm 0 P * sobolevNorm α N + sobolevNorm 0 N * sobolevNorm α P))) +
            2 * sobolevNorm α N := by gcongr
      _ = (sobolevNorm 0 N + 2 * sobolevNorm α N) + (ENNReal.ofReal (tameConst 2 α) * C₁) *
            ((sobolevNorm 0 N * sobolevNorm 0 P) * sobolevNorm α N +
              (sobolevNorm 0 N) ^ 2 * sobolevNorm α P) := by ring
      _ ≤ (sobolevNorm α N + 2 * sobolevNorm α N) + (ENNReal.ofReal (tameConst 2 α) * C₁) *
            (1 * sobolevNorm α N + (sobolevNorm 0 N) ^ 2 * sobolevNorm α P) := by gcongr
      _ = 3 * sobolevNorm α N + (ENNReal.ofReal (tameConst 2 α) * C₁) *
            (sobolevNorm α N + (sobolevNorm 0 N) ^ 2 * sobolevNorm α P) := by
          rw [one_mul]; congr 1; ring
      _ ≤ _ := by rw [add_mul]; gcongr; exact le_self_add
  calc sobolevNorm α (S ∘L N)
      ≤ ENNReal.ofReal (tameConst 2 α) *
          (sobolevNorm 0 N * sobolevNorm α S + sobolevNorm 0 S * sobolevNorm α N) :=
        sobolevNorm_comp_le hα S N
    _ ≤ ENNReal.ofReal (tameConst 2 α) * ((3 + ENNReal.ofReal (tameConst 2 α) * C₁) *
          (sobolevNorm α N + (sobolevNorm 0 N) ^ 2 * sobolevNorm α P)) := by gcongr
    _ = pertConst α * (sobolevNorm α N + (sobolevNorm 0 N) ^ 2 * sobolevNorm α P) := by
        rw [pertConst_def, ← hC₁_mul, mul_assoc]
end Perturbation

/-! ### 6. Off-Diagonal Decay (`oddgf`) -/

section OffDiagonalDecay
variable {d : ℕ}
/-- Off-diagonal decay estimate (`\eqref{oddgf}`): if `n'` ranges over a set `Λ'` at distance at
least `R / 100` from `n` with `R > 0` and `α₁ ≥ 0`, then
`∑' n' : Λ', ‖M(n, n')‖ ≤ 100^{α₁} R^{-α₁} ‖M‖_{α₁}`. -/
theorem sum_opEntry_le_of_dist_ge {M : L2Op d} {Λ' : Set (Fin d → ℤ)} {n : Fin d → ℤ}
    {α₁ R : ℝ} (hα₁ : 0 ≤ α₁) (hR : 0 < R) (hdist : ∀ n' ∈ Λ', R / 100 ≤ ‖n - n'‖) :
    ∑' n' : Λ', (‖opEntry M n n'.1‖₊ : ℝ≥0∞) ≤
      ENNReal.ofReal ((100 : ℝ) ^ α₁ * R ^ (-α₁)) * sobolevNorm α₁ M := by
  have hCnn : 0 ≤ (100 : ℝ) ^ α₁ * R ^ (-α₁) := by positivity
  have hterm (n' : Λ') :
      (‖opEntry M n n'.1‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal ((100 : ℝ) ^ α₁ * R ^ (-α₁)) *
        ((‖opEntry M n n'.1‖₊ : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖n - n'.1‖) ^ α₁)) := by
    have h1 : (1 : ℝ) ≤ ((100 : ℝ) ^ α₁ * R ^ (-α₁)) * (1 + ‖n - n'.1‖) ^ α₁ := by
      have hrp := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ R / 100)
        (by linarith [hdist n'.1 n'.2] : R / 100 ≤ 1 + ‖n - n'.1‖) hα₁
      have hinv : ((100 : ℝ) ^ α₁ * R ^ (-α₁)) * (R / 100) ^ α₁ = 1 := by
        rw [Real.div_rpow hR.le (by norm_num), Real.rpow_neg hR.le]
        have h100 : (100 : ℝ) ^ α₁ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) α₁).ne'
        have hRp : R ^ α₁ ≠ 0 := (Real.rpow_pos_of_pos hR α₁).ne'
        field_simp [h100, hRp]
      conv_lhs => rw [← hinv]
      exact mul_le_mul_of_nonneg_left hrp hCnn
    calc (‖opEntry M n n'.1‖₊ : ℝ≥0∞) = (‖opEntry M n n'.1‖₊ : ℝ≥0∞) * ENNReal.ofReal 1 := by simp
      _ ≤ (‖opEntry M n n'.1‖₊ : ℝ≥0∞) *
            ENNReal.ofReal (((100 : ℝ) ^ α₁ * R ^ (-α₁)) * (1 + ‖n - n'.1‖) ^ α₁) := by gcongr
      _ = ENNReal.ofReal ((100 : ℝ) ^ α₁ * R ^ (-α₁)) *
            ((‖opEntry M n n'.1‖₊ : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖n - n'.1‖) ^ α₁)) := by
          rw [ENNReal.ofReal_mul hCnn]; ring
  calc ∑' n' : Λ', (‖opEntry M n n'.1‖₊ : ℝ≥0∞)
      ≤ ENNReal.ofReal ((100 : ℝ) ^ α₁ * R ^ (-α₁)) * ∑' n' : Λ',
          (‖opEntry M n n'.1‖₊ : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖n - n'.1‖) ^ α₁) := by
        rw [← ENNReal.tsum_mul_left]; exact tsum_le_tsum hterm
    _ ≤ ENNReal.ofReal ((100 : ℝ) ^ α₁ * R ^ (-α₁)) * ∑' n' : Fin d → ℤ,
          (‖opEntry M n n'‖₊ : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖n - n'‖) ^ α₁) := by
        gcongr; exact tsum_comp_le_tsum_of_injective Subtype.val_injective
          (fun n' : Fin d → ℤ ↦ (‖opEntry M n n'‖₊ : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖n - n'‖) ^ α₁))
    _ = ENNReal.ofReal ((100 : ℝ) ^ α₁ * R ^ (-α₁)) * ∑' k : Fin d → ℤ,
          (‖opEntry M (k + (n - k)) (n - k)‖₊ : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖k‖) ^ α₁) := by
        congr 1; rw [← (Equiv.subLeft n).tsum_eq]; exact tsum_congr fun k ↦ by simp
    _ ≤ ENNReal.ofReal ((100 : ℝ) ^ α₁ * R ^ (-α₁)) * sobolevNorm α₁ M := by
        gcongr; refine tsum_le_tsum fun k ↦ ?_; gcongr
        exact le_iSup (fun l ↦ (‖opEntry M (k + l) l‖₊ : ℝ≥0∞)) (n - k)
/-- Off-diagonal decay for a restricted operator `restrictSub F Λ` in terms of `Metric.diam Λ`
(`\eqref{oddgf}`). -/
theorem sum_opEntry_restrictSub_le_of_diam {F : L2Op d} {Λ Λ' : Set (Fin d → ℤ)} {n : Fin d → ℤ}
    {α₁ : ℝ} (hα₁ : 0 ≤ α₁) (hdiam : 0 < Metric.diam Λ)
    (hdist : ∀ n' ∈ Λ', Metric.diam Λ / 100 ≤ ‖n - n'‖) :
    ∑' n' : Λ', (‖opEntry (restrictSub F Λ) n n'.1‖₊ : ℝ≥0∞) ≤
      ENNReal.ofReal ((100 : ℝ) ^ α₁ * (Metric.diam Λ) ^ (-α₁)) *
        sobolevNorm α₁ (restrictSub F Λ) := sum_opEntry_le_of_dist_ge hα₁ hdiam hdist
end OffDiagonalDecay

end Papers.arxiv_2408_01913
