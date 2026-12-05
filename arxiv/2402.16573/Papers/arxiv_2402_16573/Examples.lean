module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelilah Karara, Mohamed Rossafi,
   "Continuous K-biframes in Hilbert spaces", arXiv:2402.16573,
   https://arxiv.org/abs/2402.16573. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ContinuousFrame.Biframe
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Examples of Continuous K-Biframes and Counterexamples

This module formalizes concrete Hilbert-space examples of continuous `K`-biframes and
counterexamples on genuine inner product spaces under standard Lean axioms:

1. An infinite-dimensional `ℓ²(ℕ, ℂ)` continuous `K`-biframe construction over an arbitrary
   countably partitioned measure space `(Ω, μ)`, proving the exact `K`-frame and `K`-biframe
   bounds `(1, 3)` and `(2/3, 2)` together with the failure of lower bound `A = 1`.
2. A two-dimensional diagonal matrix space `ℝ²` continuous `K`-biframe over `([0, 1], dx)`,
   evaluating the exact quadratic form integral and proving the sharp `K`-biframe bounds
   `(1/36, 3)` together with the failure of the diagonal-approximation bounds `(1/3, 2)`.
3. Counterexamples on `EuclideanSpace ℂ (Fin 2)` over `([0, 1], dx)` showing that a Parseval
   continuous `K`-biframe `(X, X)` need not be a continuous frame (nor `1`- or `(1, 1)`-controlled
   frame), and that applying an invertible unitary operator `T` need not preserve the continuous
   `K`-biframe property when `T` does not commute with `K`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_16573

open InnerProductSpace MeasureTheory
open scoped ENNReal NNReal

/-! ### Sequence and Partitioned Measure Space Construction on `ℓ²(ℕ, ℂ)` -/

section Ex33

/-- The complex sequence Hilbert space `ℓ²(ℕ, ℂ)`. -/
abbrev Ex33Space := lp (fun _ : ℕ ↦ ℂ) 2

/-- The `n`-th standard orthonormal basis vector of `ℓ²(ℕ, ℂ)` (zero-indexed). -/
def ex33Basis (n : ℕ) : Ex33Space := lp.single 2 n 1

/-- The first sequence `[e₀, e₀, e₀, e₁, e₂, ...]` in `ℓ²(ℕ, ℂ)`. -/
def ex33SeqX : ℕ → Ex33Space
  | 0 | 1 | 2 => ex33Basis 0
  | n + 3 => ex33Basis (n + 1)

/-- The second sequence `[0, e₀, e₀, e₁, e₂, ...]` in `ℓ²(ℕ, ℂ)`. -/
def ex33SeqY : ℕ → Ex33Space
  | 0 => 0
  | 1 | 2 => ex33Basis 0
  | n + 3 => ex33Basis (n + 1)

private lemma lp_norm_sq_eq_tsum (f : Ex33Space) : ‖f‖ ^ 2 = ∑' n, ‖f n‖ ^ 2 := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum h2 f
  norm_cast at h

private lemma lp_summable_norm_sq (f : Ex33Space) : Summable (fun n ↦ ‖f n‖ ^ 2) := by
  simpa using (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

private lemma lp_tail_nonneg (f : Ex33Space) (k : ℕ) : 0 ≤ ∑' n, ‖f (n + k)‖ ^ 2 :=
  ((summable_nat_add_iff k).mpr (lp_summable_norm_sq f)).hasSum.nonneg fun _ ↦ sq_nonneg _

private lemma lp_norm_sq_split_one (f : Ex33Space) :
    ‖f‖ ^ 2 = ‖f 0‖ ^ 2 + ∑' n, ‖f (n + 1)‖ ^ 2 := by
  rw [lp_norm_sq_eq_tsum, ← (lp_summable_norm_sq f).sum_add_tsum_nat_add 1]
  simp

private lemma inner_ex33Basis_left (n : ℕ) (f : Ex33Space) :
    ⟪ex33Basis n, f⟫_ℂ = f n := by
  rw [ex33Basis, lp.inner_single_left]
  simp

private lemma inner_ex33Basis_right (n : ℕ) (f : Ex33Space) :
    ⟪f, ex33Basis n⟫_ℂ = starRingEnd ℂ (f n) := by
  rw [ex33Basis, lp.inner_single_right]
  simp

/-- Coordinate-level definition of the operator `ex33K`. -/
def ex33KRaw (x : Ex33Space) : ℕ → ℂ
  | 0 => x 0 + x 1 + x 2
  | n + 1 => x (n + 3)

/-- Square-summability of `ex33KRaw x` for `x ∈ ℓ²(ℕ, ℂ)`. -/
lemma ex33KRaw_mem (x : Ex33Space) : Memℓp (ex33KRaw x) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hs : Summable (fun n ↦ ‖ex33KRaw x (n + 1)‖ ^ 2) := by
    simpa [ex33KRaw] using (summable_nat_add_iff 3).mpr (lp_summable_norm_sq x)
  exact (summable_nat_add_iff 1).mp hs

/-- Underlying map of `ex33K` on `ℓ²(ℕ, ℂ)`. -/
def ex33KFun (x : Ex33Space) : Ex33Space := ⟨ex33KRaw x, ex33KRaw_mem x⟩

/-- Operator norm bound `‖ex33KFun x‖ ≤ 2 * ‖x‖`. -/
lemma ex33KFun_norm_le (x : Ex33Space) : ‖ex33KFun x‖ ≤ 2 * ‖x‖ := by
  have hsum_k : ∑' m, ‖ex33KFun x m‖ ^ 2 =
      ‖x 0 + x 1 + x 2‖ ^ 2 + ∑' n, ‖x (n + 3)‖ ^ 2 := by
    rw [← ((lp_summable_norm_sq (ex33KFun x)).sum_add_tsum_nat_add 1)]
    simp [ex33KFun, ex33KRaw]
  have hsum_x : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 + ∑' n, ‖x (n + 3)‖ ^ 2 := by
    rw [lp_norm_sq_eq_tsum, ← (lp_summable_norm_sq x).sum_add_tsum_nat_add 3]
    simp [Finset.sum_range_succ, add_assoc]
  have htri : ‖x 0 + x 1 + x 2‖ ^ 2 ≤ 3 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2) := by
    have h1 : ‖x 0 + x 1 + x 2‖ ≤ ‖x 0‖ + ‖x 1‖ + ‖x 2‖ := by
      linarith [norm_add_le (x 0 + x 1) (x 2), norm_add_le (x 0) (x 1)]
    have h2 : (‖x 0‖ + ‖x 1‖ + ‖x 2‖) ^ 2 ≤ 3 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2) := by
      nlinarith [sq_nonneg (‖x 0‖ - ‖x 1‖), sq_nonneg (‖x 0‖ - ‖x 2‖), sq_nonneg (‖x 1‖ - ‖x 2‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have htail : 0 ≤ ∑' n, ‖x (n + 3)‖ ^ 2 := lp_tail_nonneg x 3
  have hsq : ‖ex33KFun x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
    rw [lp_norm_sq_eq_tsum, hsum_k]
    nlinarith
  nlinarith [norm_nonneg (ex33KFun x), norm_nonneg x]

/-- The bounded linear operator `K` on `ℓ²(ℕ, ℂ)` sending `e₀, e₁, e₂ ↦ e₀` and `e_{n+3} ↦ e_{n+1}`.
-/
def ex33K : Ex33Space →L[ℂ] Ex33Space :=
  ({ toFun := ex33KFun
     map_add' := fun x y ↦ by
       ext m
       change ex33KRaw (x + y) m = ex33KRaw x m + ex33KRaw y m
       cases m with
       | zero => simp [ex33KRaw]; ring
       | succ n => simp [ex33KRaw]
     map_smul' := fun c x ↦ by
       ext m
       cases m with
       | zero => simp [ex33KFun, ex33KRaw, lp.coeFn_smul]; ring
       | succ n => simp [ex33KFun, ex33KRaw, lp.coeFn_smul] } :
    Ex33Space →ₗ[ℂ] Ex33Space).mkContinuous 2 ex33KFun_norm_le

private lemma ex33K_apply (x : Ex33Space) (m : ℕ) : ex33K x m = ex33KRaw x m := rfl

/-- Action of `ex33K` on the standard orthonormal basis vectors of `ℓ²(ℕ, ℂ)`. -/
theorem ex33K_apply_basis :
    ex33K (ex33Basis 0) = ex33Basis 0 ∧
    ex33K (ex33Basis 1) = ex33Basis 0 ∧
    ex33K (ex33Basis 2) = ex33Basis 0 ∧
    ∀ n : ℕ, ex33K (ex33Basis (n + 3)) = ex33Basis (n + 1) := by
  refine ⟨?_, ?_, ?_, fun n ↦ ?_⟩
  · ext m; cases m <;> simp [ex33K_apply, ex33KRaw, ex33Basis, lp.single_apply]
  · ext m; cases m <;> simp [ex33K_apply, ex33KRaw, ex33Basis, lp.single_apply]
  · ext m; cases m <;> simp [ex33K_apply, ex33KRaw, ex33Basis, lp.single_apply]
  · ext m
    cases m with
    | zero => simp [ex33K_apply, ex33KRaw, ex33Basis, lp.single_apply]
    | succ k =>
        by_cases hnk : n = k <;> simp [ex33K_apply, ex33KRaw, ex33Basis, hnk]

private def ex33KAdjRaw (f : Ex33Space) : ℕ → ℂ
  | 0 | 1 | 2 => f 0
  | n + 3 => f (n + 1)

private lemma ex33KAdjRaw_mem (f : Ex33Space) : Memℓp (ex33KAdjRaw f) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hs : Summable (fun n ↦ ‖ex33KAdjRaw f (n + 3)‖ ^ 2) := by
    simpa [ex33KAdjRaw] using (summable_nat_add_iff 1).mpr (lp_summable_norm_sq f)
  exact (summable_nat_add_iff 3).mp hs

private def ex33KAdjFun (f : Ex33Space) : Ex33Space := ⟨ex33KAdjRaw f, ex33KAdjRaw_mem f⟩

private lemma ex33KAdjFun_norm_le (f : Ex33Space) : ‖ex33KAdjFun f‖ ≤ 2 * ‖f‖ := by
  have hsum : ‖ex33KAdjFun f‖ ^ 2 = 2 * ‖f 0‖ ^ 2 + ‖f‖ ^ 2 := by
    rw [lp_norm_sq_eq_tsum, ← (lp_summable_norm_sq (ex33KAdjFun f)).sum_add_tsum_nat_add 3,
      lp_norm_sq_split_one f]
    simp [ex33KAdjFun, ex33KAdjRaw, Finset.sum_range_succ]
    ring
  have h0 : ‖f 0‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [lp_norm_sq_split_one f]
    linarith [lp_tail_nonneg f 1]
  have hsq : ‖ex33KAdjFun f‖ ^ 2 ≤ (2 * ‖f‖) ^ 2 := by nlinarith
  nlinarith [norm_nonneg (ex33KAdjFun f), norm_nonneg f]

private def ex33KAdj : Ex33Space →L[ℂ] Ex33Space :=
  ({ toFun := ex33KAdjFun
     map_add' := fun f g ↦ by
       ext m
       change ex33KAdjRaw (f + g) m = ex33KAdjRaw f m + ex33KAdjRaw g m
       rcases m with _ | _ | _ | n <;> simp [ex33KAdjRaw]
     map_smul' := fun c f ↦ by
       ext m
       rcases m with _ | _ | _ | n <;> simp [ex33KAdjFun, ex33KAdjRaw, lp.coeFn_smul] } :
    Ex33Space →ₗ[ℂ] Ex33Space).mkContinuous 2 ex33KAdjFun_norm_le

private lemma ex33KAdj_apply (f : Ex33Space) (m : ℕ) : ex33KAdj f m = ex33KAdjRaw f m := rfl

private lemma inner_ex33KAdj_eq (f x : Ex33Space) :
    ⟪ex33KAdj f, x⟫_ℂ = ⟪f, ex33K x⟫_ℂ := by
  have hs1 : Summable (fun i ↦ ⟪ex33KAdj f i, x i⟫_ℂ) := lp.summable_inner (ex33KAdj f) x
  have hs2 : Summable (fun i ↦ ⟪f i, ex33K x i⟫_ℂ) := lp.summable_inner f (ex33K x)
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← hs1.sum_add_tsum_nat_add 3,
    ← hs2.sum_add_tsum_nat_add 1]
  have htail : (∑' k, ⟪ex33KAdj f (k + 3), x (k + 3)⟫_ℂ) =
      ∑' k, ⟪f (k + 1), ex33K x (k + 1)⟫_ℂ :=
    tsum_congr fun k ↦ by simp only [ex33K_apply, ex33KAdj_apply, ex33KRaw, ex33KAdjRaw]
  rw [htail]
  simp only [ex33K_apply, ex33KAdj_apply, ex33KRaw, ex33KAdjRaw, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, inner_add_right]

private lemma ex33K_adjoint_eq : ex33K.adjoint = ex33KAdj :=
  ((ContinuousLinearMap.eq_adjoint_iff ex33KAdj ex33K).mpr inner_ex33KAdj_eq).symm

/-- Norm-squared formula `‖ex33K.adjoint f‖ ^ 2 = 2 * ‖f 0‖ ^ 2 + ‖f‖ ^ 2` for `f ∈ ℓ²(ℕ, ℂ)`. -/
theorem ex33K_adjoint_norm_sq (f : Ex33Space) :
    ‖ex33K.adjoint f‖ ^ 2 = 2 * ‖f 0‖ ^ 2 + ‖f‖ ^ 2 := by
  rw [ex33K_adjoint_eq, lp_norm_sq_eq_tsum,
    ← (lp_summable_norm_sq (ex33KAdj f)).sum_add_tsum_nat_add 3, lp_norm_sq_split_one f]
  simp [ex33KAdj_apply, ex33KAdjRaw, Finset.sum_range_succ]
  ring

/-- The normalized first continuous family on `Ω` induced by a countable measurable partition `E`.
-/
def ex33FamilyX {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : ℕ → Set Ω)
    (hE_cover : (⋃ i, E i) = Set.univ) (ω : Ω) : Ex33Space :=
  let i := Classical.choose (Set.mem_iUnion.mp (hE_cover ▸ Set.mem_univ ω))
  (Real.sqrt (μ.real (E i)))⁻¹ • ex33SeqX i

/-- The normalized second continuous family on `Ω` induced by a countable measurable partition `E`.
-/
def ex33FamilyY {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : ℕ → Set Ω)
    (hE_cover : (⋃ i, E i) = Set.univ) (ω : Ω) : Ex33Space :=
  let i := Classical.choose (Set.mem_iUnion.mp (hE_cover ▸ Set.mem_univ ω))
  (Real.sqrt (μ.real (E i)))⁻¹ • ex33SeqY i

private lemma ex33FamilyX_eq_of_mem {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : ℕ → Set Ω} (hE_disj : Pairwise (Function.onFun Disjoint E))
    (hE_cover : (⋃ i, E i) = Set.univ) {i : ℕ} {ω : Ω} (hω : ω ∈ E i) :
    ex33FamilyX μ E hE_cover ω = (Real.sqrt (μ.real (E i)))⁻¹ • ex33SeqX i := by
  dsimp only [ex33FamilyX]
  have hmem := Classical.choose_spec (Set.mem_iUnion.mp (hE_cover ▸ Set.mem_univ ω))
  have hi : Classical.choose (Set.mem_iUnion.mp (hE_cover ▸ Set.mem_univ ω)) = i := by
    by_contra hne
    exact Set.disjoint_left.mp (hE_disj hne) hmem hω
  rw [hi]

private lemma ex33FamilyY_eq_of_mem {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : ℕ → Set Ω} (hE_disj : Pairwise (Function.onFun Disjoint E))
    (hE_cover : (⋃ i, E i) = Set.univ) {i : ℕ} {ω : Ω} (hω : ω ∈ E i) :
    ex33FamilyY μ E hE_cover ω = (Real.sqrt (μ.real (E i)))⁻¹ • ex33SeqY i := by
  dsimp only [ex33FamilyY]
  have hmem := Classical.choose_spec (Set.mem_iUnion.mp (hE_cover ▸ Set.mem_univ ω))
  have hi : Classical.choose (Set.mem_iUnion.mp (hE_cover ▸ Set.mem_univ ω)) = i := by
    by_contra hne
    exact Set.disjoint_left.mp (hE_disj hne) hmem hω
  rw [hi]

private lemma measurable_of_partition_const {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {E : ℕ → Set Ω} (hE_meas : ∀ i, MeasurableSet (E i))
    (hE_cover : (⋃ i, E i) = Set.univ) (g : Ω → α) (v : ℕ → α)
    (hg : ∀ i, ∀ ω ∈ E i, g ω = v i) : Measurable g := by
  classical
  intro U _
  have hpre : g ⁻¹' U = ⋃ i, if v i ∈ U then E i else ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro hω
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hE_cover ▸ Set.mem_univ ω)
      refine ⟨i, ?_⟩
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (hg i ω hi ▸ hω) hnot]
      exact hi
    · rintro ⟨i, hi⟩
      split_ifs at hi with hv
      · exact (hg i ω hi).symm ▸ hv
      · exact False.elim hi
  rw [hpre]
  exact MeasurableSet.iUnion fun i ↦ by
    split_ifs
    · exact hE_meas i
    · exact MeasurableSet.empty

private lemma integrable_and_integral_of_partition {Ω F : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {E : ℕ → Set Ω}
    (hE_meas : ∀ i, MeasurableSet (E i)) (hE_disj : Pairwise (Function.onFun Disjoint E))
    (hE_cover : (⋃ i, E i) = Set.univ) (hE_fin : ∀ i, μ (E i) ≠ ⊤)
    (g : Ω → F) (v : ℕ → F) (hg : ∀ i, ∀ ω ∈ E i, g ω = v i)
    (hsum : Summable (fun i ↦ (μ (E i)).toReal * ‖v i‖)) :
    Integrable g μ ∧ ∫ ω, g ω ∂μ = ∑' i, (μ (E i)).toReal • v i := by
  have hμ : μ = Measure.sum (fun i ↦ μ.restrict (E i)) := by
    rw [← Measure.restrict_iUnion hE_disj hE_meas, hE_cover, Measure.restrict_univ]
  have hfin : ∀ i, IsFiniteMeasure (μ.restrict (E i)) := fun i ↦
    ⟨by simpa using lt_top_iff_ne_top.mpr (hE_fin i)⟩
  have hae : ∀ i, g =ᵐ[μ.restrict (E i)] fun _ ↦ v i := fun i ↦
    Filter.eventuallyEq_of_mem (ae_restrict_mem (hE_meas i)) (hg i)
  have hint_i : ∀ i, Integrable g (μ.restrict (E i)) := fun i ↦
    (integrable_const (v i)).congr (hae i).symm
  have hval_i : ∀ i, ∫ ω, g ω ∂(μ.restrict (E i)) = (μ (E i)).toReal • v i := fun i ↦ by
    rw [integral_congr_ae (hae i), integral_const]
    simp [Measure.real_def]
  have hnorm_i : ∀ i, ∫ ω, ‖g ω‖ ∂(μ.restrict (E i)) = (μ (E i)).toReal * ‖v i‖ := fun i ↦ by
    rw [integral_congr_ae ((hae i).mono fun ω hω ↦ congr_arg norm hω), integral_const]
    simp [Measure.real_def]
  have hsum_int : (∑' i, ∫ ω, g ω ∂(μ.restrict (E i))) = ∑' i, (μ (E i)).toReal • v i :=
    congr_arg tsum (funext hval_i)
  have hint : Integrable g μ := by
    rw [hμ]
    exact integrable_sum_measure hint_i (by simpa [hnorm_i] using hsum)
  refine ⟨hint, ?_⟩
  have hint' : Integrable g (Measure.sum (fun i ↦ μ.restrict (E i))) := hμ ▸ hint
  conv_lhs => rw [hμ]
  rw [integral_sum_measure hint', hsum_int]

private lemma inv_sqrt_measure_sq_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : Set Ω}
    (hpos : 0 < μ s) (hfin : μ s ≠ ⊤) :
    (μ s).toReal * ((Real.sqrt (μ.real s))⁻¹) ^ 2 = 1 := by
  have hreal : 0 < (μ s).toReal := ENNReal.toReal_pos hpos.ne' hfin
  rw [Measure.real_def, inv_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  exact mul_inv_cancel₀ hreal.ne'

private lemma real_smul_inner_norm_sq (r : ℝ) (u f : Ex33Space) :
    ‖⟪r • u, f⟫_ℂ‖ ^ 2 = r ^ 2 * ‖⟪u, f⟫_ℂ‖ ^ 2 := by
  rw [← algebraMap_smul ℂ r u, inner_smul_left]
  simp [Complex.coe_algebraMap, mul_pow]

private lemma real_smul_biframe_integrand (r : ℝ) (u v f : Ex33Space) :
    ⟪r • u, f⟫_ℂ * ⟪f, r • v⟫_ℂ = ((r ^ 2 : ℝ) : ℂ) * (⟪u, f⟫_ℂ * ⟪f, v⟫_ℂ) := by
  rw [← algebraMap_smul ℂ r u, ← algebraMap_smul ℂ r v, inner_smul_left, inner_smul_right]
  simp only [Complex.coe_algebraMap, Complex.conj_ofReal, Complex.ofReal_pow]
  ring

private lemma summable_ex33SeqX_inner_sq (f : Ex33Space) :
    Summable (fun i ↦ ‖⟪ex33SeqX i, f⟫_ℂ‖ ^ 2) := by
  rw [← summable_nat_add_iff 3]
  simpa [ex33SeqX, inner_ex33Basis_left] using (summable_nat_add_iff 1).mpr (lp_summable_norm_sq f)

private lemma tsum_ex33SeqX_inner_sq (f : Ex33Space) :
    ∑' i, ‖⟪ex33SeqX i, f⟫_ℂ‖ ^ 2 = 2 * ‖f 0‖ ^ 2 + ‖f‖ ^ 2 := by
  rw [← (summable_ex33SeqX_inner_sq f).sum_add_tsum_nat_add 3, lp_norm_sq_split_one f]
  simp [ex33SeqX, inner_ex33Basis_left, Finset.sum_range_succ]
  ring

private lemma summable_ex33SeqY_inner_sq (f : Ex33Space) :
    Summable (fun i ↦ ‖⟪ex33SeqY i, f⟫_ℂ‖ ^ 2) := by
  rw [← summable_nat_add_iff 3]
  simpa [ex33SeqY, inner_ex33Basis_left] using (summable_nat_add_iff 1).mpr (lp_summable_norm_sq f)

private lemma tsum_ex33SeqY_inner_sq (f : Ex33Space) :
    ∑' i, ‖⟪ex33SeqY i, f⟫_ℂ‖ ^ 2 = ‖f 0‖ ^ 2 + ‖f‖ ^ 2 := by
  rw [← (summable_ex33SeqY_inner_sq f).sum_add_tsum_nat_add 3, lp_norm_sq_split_one f]
  simp [ex33SeqY, inner_ex33Basis_left, Finset.sum_range_succ]
  ring

private lemma summable_ex33SeqXY_inner (f : Ex33Space) :
    Summable (fun i ↦ ⟪ex33SeqX i, f⟫_ℂ * ⟪f, ex33SeqY i⟫_ℂ) := by
  rw [← summable_nat_add_iff 3]
  have h1 : (fun n ↦ ⟪ex33SeqX (n + 3), f⟫_ℂ * ⟪f, ex33SeqY (n + 3)⟫_ℂ) =
      fun n ↦ ((‖f (n + 1)‖ ^ 2 : ℝ) : ℂ) := by
    ext n
    simp [ex33SeqX, ex33SeqY, inner_ex33Basis_left, inner_ex33Basis_right, RCLike.mul_conj]
  rw [h1]
  exact Complex.ofRealCLM.summable ((summable_nat_add_iff 1).mpr (lp_summable_norm_sq f))

private lemma tsum_ex33SeqXY_inner (f : Ex33Space) :
    ∑' i, ⟪ex33SeqX i, f⟫_ℂ * ⟪f, ex33SeqY i⟫_ℂ = ((‖f 0‖ ^ 2 + ‖f‖ ^ 2 : ℝ) : ℂ) := by
  rw [← (summable_ex33SeqXY_inner f).sum_add_tsum_nat_add 3]
  have htail : ∑' n, ⟪ex33SeqX (n + 3), f⟫_ℂ * ⟪f, ex33SeqY (n + 3)⟫_ℂ =
      ((∑' n, ‖f (n + 1)‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : (fun n ↦ ⟪ex33SeqX (n + 3), f⟫_ℂ * ⟪f, ex33SeqY (n + 3)⟫_ℂ) =
        fun n ↦ ((‖f (n + 1)‖ ^ 2 : ℝ) : ℂ) := by
      ext n
      simp [ex33SeqX, ex33SeqY, inner_ex33Basis_left, inner_ex33Basis_right, RCLike.mul_conj]
    rw [h1, Complex.ofReal_tsum]
  rw [htail, lp_norm_sq_split_one f]
  simp only [ex33SeqX, ex33SeqY, inner_ex33Basis_left, inner_ex33Basis_right, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, inner_zero_right, mul_zero,
    RCLike.mul_conj, Complex.ofReal_add, Complex.ofReal_pow]
  ac_rfl

private lemma ex33FamilyX_weaklyMeasurable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : ℕ → Set Ω} (hE_meas : ∀ i, MeasurableSet (E i))
    (hE_disj : Pairwise (Function.onFun Disjoint E)) (hE_cover : (⋃ i, E i) = Set.univ) :
    IsWeaklyMeasurableInner ℂ (ex33FamilyX μ E hE_cover) := by
  intro f
  refine measurable_of_partition_const hE_meas hE_cover _
    (fun i ↦ ⟪f, (Real.sqrt (μ.real (E i)))⁻¹ • ex33SeqX i⟫_ℂ) fun i ω hω ↦ ?_
  rw [ex33FamilyX_eq_of_mem μ hE_disj hE_cover hω]

private lemma ex33FamilyY_weaklyMeasurable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : ℕ → Set Ω} (hE_meas : ∀ i, MeasurableSet (E i))
    (hE_disj : Pairwise (Function.onFun Disjoint E)) (hE_cover : (⋃ i, E i) = Set.univ) :
    IsWeaklyMeasurableInner ℂ (ex33FamilyY μ E hE_cover) := by
  intro f
  refine measurable_of_partition_const hE_meas hE_cover _
    (fun i ↦ ⟪f, (Real.sqrt (μ.real (E i)))⁻¹ • ex33SeqY i⟫_ℂ) fun i ω hω ↦ ?_
  rw [ex33FamilyY_eq_of_mem μ hE_disj hE_cover hω]

/-- `ex33FamilyX` is a continuous `K`-frame on `ℓ²(ℕ, ℂ)` with sharp bounds `1` and `3`. -/
theorem ex33_isContinuousKFrameWithBounds_left {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : ℕ → Set Ω} (hE_meas : ∀ i, MeasurableSet (E i))
    (hE_disj : Pairwise (Function.onFun Disjoint E)) (hE_cover : (⋃ i, E i) = Set.univ)
    (hE_pos : ∀ i, 0 < μ (E i)) (hE_fin : ∀ i, μ (E i) ≠ ⊤) :
    IsContinuousKFrameWithBounds ℂ μ (ex33FamilyX μ E hE_cover) ex33K 1 3 := by
  refine ⟨zero_lt_one, by norm_num, ex33FamilyX_weaklyMeasurable μ hE_meas hE_disj hE_cover, ?_⟩
  intro f
  have hpart := integrable_and_integral_of_partition hE_meas hE_disj hE_cover hE_fin
    (fun ω ↦ ‖⟪ex33FamilyX μ E hE_cover ω, f⟫_ℂ‖ ^ 2)
    (fun i ↦ ((Real.sqrt (μ.real (E i)))⁻¹) ^ 2 * ‖⟪ex33SeqX i, f⟫_ℂ‖ ^ 2)
    (fun i ω hω ↦ by
      rw [ex33FamilyX_eq_of_mem μ hE_disj hE_cover hω, real_smul_inner_norm_sq])
    (by
      have hterm : (fun i ↦ (μ (E i)).toReal *
          ‖((Real.sqrt (μ.real (E i)))⁻¹) ^ 2 * ‖⟪ex33SeqX i, f⟫_ℂ‖ ^ 2‖) =
          fun i ↦ ‖⟪ex33SeqX i, f⟫_ℂ‖ ^ 2 := by
        ext i
        rw [Real.norm_of_nonneg (by positivity), ← mul_assoc,
          inv_sqrt_measure_sq_mul (hE_pos i) (hE_fin i), one_mul]
      rw [hterm]
      exact summable_ex33SeqX_inner_sq f)
  have hint_eq : (∫ ω, ‖⟪ex33FamilyX μ E hE_cover ω, f⟫_ℂ‖ ^ 2 ∂μ) = 2 * ‖f 0‖ ^ 2 + ‖f‖ ^ 2 := by
    rw [hpart.2]
    have hterm : (fun i ↦ (μ (E i)).toReal •
        (((Real.sqrt (μ.real (E i)))⁻¹) ^ 2 * ‖⟪ex33SeqX i, f⟫_ℂ‖ ^ 2)) =
        fun i ↦ ‖⟪ex33SeqX i, f⟫_ℂ‖ ^ 2 := by
      ext i
      rw [smul_eq_mul, ← mul_assoc, inv_sqrt_measure_sq_mul (hE_pos i) (hE_fin i), one_mul]
    rw [hterm, tsum_ex33SeqX_inner_sq]
  have h0 : ‖f 0‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [lp_norm_sq_split_one f]
    linarith [lp_tail_nonneg f 1]
  refine ⟨hpart.1, ?_, ?_⟩
  · rw [hint_eq, ex33K_adjoint_norm_sq, one_mul]
  · rw [hint_eq]; linarith

/-- `ex33FamilyY` is a continuous `K`-frame on `ℓ²(ℕ, ℂ)` with sharp bounds `2 / 3` and `2`. -/
theorem ex33_isContinuousKFrameWithBounds_right {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : ℕ → Set Ω} (hE_meas : ∀ i, MeasurableSet (E i))
    (hE_disj : Pairwise (Function.onFun Disjoint E)) (hE_cover : (⋃ i, E i) = Set.univ)
    (hE_pos : ∀ i, 0 < μ (E i)) (hE_fin : ∀ i, μ (E i) ≠ ⊤) :
    IsContinuousKFrameWithBounds ℂ μ (ex33FamilyY μ E hE_cover) ex33K (2 / 3) 2 := by
  refine ⟨by norm_num, by norm_num, ex33FamilyY_weaklyMeasurable μ hE_meas hE_disj hE_cover, ?_⟩
  intro f
  have hpart := integrable_and_integral_of_partition hE_meas hE_disj hE_cover hE_fin
    (fun ω ↦ ‖⟪ex33FamilyY μ E hE_cover ω, f⟫_ℂ‖ ^ 2)
    (fun i ↦ ((Real.sqrt (μ.real (E i)))⁻¹) ^ 2 * ‖⟪ex33SeqY i, f⟫_ℂ‖ ^ 2)
    (fun i ω hω ↦ by
      rw [ex33FamilyY_eq_of_mem μ hE_disj hE_cover hω, real_smul_inner_norm_sq])
    (by
      have hterm : (fun i ↦ (μ (E i)).toReal *
          ‖((Real.sqrt (μ.real (E i)))⁻¹) ^ 2 * ‖⟪ex33SeqY i, f⟫_ℂ‖ ^ 2‖) =
          fun i ↦ ‖⟪ex33SeqY i, f⟫_ℂ‖ ^ 2 := by
        ext i
        rw [Real.norm_of_nonneg (by positivity), ← mul_assoc,
          inv_sqrt_measure_sq_mul (hE_pos i) (hE_fin i), one_mul]
      rw [hterm]
      exact summable_ex33SeqY_inner_sq f)
  have hint_eq : (∫ ω, ‖⟪ex33FamilyY μ E hE_cover ω, f⟫_ℂ‖ ^ 2 ∂μ) = ‖f 0‖ ^ 2 + ‖f‖ ^ 2 := by
    rw [hpart.2]
    have hterm : (fun i ↦ (μ (E i)).toReal •
        (((Real.sqrt (μ.real (E i)))⁻¹) ^ 2 * ‖⟪ex33SeqY i, f⟫_ℂ‖ ^ 2)) =
        fun i ↦ ‖⟪ex33SeqY i, f⟫_ℂ‖ ^ 2 := by
      ext i
      rw [smul_eq_mul, ← mul_assoc, inv_sqrt_measure_sq_mul (hE_pos i) (hE_fin i), one_mul]
    rw [hterm, tsum_ex33SeqY_inner_sq]
  have h0 : ‖f 0‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [lp_norm_sq_split_one f]
    linarith [lp_tail_nonneg f 1]
  refine ⟨hpart.1, ?_, ?_⟩
  · rw [hint_eq, ex33K_adjoint_norm_sq]; linarith
  · rw [hint_eq]; linarith

private lemma ex33_biframe_integrable_and_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : ℕ → Set Ω} (hE_meas : ∀ i, MeasurableSet (E i))
    (hE_disj : Pairwise (Function.onFun Disjoint E)) (hE_cover : (⋃ i, E i) = Set.univ)
    (hE_pos : ∀ i, 0 < μ (E i)) (hE_fin : ∀ i, μ (E i) ≠ ⊤) (f : Ex33Space) :
    Integrable (fun ω ↦ ⟪ex33FamilyX μ E hE_cover ω, f⟫_ℂ *
      ⟪f, ex33FamilyY μ E hE_cover ω⟫_ℂ) μ ∧
    (∫ ω, ⟪ex33FamilyX μ E hE_cover ω, f⟫_ℂ * ⟪f, ex33FamilyY μ E hE_cover ω⟫_ℂ ∂μ) =
      ((‖f 0‖ ^ 2 + ‖f‖ ^ 2 : ℝ) : ℂ) := by
  have hpart := integrable_and_integral_of_partition hE_meas hE_disj hE_cover hE_fin
    (fun ω ↦ ⟪ex33FamilyX μ E hE_cover ω, f⟫_ℂ * ⟪f, ex33FamilyY μ E hE_cover ω⟫_ℂ)
    (fun i ↦ ((((Real.sqrt (μ.real (E i)))⁻¹) ^ 2 : ℝ) : ℂ) *
      (⟪ex33SeqX i, f⟫_ℂ * ⟪f, ex33SeqY i⟫_ℂ))
    (fun i ω hω ↦ by
      rw [ex33FamilyX_eq_of_mem μ hE_disj hE_cover hω,
        ex33FamilyY_eq_of_mem μ hE_disj hE_cover hω, real_smul_biframe_integrand])
    (by
      have hterm : (fun i ↦ (μ (E i)).toReal *
          ‖((((Real.sqrt (μ.real (E i)))⁻¹) ^ 2 : ℝ) : ℂ) *
            (⟪ex33SeqX i, f⟫_ℂ * ⟪f, ex33SeqY i⟫_ℂ)‖) =
          fun i ↦ ‖⟪ex33SeqX i, f⟫_ℂ * ⟪f, ex33SeqY i⟫_ℂ‖ := by
        ext i
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← mul_assoc,
          inv_sqrt_measure_sq_mul (hE_pos i) (hE_fin i), one_mul]
      rw [hterm]
      exact (summable_ex33SeqXY_inner f).norm)
  refine ⟨hpart.1, ?_⟩
  rw [hpart.2]
  have hterm : (fun i ↦ (μ (E i)).toReal •
      (((((Real.sqrt (μ.real (E i)))⁻¹) ^ 2 : ℝ) : ℂ) *
        (⟪ex33SeqX i, f⟫_ℂ * ⟪f, ex33SeqY i⟫_ℂ))) =
      fun i ↦ ⟪ex33SeqX i, f⟫_ℂ * ⟪f, ex33SeqY i⟫_ℂ := by
    ext i
    rw [Complex.real_smul, ← mul_assoc]
    norm_cast
    rw [inv_sqrt_measure_sq_mul (hE_pos i) (hE_fin i)]
    simp
  rw [hterm, tsum_ex33SeqXY_inner]

/-- `(ex33FamilyX, ex33FamilyY)` is a continuous `K`-biframe on `ℓ²(ℕ, ℂ)` with sharp bounds
`2 / 3` and `2`. -/
theorem ex33_isContinuousKBiframeWithBounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : ℕ → Set Ω} (hE_meas : ∀ i, MeasurableSet (E i))
    (hE_disj : Pairwise (Function.onFun Disjoint E)) (hE_cover : (⋃ i, E i) = Set.univ)
    (hE_pos : ∀ i, 0 < μ (E i)) (hE_fin : ∀ i, μ (E i) ≠ ⊤) :
    IsContinuousKBiframeWithBounds ℂ μ (ex33FamilyX μ E hE_cover) (ex33FamilyY μ E hE_cover)
      ex33K (2 / 3) 2 := by
  refine ⟨by norm_num, by norm_num,
    ex33FamilyX_weaklyMeasurable μ hE_meas hE_disj hE_cover,
    ex33FamilyY_weaklyMeasurable μ hE_meas hE_disj hE_cover, fun f ↦ ?_⟩
  obtain ⟨hint, hint_eq⟩ :=
    ex33_biframe_integrable_and_integral μ hE_meas hE_disj hE_cover hE_pos hE_fin f
  have h0 : ‖f 0‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [lp_norm_sq_split_one f]
    linarith [lp_tail_nonneg f 1]
  refine ⟨hint, ?_, ?_, ?_⟩
  · rw [hint_eq]; rfl
  · rw [hint_eq, ex33K_adjoint_norm_sq]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    linarith
  · rw [hint_eq]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    linarith

/-- The lower bound `A = 1` fails for `(ex33FamilyX, ex33FamilyY)` at `f = ex33Basis 0`, where
`‖ex33K.adjoint e₀‖ ^ 2 = 3` while the biframe integral equals `2`. -/
theorem ex33_not_lower_bound_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : ℕ → Set Ω} (hE_meas : ∀ i, MeasurableSet (E i))
    (hE_disj : Pairwise (Function.onFun Disjoint E)) (hE_cover : (⋃ i, E i) = Set.univ)
    (hE_pos : ∀ i, 0 < μ (E i)) (hE_fin : ∀ i, μ (E i) ≠ ⊤) :
    ¬ IsContinuousKBiframeWithBounds ℂ μ (ex33FamilyX μ E hE_cover) (ex33FamilyY μ E hE_cover)
      ex33K 1 2 := by
  intro h
  have hlo := h.lower_bound (ex33Basis 0)
  obtain ⟨_, hint_eq⟩ := ex33_biframe_integrable_and_integral μ hE_meas hE_disj hE_cover
    hE_pos hE_fin (ex33Basis 0)
  have hnorm : ‖ex33Basis 0‖ ^ 2 = 1 := by
    rw [lp_norm_sq_eq_tsum, ← (lp_summable_norm_sq (ex33Basis 0)).sum_add_tsum_nat_add 1]
    simp [ex33Basis, lp.single_apply]
  rw [hint_eq, ex33K_adjoint_norm_sq, one_mul] at hlo
  have h0 : ‖ex33Basis 0 0‖ ^ 2 = 1 := by simp [ex33Basis, lp.single_apply]
  simp [hnorm, h0] at hlo

end Ex33

/-! ### Continuous K-Biframe on `EuclideanSpace ℝ (Fin 2)` over `([0, 1], dx)` -/

section Ex34

/-- Lebesgue measure restricted to the compact unit interval `[0, 1]`. -/
def ex34Measure : Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)

/-- The first continuous family `ω ↦ (2ω, 1 - ω)` on `EuclideanSpace ℝ (Fin 2)`. -/
def ex34X (ω : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * ω, 1 - ω]

/-- The second continuous family `ω ↦ (3ω, ω + 1)` on `EuclideanSpace ℝ (Fin 2)`. -/
def ex34Y (ω : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 * ω, ω + 1]

/-- The scaling operator `K = √2 · I` on `EuclideanSpace ℝ (Fin 2)`. -/
def ex34K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Real.sqrt 2 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

private lemma realFinTwo_norm_sq (f : EuclideanSpace ℝ (Fin 2)) :
    ‖f‖ ^ 2 = (f 0) ^ 2 + (f 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma ex34K_adjoint_norm_sq (f : EuclideanSpace ℝ (Fin 2)) :
    ‖ex34K.adjoint f‖ ^ 2 = 2 * ((f 0) ^ 2 + (f 1) ^ 2) := by
  have hadj : ex34K.adjoint = ex34K := by
    refine ((ContinuousLinearMap.eq_adjoint_iff ex34K ex34K).mpr fun x y ↦ ?_).symm
    simp [ex34K, inner_smul_left, inner_smul_right]
  rw [hadj, ex34K, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
    mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    realFinTwo_norm_sq]

private lemma ex34_integrand_eq (f : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    ⟪ex34X ω, f⟫_ℝ * ⟪f, ex34Y ω⟫_ℝ =
      (6 * (f 0) ^ 2 - (f 0) * (f 1) - (f 1) ^ 2) * ω ^ 2 +
        (5 * (f 0) * (f 1)) * ω + (f 1) ^ 2 := by
  simp only [ex34X, ex34Y, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma ex34_integrand_continuous (f : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun ω ↦ ⟪ex34X ω, f⟫_ℝ * ⟪f, ex34Y ω⟫_ℝ) := by
  simp_rw [ex34_integrand_eq f]
  fun_prop

/-- Exact integral formula `2 a² + (13/6) a b + (2/3) b²` for the biframe quadratic form over
`[0, 1]`. -/
theorem ex34_integral_eq (f : EuclideanSpace ℝ (Fin 2)) :
    (∫ ω, ⟪ex34X ω, f⟫_ℝ * ⟪f, ex34Y ω⟫_ℝ ∂ex34Measure) =
      2 * (f 0) ^ 2 + (13 / 6) * (f 0) * (f 1) + (2 / 3) * (f 1) ^ 2 := by
  rw [ex34Measure, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  simp_rw [ex34_integrand_eq f]
  have h1 : IntervalIntegrable (fun ω ↦ (6 * (f 0) ^ 2 - (f 0) * (f 1) - (f 1) ^ 2) * ω ^ 2)
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  have h2 : IntervalIntegrable (fun ω ↦ (5 * (f 0) * (f 1)) * ω)
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  have h3 : IntervalIntegrable (fun _ : ℝ ↦ (f 1) ^ 2)
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable continuous_const 0 1
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id, intervalIntegral.integral_const]
  norm_num
  ring

/-- `(ex34X, ex34Y)` is a continuous `ex34K`-biframe on `EuclideanSpace ℝ (Fin 2)` over `[0, 1]`
with bounds `1 / 36` and `3`. -/
theorem ex34_isContinuousKBiframeWithBounds :
    IsContinuousKBiframeWithBounds ℝ ex34Measure ex34X ex34Y ex34K (1 / 36) 3 := by
  refine ⟨by norm_num, by norm_num, fun f ↦ ?_, fun f ↦ ?_, fun f ↦ ?_⟩
  · have hc : Continuous (fun ω ↦ ⟪f, ex34X ω⟫_ℝ) := by
      have heq : (fun ω ↦ ⟪f, ex34X ω⟫_ℝ) = fun ω ↦ 2 * (f 0) * ω + (f 1) * (1 - ω) := by
        ext ω
        simp [ex34X, PiLp.inner_apply, Fin.sum_univ_two]
        ring
      rw [heq]; fun_prop
    exact hc.measurable
  · have hc : Continuous (fun ω ↦ ⟪f, ex34Y ω⟫_ℝ) := by
      have heq : (fun ω ↦ ⟪f, ex34Y ω⟫_ℝ) = fun ω ↦ 3 * (f 0) * ω + (f 1) * (ω + 1) := by
        ext ω
        simp [ex34Y, PiLp.inner_apply, Fin.sum_univ_two]
        ring
      rw [heq]; fun_prop
    exact hc.measurable
  · refine ⟨(ex34_integrand_continuous f).integrableOn_Icc, by simp, ?_, ?_⟩
    · rw [RCLike.re_to_real, ex34_integral_eq, ex34K_adjoint_norm_sq]
      nlinarith [sq_nonneg (6 * (f 0) + (13 / 4) * (f 1)), sq_nonneg (f 1)]
    · rw [RCLike.re_to_real, ex34_integral_eq, realFinTwo_norm_sq]
      nlinarith [sq_nonneg ((f 0) - (13 / 12) * (f 1)), sq_nonneg (f 1)]

/-- The diagonal-approximation bounds `(1 / 3, 2)` fail for `(ex34X, ex34Y)` because of the
off-diagonal cross term `(13 / 6) a b` at `f = (1, 1)`. -/
theorem ex34_not_bounds_one_third_two :
    ¬ IsContinuousKBiframeWithBounds ℝ ex34Measure ex34X ex34Y ex34K (1 / 3) 2 := by
  intro h
  have hup := h.upper_bound (WithLp.toLp 2 ![1, 1])
  rw [RCLike.re_to_real, ex34_integral_eq, realFinTwo_norm_sq] at hup
  norm_num at hup

end Ex34

/-! ### Counterexamples on `EuclideanSpace ℂ (Fin 2)` over `([0, 1], dx)` -/

section Counterexamples

/-- The rank-one orthogonal projection `P_{e₀}` on `EuclideanSpace ℂ (Fin 2)`. -/
def exCounterK : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  InnerProductSpace.rankOne ℂ (stdFinTwo 0) (stdFinTwo 0)

/-- The constant family `ω ↦ e₀` on `[0, 1]` taking values in `EuclideanSpace ℂ (Fin 2)`. -/
def exCounterX : ℝ → EuclideanSpace ℂ (Fin 2) := fun _ ↦ stdFinTwo 0

/-- The unitary coordinate swap `T(z₀, z₁) = (z₁, z₀)` on `EuclideanSpace ℂ (Fin 2)`. -/
def exCounterSwap : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ({ toFun := fun f ↦ WithLp.toLp 2 ![f 1, f 0]
     map_add' := fun f g ↦ by
       ext i
       fin_cases i <;> simp
     map_smul' := fun c f ↦ by
       ext i
       fin_cases i <;> simp } :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).mkContinuous 1 fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : ‖(WithLp.toLp 2 ![f 1, f 0] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = ‖f‖ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, add_comm]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![f 1, f 0] : EuclideanSpace ℂ (Fin 2)), norm_nonneg f]

private lemma exCounterSwap_apply (f : EuclideanSpace ℂ (Fin 2)) :
    exCounterSwap f = WithLp.toLp 2 ![f 1, f 0] := rfl

private lemma stdFinTwo_zero_eq : stdFinTwo 0 = WithLp.toLp 2 ![1, 0] := rfl

private lemma stdFinTwo_one_eq : stdFinTwo 1 = WithLp.toLp 2 ![0, 1] := rfl

private lemma inner_stdFinTwo0 (f : EuclideanSpace ℂ (Fin 2)) :
    ⟪stdFinTwo 0, f⟫_ℂ = f 0 := by
  simp [stdFinTwo_zero_eq, PiLp.inner_apply, Fin.sum_univ_two]

private lemma inner_stdFinTwo1 (f : EuclideanSpace ℂ (Fin 2)) :
    ⟪stdFinTwo 1, f⟫_ℂ = f 1 := by
  simp [stdFinTwo_one_eq, PiLp.inner_apply, Fin.sum_univ_two]

private lemma complexFinTwo_norm_sq (f : EuclideanSpace ℂ (Fin 2)) :
    ‖f‖ ^ 2 = ‖f 0‖ ^ 2 + ‖f 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma ex34Measure_isFinite : IsFiniteMeasure ex34Measure := by
  refine ⟨?_⟩
  rw [ex34Measure, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private lemma ex34Measure_univ_real : ex34Measure.real Set.univ = 1 := by
  rw [Measure.real_def, ex34Measure, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private lemma exCounter_parseval :
    IsParsevalContinuousKBiframe ℂ ex34Measure exCounterX exCounterX exCounterK := by
  have : IsFiniteMeasure ex34Measure := ex34Measure_isFinite
  rw [isParsevalContinuousKBiframe_iff, isContinuousKBiframeWithBounds_self_iff]
  have he₀ : ‖stdFinTwo 0‖ = 1 := by
    have hsq : ‖stdFinTwo 0‖ ^ 2 = 1 := by simp [stdFinTwo_zero_eq, complexFinTwo_norm_sq]
    nlinarith [norm_nonneg (stdFinTwo 0)]
  have hKadj : exCounterK.adjoint = exCounterK := by
    refine ((ContinuousLinearMap.eq_adjoint_iff exCounterK exCounterK).mpr fun x y ↦ ?_).symm
    simp [exCounterK, inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]
  refine ⟨zero_lt_one, le_rfl, fun f ↦ measurable_const (a := ⟪f, stdFinTwo 0⟫_ℂ), fun f ↦
    ⟨integrable_const (‖⟪stdFinTwo 0, f⟫_ℂ‖ ^ 2), ?_, ?_⟩⟩
  · change 1 * ‖exCounterK.adjoint f‖ ^ 2 ≤ ∫ _ : ℝ, ‖⟪stdFinTwo 0, f⟫_ℂ‖ ^ 2 ∂ex34Measure
    rw [integral_const, smul_eq_mul, ex34Measure_univ_real, one_mul, one_mul, hKadj]
    simp [exCounterK, InnerProductSpace.rankOne_apply, norm_smul, he₀]
  · change (∫ _ : ℝ, ‖⟪stdFinTwo 0, f⟫_ℂ‖ ^ 2 ∂ex34Measure) ≤ 1 * ‖f‖ ^ 2
    rw [integral_const, smul_eq_mul, ex34Measure_univ_real, one_mul, one_mul]
    calc ‖⟪stdFinTwo 0, f⟫_ℂ‖ ^ 2 ≤ (‖stdFinTwo 0‖ * ‖f‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (stdFinTwo 0) f) 2
      _ = ‖f‖ ^ 2 := by simp [he₀]

/-- Counterexample showing that `(X, X)` can be a Parseval continuous `K`-biframe while `X` fails
to be a continuous frame, a `1`-controlled continuous frame, or a `(1, 1)`-controlled continuous
frame. -/
theorem counterexample_remark_3_2 :
    IsParsevalContinuousKBiframe ℂ ex34Measure exCounterX exCounterX exCounterK ∧
    ¬ IsContinuousFrame ℂ ex34Measure exCounterX ∧
    ¬ IsControlledContinuousFrame ℂ ex34Measure exCounterX 1 ∧
    ¬ IsTwoControlledContinuousFrame ℂ ex34Measure exCounterX 1 1 := by
  have : IsFiniteMeasure ex34Measure := ex34Measure_isFinite
  have hnot_frame : ¬ IsContinuousFrame ℂ ex34Measure exCounterX := by
    rintro ⟨A, B, hAB⟩
    have hlo := (hAB.2.2 (stdFinTwo 1)).2.1
    have h0 : ⟪stdFinTwo 0, stdFinTwo 1⟫_ℂ = 0 := by rw [inner_stdFinTwo0]; rfl
    have h1 : ‖stdFinTwo 1‖ ^ 2 = 1 := by simp [stdFinTwo_one_eq, complexFinTwo_norm_sq]
    simp [exCounterX, h0, h1] at hlo
    linarith [hAB.1]
  refine ⟨exCounter_parseval, hnot_frame, ?_, ?_⟩
  · rintro ⟨A, B, hAB⟩
    exact hnot_frame ⟨A, B, (isControlledContinuousFrameWithBounds_one_iff.mp hAB).2⟩
  · rintro ⟨A, B, hAB⟩
    exact hnot_frame ⟨A, B, (isControlledContinuousFrameWithBounds_one_iff.mp
      (isTwoControlledContinuousFrameWithBounds_one_left_iff.mp hAB)).2⟩

/-- Counterexample showing that an invertible operator `T` need not preserve the continuous
`K`-biframe property: `(X, X)` is a Parseval continuous `K`-biframe and `T` is unitary, yet
`(T ∘ X, T ∘ X)` is not a continuous `K`-biframe. -/
theorem counterexample_theorem_3_8 :
    IsParsevalContinuousKBiframe ℂ ex34Measure exCounterX exCounterX exCounterK ∧
    IsUnit exCounterSwap ∧
    ¬ IsContinuousKBiframe ℂ ex34Measure
      (fun ω ↦ exCounterSwap (exCounterX ω)) (fun ω ↦ exCounterSwap (exCounterX ω)) exCounterK := by
  have : IsFiniteMeasure ex34Measure := ex34Measure_isFinite
  have hinv : exCounterSwap.comp exCounterSwap =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
    ext f i
    fin_cases i <;> simp [exCounterSwap_apply]
  have hunit : IsUnit exCounterSwap := ⟨⟨exCounterSwap, exCounterSwap, hinv, hinv⟩, rfl⟩
  have hnot_kbiframe : ¬ IsContinuousKBiframe ℂ ex34Measure
      (fun ω ↦ exCounterSwap (exCounterX ω)) (fun ω ↦ exCounterSwap (exCounterX ω)) exCounterK := by
    rintro ⟨A, B, hAB⟩
    have hlo := hAB.lower_bound (stdFinTwo 0)
    have hswap0 : exCounterSwap (stdFinTwo 0) = stdFinTwo 1 := by
      ext i
      fin_cases i <;> simp [exCounterSwap_apply, stdFinTwo_zero_eq, stdFinTwo_one_eq]
    have h0 : ⟪stdFinTwo 1, stdFinTwo 0⟫_ℂ = 0 := by rw [inner_stdFinTwo1]; rfl
    have he₀ : ‖stdFinTwo 0‖ = 1 := by
      have hsq : ‖stdFinTwo 0‖ ^ 2 = 1 := by simp [stdFinTwo_zero_eq, complexFinTwo_norm_sq]
      nlinarith [norm_nonneg (stdFinTwo 0)]
    simp [exCounterX, hswap0, h0, exCounterK, InnerProductSpace.rankOne_apply, he₀] at hlo
    linarith [hAB.lower_pos]
  exact ⟨exCounter_parseval, hunit, hnot_kbiframe⟩

end Counterexamples

end Papers.arxiv_2402_16573
