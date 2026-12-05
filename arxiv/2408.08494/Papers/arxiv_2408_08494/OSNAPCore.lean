module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, Honghao Lin, David P. Woodruff,
   "Optimal Sketching for Residual Error Estimation for Matrix and Vector Norms",
   arXiv:2408.08494, https://arxiv.org/abs/2408.08494. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08494.Preliminaries
public import Papers.arxiv_2408_08494.PCPCore
public import Papers.arxiv_2408_08494.CountSketchPCP
public import Papers.arxiv_2408_08494.OSNAPLieb
public import Papers.arxiv_2408_08494.OSNAPMoments
import TauCeti.Analysis.Matrix.FunctionalCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Block-OSNAP Construction, Literal-Sparsity Counterexample, and Bucket MGF Bounds

This module defines the block-OSNAP sketching matrix family `osnapMatrix` / `osnapMeasure`
(`s` independent blocks of `b` buckets, total embedding dimension `m = s * b`, column sparsity `s`),
and establishes:

1. **Case-1 counterexample (`osnap_literal_sparsity_counterexample`)** to the literal
   `δ`-independent sparsity claim `s = O(log(1/ε))` in Lemma 3.5(3) (`main.tex:497`).
2. **Exact bucket variance identity and PSD upper bound** (`bucketVarMat_quadratic_eq`,
   `bucketVarMat_le`).
3. **Single-bucket conditional matrix exponential MGF bound** (`bucket_cond_mgf_le`).

## Main definitions

- `Papers.arxiv_2408_08494.osnapMatrix`: block-OSNAP matrix in `ℝ^{(s * b) × n}`.
- `Papers.arxiv_2408_08494.osnapMeasure`: uniform law of `osnapMatrix s b n`.
- `Papers.arxiv_2408_08494.bucketCenteredMat`: centered outer-product matrix `X_B(σ)`.
- `Papers.arxiv_2408_08494.bucketVarMat`: exact second moment `𝔼_σ[X_B(σ)²]`.

## Main results

- `Papers.arxiv_2408_08494.osnap_literal_sparsity_counterexample`: refutes the literal
  `s = O(log(1/ε))` sparsity claim of Lemma 3.5(3) (`main.tex:497`) on `A = I₂`, `k = 1`.
- `Papers.arxiv_2408_08494.bucketVarMat_le`: deterministic PSD bound `V_B ≤ (tr G + 1) • G`.
- `Papers.arxiv_2408_08494.bucket_cond_mgf_le`: single-bucket conditional matrix MGF bound.
-/

open MeasureTheory ProbabilityTheory Matrix Matrix.OrderedSVD
open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2408_08494

public section

/-! ### Block-OSNAP matrix and measure -/

/-- Block-OSNAP matrix `S ∈ ℝ^{(s * b) × n}` with `s` independent CountSketch blocks of `b`
buckets each, scaled by `1 / √s`. -/
@[expose] noncomputable def osnapMatrix (s b n : ℕ) (ω : Fin s → Fin n → Fin b × Bool) :
    Matrix (Fin (s * b)) (Fin n) ℝ :=
  Matrix.of fun r i ↦
    let p := finProdFinEquiv.symm r
    if (ω p.1 i).1 = p.2 then (Real.sqrt (s : ℝ))⁻¹ * csSign (ω p.1 i).2 else 0

/-- Entrywise formula for `osnapMatrix`. -/
theorem osnapMatrix_apply (s b n : ℕ) (ω : Fin s → Fin n → Fin b × Bool)
    (r : Fin (s * b)) (i : Fin n) :
    osnapMatrix s b n ω r i =
      if (ω (finProdFinEquiv.symm r).1 i).1 = (finProdFinEquiv.symm r).2 then
        (Real.sqrt (s : ℝ))⁻¹ * csSign (ω (finProdFinEquiv.symm r).1 i).2
      else 0 := rfl

/-- Uniform probability distribution of block-OSNAP matrices `osnapMatrix s b n`. -/
@[expose] noncomputable def osnapMeasure (s b n : ℕ) :
    Measure (Matrix (Fin (s * b)) (Fin n) ℝ) :=
  if 0 < b then
    let : MeasurableSpace (Fin s → Fin n → Fin b × Bool) := ⊤
    ((Fintype.card (Fin s → Fin n → Fin b × Bool) : ℝ≥0∞)⁻¹ •
      (Measure.count : Measure (Fin s → Fin n → Fin b × Bool))).map (osnapMatrix s b n)
  else
    Measure.dirac 0

/-- Pushforward characterization of `osnapMeasure` when `0 < b`. -/
theorem osnapMeasure_eq_map {s b n : ℕ} (hb : 0 < b) :
    osnapMeasure s b n =
      let : MeasurableSpace (Fin s → Fin n → Fin b × Bool) := ⊤
      ((Fintype.card (Fin s → Fin n → Fin b × Bool) : ℝ≥0∞)⁻¹ •
        (Measure.count : Measure (Fin s → Fin n → Fin b × Bool))).map (osnapMatrix s b n) := by
  simp [osnapMeasure, hb]

theorem isProbabilityMeasure_osnapMeasure (s b n : ℕ) :
    IsProbabilityMeasure (osnapMeasure s b n) := by
  unfold osnapMeasure
  split_ifs with hb
  · have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
    let : MeasurableSpace (Fin s → Fin n → Fin b × Bool) := ⊤
    have : DiscreteMeasurableSpace (Fin s → Fin n → Fin b × Bool) := ⟨fun _ ↦ trivial⟩
    have hprob : IsProbabilityMeasure
        ((Fintype.card (Fin s → Fin n → Fin b × Bool) : ℝ≥0∞)⁻¹ •
          (Measure.count : Measure (Fin s → Fin n → Fin b × Bool))) := by
      constructor
      rw [smul_apply, smul_eq_mul, ← Finset.coe_univ,
        Measure.count_apply_finset' MeasurableSet.of_discrete, Finset.card_univ]
      exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)
    exact (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr hprob
  · infer_instance

/-- Gram decomposition of a block-OSNAP matrix as the average over its `s` CountSketch blocks. -/
theorem osnapMatrix_transpose_mul_self {s b n : ℕ}
    (ω : Fin s → Fin n → Fin b × Bool) (i j : Fin n) :
    ((osnapMatrix s b n ω)ᵀ * osnapMatrix s b n ω) i j =
      (s : ℝ)⁻¹ * ∑ t : Fin s,
        if (ω t i).1 = (ω t j).1 then csSign (ω t i).2 * csSign (ω t j).2 else 0 := by
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hsq : (Real.sqrt (s : ℝ))⁻¹ * (Real.sqrt (s : ℝ))⁻¹ = (s : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg s)]
  simp only [osnapMatrix, Matrix.transpose_apply, Matrix.of_apply, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single (ω t i).1]
  · simp only [↓reduceIte]
    by_cases hij : (ω t i).1 = (ω t j).1
    · simp only [hij.symm, ↓reduceIte]
      calc (Real.sqrt (s : ℝ))⁻¹ * csSign (ω t i).2 *
              ((Real.sqrt (s : ℝ))⁻¹ * csSign (ω t j).2)
          = ((Real.sqrt (s : ℝ))⁻¹ * (Real.sqrt (s : ℝ))⁻¹) *
              (csSign (ω t i).2 * csSign (ω t j).2) := by ring
        _ = (s : ℝ)⁻¹ * (csSign (ω t i).2 * csSign (ω t j).2) := by rw [hsq]
    · have hji : (ω t j).1 ≠ (ω t i).1 := fun h ↦ hij h.symm
      simp [hij, hji]
  · intro r _ hne
    simp [Ne.symm hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### Case-1 counterexample to literal `δ`-independent sparsity (`main.tex:497`) -/

/-- Exact collision failure lower bound on `A = I₂`, `k = 1`: whenever columns `0` and `1` receive
the exact same bucket and sign in every block `t : Fin s` (probability `(2 b)⁻ˢ`), the block-OSNAP
matrix annihilates `e₀ - e₁` and hence fails `IsColumnPCP 1 ε 0 1` for every `ε < 1`. -/
theorem osnap_collision_fail_prob_ge {s b : ℕ} (_hs : 1 ≤ s) (hb : 1 ≤ b)
    {ε : ℝ} (hε1 : ε < 1) :
    (((2 * b : ℕ) : ℝ) ^ s)⁻¹ ≤
      (osnapMeasure s b 2).real
        { S | ¬ IsColumnPCP (1 : Matrix (Fin 2) (Fin 2) ℝ) ε 0 1 S } := by
  classical
  have hb0 : 0 < b := hb
  let Ω := Fin s → Fin 2 → Fin b × Bool
  have : Nonempty (Fin b) := ⟨⟨0, hb0⟩⟩
  let : MeasurableSpace Ω := ⊤
  have : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  let μ : Measure Ω := (Fintype.card Ω : ℝ≥0∞)⁻¹ • (Measure.count : Measure Ω)
  have hos : osnapMeasure s b 2 = μ.map (osnapMatrix s b 2) := by
    simp only [osnapMeasure, hb0, ↓reduceIte, μ, Ω]
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
  have hP_proj : IsOrthProjRank 1 P := by
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [P]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · have hP_eq : P = Matrix.of (fun _ : Fin 2 ↦ fun _ : Fin 1 ↦ (1 / 2 : ℝ)) *
          Matrix.of (fun _ : Fin 1 ↦ fun _ : Fin 2 ↦ (1 : ℝ)) := by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.mul_apply]
      have hle1 : P.rank ≤ 1 := by
        rw [hP_eq]
        exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_width _).trans (by simp))
      have hne0 : P.rank ≠ 0 := by
        intro h0
        have hbot : LinearMap.range P.mulVecLin = ⊥ :=
          Submodule.finrank_eq_zero.mp h0
        have hmem : P.mulVecLin ![1, 1] ∈ (⊥ : Submodule ℝ (Fin 2 → ℝ)) :=
          hbot ▸ LinearMap.mem_range_self _ _
        have hzero : (P *ᵥ ![1, 1]) 0 = 0 := by
          have := (Submodule.mem_bot ℝ).mp hmem
          exact congrFun this 0
        simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hzero
      omega
  let Coll : Finset Ω := Finset.univ.filter fun ω : Ω ↦ ∀ t : Fin s, ω t 0 = ω t 1
  have hColl_card : Coll.card = (2 * b) ^ s := by
    let e : (Fin s → Fin b × Bool) ≃ { ω : Ω // ω ∈ Coll } :=
      { toFun := fun f ↦ ⟨fun t _ ↦ f t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ rfl⟩⟩
        invFun := fun ω t ↦ ω.1 t 0
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨ω, hω⟩ ↦ by
          apply Subtype.ext
          funext t i
          have h01 := (Finset.mem_filter.mp hω).2 t
          fin_cases i
          · rfl
          · exact h01 }
    have hc := Fintype.card_congr e
    rw [Fintype.card_coe] at hc
    rw [← hc, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_fin, mul_comm]
  have hcard_Ω : Fintype.card Ω = ((2 * b) ^ s) ^ 2 := by
    dsimp [Ω]
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, mul_comm b 2, ← pow_mul, mul_comm 2 s,
      pow_mul]
  have hColl_fail : ∀ ω ∈ Coll,
      ¬ IsColumnPCP (1 : Matrix (Fin 2) (Fin 2) ℝ) ε 0 1 (osnapMatrix s b 2 ω) := by
    intro ω hω hpcp
    have h01 : ∀ t : Fin s, ω t 0 = ω t 1 := (Finset.mem_filter.mp hω).2
    have hcol : ∀ r : Fin (s * b), osnapMatrix s b 2 ω r 0 = osnapMatrix s b 2 ω r 1 := by
      intro r
      simp only [osnapMatrix, Matrix.of_apply, h01]
    have hzero : osnapMatrix s b 2 ω * (1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 - P) = 0 := by
      rw [Matrix.mul_one]
      ext r c
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
        Matrix.zero_apply, hcol r]
      fin_cases c <;> simp [P] <;> ring
    have h1P_norm :
        open scoped Matrix.Norms.Frobenius in
        ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 - P)‖ ^ 2 = 1 := by
      open scoped Matrix.Norms.Frobenius in
      rw [Matrix.one_mul, Matrix.frobenius_norm_def]
      have hsum : ∑ i : Fin 2, ∑ j : Fin 2,
          ‖(1 - P : Matrix (Fin 2) (Fin 2) ℝ) i j‖ ^ (2 : ℝ) = 1 := by
        simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply, P, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Real.norm_eq_abs, Real.rpow_two, sq_abs]
        norm_num
      rw [hsum, Real.one_rpow, one_pow]
    have hlo := (hpcp P hP_proj).1
    open scoped Matrix.Norms.Frobenius in
    rw [hzero, norm_zero, zero_pow two_ne_zero, add_zero, h1P_norm, mul_one] at hlo
    linarith
  have hmeas_E : MeasurableSet (osnapMatrix s b 2 '' (Coll : Set Ω)) :=
    (Set.toFinite _).measurableSet
  have hsub : osnapMatrix s b 2 '' (Coll : Set Ω) ⊆
      { S | ¬ IsColumnPCP (1 : Matrix (Fin 2) (Fin 2) ℝ) ε 0 1 S } := by
    rintro S ⟨ω, hω, rfl⟩
    exact hColl_fail ω hω
  have hpre : (Coll : Set Ω) ⊆ osnapMatrix s b 2 ⁻¹' (osnapMatrix s b 2 '' (Coll : Set Ω)) :=
    Set.subset_preimage_image _ _
  have hprob_le : (Fintype.card Ω : ℝ≥0∞)⁻¹ * (Coll.card : ℝ≥0∞) ≤
      (osnapMeasure s b 2) { S | ¬ IsColumnPCP (1 : Matrix (Fin 2) (Fin 2) ℝ) ε 0 1 S } := by
    rw [hos]
    calc (Fintype.card Ω : ℝ≥0∞)⁻¹ * (Coll.card : ℝ≥0∞)
        = μ (Coll : Set Ω) := by
          rw [smul_apply, smul_eq_mul, Measure.count_apply_finset' MeasurableSet.of_discrete]
      _ ≤ μ (osnapMatrix s b 2 ⁻¹' (osnapMatrix s b 2 '' (Coll : Set Ω))) := measure_mono hpre
      _ = (μ.map (osnapMatrix s b 2)) (osnapMatrix s b 2 '' (Coll : Set Ω)) :=
          (Measure.map_apply (measurable_of_finite _) hmeas_E).symm
      _ ≤ (μ.map (osnapMatrix s b 2))
            { S | ¬ IsColumnPCP (1 : Matrix (Fin 2) (Fin 2) ℝ) ε 0 1 S } := measure_mono hsub
  have : IsProbabilityMeasure (osnapMeasure s b 2) := isProbabilityMeasure_osnapMeasure s b 2
  have hreal := ENNReal.toReal_mono (measure_ne_top (osnapMeasure s b 2) _) hprob_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    hColl_card, hcard_Ω] at hreal
  have hpos : (0 : ℝ) < (((2 * b : ℕ) : ℝ) ^ s) := by positivity
  have hsimp : ((((2 * b) ^ s) ^ 2 : ℕ) : ℝ)⁻¹ * (((2 * b) ^ s : ℕ) : ℝ) =
      (((2 * b : ℕ) : ℝ) ^ s)⁻¹ := by
    push_cast
    field_simp [hpos.ne']
  rw [hsimp] at hreal
  exact hreal

/-- **Case-1 counterexample (`main.tex:497`)**: for every choice of constants `C_s, C_m > 0`, at
`ε = 1 / 4`, `k = 1`, `A = I₂`, there exists `δ ∈ (0, 1 / 2]` such that no block-OSNAP with
`s ≤ C_s * log(1 / ε)` and `s * b ≤ C_m * log(1 / δ) / ε²` achieves `(1 - δ)` PCP success. -/
theorem osnap_literal_sparsity_counterexample (C_s C_m : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ {s b : ℕ}, 1 ≤ s → 1 ≤ b →
        (s : ℝ) ≤ C_s * Real.log (1 / (1 / 4 : ℝ)) →
        ((s * b : ℕ) : ℝ) ≤ C_m * (1 * Real.log (1 / δ)) / (1 / 4 : ℝ) ^ 2 →
        (osnapMeasure s b 2).real
          { S | IsColumnPCP (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 4) 0 1 S } < 1 - δ := by
  let S_max : ℕ := ⌈C_s * Real.log 4⌉₊ + 1
  let A_c : ℝ := max 1 (32 * C_m)
  have hA_ge1 : 1 ≤ A_c := le_max_left _ _
  have hA_pos : 0 < A_c := by positivity
  let M : ℕ := S_max + 1
  let B : ℝ := 2 * (M.factorial : ℝ) * A_c ^ S_max + 2
  let t : ℝ := max 2 B
  have ht_ge2 : 2 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := by linarith
  have hB_le_t : B ≤ t := le_max_right _ _
  let δ : ℝ := Real.exp (-t)
  have hδ0 : 0 < δ := Real.exp_pos (-t)
  have hδ1 : δ ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    dsimp [δ]
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos t) (by norm_num)]
    linarith
  refine ⟨δ, hδ0, hδ1, ?_⟩
  intro s b hs hb hs_le hsb_le
  have hb0 : 0 < b := hb
  have hlog4 : (1 / (1 / 4 : ℝ)) = 4 := by norm_num
  rw [hlog4] at hs_le
  have hs_le_S : s ≤ S_max := by
    have h1 : (s : ℝ) < (⌈C_s * Real.log 4⌉₊ + 1 : ℕ) := by
      push_cast
      linarith [Nat.le_ceil (C_s * Real.log 4)]
    have h2 : s < ⌈C_s * Real.log 4⌉₊ + 1 := by exact_mod_cast h1
    omega
  have hlogδ : Real.log (1 / δ) = t := by
    simp [δ, Real.exp_neg]
  rw [hlogδ] at hsb_le
  have hb_le : (b : ℝ) ≤ 16 * C_m * t := by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have h1 : (b : ℝ) ≤ ((s * b : ℕ) : ℝ) := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) b]
    have h2 : C_m * (1 * t) / (1 / 4 : ℝ) ^ 2 = 16 * C_m * t := by ring
    linarith
  have h2b_le : (2 * (b : ℝ)) ≤ A_c * t := by
    have h32 : 32 * C_m ≤ A_c := le_max_right _ _
    have := mul_le_mul_of_nonneg_right h32 ht_pos.le
    linarith
  have hpow_lt : ((2 * b : ℕ) : ℝ) ^ s < Real.exp t := by
    have h1 : ((2 * b : ℕ) : ℝ) ^ s ≤ (A_c * t) ^ s := by
      push_cast
      exact pow_le_pow_left₀ (by positivity) h2b_le s
    have hAt_ge1 : 1 ≤ A_c * t := by nlinarith
    have h2 : (A_c * t) ^ s ≤ (A_c * t) ^ S_max := pow_le_pow_right₀ hAt_ge1 hs_le_S
    have h3 : t ^ M / (M.factorial : ℝ) ≤ Real.exp t := Real.pow_div_factorial_le_exp t ht_pos.le M
    have hM_fac_pos : (0 : ℝ) < (M.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos M)
    have h4 : (A_c * t) ^ S_max < t ^ M / (M.factorial : ℝ) := by
      rw [lt_div_iff₀ hM_fac_pos, mul_pow]
      have htM : t ^ M = t * t ^ S_max := by simp [M, pow_succ']
      rw [htM]
      have hcoeff : A_c ^ S_max * (M.factorial : ℝ) < t := by
        have hposA : 0 < A_c ^ S_max := pow_pos hA_pos S_max
        dsimp [B] at hB_le_t
        nlinarith
      have hts_pos : 0 < t ^ S_max := pow_pos ht_pos S_max
      have := mul_lt_mul_of_pos_right hcoeff hts_pos
      linarith
    exact (h1.trans h2).trans_lt (h4.trans_le h3)
  have hδ_lt_inv : δ < (((2 * b : ℕ) : ℝ) ^ s)⁻¹ := by
    dsimp [δ]
    rw [Real.exp_neg]
    exact inv_strictAnti₀ (by positivity) hpow_lt
  have hfail := osnap_collision_fail_prob_ge hs hb (ε := 1 / 4) (by norm_num)
  have : IsProbabilityMeasure (osnapMeasure s b 2) := isProbabilityMeasure_osnapMeasure s b 2
  let E : Set (Matrix (Fin (s * b)) (Fin 2) ℝ) :=
    { S | IsColumnPCP (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 4) 0 1 S }
  have hcompl : (osnapMeasure s b 2).real E + (osnapMeasure s b 2).real Eᶜ ≤ 1 := by
    have hunion : (osnapMeasure s b 2).real E + (osnapMeasure s b 2).real Eᶜ =
        (osnapMeasure s b 2).real Set.univ := by
      let Ω := Fin s → Fin 2 → Fin b × Bool
      have : Nonempty (Fin b) := ⟨⟨0, hb0⟩⟩
      let : MeasurableSpace Ω := ⊤
      have : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
      let μ : Measure Ω := (Fintype.card Ω : ℝ≥0∞)⁻¹ • (Measure.count : Measure Ω)
      have hos : osnapMeasure s b 2 = μ.map (osnapMatrix s b 2) := by
        simp only [osnapMeasure, hb0, ↓reduceIte, μ, Ω]
      have hE_meas : ∀ A : Set (Matrix (Fin (s * b)) (Fin 2) ℝ),
          (μ.map (osnapMatrix s b 2)) A = μ (osnapMatrix s b 2 ⁻¹' A) := by
        intro A
        let tA := (Set.range (osnapMatrix s b 2))ᶜ ∪
          (osnapMatrix s b 2 '' (osnapMatrix s b 2 ⁻¹' A))
        have htA : MeasurableSet tA :=
          (Set.toFinite _).measurableSet.compl.union (Set.toFinite _).measurableSet
        have hAt : A ⊆ tA := fun y hy ↦ by
          by_cases hr : y ∈ Set.range (osnapMatrix s b 2)
          · obtain ⟨ω, rfl⟩ := hr; exact Or.inr ⟨ω, hy, rfl⟩
          · exact Or.inl hr
        have hpre : osnapMatrix s b 2 ⁻¹' tA = osnapMatrix s b 2 ⁻¹' A := by
          ext ω; simp only [Set.mem_preimage, tA, Set.mem_union, Set.mem_compl_iff, Set.mem_range,
            Set.mem_image]
          constructor
          · rintro (h | ⟨ω', hω', hEq⟩)
            · exact (h ⟨ω, rfl⟩).elim
            · rwa [← hEq]
          · intro h; exact Or.inr ⟨ω, h, rfl⟩
        refine le_antisymm ?_ ?_
        · calc (μ.map (osnapMatrix s b 2)) A
              ≤ (μ.map (osnapMatrix s b 2)) tA := measure_mono hAt
            _ = μ (osnapMatrix s b 2 ⁻¹' tA) := Measure.map_apply (measurable_of_finite _) htA
            _ = μ (osnapMatrix s b 2 ⁻¹' A) := by rw [hpre]
        · exact Measure.le_map_apply (measurable_of_finite _).aemeasurable A
      rw [hos, Measure.real, Measure.real, Measure.real, hE_meas E, hE_meas Eᶜ, hE_meas Set.univ,
        Set.preimage_compl, Set.preimage_univ]
      have hadd := measure_add_measure_compl (μ := μ)
        (s := osnapMatrix s b 2 ⁻¹' E) MeasurableSet.of_discrete
      have hμ_prob : IsProbabilityMeasure μ := by
        constructor
        rw [smul_apply, smul_eq_mul, ← Finset.coe_univ,
          Measure.count_apply_finset' MeasurableSet.of_discrete, Finset.card_univ]
        exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)
      rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), hadd]
    rw [hunion, probReal_univ]
  have hEc : Eᶜ = { S : Matrix (Fin (s * b)) (Fin 2) ℝ |
      ¬ IsColumnPCP (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 4) 0 1 S } := rfl
  rw [hEc] at hcompl
  linarith

/-! ### Single-bucket centered matrix, exact variance bound, and conditional MGF -/

private lemma posSemidef_transpose_mul_self_core {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ) :
    (Bᵀ * B).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self B

private lemma exp_sub_one_sub_le_half_sq_mul_exp_abs (x : ℝ) :
    Real.exp x - 1 - x ≤ x ^ 2 / 2 * Real.exp |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have hderiv : ∀ y ∈ Set.Ici (0 : ℝ),
        0 ≤ deriv (fun t ↦ t ^ 2 / 2 * Real.exp t - (Real.exp t - 1 - t)) y := by
      intro y _
      have hd : HasDerivAt (fun t ↦ t ^ 2 / 2 * Real.exp t - (Real.exp t - 1 - t))
          ((y + y ^ 2 / 2 - 1) * Real.exp y + 1) y := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) y y := by
          simpa using ((hasDerivAt_pow 2 y).div_const 2)
        have h2 := h1.fun_mul (Real.hasDerivAt_exp y)
        have h3 := ((Real.hasDerivAt_exp y).sub_const 1).fun_sub (hasDerivAt_id' y)
        have hsub := h2.fun_sub h3
        convert hsub using 1
        ring
      rw [hd.deriv]
      have hneg := Real.add_one_le_exp (-y)
      have hmul := mul_le_mul_of_nonneg_left hneg (Real.exp_pos y).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      have hy2 : 0 ≤ y ^ 2 / 2 * Real.exp y := by positivity
      nlinarith
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) (by fun_prop)
      (fun y _ ↦ (by fun_prop : DifferentiableAt ℝ _ y).differentiableWithinAt)
      (fun y hy ↦ hderiv y (interior_subset hy))
    have h0 := hm (Set.self_mem_Ici (a := (0 : ℝ))) hx hx
    simp only [zero_pow two_ne_zero, zero_div, Real.exp_zero, zero_mul, sub_self] at h0
    linarith
  · set y := -x
    have hy : 0 < y := neg_pos.mpr hx
    rw [abs_of_neg hx]
    have h1 : Real.exp (-y) - 1 + y ≤ y ^ 2 / 2 := by
      have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
          0 ≤ deriv (fun t ↦ t ^ 2 / 2 - (Real.exp (-t) - 1 + t)) u := by
        intro u _
        have hd : HasDerivAt (fun t ↦ t ^ 2 / 2 - (Real.exp (-t) - 1 + t))
            (u + Real.exp (-u) - 1) u := by
          have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) u u := by
            simpa using ((hasDerivAt_pow 2 u).div_const 2)
          have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
            simpa [Function.comp_def] using (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
          have h3 := (h2.sub_const 1).fun_add (hasDerivAt_id' u)
          have hsub := h1.fun_sub h3
          convert hsub using 1
          ring
        rw [hd.deriv]
        linarith [Real.add_one_le_exp (-u)]
      have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) (by fun_prop)
        (fun u _ ↦ (by fun_prop : DifferentiableAt ℝ _ u).differentiableWithinAt)
        (fun u hu ↦ hderiv u (interior_subset hu))
      have h0 := hm (Set.self_mem_Ici (a := (0 : ℝ))) hy.le hy.le
      simp only [zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero, sub_self, add_zero] at h0
      linarith
    have he1 : 1 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    have hmul := mul_le_mul_of_nonneg_left he1 (show 0 ≤ y ^ 2 / 2 by positivity)
    have hx1 : Real.exp x = Real.exp (-y) := by congr 1; linarith
    have hx2 : Real.exp (-x) = Real.exp y := rfl
    have hx3 : x ^ 2 = y ^ 2 := by dsimp [y]; ring
    rw [hx1, hx2, hx3]
    linarith

/-- Bucket matrix `X_B(σ) = (Bᵀ σ)(Bᵀ σ)ᵀ - Bᵀ B` for a single bucket's row submatrix `B`. -/
@[expose] noncomputable def bucketCenteredMat {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ)
    (σ : Fin m → Bool) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r c ↦
    (∑ i : Fin m, csSign (σ i) * B i r) * (∑ j : Fin m, csSign (σ j) * B j c) - (Bᵀ * B) r c

/-- Entrywise formula for `bucketCenteredMat`. -/
theorem bucketCenteredMat_apply {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ)
    (σ : Fin m → Bool) (r c : Fin d) :
    bucketCenteredMat B σ r c =
      (∑ i : Fin m, csSign (σ i) * B i r) * (∑ j : Fin m, csSign (σ j) * B j c) -
        (Bᵀ * B) r c := rfl

/-- Exact second moment `V_B = 𝔼_σ[X_B(σ)²]` of a single bucket's centered matrix. -/
@[expose] noncomputable def bucketVarMat {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((2 : ℝ) ^ m)⁻¹ • ∑ σ : Fin m → Bool, bucketCenteredMat B σ * bucketCenteredMat B σ

theorem bucketCenteredMat_isHermitian {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ)
    (σ : Fin m → Bool) : (bucketCenteredMat B σ).IsHermitian := by
  ext r c
  simp only [Matrix.conjTranspose_apply, star_trivial, bucketCenteredMat, Matrix.of_apply,
    Matrix.mul_apply, Matrix.transpose_apply]
  rw [mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma dotProduct_mul_self_of_isHermitian {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (v : Fin d → ℝ) :
    v ⬝ᵥ (M * M) *ᵥ v = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
  have hMt : Mᵀ = M := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM.eq
  calc v ⬝ᵥ (M * M) *ᵥ v = v ⬝ᵥ Mᵀ *ᵥ (M *ᵥ v) := by rw [Matrix.mulVec_mulVec, hMt]
    _ = (v ᵥ* Mᵀ) ⬝ᵥ (M *ᵥ v) := Matrix.dotProduct_mulVec v Mᵀ (M *ᵥ v)
    _ = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by rw [Matrix.vecMul_transpose]

private lemma dotProduct_transpose_mul_self {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ)
    (v : Fin d → ℝ) : v ⬝ᵥ (Bᵀ * B) *ᵥ v = (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
  calc v ⬝ᵥ (Bᵀ * B) *ᵥ v = v ⬝ᵥ Bᵀ *ᵥ (B *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = (v ᵥ* Bᵀ) ⬝ᵥ (B *ᵥ v) := Matrix.dotProduct_mulVec v Bᵀ (B *ᵥ v)
    _ = (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by rw [Matrix.vecMul_transpose]

theorem bucketVarMat_posSemidef {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ) :
    (bucketVarMat B).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v ↦ ?_⟩
  · unfold bucketVarMat
    have hsum : ∀ s : Finset (Fin m → Bool),
        (∑ σ ∈ s, bucketCenteredMat B σ * bucketCenteredMat B σ).IsHermitian := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have hH := bucketCenteredMat_isHermitian B a
        have hsq : (bucketCenteredMat B a * bucketCenteredMat B a).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hH.eq]
        exact hsq.add ih
    exact (hsum Finset.univ).smul (IsSelfAdjoint.all _)
  · unfold bucketVarMat
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum,
      star_trivial]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ ↦ ?_)
    rw [dotProduct_mul_self_of_isHermitian (bucketCenteredMat_isHermitian B σ) v]
    exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_bucketVarMat_mulVec {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ)
    (v : Fin d → ℝ) :
    v ⬝ᵥ bucketVarMat B *ᵥ v =
      ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, ∑ r : Fin d, (bucketCenteredMat B σ *ᵥ v) r ^ 2 := by
  unfold bucketVarMat
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [dotProduct_mul_self_of_isHermitian (bucketCenteredMat_isHermitian B σ) v]
  simp [dotProduct, sq]

private lemma bucketCenteredMat_mulVec {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ)
    (v : Fin d → ℝ) (σ : Fin m → Bool) (r : Fin d) :
    (bucketCenteredMat B σ *ᵥ v) r =
      ∑ i : Fin m, ∑ j : Fin m,
        if i = j then 0 else B i r * (∑ c : Fin d, B j c * v c) * csSign (σ i) * csSign (σ j) := by
  have hsplit : (bucketCenteredMat B σ *ᵥ v) r =
      (∑ x : Fin d, (∑ i : Fin m, csSign (σ i) * B i r) *
        (∑ j : Fin m, csSign (σ j) * B j x) * v x) -
      ∑ x : Fin d, (∑ i : Fin m, B i r * B i x) * v x := by
    simp only [Matrix.mulVec, dotProduct, bucketCenteredMat, Matrix.of_apply, Matrix.mul_apply,
      Matrix.transpose_apply, sub_mul, Finset.sum_sub_distrib]
  have h1 : (∑ x : Fin d, (∑ i : Fin m, csSign (σ i) * B i r) *
        (∑ j : Fin m, csSign (σ j) * B j x) * v x) =
      ∑ i : Fin m, ∑ j : Fin m,
        B i r * (∑ c : Fin d, B j c * v c) * csSign (σ i) * csSign (σ j) := by
    calc (∑ x : Fin d, (∑ i : Fin m, csSign (σ i) * B i r) *
            (∑ j : Fin m, csSign (σ j) * B j x) * v x)
        = ∑ x : Fin d, ∑ i : Fin m, ∑ j : Fin m,
            csSign (σ i) * B i r * (csSign (σ j) * B j x) * v x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ i : Fin m, ∑ x : Fin d, ∑ j : Fin m,
            csSign (σ i) * B i r * (csSign (σ j) * B j x) * v x := Finset.sum_comm
      _ = ∑ i : Fin m, ∑ j : Fin m, ∑ c : Fin d,
            csSign (σ i) * B i r * (csSign (σ j) * B j c) * v c :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin m, ∑ j : Fin m,
            B i r * (∑ c : Fin d, B j c * v c) * csSign (σ i) * csSign (σ j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ ↦ by ring
  have h2 : (∑ x : Fin d, (∑ i : Fin m, B i r * B i x) * v x) =
      ∑ i : Fin m, ∑ j : Fin m,
        if i = j then B i r * (∑ c : Fin d, B j c * v c) * csSign (σ i) * csSign (σ j)
        else 0 := by
    calc (∑ x : Fin d, (∑ i : Fin m, B i r * B i x) * v x)
        = ∑ x : Fin d, ∑ i : Fin m, B i r * B i x * v x :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
      _ = ∑ i : Fin m, ∑ x : Fin d, B i r * B i x * v x := Finset.sum_comm
      _ = ∑ i : Fin m, B i r * (∑ c : Fin d, B i c * v c) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ by ring
      _ = ∑ i : Fin m, ∑ j : Fin m,
            if i = j then B i r * (∑ c : Fin d, B j c * v c) * csSign (σ i) * csSign (σ j)
            else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_ite_eq Finset.univ i]
          have hsq : csSign (σ i) * csSign (σ i) = 1 := csSign_mul_self (σ i)
          simp only [Finset.mem_univ, ↓reduceIte]
          calc B i r * ∑ c : Fin d, B i c * v c
              = B i r * (∑ c : Fin d, B i c * v c) * (csSign (σ i) * csSign (σ i)) := by
                rw [hsq, mul_one]
            _ = B i r * (∑ c : Fin d, B i c * v c) * csSign (σ i) * csSign (σ i) := by ring
  rw [hsplit, h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring

private lemma rademacher_avg_offdiag {m : ℕ} (f : Fin m → Fin m → ℝ) :
    ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
        ∑ i : Fin m, ∑ j : Fin m, (if i = j then 0 else f i j * csSign (σ i) * csSign (σ j)) =
      0 := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    have hflip : ∑ σ : Fin m → Bool, f i j * csSign (σ i) * csSign (σ j) =
        -(∑ σ : Fin m → Bool, f i j * csSign (σ i) * csSign (σ j)) := by
      let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
        { toFun := fun σ k ↦ if k = i then !σ i else σ k
          invFun := fun σ k ↦ if k = i then !σ i else σ k
          left_inv := fun σ ↦ by ext k; by_cases h : k = i <;> simp [h]
          right_inv := fun σ ↦ by ext k; by_cases h : k = i <;> simp [h] }
      conv_lhs =>
        rw [Fintype.sum_equiv flip _ (fun σ ↦ -(f i j * csSign (σ i) * csSign (σ j))) (fun σ ↦ by
          have hj : j ≠ i := fun h ↦ hij h.symm
          have hnot : csSign (!σ i) = -csSign (σ i) := csSign_not (σ i)
          dsimp only [flip, Equiv.coe_fn_mk]
          simp only [↓reduceIte, hj, hnot]
          ring)]
      rw [Finset.sum_neg_distrib]
    have h0 : ∑ σ : Fin m → Bool, f i j * csSign (σ i) * csSign (σ j) = 0 := by linarith
    rw [h0, mul_zero]

/-- Explicit quadratic-form identity for a single bucket's variance matrix `V_B = 𝔼_σ[X_B(σ)²]`,
exhibiting exact diagonal cancellation (`i = j` terms vanish). -/
theorem bucketVarMat_quadratic_eq {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ) (v : Fin d → ℝ) :
    v ⬝ᵥ bucketVarMat B *ᵥ v =
      ∑ i : Fin m, ∑ j : Fin m,
        if i = j then 0
        else (∑ r : Fin d, B j r ^ 2) * (∑ c : Fin d, B i c * v c) ^ 2 +
          (∑ r : Fin d, B i r * B j r) * (∑ c : Fin d, B i c * v c) *
            (∑ c : Fin d, B j c * v c) := by
  rw [dotProduct_bucketVarMat_mulVec]
  let a : Fin m → ℝ := fun i ↦ ∑ c : Fin d, B i c * v c
  have hpair_avg : ∀ (i₁ j₁ i₂ j₂ : Fin m), i₁ ≠ j₁ → i₂ ≠ j₂ →
      ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
          csSign (σ i₁) * csSign (σ j₁) * csSign (σ i₂) * csSign (σ j₂) =
        if (i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂) then 1 else 0 := by
    intro i₁ j₁ i₂ j₂ h1 h2
    by_cases hmatch : (i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂)
    · simp only [hmatch, ↓reduceIte]
      have hterm : ∀ σ : Fin m → Bool,
          csSign (σ i₁) * csSign (σ j₁) * csSign (σ i₂) * csSign (σ j₂) = 1 := by
        intro σ
        have hsq : ∀ b : Bool, csSign b * csSign b = 1 := csSign_mul_self
        rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · calc csSign (σ i₁) * csSign (σ j₁) * csSign (σ i₁) * csSign (σ j₁)
              = (csSign (σ i₁) * csSign (σ i₁)) * (csSign (σ j₁) * csSign (σ j₁)) := by ring
            _ = 1 := by rw [hsq, hsq, mul_one]
        · calc csSign (σ i₁) * csSign (σ j₁) * csSign (σ j₁) * csSign (σ i₁)
              = (csSign (σ i₁) * csSign (σ i₁)) * (csSign (σ j₁) * csSign (σ j₁)) := by ring
            _ = 1 := by rw [hsq, hsq, mul_one]
      simp_rw [hterm]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
        inv_mul_cancel₀ (pow_ne_zero m (two_ne_zero : (2 : ℝ) ≠ 0))]
    · simp only [hmatch, ↓reduceIte]
      have hodd : ∃ k : Fin m, (k = i₁ ∧ k ≠ j₁ ∧ k ≠ i₂ ∧ k ≠ j₂) ∨
          (k = j₁ ∧ k ≠ i₁ ∧ k ≠ i₂ ∧ k ≠ j₂) ∨
          (k = i₂ ∧ k ≠ i₁ ∧ k ≠ j₁ ∧ k ≠ j₂) ∨
          (k = j₂ ∧ k ≠ i₁ ∧ k ≠ j₁ ∧ k ≠ i₂) := by
        by_cases hi12 : i₁ = i₂
        · refine ⟨j₁, Or.inr (Or.inl ⟨rfl, h1.symm, ?_, ?_⟩)⟩
          · exact fun h ↦ h1 (hi12.trans h.symm)
          · exact fun h ↦ hmatch (Or.inl ⟨hi12, h⟩)
        · by_cases hi1j2 : i₁ = j₂
          · refine ⟨j₁, Or.inr (Or.inl ⟨rfl, h1.symm, ?_, ?_⟩)⟩
            · exact fun h ↦ hmatch (Or.inr ⟨hi1j2, h⟩)
            · exact fun h ↦ h1 (hi1j2.trans h.symm)
          · exact ⟨i₁, Or.inl ⟨rfl, h1, hi12, hi1j2⟩⟩
      obtain ⟨k, hk⟩ := hodd
      let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
        { toFun := fun σ x ↦ if x = k then !σ k else σ x
          invFun := fun σ x ↦ if x = k then !σ k else σ x
          left_inv := fun σ ↦ by ext x; by_cases h : x = k <;> simp [h]
          right_inv := fun σ ↦ by ext x; by_cases h : x = k <;> simp [h] }
      have hneg : ∑ σ : Fin m → Bool,
            csSign (σ i₁) * csSign (σ j₁) * csSign (σ i₂) * csSign (σ j₂) =
          -(∑ σ : Fin m → Bool,
            csSign (σ i₁) * csSign (σ j₁) * csSign (σ i₂) * csSign (σ j₂)) := by
        conv_lhs =>
          rw [Fintype.sum_equiv flip _
            (fun σ ↦ -(csSign (σ i₁) * csSign (σ j₁) * csSign (σ i₂) * csSign (σ j₂)))
            (fun σ ↦ by
              have hnot : csSign (!σ k) = -csSign (σ k) := csSign_not (σ k)
              dsimp only [flip, Equiv.coe_fn_mk]
              rcases hk with ⟨rfl, hA, hB, hC⟩ | ⟨rfl, hA, hB, hC⟩ | ⟨rfl, hA, hB, hC⟩ |
                  ⟨rfl, hA, hB, hC⟩
              · simp only [↓reduceIte, hA.symm, hB.symm, hC.symm, hnot]; ring
              · simp only [↓reduceIte, hA.symm, hB.symm, hC.symm, hnot]; ring
              · simp only [↓reduceIte, hA.symm, hB.symm, hC.symm, hnot]; ring
              · simp only [↓reduceIte, hA.symm, hB.symm, hC.symm, hnot]; ring)]
        rw [Finset.sum_neg_distrib]
      have h0 : ∑ σ : Fin m → Bool,
          csSign (σ i₁) * csSign (σ j₁) * csSign (σ i₂) * csSign (σ j₂) = 0 := by linarith
      rw [h0, mul_zero]
  simp_rw [bucketCenteredMat_mulVec]
  have hswap : ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, ∑ r : Fin d,
        (∑ i : Fin m, ∑ j : Fin m,
          if i = j then 0 else B i r * a j * csSign (σ i) * csSign (σ j)) ^ 2 =
      ∑ r : Fin d, ∑ i₁ : Fin m, ∑ j₁ : Fin m, ∑ i₂ : Fin m, ∑ j₂ : Fin m,
        (if i₁ = j₁ ∨ i₂ = j₂ then 0
         else B i₁ r * a j₁ * B i₂ r * a j₂ *
           (((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
             csSign (σ i₁) * csSign (σ j₁) * csSign (σ i₂) * csSign (σ j₂))) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hexp_sq : ∀ σ : Fin m → Bool,
        (∑ i : Fin m, ∑ j : Fin m,
          if i = j then 0 else B i r * a j * csSign (σ i) * csSign (σ j)) ^ 2 =
        ∑ i₁ : Fin m, ∑ j₁ : Fin m, ∑ i₂ : Fin m, ∑ j₂ : Fin m,
          if i₁ = j₁ ∨ i₂ = j₂ then 0
          else B i₁ r * a j₁ * B i₂ r * a j₂ *
            (csSign (σ i₁) * csSign (σ j₁) * csSign (σ i₂) * csSign (σ j₂)) := by
      intro σ
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]; ring
    simp_rw [hexp_sq]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    by_cases h12 : i₁ = j₁ ∨ i₂ = j₂
    · simp [h12]
    · simp only [h12, ↓reduceIte, ← Finset.mul_sum]; ring
  rw [hswap]
  have hcollapse : ∀ (r : Fin d) (i₁ j₁ : Fin m),
      ∑ i₂ : Fin m, ∑ j₂ : Fin m,
        (if i₁ = j₁ ∨ i₂ = j₂ then 0
         else B i₁ r * a j₁ * B i₂ r * a j₂ *
           (((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
             csSign (σ i₁) * csSign (σ j₁) * csSign (σ i₂) * csSign (σ j₂))) =
      if i₁ = j₁ then 0
      else B i₁ r ^ 2 * a j₁ ^ 2 + B i₁ r * B j₁ r * a i₁ * a j₁ := by
    intro r i₁ j₁
    by_cases h1 : i₁ = j₁
    · simp [h1]
    · simp only [h1, false_or, ↓reduceIte]
      have hterm : ∀ i₂ j₂ : Fin m,
          (if i₂ = j₂ then (0 : ℝ)
           else B i₁ r * a j₁ * B i₂ r * a j₂ *
             (((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
               csSign (σ i₁) * csSign (σ j₁) * csSign (σ i₂) * csSign (σ j₂))) =
          (if i₁ = i₂ ∧ j₁ = j₂ then B i₁ r ^ 2 * a j₁ ^ 2 else 0) +
            (if i₁ = j₂ ∧ j₁ = i₂ then B i₁ r * B j₁ r * a i₁ * a j₁ else 0) := by
        intro i₂ j₂
        by_cases h2 : i₂ = j₂
        · subst h2
          have hA : ¬ (i₁ = i₂ ∧ j₁ = i₂) := fun ⟨ha, hb⟩ ↦ h1 (ha.trans hb.symm)
          simp [hA]
        · simp only [h2, ↓reduceIte, hpair_avg i₁ j₁ i₂ j₂ h1 h2]
          by_cases hA : i₁ = i₂ ∧ j₁ = j₂
          · rcases hA with ⟨rfl, rfl⟩
            have hB : ¬ (i₁ = j₁ ∧ j₁ = i₁) := fun ⟨h, _⟩ ↦ h1 h
            simp only [and_self, true_or, ↓reduceIte, hB, mul_one, add_zero]; ring
          · by_cases hB : i₁ = j₂ ∧ j₁ = i₂
            · rcases hB with ⟨rfl, rfl⟩
              have hA' : ¬ (i₁ = j₁ ∧ j₁ = i₁) := fun ⟨h, _⟩ ↦ h1 h
              simp only [hA', and_self, or_true, ↓reduceIte, mul_one, zero_add]; ring
            · simp [hA, hB]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hs1 : ∑ i₂ : Fin m, ∑ j₂ : Fin m,
          (if i₁ = i₂ ∧ j₁ = j₂ then B i₁ r ^ 2 * a j₁ ^ 2 else 0) = B i₁ r ^ 2 * a j₁ ^ 2 := by
        rw [Finset.sum_eq_single i₁]
        · rw [Finset.sum_eq_single j₁]
          · simp
          · intro x _ hx; simp [Ne.symm hx]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hs2 : ∑ i₂ : Fin m, ∑ j₂ : Fin m,
          (if i₁ = j₂ ∧ j₁ = i₂ then B i₁ r * B j₁ r * a i₁ * a j₁ else 0) =
            B i₁ r * B j₁ r * a i₁ * a j₁ := by
        rw [Finset.sum_eq_single j₁]
        · rw [Finset.sum_eq_single i₁]
          · simp
          · intro x _ hx; simp [Ne.symm hx]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hs1, hs2]
  simp_rw [hcollapse]
  rw [Finset.sum_comm]
  have hinner : ∀ i₁ : Fin m,
      ∑ r : Fin d, ∑ j₁ : Fin m,
        (if i₁ = j₁ then (0 : ℝ) else B i₁ r ^ 2 * a j₁ ^ 2 + B i₁ r * B j₁ r * a i₁ * a j₁) =
      ∑ j₁ : Fin m, if i₁ = j₁ then 0
        else (∑ r : Fin d, B i₁ r ^ 2) * a j₁ ^ 2 +
          (∑ r : Fin d, B i₁ r * B j₁ r) * a i₁ * a j₁ := by
    intro i₁
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    by_cases h : i₁ = j₁
    · simp [h]
    · simp only [h, ↓reduceIte, Finset.sum_add_distrib, ← Finset.sum_mul]
  simp_rw [hinner]
  have hsplit_sum :
      (∑ i : Fin m, ∑ j : Fin m, if i = j then (0 : ℝ)
        else (∑ r : Fin d, B i r ^ 2) * a j ^ 2 +
          (∑ r : Fin d, B i r * B j r) * a i * a j) =
      (∑ i : Fin m, ∑ j : Fin m, if i = j then (0 : ℝ) else (∑ r : Fin d, B i r ^ 2) * a j ^ 2) +
        (∑ i : Fin m, ∑ j : Fin m, if i = j then (0 : ℝ)
          else (∑ r : Fin d, B i r * B j r) * a i * a j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have hsplit_rhs :
      (∑ i : Fin m, ∑ j : Fin m, if i = j then (0 : ℝ)
        else (∑ r : Fin d, B j r ^ 2) * a i ^ 2 +
          (∑ r : Fin d, B i r * B j r) * a i * a j) =
      (∑ i : Fin m, ∑ j : Fin m, if i = j then (0 : ℝ) else (∑ r : Fin d, B j r ^ 2) * a i ^ 2) +
        (∑ i : Fin m, ∑ j : Fin m, if i = j then (0 : ℝ)
          else (∑ r : Fin d, B i r * B j r) * a i * a j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hsplit_sum, hsplit_rhs]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Deterministic PSD upper bound on a single bucket's variance matrix:
if `Bᵀ * B ≤ 1`, then `V_B ≤ (tr(Bᵀ B) + 1) • (Bᵀ B)`. -/
theorem bucketVarMat_le {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ)
    (hB1 : (1 - Bᵀ * B).PosSemidef) :
    (((Bᵀ * B).trace + 1) • (Bᵀ * B) - bucketVarMat B).PosSemidef := by
  let G := Bᵀ * B
  have hG : G.PosSemidef := posSemidef_transpose_mul_self_core B
  have hV := bucketVarMat_posSemidef B
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨(hG.isHermitian.smul (IsSelfAdjoint.all _)).sub hV.isHermitian, fun v ↦ ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    star_trivial, bucketVarMat_quadratic_eq]
  let a : Fin m → ℝ := fun i ↦ ∑ c : Fin d, B i c * v c
  have hGtr : G.trace = ∑ j : Fin m, ∑ r : Fin d, B j r ^ 2 := by
    simp only [G, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
    exact Finset.sum_comm
  have hGv : v ⬝ᵥ G *ᵥ v = ∑ i : Fin m, a i ^ 2 := by
    rw [dotProduct_transpose_mul_self]
    simp [dotProduct, Matrix.mulVec, a, sq]
  have hsum1 : (∑ i : Fin m, ∑ j : Fin m,
      if i = j then (0 : ℝ) else (∑ r : Fin d, B j r ^ 2) * a i ^ 2) ≤
      G.trace * (v ⬝ᵥ G *ᵥ v) := by
    rw [hGtr, hGv, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs
    · exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
    · exact le_rfl
  have hsum2 : (∑ i : Fin m, ∑ j : Fin m,
      if i = j then (0 : ℝ) else (∑ r : Fin d, B i r * B j r) * a i * a j) ≤
      v ⬝ᵥ G *ᵥ v := by
    have hall : (∑ i : Fin m, ∑ j : Fin m, (∑ r : Fin d, B i r * B j r) * a i * a j) =
        (G *ᵥ v) ⬝ᵥ (G *ᵥ v) := by
      have hGv_r : ∀ r : Fin d, (G *ᵥ v) r = ∑ i : Fin m, B i r * a i := by
        intro r
        calc (G *ᵥ v) r = ∑ c : Fin d, (∑ i : Fin m, B i r * B i c) * v c := by
              simp only [G, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
          _ = ∑ c : Fin d, ∑ i : Fin m, B i r * (B i c * v c) := by
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = ∑ i : Fin m, ∑ c : Fin d, B i r * (B i c * v c) := Finset.sum_comm
          _ = ∑ i : Fin m, B i r * a i :=
              Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      calc (∑ i : Fin m, ∑ j : Fin m, (∑ r : Fin d, B i r * B j r) * a i * a j)
          = ∑ i : Fin m, ∑ j : Fin m, ∑ r : Fin d, (B i r * a i) * (B j r * a j) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = ∑ i : Fin m, ∑ r : Fin d, ∑ j : Fin m, (B i r * a i) * (B j r * a j) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ r : Fin d, ∑ i : Fin m, ∑ j : Fin m, (B i r * a i) * (B j r * a j) := Finset.sum_comm
        _ = ∑ r : Fin d, (∑ i : Fin m, B i r * a i) * (∑ j : Fin m, B j r * a j) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        _ = (G *ᵥ v) ⬝ᵥ (G *ᵥ v) := by
            simp only [dotProduct, hGv_r]
    have hsub_diag :
        (∑ i : Fin m, ∑ j : Fin m,
          if i = j then (0 : ℝ) else (∑ r : Fin d, B i r * B j r) * a i * a j) ≤
        ∑ i : Fin m, ∑ j : Fin m, (∑ r : Fin d, B i r * B j r) * a i * a j := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs with h
      · subst h
        have : 0 ≤ (∑ r : Fin d, B i r * B i r) * (a i * a i) :=
          mul_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (mul_self_nonneg _)
        linarith
      · exact le_rfl
    have hGG : (G *ᵥ v) ⬝ᵥ (G *ᵥ v) ≤ v ⬝ᵥ G *ᵥ v := by
      have hH := hG.isHermitian
      have hG2_le : (G - G * G).PosSemidef := by
        have heq : G - G * G = cfc (fun x : ℝ ↦ x - x * x) G := by
          rw [cfc_sub (f := fun x : ℝ ↦ x) (g := fun x : ℝ ↦ x * x),
            cfc_mul (f := fun x : ℝ ↦ x) (g := fun x : ℝ ↦ x), cfc_id' ℝ G]
        rw [heq]
        refine isHermitian_cfc_posSemidef_of_nonneg hH fun i ↦ ?_
        have h0 := hG.eigenvalues_nonneg i
        have h1 : hH.eigenvalues i ≤ 1 := by
          let u : Fin d → ℝ := hH.eigenvectorBasis i
          have hu_norm : u ⬝ᵥ u = 1 := by
            have hsq : ‖hH.eigenvectorBasis i‖ ^ 2 = 1 := by
              rw [hH.eigenvectorBasis.orthonormal.1 i, one_pow]
            rw [EuclideanSpace.norm_sq_eq] at hsq
            simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq, u] using hsq
          have hnn := hB1.dotProduct_mulVec_nonneg u
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hH.mulVec_eigenvectorBasis i,
            dotProduct_smul, smul_eq_mul, star_trivial, hu_norm, mul_one] at hnn
          linarith
        nlinarith
      have hnn := hG2_le.dotProduct_mulVec_nonneg v
      rw [Matrix.sub_mulVec, dotProduct_sub, star_trivial,
        dotProduct_mul_self_of_isHermitian hH v] at hnn
      linarith
    exact hsub_diag.trans (hall ▸ hGG)
  have hsplit : (∑ i : Fin m, ∑ j : Fin m, if i = j then (0 : ℝ)
      else (∑ r : Fin d, B j r ^ 2) * a i ^ 2 + (∑ r : Fin d, B i r * B j r) * a i * a j) =
      (∑ i : Fin m, ∑ j : Fin m, if i = j then (0 : ℝ) else (∑ r : Fin d, B j r ^ 2) * a i ^ 2) +
        (∑ i : Fin m, ∑ j : Fin m,
          if i = j then (0 : ℝ) else (∑ r : Fin d, B i r * B j r) * a i * a j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hsplit]
  linarith

/-- **Single-bucket conditional matrix exponential MGF bound**: for any bucket submatrix
`B : Matrix (Fin m) (Fin d) ℝ` with `G = Bᵀ * B ≤ 1` and `|η| ≤ 1 / 8`,
`𝔼_σ[exp(η X_B(σ))] ≤ exp((4 η² exp(2 |η| tr G)) • V_B)` in the PSD order. -/
theorem bucket_cond_mgf_le {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ)
    (hB1 : (1 - Bᵀ * B).PosSemidef) {η : ℝ} (hη : |η| ≤ 1 / 8) :
    let c := 4 * η ^ 2 * Real.exp (2 * |η| * (Bᵀ * B).trace)
    (NormedSpace.exp (c • bucketVarMat B) -
      ((2 : ℝ) ^ m)⁻¹ • ∑ σ : Fin m → Bool,
        NormedSpace.exp (η • bucketCenteredMat B σ)).PosSemidef := by
  intro c
  let G := Bᵀ * B
  have hV_psd := bucketVarMat_posSemidef B
  have h1_le_exp : (NormedSpace.exp (c • bucketVarMat B) - (1 + c • bucketVarMat B)).PosSemidef :=
    one_add_le_exp_posSemidef (hV_psd.isHermitian.smul (IsSelfAdjoint.all _))
  suffices hlin : ((1 + c • bucketVarMat B) -
      ((2 : ℝ) ^ m)⁻¹ • ∑ σ : Fin m → Bool,
        NormedSpace.exp (η • bucketCenteredMat B σ)).PosSemidef by
    have hsum := h1_le_exp.add hlin
    convert hsum using 1; abel
  have hH_avg : (((2 : ℝ) ^ m)⁻¹ • ∑ σ : Fin m → Bool,
      NormedSpace.exp (η • bucketCenteredMat B σ)).IsHermitian := by
    have hsum : ∀ s : Finset (Fin m → Bool),
        (∑ σ ∈ s, NormedSpace.exp (η • bucketCenteredMat B σ)).IsHermitian := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have hX := (bucketCenteredMat_isHermitian B a).smul (IsSelfAdjoint.all η)
        exact (Matrix.IsHermitian.exp hX).add ih
    exact (hsum Finset.univ).smul (IsSelfAdjoint.all _)
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨(Matrix.isHermitian_one.add (hV_psd.isHermitian.smul (IsSelfAdjoint.all c))).sub hH_avg,
      fun v ↦ ?_⟩
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul,
    dotProduct_smul, dotProduct_sum, smul_eq_mul, smul_eq_mul, star_trivial]
  let w : (Fin m → Bool) → Fin d → ℝ := fun σ r ↦ ∑ i : Fin m, csSign (σ i) * B i r
  have hpt : ∀ σ : Fin m → Bool,
      v ⬝ᵥ NormedSpace.exp (η • bucketCenteredMat B σ) *ᵥ v ≤
        v ⬝ᵥ v + η * (v ⬝ᵥ bucketCenteredMat B σ *ᵥ v) +
          (η ^ 2 / 2 * Real.exp |η|) *
            Real.exp (|η| * ∑ r : Fin d, w σ r ^ 2) *
            ((bucketCenteredMat B σ *ᵥ v) ⬝ᵥ (bucketCenteredMat B σ *ᵥ v)) := by
    intro σ
    let X := bucketCenteredMat B σ
    have hX := bucketCenteredMat_isHermitian B σ
    let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
    have hquad_cfc : ∀ f : ℝ → ℝ,
        v ⬝ᵥ cfc f X *ᵥ v = ∑ a : Fin d, f (hX.eigenvalues a) * ⟪hX.eigenvectorBasis a, u⟫ ^ 2 := by
      intro f
      have hlin_f : Matrix.toEuclideanLin (cfc f X) u =
          ∑ a : Fin d, (f (hX.eigenvalues a) * ⟪hX.eigenvectorBasis a, u⟫) •
            hX.eigenvectorBasis a := by
        have hrepr := hX.eigenvectorBasis.sum_repr' u
        conv_lhs => rw [← hrepr]
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_smul, hX.toEuclideanLin_cfc_apply_of_apply_eq_smul f (μ := hX.eigenvalues a)
          (by ext r; simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
            congrFun (hX.mulVec_eigenvectorBasis a) r), smul_smul, mul_comm]
        simp only [RCLike.ofReal_real_eq_id, id_eq]
      have hinner : v ⬝ᵥ cfc f X *ᵥ v = ⟪u, Matrix.toEuclideanLin (cfc f X) u⟫ := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, u, mul_comm]
      rw [hinner, hlin_f, inner_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [real_inner_smul_right, real_inner_comm]
      ring
    have hexp_cfc : NormedSpace.exp (η • X) = cfc (fun x : ℝ ↦ Real.exp (η * x)) X := by
      rw [isHermitian_exp_eq_cfc (hX.smul (IsSelfAdjoint.all _))]
      have hsc : η • X = cfc (fun x : ℝ ↦ η * x) X := by
        rw [cfc_const_mul η (fun x : ℝ ↦ x) X, cfc_id' ℝ X]
      conv_lhs => rw [hsc]
      rw [← cfc_comp Real.exp (fun x : ℝ ↦ η * x) X]; rfl
    have hvv : v ⬝ᵥ v = ∑ a : Fin d, ⟪hX.eigenvectorBasis a, u⟫ ^ 2 := by
      have := hX.eigenvectorBasis.sum_sq_norm_inner_right u
      rw [EuclideanSpace.norm_sq_eq] at this
      simpa [dotProduct, sq, u, Real.norm_eq_abs, sq_abs] using this.symm
    have hvXv : v ⬝ᵥ X *ᵥ v = ∑ a : Fin d, hX.eigenvalues a * ⟪hX.eigenvectorBasis a, u⟫ ^ 2 := by
      simpa [cfc_id' ℝ X] using hquad_cfc (fun x : ℝ ↦ x)
    have hXv2 : (X *ᵥ v) ⬝ᵥ (X *ᵥ v) =
        ∑ a : Fin d, hX.eigenvalues a ^ 2 * ⟪hX.eigenvectorBasis a, u⟫ ^ 2 := by
      rw [← dotProduct_mul_self_of_isHermitian hX v]
      have hXX : X * X = cfc (fun x : ℝ ↦ x ^ 2) X := by
        have hfun : (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ x * x := by ext x; ring
        rw [hfun, cfc_mul (f := fun x : ℝ ↦ x) (g := fun x : ℝ ↦ x), cfc_id' ℝ X]
      rw [hXX]
      exact hquad_cfc (fun x : ℝ ↦ x ^ 2)
    have heig_le : ∀ a : Fin d, |hX.eigenvalues a| ≤ (∑ r : Fin d, w σ r ^ 2) + 1 := by
      intro a
      let e_a : Fin d → ℝ := hX.eigenvectorBasis a
      have he_norm : e_a ⬝ᵥ e_a = 1 := by
        have hsq : ‖hX.eigenvectorBasis a‖ ^ 2 = 1 := by
          rw [hX.eigenvectorBasis.orthonormal.1 a, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hsq
        simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq, e_a] using hsq
      have hlam_eq : hX.eigenvalues a = (w σ ⬝ᵥ e_a) ^ 2 - e_a ⬝ᵥ G *ᵥ e_a := by
        have h1 : e_a ⬝ᵥ X *ᵥ e_a = hX.eigenvalues a := by
          rw [hX.mulVec_eigenvectorBasis a, dotProduct_smul, smul_eq_mul, he_norm, mul_one]
        rw [← h1]
        have hsplit : e_a ⬝ᵥ X *ᵥ e_a =
            (∑ r : Fin d, e_a r * ∑ c : Fin d, w σ r * w σ c * e_a c) - e_a ⬝ᵥ G *ᵥ e_a := by
          simp only [X, bucketCenteredMat, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul,
            Finset.sum_sub_distrib, mul_sub, w, G]
        rw [hsplit]
        congr 1
        rw [sq, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ by ring
      have hcs_w : (w σ ⬝ᵥ e_a) ^ 2 ≤ ∑ r : Fin d, w σ r ^ 2 := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (w σ) e_a
        have h2 : ∑ r : Fin d, e_a r ^ 2 = 1 := by simpa [dotProduct, sq] using he_norm
        simpa [dotProduct, h2] using h1
      have hGe_nn : 0 ≤ e_a ⬝ᵥ G *ᵥ e_a := by
        simpa using (posSemidef_transpose_mul_self_core B).dotProduct_mulVec_nonneg e_a
      have hGe_le1 : e_a ⬝ᵥ G *ᵥ e_a ≤ 1 := by
        have hnn := hB1.dotProduct_mulVec_nonneg e_a
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, star_trivial, he_norm] at hnn
        linarith
      rw [hlam_eq, abs_le]
      constructor <;> linarith [sq_nonneg (w σ ⬝ᵥ e_a)]
    rw [hexp_cfc, hquad_cfc, hvv, hvXv, hXv2, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hsc := exp_sub_one_sub_le_half_sq_mul_exp_abs (η * hX.eigenvalues a)
    have hexp_bound : Real.exp |η * hX.eigenvalues a| ≤
        Real.exp |η| * Real.exp (|η| * ∑ r : Fin d, w σ r ^ 2) := by
      rw [abs_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_left (heig_le a) (abs_nonneg η)
      linarith
    have h1 : Real.exp (η * hX.eigenvalues a) ≤
        1 + η * hX.eigenvalues a +
          (η ^ 2 / 2 * Real.exp |η|) * Real.exp (|η| * ∑ r : Fin d, w σ r ^ 2) *
            hX.eigenvalues a ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hexp_bound
        (show 0 ≤ (η * hX.eigenvalues a) ^ 2 / 2 by positivity)
      linarith [hsc.trans hmul]
    have hmul_u := mul_le_mul_of_nonneg_right h1 (sq_nonneg ⟪hX.eigenvectorBasis a, u⟫)
    linarith
  have hmean0 : ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, v ⬝ᵥ bucketCenteredMat B σ *ᵥ v = 0 := by
    have hterm : ∀ σ : Fin m → Bool,
        v ⬝ᵥ bucketCenteredMat B σ *ᵥ v =
          ∑ i : Fin m, ∑ j : Fin m,
            if i = j then 0
            else (∑ r : Fin d, B i r * v r) * (∑ c : Fin d, B j c * v c) *
              csSign (σ i) * csSign (σ j) := by
      intro σ
      let a : Fin m → ℝ := fun i ↦ ∑ r : Fin d, B i r * v r
      have h1 : v ⬝ᵥ bucketCenteredMat B σ *ᵥ v =
          (∑ i : Fin m, a i * csSign (σ i)) ^ 2 - ∑ i : Fin m, a i ^ 2 := by
        have hsplit : v ⬝ᵥ bucketCenteredMat B σ *ᵥ v =
            (∑ r : Fin d, v r * ∑ c : Fin d, w σ r * w σ c * v c) - v ⬝ᵥ G *ᵥ v := by
          simp only [bucketCenteredMat, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul,
            Finset.sum_sub_distrib, mul_sub, w, G]
        rw [hsplit]
        congr 1
        · have hfac : ∑ r : Fin d, v r * w σ r = ∑ i : Fin m, a i * csSign (σ i) := by
            simp only [w, a, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
          calc (∑ r : Fin d, v r * ∑ c : Fin d, w σ r * w σ c * v c)
              = (∑ r : Fin d, v r * w σ r) * (∑ c : Fin d, v c * w σ c) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun c _ ↦ by ring
            _ = (∑ i : Fin m, a i * csSign (σ i)) ^ 2 := by rw [hfac, sq]
        · rw [dotProduct_transpose_mul_self]
          simp [dotProduct, Matrix.mulVec, a, sq]
      rw [h1, sq, Finset.sum_mul]
      have hdiag : ∑ i : Fin m, a i ^ 2 =
          ∑ i : Fin m, ∑ j : Fin m,
            if i = j then a i * a j * csSign (σ i) * csSign (σ j) else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_ite_eq Finset.univ i]
        have hsq : csSign (σ i) * csSign (σ i) = 1 := csSign_mul_self (σ i)
        simp only [Finset.mem_univ, ↓reduceIte]
        calc a i ^ 2 = a i * a i * (csSign (σ i) * csSign (σ i)) := by rw [hsq, mul_one, sq]
          _ = a i * a i * csSign (σ i) * csSign (σ i) := by ring
      rw [hdiag, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    simp_rw [hterm]
    exact rademacher_avg_offdiag _
  have havg_cs : ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
        Real.exp (|η| * ∑ r : Fin d, w σ r ^ 2) *
          ((bucketCenteredMat B σ *ᵥ v) ⬝ᵥ (bucketCenteredMat B σ *ᵥ v)) ≤
      Real.sqrt 27 * Real.exp (2 * |η| * G.trace) * (v ⬝ᵥ bucketVarMat B *ᵥ v) := by
    let Eexp : ℝ := ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
      Real.exp (2 * |η| * ∑ r : Fin d, w σ r ^ 2)
    let E4 : ℝ := ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
      ((bucketCenteredMat B σ *ᵥ v) ⬝ᵥ (bucketCenteredMat B σ *ᵥ v)) ^ 2
    have hEexp : Eexp ≤ Real.exp (4 * |η| * G.trace) := by
      have h := rademacher_quad_mgf_le B hB1 (lam := 2 * |η|) (by positivity) (by linarith)
      simpa [Eexp, w, G, show 2 * (2 * |η|) = 4 * |η| by ring] using h
    have hE4 : E4 ≤ 27 * (v ⬝ᵥ bucketVarMat B *ᵥ v) ^ 2 := by
      let C : Fin d → Fin m → Fin m → ℝ := fun r i j ↦
        if i = j then 0 else B i r * (∑ c : Fin d, B j c * v c)
      have hC : ∀ r i, C r i i = 0 := fun r i ↦ by simp [C]
      have h4 := rademacher_vec_deg2_fourth_moment C hC
      have hf_eq : ∀ σ : Fin m → Bool, ∀ r : Fin d,
          (∑ i : Fin m, ∑ j : Fin m, C r i j * csSign (σ i) * csSign (σ j)) =
            (bucketCenteredMat B σ *ᵥ v) r := by
        intro σ r
        rw [bucketCenteredMat_mulVec]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [C]; split_ifs <;> ring
      simp_rw [hf_eq] at h4
      rw [dotProduct_bucketVarMat_mulVec]
      simpa [E4, dotProduct, sq] using h4
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m → Bool))
      (fun σ ↦ Real.exp (|η| * ∑ r : Fin d, w σ r ^ 2))
      (fun σ ↦ (bucketCenteredMat B σ *ᵥ v) ⬝ᵥ (bucketCenteredMat B σ *ᵥ v))
    have hexp_sq : ∀ σ : Fin m → Bool,
        Real.exp (|η| * ∑ r : Fin d, w σ r ^ 2) ^ 2 =
          Real.exp (2 * |η| * ∑ r : Fin d, w σ r ^ 2) := fun σ ↦ by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    simp_rw [hexp_sq] at hcs
    have hsq_le : (((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
        Real.exp (|η| * ∑ r : Fin d, w σ r ^ 2) *
          ((bucketCenteredMat B σ *ᵥ v) ⬝ᵥ (bucketCenteredMat B σ *ᵥ v))) ^ 2 ≤
        (Real.sqrt 27 * Real.exp (2 * |η| * G.trace) * (v ⬝ᵥ bucketVarMat B *ᵥ v)) ^ 2 := by
      have h1 : (((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
          Real.exp (|η| * ∑ r : Fin d, w σ r ^ 2) *
            ((bucketCenteredMat B σ *ᵥ v) ⬝ᵥ (bucketCenteredMat B σ *ᵥ v))) ^ 2 ≤ Eexp * E4 := by
        have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg (((2 : ℝ) ^ m)⁻¹))
        calc (((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
              Real.exp (|η| * ∑ r : Fin d, w σ r ^ 2) *
                ((bucketCenteredMat B σ *ᵥ v) ⬝ᵥ (bucketCenteredMat B σ *ᵥ v))) ^ 2
            = (((2 : ℝ) ^ m)⁻¹) ^ 2 * (∑ σ : Fin m → Bool,
                Real.exp (|η| * ∑ r : Fin d, w σ r ^ 2) *
                  ((bucketCenteredMat B σ *ᵥ v) ⬝ᵥ (bucketCenteredMat B σ *ᵥ v))) ^ 2 := by ring
          _ ≤ (((2 : ℝ) ^ m)⁻¹) ^ 2 *
                ((∑ σ : Fin m → Bool, Real.exp (2 * |η| * ∑ r : Fin d, w σ r ^ 2)) *
                  ∑ σ : Fin m → Bool,
                    ((bucketCenteredMat B σ *ᵥ v) ⬝ᵥ (bucketCenteredMat B σ *ᵥ v)) ^ 2) := hmul
          _ = Eexp * E4 := by dsimp [Eexp, E4]; ring
      have h2 : Eexp * E4 ≤ Real.exp (4 * |η| * G.trace) * (27 * (v ⬝ᵥ bucketVarMat B *ᵥ v) ^ 2) :=
        mul_le_mul hEexp hE4 (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          (Real.exp_pos _).le
      have h3 : Real.exp (4 * |η| * G.trace) * (27 * (v ⬝ᵥ bucketVarMat B *ᵥ v) ^ 2) =
          (Real.sqrt 27 * Real.exp (2 * |η| * G.trace) * (v ⬝ᵥ bucketVarMat B *ᵥ v)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]
        have : ((2 : ℕ) : ℝ) * (2 * |η| * G.trace) = 4 * |η| * G.trace := by push_cast; ring
        rw [this]; ring
      exact (h1.trans h2).trans_eq h3
    have hV_nn : 0 ≤ v ⬝ᵥ bucketVarMat B *ᵥ v := by simpa using hV_psd.dotProduct_mulVec_nonneg v
    have hrhs_nn : 0 ≤ Real.sqrt 27 * Real.exp (2 * |η| * G.trace) * (v ⬝ᵥ bucketVarMat B *ᵥ v) :=
      mul_nonneg (by positivity) hV_nn
    nlinarith
  have hconst_le : Real.exp |η| * Real.sqrt 27 / 2 ≤ 4 := by
    have he18 : Real.exp |η| ≤ 4 / 3 := by
      have h1 : Real.exp |η| ≤ Real.exp (1 / 8) := Real.exp_le_exp.mpr hη
      have h2 : Real.exp (-(1 / 8 : ℝ)) ≥ 7 / 8 := by linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
      have h3 : Real.exp (1 / 8) ≤ 8 / 7 := by
        rw [show (1 / 8 : ℝ) = -(-(1 / 8)) by ring, Real.exp_neg]
        rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith
      linarith
    have hsq27 : Real.sqrt 27 ≤ 6 := by
      have : Real.sqrt 27 ≤ Real.sqrt 36 := Real.sqrt_le_sqrt (by norm_num)
      simpa [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)] using this
    nlinarith [Real.exp_pos |η|, Real.sqrt_nonneg 27]
  have hsum_pt := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) ↦ hpt σ
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_pt
  have hmul_pt := mul_le_mul_of_nonneg_left hsum_pt (show (0 : ℝ) ≤ ((2 : ℝ) ^ m)⁻¹ by positivity)
  have hcard : ((2 : ℝ) ^ m)⁻¹ * ∑ _σ : Fin m → Bool, (v ⬝ᵥ v) = v ⬝ᵥ v := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [pow_ne_zero m (two_ne_zero : (2 : ℝ) ≠ 0)]
  rw [mul_add, mul_add, hcard, show ((2 : ℝ) ^ m)⁻¹ *
      (η * ∑ σ : Fin m → Bool, v ⬝ᵥ bucketCenteredMat B σ *ᵥ v) =
      η * (((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, v ⬝ᵥ bucketCenteredMat B σ *ᵥ v) by ring,
    hmean0, mul_zero, add_zero] at hmul_pt
  have hV_nn : 0 ≤ v ⬝ᵥ bucketVarMat B *ᵥ v := by simpa using hV_psd.dotProduct_mulVec_nonneg v
  have htail_le : ((2 : ℝ) ^ m)⁻¹ *
      (η ^ 2 / 2 * Real.exp |η| * ∑ σ : Fin m → Bool,
        Real.exp (|η| * ∑ r : Fin d, w σ r ^ 2) *
          ((bucketCenteredMat B σ *ᵥ v) ⬝ᵥ (bucketCenteredMat B σ *ᵥ v))) ≤
      c * (v ⬝ᵥ bucketVarMat B *ᵥ v) := by
    have hrw : ((2 : ℝ) ^ m)⁻¹ *
        (η ^ 2 / 2 * Real.exp |η| * ∑ σ : Fin m → Bool,
          Real.exp (|η| * ∑ r : Fin d, w σ r ^ 2) *
            ((bucketCenteredMat B σ *ᵥ v) ⬝ᵥ (bucketCenteredMat B σ *ᵥ v))) =
        (η ^ 2 / 2 * Real.exp |η|) * (((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
          Real.exp (|η| * ∑ r : Fin d, w σ r ^ 2) *
            ((bucketCenteredMat B σ *ᵥ v) ⬝ᵥ (bucketCenteredMat B σ *ᵥ v))) := by ring
    rw [hrw]
    calc (η ^ 2 / 2 * Real.exp |η|) * (((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
            Real.exp (|η| * ∑ r : Fin d, w σ r ^ 2) *
              ((bucketCenteredMat B σ *ᵥ v) ⬝ᵥ (bucketCenteredMat B σ *ᵥ v)))
        ≤ (η ^ 2 / 2 * Real.exp |η|) *
            (Real.sqrt 27 * Real.exp (2 * |η| * G.trace) * (v ⬝ᵥ bucketVarMat B *ᵥ v)) :=
          mul_le_mul_of_nonneg_left havg_cs (by positivity)
      _ = (Real.exp |η| * Real.sqrt 27 / 2) *
            (η ^ 2 * Real.exp (2 * |η| * G.trace) * (v ⬝ᵥ bucketVarMat B *ᵥ v)) := by ring
      _ ≤ 4 * (η ^ 2 * Real.exp (2 * |η| * G.trace) * (v ⬝ᵥ bucketVarMat B *ᵥ v)) :=
          mul_le_mul_of_nonneg_right hconst_le (mul_nonneg (by positivity) hV_nn)
      _ = c * (v ⬝ᵥ bucketVarMat B *ᵥ v) := by dsimp [c, G]; ring
  have hfac_tail : (∑ σ : Fin m → Bool,
      η ^ 2 / 2 * Real.exp |η| * Real.exp (|η| * ∑ r : Fin d, w σ r ^ 2) *
        ((bucketCenteredMat B σ *ᵥ v) ⬝ᵥ (bucketCenteredMat B σ *ᵥ v))) =
      (η ^ 2 / 2 * Real.exp |η|) * ∑ σ : Fin m → Bool,
        Real.exp (|η| * ∑ r : Fin d, w σ r ^ 2) *
          ((bucketCenteredMat B σ *ᵥ v) ⬝ᵥ (bucketCenteredMat B σ *ᵥ v)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfac_tail] at hmul_pt
  linarith

end

end Papers.arxiv_2408_08494
