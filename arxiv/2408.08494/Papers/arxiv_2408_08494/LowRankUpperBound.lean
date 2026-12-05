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
public import Papers.arxiv_2408_08494.DenseJLPCP
public import Papers.arxiv_2408_08494.LowRankLowerBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases

/-!
# Bilinear Sketching Upper Bound for Low-Rank Residual Error (Section 3.2, Theorem 3.7)

This module proves **Theorem 3.7** (`eqn:SAT-approx`) of Li–Lin–Woodruff (`arXiv:2408.08494`):
composing a CountSketch matrix `S₂ ∈ ℝ^{m₂ × n}` (`m₂ = O(k² / ε²)`) with a rescaled dense
Rademacher JL matrix `S₁ ∈ ℝ^{m₁ × m₂}` (`m₁ = O(k / ε²)`) symmetrically on the left (`S = S₁ S₂`)
and right (`Tᵀ = T₁ᵀ T₂ᵀ`) produces random sketching matrices `S ∈ ℝ^{O(k/ε²) × n}` and
`T ∈ ℝ^{d × O(k/ε²)}` such that for every `A ∈ ℝ^{n × d}`, with probability at least `2 / 3`,
`‖A - A_k‖_F² ≤ ‖S A T - [S A T]_k‖_F² ≤ (1 + ε) ‖A - A_k‖_F²`.
Furthermore, we prove the exact `nnz(A)` evaluation identity for `S₂ A T₂` and bound the total
arithmetic operation count of forming `S A T = S₁ (S₂ A T₂) T₁` by `nnz(A) + O((k / ε)⁶)`.
We also record unconditional non-degenerate joint-hypothesis witnesses for Section 3 headline
theorems.

## Main definitions

- `Papers.arxiv_2408_08494.matrixNnz`: number of nonzero entries `nnz(A)` of a matrix `A`.
- `Papers.arxiv_2408_08494.bilinearSketchOps`: explicit arithmetic operation count
  `nnz(A) + m₁ m₂² + m₁² m₂` for evaluating `S₁ (S₂ A T₂) T₁`.

## Main results

- `Papers.arxiv_2408_08494.countSketch_bilinear_eq_sum_nnz`: exact `nnz(A)` evaluation formula
  for `S₂ A T₂`.
- `Papers.arxiv_2408_08494.thm_bilinear_upper_bound`: **Theorem 3.7** (`eqn:SAT-approx`),
  giving `s, t = O(k / ε²)`, `(1 + ε)` residual approximation with probability `≥ 2 / 3`, and
  `nnz(A) + O((k / ε)⁶)` arithmetic operations.
-/

open MeasureTheory ProbabilityTheory Matrix.OrderedSVD
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2408_08494

public section

/-- Number of nonzero entries `nnz(A)` of an `n × d` real matrix `A`. -/
@[expose] noncomputable def matrixNnz {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) : ℕ :=
  (@Finset.filter _ (fun p : Fin n × Fin d ↦ A p.1 p.2 ≠ 0)
    (Classical.decPred _) Finset.univ).card

/-- Arithmetic operation count for computing `S₁ * (S₂ * A * T₂) * T₁` where `S₂ ∈ ℝ^{m₂ × n}` and
`T₂ ∈ ℝ^{d × m₂}` are CountSketch matrices and `S₁ ∈ ℝ^{m₁ × m₂}`, `T₁ ∈ ℝ^{m₂ × m₁}` are dense:
each nonzero entry of `A` contributes to one bucket `(h_S(i), h_T(j))` of `S₂ A T₂` (`nnz(A)` ops),
followed by dense matrix products `(S₁ * M)` (`m₁ m₂²` ops) and `(S₁ M) * T₁` (`m₁² m₂` ops). -/
@[expose] noncomputable def bilinearSketchOps {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (m₁ m₂ : ℕ) : ℕ :=
  matrixNnz A + m₁ * m₂ * m₂ + m₁ * m₂ * m₁

/-- Exact `nnz(A)` evaluation formula for the bilinear CountSketch product `S₂ * A * T₂`:
each entry `(r, c)` is the signed sum strictly over nonzero entries `(i, j)` of `A` hashing to
bucket `(r, c)`. -/
theorem countSketch_bilinear_eq_sum_nnz {n d m₂ : ℕ}
    (ωS : Fin n → Fin m₂ × Bool) (ωT : Fin d → Fin m₂ × Bool)
    (A : Matrix (Fin n) (Fin d) ℝ) (r c : Fin m₂) :
    (countSketchMatrix m₂ n ωS * A * (countSketchMatrix m₂ d ωT)ᵀ) r c =
      ∑ p ∈ @Finset.filter _
          (fun p : Fin n × Fin d ↦ A p.1 p.2 ≠ 0 ∧ (ωS p.1).1 = r ∧ (ωT p.2).1 = c)
          (Classical.decPred _) Finset.univ,
        csSign (ωS p.1).2 * A p.1 p.2 * csSign (ωT p.2).2 := by
  classical
  have hmul : (countSketchMatrix m₂ n ωS * A * (countSketchMatrix m₂ d ωT)ᵀ) r c =
      ∑ p : Fin n × Fin d,
        countSketchMatrix m₂ n ωS r p.1 * A p.1 p.2 * countSketchMatrix m₂ d ωT c p.2 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hmul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [countSketchMatrix_apply]
  by_cases hA : A p.1 p.2 = 0
  · simp [hA]
  · by_cases hS : (ωS p.1).1 = r <;> by_cases hT : (ωT p.2).1 = c <;> simp [hA, hS, hT]

/-! ### Finite Rademacher support equivalence & finite conditioning helpers -/

private lemma isProbabilityMeasure_uniformFin {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] :
    IsProbabilityMeasure ((Fintype.card α : ℝ≥0∞)⁻¹ • (Measure.count : Measure α)) := by
  constructor
  rw [smul_apply, smul_eq_mul, ← Finset.coe_univ,
    Measure.count_apply_finset' MeasurableSet.of_discrete, Finset.card_univ]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

private lemma uniformBool_map_csSign :
    (((Fintype.card Bool : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)).map csSign) =
      TauCeti.Probability.rademacherMeasure := by
  classical
  have hcount : (Measure.count : Measure Bool) = Measure.dirac true + Measure.dirac false := by
    ext s _
    rw [Measure.count_apply MeasurableSet.of_discrete, add_apply,
      Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · have hs : s = Set.univ := by ext b; cases b <;> simp [ht, hf]
      subst hs
      rw [← Finset.coe_univ, Set.encard_coe_eq_coe_finsetCard]
      simp [one_add_one_eq_two]
    · have hs : s = {true} := by ext b; cases b <;> simp [ht, hf]
      subst hs; simp
    · have hs : s = {false} := by ext b; cases b <;> simp [ht, hf]
      subst hs; simp
    · have hs : s = ∅ := by ext b; cases b <;> simp [ht, hf]
      subst hs; simp
  have hmap_d : ∀ b : Bool, (Measure.dirac b).map csSign = Measure.dirac (csSign b) := by
    intro b
    ext s hs
    rw [Measure.map_apply (measurable_of_finite csSign) hs, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ ((measurable_of_finite csSign) hs)]
    rfl
  rw [hcount, Fintype.card_bool, Nat.cast_ofNat, smul_add,
    Measure.map_add _ _ (measurable_of_finite csSign),
    Measure.map_smul, Measure.map_smul, hmap_d true, hmap_d false,
    TauCeti.Probability.rademacherMeasure_eq, add_comm]
  · simp only [csSign_true, csSign_false]
    have hhalf : ((2 : ℝ≥0∞)⁻¹) = (((1 / 2 : ℝ≥0) : ℝ≥0∞)) := by
      simp [ENNReal.coe_inv]
    have hsmul : ∀ (μ : Measure ℝ), (1 / 2 : ℝ≥0) • μ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) • μ := fun _ ↦ rfl
    rw [hsmul, hsmul, ← hhalf]
  · exact (measurable_of_finite csSign).aemeasurable
  · exact (measurable_of_finite csSign).aemeasurable

private lemma denseJLMeasure_eq_map_bool (m n : ℕ) :
    denseJLMeasure m n =
      (((Fintype.card (Fin m × Fin n → Bool) : ℝ≥0∞)⁻¹ •
        (Measure.count : Measure (Fin m × Fin n → Bool)))).map
        (fun b ↦ denseJLMatrix m n fun p ↦ csSign (b p)) := by
  classical
  let μB : Measure Bool := (Fintype.card Bool : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)
  have : IsProbabilityMeasure μB := isProbabilityMeasure_uniformFin
  have hpi_bool : Measure.pi (fun _ : Fin m × Fin n ↦ μB) =
      (Fintype.card (Fin m × Fin n → Bool) : ℝ≥0∞)⁻¹ •
        (Measure.count : Measure (Fin m × Fin n → Bool)) := by
    have : IsProbabilityMeasure
        ((Fintype.card (Fin m × Fin n → Bool) : ℝ≥0∞)⁻¹ •
          (Measure.count : Measure (Fin m × Fin n → Bool))) := isProbabilityMeasure_uniformFin
    refine (Measure.pi_eq (μ := fun _ : Fin m × Fin n ↦ μB) fun s _ ↦ ?_)
    have hs_eq : Set.univ.pi s =
        ((Finset.univ.filter fun f : Fin m × Fin n → Bool ↦ ∀ p, f p ∈ s p :
          Finset (Fin m × Fin n → Bool)) : Set (Fin m × Fin n → Bool)) := by
      ext f; simp
    rw [hs_eq, smul_apply, smul_eq_mul, Measure.count_apply_finset' MeasurableSet.of_discrete]
    have hprod_card :
        ((Finset.univ.filter fun f : Fin m × Fin n → Bool ↦ ∀ p, f p ∈ s p).card : ℝ≥0∞) =
          ∏ p : Fin m × Fin n,
            ((Finset.univ.filter fun b : Bool ↦ b ∈ s p).card : ℝ≥0∞) := by
      have hcard_nat :
          (Finset.univ.filter fun f : Fin m × Fin n → Bool ↦ ∀ p, f p ∈ s p).card =
            ∏ p : Fin m × Fin n, (Finset.univ.filter fun b : Bool ↦ b ∈ s p).card := by
        rw [← Fintype.card_piFinset]
        congr 1; ext f; simp
      exact_mod_cast hcard_nat
    rw [hprod_card, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow,
      ← Finset.card_univ (α := Fin m × Fin n), ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hsp : s p = ((Finset.univ.filter fun b : Bool ↦ b ∈ s p : Finset Bool) : Set Bool) := by
      ext b; simp
    conv_rhs => rw [hsp]
    rw [smul_apply, smul_eq_mul, Measure.count_apply_finset' MeasurableSet.of_discrete]
  have hpi_rad : Measure.pi (fun _ : Fin m × Fin n ↦ TauCeti.Probability.rademacherMeasure) =
      (Measure.pi fun _ : Fin m × Fin n ↦ μB).map (fun b p ↦ csSign (b p)) := by
    have h1 := Measure.pi_map_pi (μ := fun _ : Fin m × Fin n ↦ μB)
      (f := fun _ : Fin m × Fin n ↦ csSign)
      (fun _ ↦ (measurable_of_finite csSign).aemeasurable)
    have hμB : μB.map csSign = TauCeti.Probability.rademacherMeasure := uniformBool_map_csSign
    simpa only [hμB] using h1.symm
  rw [denseJLMeasure_eq_map, hpi_rad, hpi_bool,
    Measure.map_map (measurable_denseJLMatrix m n) (measurable_of_finite _)]
  rfl

private lemma uniformFin_map_apply_le {α β : Type*} [Fintype α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (f : α → β) (E : Set β) :
    (((Fintype.card α : ℝ≥0∞)⁻¹ • (Measure.count : Measure α)).map f) E ≤
      (Fintype.card α : ℝ≥0∞)⁻¹ *
        ((@Finset.filter _ (fun a : α ↦ f a ∈ E) (Classical.decPred _) Finset.univ).card :
          ℝ≥0∞) := by
  classical
  let μ : Measure α := (Fintype.card α : ℝ≥0∞)⁻¹ • (Measure.count : Measure α)
  let t : Set β := (Set.range f)ᶜ ∪ (f '' (f ⁻¹' E))
  have ht : MeasurableSet t :=
    (Set.toFinite (Set.range f)).measurableSet.compl.union
      (Set.toFinite (f '' (f ⁻¹' E))).measurableSet
  have hEt : E ⊆ t := by
    intro y hy
    by_cases hr : y ∈ Set.range f
    · obtain ⟨a, rfl⟩ := hr
      exact Or.inr ⟨a, hy, rfl⟩
    · exact Or.inl hr
  have hpre : f ⁻¹' t = ((Finset.univ.filter fun a : α ↦ f a ∈ E : Finset α) : Set α) := by
    ext a
    simp only [Set.mem_preimage, t, Set.mem_union, Set.mem_compl_iff, Set.mem_range,
      Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (hnr | ⟨b, hb, hba⟩)
      · exact (hnr ⟨a, rfl⟩).elim
      · rwa [← hba]
    · intro ha
      exact Or.inr ⟨a, ha, rfl⟩
  calc (μ.map f) E ≤ (μ.map f) t := measure_mono hEt
    _ = μ (f ⁻¹' t) := Measure.map_apply (measurable_of_finite f) ht
    _ = (Fintype.card α : ℝ≥0∞)⁻¹ *
          ((Finset.univ.filter fun a : α ↦ f a ∈ E).card : ℝ≥0∞) := by
      rw [hpre, smul_apply, smul_eq_mul, Measure.count_apply_finset' MeasurableSet.of_discrete]

private lemma uniformFin_card_ge_of_map_real {α β : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (f : α → β) (E : Set β) {p : ℝ}
    (hp : p ≤ (((Fintype.card α : ℝ≥0∞)⁻¹ • (Measure.count : Measure α)).map f).real E) :
    p * (Fintype.card α : ℝ) ≤
      ((@Finset.filter _ (fun a : α ↦ f a ∈ E) (Classical.decPred _) Finset.univ).card : ℝ) := by
  classical
  have hle_enn := uniformFin_map_apply_le f E
  have hne_top :
      (Fintype.card α : ℝ≥0∞)⁻¹ *
        ((Finset.univ.filter fun a : α ↦ f a ∈ E).card : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast Fintype.card_ne_zero))
      (ENNReal.natCast_ne_top _)
  have hle_real :
      (((Fintype.card α : ℝ≥0∞)⁻¹ • (Measure.count : Measure α)).map f).real E ≤
        (Fintype.card α : ℝ)⁻¹ * ((Finset.univ.filter fun a : α ↦ f a ∈ E).card : ℝ) := by
    have htr := ENNReal.toReal_mono hne_top hle_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast] at htr
  have hcomb : p ≤ (Fintype.card α : ℝ)⁻¹ * ((Finset.univ.filter fun a : α ↦ f a ∈ E).card : ℝ) :=
    hp.trans hle_real
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmul := mul_le_mul_of_nonneg_right hcomb hpos.le
  rwa [mul_comm ((Fintype.card α : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at hmul

private lemma isColumnPCP_mono_eps {n d s k : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {S : Matrix (Fin s) (Fin n) ℝ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (hpcp : IsColumnPCP A ε₁ 0 k S) : IsColumnPCP A ε₂ 0 k S := by
  open scoped Matrix.Norms.Frobenius in
  intro P hP
  obtain ⟨hlo, hhi⟩ := hpcp P hP
  have hnn : 0 ≤ ‖A * (1 - P)‖ ^ 2 := sq_nonneg _
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith) hnn) hlo,
    hhi.trans (mul_le_mul_of_nonneg_right (by linarith) hnn)⟩

private lemma rankKResidualSq_eq_zero_of_rank_le {m n k : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (hr : M.rank ≤ k) : rankKResidualSq M k = 0 := by
  rw [rankKResidualSq_eq_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split_ifs with h
  · have h0 : singVal M i = 0 := (singVal_eq_zero_iff_rank_le M i).mpr (hr.trans h)
    simp [h0]
  · rfl

private lemma rankKResidualSq_mul_eq_zero_of_lt {n d s t k : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) (S : Matrix (Fin s) (Fin n) ℝ) (T : Matrix (Fin d) (Fin t) ℝ)
    (hlt : d < k ∨ n < k) :
    rankKResidualSq A k = 0 ∧ rankKResidualSq (S * A * T) k = 0 := by
  have hArank : A.rank ≤ k := by
    rcases hlt with hd | hn
    · exact (Matrix.rank_le_width A).trans hd.le
    · exact (Matrix.rank_le_height A).trans hn.le
  have hSATrank : (S * A * T).rank ≤ k :=
    ((Matrix.rank_mul_le_left (S * A) T).trans (Matrix.rank_mul_le_right S A)).trans hArank
  exact ⟨rankKResidualSq_eq_zero_of_rank_le A hArank,
    rankKResidualSq_eq_zero_of_rank_le (S * A * T) hSATrank⟩

/-- **Theorem 3.7** (`eqn:SAT-approx`, bilinear sketching upper bound):
There exist absolute constants `C_dim, C_time > 0` such that for all `n, d, k : ℕ` (`1 ≤ k`) and
`0 < ε ≤ 1 / 2`, there exist sketching dimensions `s, t ≤ C_dim * k / ε²` (with internal
CountSketch dimension `m₂`), a probability space `(Ω, P)`, and measurable random sketching matrices
`S : Ω → ℝ^{s × n}` and `T : Ω → ℝ^{d × t}` (specifically rescaled compositions `S = α (S₁ S₂)`
and `T = α (T₂ T₁)` of CountSketch and dense Rademacher JL matrices) such that:
1. for every `A : Matrix (Fin n) (Fin d) ℝ`, with probability at least `2 / 3`,
   `‖A - A_k‖_F² ≤ ‖S A T - [S A T]_k‖_F² ≤ (1 + ε) ‖A - A_k‖_F²`;
2. the explicit bilinear evaluation cost `bilinearSketchOps A s m₂` satisfies
   `bilinearSketchOps A s m₂ ≤ nnz(A) + C_time * (k / ε)⁶`. -/
theorem thm_bilinear_upper_bound :
    ∃ C_dim C_time : ℝ, 0 < C_dim ∧ 0 < C_time ∧
      ∀ {n d k : ℕ}, 1 ≤ k → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
        ∃ (s m₂ : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
          (_ : IsProbabilityMeasure P)
          (S : Ω → Matrix (Fin s) (Fin n) ℝ) (T : Ω → Matrix (Fin d) (Fin s) ℝ),
          Measurable S ∧ Measurable T ∧
          (s : ℝ) ≤ C_dim * (k : ℝ) / ε ^ 2 ∧
          (∀ A : Matrix (Fin n) (Fin d) ℝ,
            (bilinearSketchOps A s m₂ : ℝ) ≤
              (matrixNnz A : ℝ) + C_time * ((k : ℝ) / ε) ^ 6) ∧
          (∀ A : Matrix (Fin n) (Fin d) ℝ,
            (2 / 3 : ℝ) ≤ P.real { ω |
              rankKResidualSq A k ≤ rankKResidualSq (S ω * A * T ω) k ∧
              rankKResidualSq (S ω * A * T ω) k ≤ (1 + ε) * rankKResidualSq A k }) := by
  let C_dim : ℝ := 500000000000000
  let C_time : ℝ := 2000000000000000000000000000000000000
  refine ⟨C_dim, C_time, by positivity, by positivity, ?_⟩
  intro n d k hk ε hε0 hε1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  let η : ℝ := ε / 20
  have hη0 : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 / 2 := by dsimp [η]; linarith
  have hη_comp : η + η + η * η ≤ ε / 9 := by dsimp [η]; nlinarith
  let δ₀ : ℝ := 1 / 12
  have hδ0 : 0 < δ₀ := by norm_num [δ₀]
  have hδ1 : δ₀ ≤ 1 / 2 := by norm_num [δ₀]
  let m₂ : ℕ := max 1 ⌈(1024 : ℝ) * (k : ℝ) ^ 2 / (η ^ 2 * δ₀)⌉₊
  let s : ℕ := max k ⌈(300000000000 : ℝ) * ((k : ℝ) + Real.log (1 / δ₀)) / η ^ 2⌉₊
  have hm₂_pos : 0 < m₂ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hs_ge_k : k ≤ s := le_max_left _ _
  have hm₂_ge : (1024 : ℝ) * (k : ℝ) ^ 2 / (η ^ 2 * δ₀) ≤ (m₂ : ℝ) := by
    have hmax : ⌈(1024 : ℝ) * (k : ℝ) ^ 2 / (η ^ 2 * δ₀)⌉₊ ≤ m₂ := le_max_right _ _
    exact (Nat.le_ceil _).trans (by exact_mod_cast hmax)
  have hs_ge : (300000000000 : ℝ) * ((k : ℝ) + Real.log (1 / δ₀)) / η ^ 2 ≤ (s : ℝ) := by
    have hmax : ⌈(300000000000 : ℝ) * ((k : ℝ) + Real.log (1 / δ₀)) / η ^ 2⌉₊ ≤ s :=
      le_max_right _ _
    exact (Nat.le_ceil _).trans (by exact_mod_cast hmax)
  have hlog12 : Real.log (1 / δ₀) ≤ 3 := by
    have h12 : (1 / δ₀ : ℝ) = 12 := by norm_num [δ₀]
    rw [h12]
    have h1 : (12 : ℝ) ≤ Real.exp 3 := by
      have he3 : (4 / 3 : ℝ) ≤ Real.exp (1 / 3) := by
        linarith [Real.add_one_le_exp (1 / 3 : ℝ)]
      have hpow3 : (4 / 3 : ℝ) ^ 9 ≤ Real.exp (1 / 3) ^ 9 := pow_le_pow_left₀ (by norm_num) he3 9
      rw [← Real.exp_nat_mul] at hpow3
      have h3'' : (9 : ℕ) * (1 / 3 : ℝ) = 3 := by norm_num
      rw [h3''] at hpow3
      linarith [show (12 : ℝ) ≤ (4 / 3 : ℝ) ^ 9 by norm_num]
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr h1
  have hm₂_le : (m₂ : ℝ) ≤ 5000000 * ((k : ℝ) ^ 2 / ε ^ 2) := by
    have hval : (1024 : ℝ) * (k : ℝ) ^ 2 / (η ^ 2 * δ₀) = 4915200 * ((k : ℝ) ^ 2 / ε ^ 2) := by
      dsimp [η, δ₀]; field_simp [hε0.ne']; ring
    have h1le : (1 : ℝ) ≤ (k : ℝ) ^ 2 / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε0)]; nlinarith
    have hceil : (⌈(1024 : ℝ) * (k : ℝ) ^ 2 / (η ^ 2 * δ₀)⌉₊ : ℝ) ≤
        4915201 * ((k : ℝ) ^ 2 / ε ^ 2) := by
      have hlt := Nat.ceil_lt_add_one
        (show (0 : ℝ) ≤ 1024 * (k : ℝ) ^ 2 / (η ^ 2 * δ₀) by positivity)
      rw [hval] at hlt ⊢
      linarith
    have hm2_cast :
        (m₂ : ℝ) = max (1 : ℝ) (⌈(1024 : ℝ) * (k : ℝ) ^ 2 / (η ^ 2 * δ₀)⌉₊ : ℝ) := by
      dsimp [m₂]; push_cast; rfl
    rw [hm2_cast]
    exact max_le (by linarith) (by linarith)
  have hs_le : (s : ℝ) ≤ C_dim * ((k : ℝ) / ε ^ 2) := by
    have hεsq_le : ε ^ 2 ≤ 1 := by nlinarith
    have h1le : (k : ℝ) ≤ (k : ℝ) / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε0)]; nlinarith
    have h1le' : (1 : ℝ) ≤ (k : ℝ) / ε ^ 2 := hk1.trans h1le
    have hval : (300000000000 : ℝ) * ((k : ℝ) + Real.log (1 / δ₀)) / η ^ 2 ≤
        480000000000000 * ((k : ℝ) / ε ^ 2) := by
      have hnum : (k : ℝ) + Real.log (1 / δ₀) ≤ 4 * (k : ℝ) := by linarith
      calc (300000000000 : ℝ) * ((k : ℝ) + Real.log (1 / δ₀)) / η ^ 2
          ≤ 300000000000 * (4 * (k : ℝ)) / η ^ 2 := by gcongr
        _ = 480000000000000 * ((k : ℝ) / ε ^ 2) := by dsimp [η]; field_simp [hε0.ne']; ring
    have hceil : (⌈(300000000000 : ℝ) * ((k : ℝ) + Real.log (1 / δ₀)) / η ^ 2⌉₊ : ℝ) ≤
        480000000000001 * ((k : ℝ) / ε ^ 2) := by
      have hnn : 0 ≤ (300000000000 : ℝ) * ((k : ℝ) + Real.log (1 / δ₀)) / η ^ 2 := by
        have hlg : 0 ≤ Real.log (1 / δ₀) := Real.log_nonneg (by norm_num [δ₀])
        positivity
      have hlt := Nat.ceil_lt_add_one hnn
      linarith
    have hs_cast : (s : ℝ) =
        max (k : ℝ) (⌈(300000000000 : ℝ) * ((k : ℝ) + Real.log (1 / δ₀)) / η ^ 2⌉₊ : ℝ) := by
      dsimp [s]; push_cast; rfl
    rw [hs_cast]
    exact max_le (by dsimp [C_dim]; linarith) (by dsimp [C_dim]; linarith)
  -- Define the 4-factor finite probability space `Ω = Ω_S2 × Ω_S1 × Ω_T2 × Ω_T1`.
  let Ω_S2 := Fin n → Fin m₂ × Bool
  let Ω_S1 := Fin s × Fin m₂ → Bool
  let Ω_T2 := Fin d → Fin m₂ × Bool
  let Ω_T1 := Fin s × Fin m₂ → Bool
  let Ω := (Ω_S2 × Ω_S1) × (Ω_T2 × Ω_T1)
  have : Nonempty Ω_S2 := ⟨fun _ ↦ (⟨0, hm₂_pos⟩, true)⟩
  have : Nonempty Ω_S1 := ⟨fun _ ↦ true⟩
  have : Nonempty Ω_T2 := ⟨fun _ ↦ (⟨0, hm₂_pos⟩, true)⟩
  have : Nonempty Ω_T1 := ⟨fun _ ↦ true⟩
  have : Nonempty Ω := inferInstance
  let : MeasurableSpace Ω := ⊤
  have : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  let P : Measure Ω := (Fintype.card Ω : ℝ≥0∞)⁻¹ • (Measure.count : Measure Ω)
  have : IsProbabilityMeasure P := isProbabilityMeasure_uniformFin
  let α : ℝ := (Real.sqrt (1 - ε / 9))⁻¹
  let S2_fn : Ω_S2 → Matrix (Fin m₂) (Fin n) ℝ := countSketchMatrix m₂ n
  let S1_fn : Ω_S1 → Matrix (Fin s) (Fin m₂) ℝ :=
    fun b ↦ denseJLMatrix s m₂ fun p ↦ csSign (b p)
  let T2_fn : Ω_T2 → Matrix (Fin m₂) (Fin d) ℝ := countSketchMatrix m₂ d
  let T1_fn : Ω_T1 → Matrix (Fin s) (Fin m₂) ℝ :=
    fun b ↦ denseJLMatrix s m₂ fun p ↦ csSign (b p)
  let S : Ω → Matrix (Fin s) (Fin n) ℝ := fun ω ↦ α • (S1_fn ω.1.2 * S2_fn ω.1.1)
  let T : Ω → Matrix (Fin d) (Fin s) ℝ := fun ω ↦ α • ((T1_fn ω.2.2 * T2_fn ω.2.1)ᵀ)
  refine ⟨s, m₂, Ω, inferInstance, P, inferInstance, S, T,
    measurable_of_finite S, measurable_of_finite T, by simpa [mul_div_assoc] using hs_le, ?_, ?_⟩
  · -- Arithmetic operation count bound: `nnz(A) + s m₂² + s² m₂ ≤ nnz(A) + C_time (k / ε)⁶`.
    intro A
    dsimp only [bilinearSketchOps]
    push_cast
    have hk2 : (k : ℝ) / ε ^ 2 ≤ ((k : ℝ) / ε) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hε0) (sq_pos_of_pos hε0)]
      have hkle : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hkle (sq_nonneg ε)
    have hs_le' : (s : ℝ) ≤ C_dim * ((k : ℝ) / ε) ^ 2 := hs_le.trans (by gcongr)
    have hm₂_le' : (m₂ : ℝ) ≤ 5000000 * ((k : ℝ) / ε) ^ 2 := by
      rwa [div_pow]
    have ht1 : (s : ℝ) * (m₂ : ℝ) * (m₂ : ℝ) ≤
        (C_dim * 5000000 * 5000000) * ((k : ℝ) / ε) ^ 6 := by
      have h1 : (s : ℝ) * (m₂ : ℝ) ≤
          (C_dim * ((k : ℝ) / ε) ^ 2) * (5000000 * ((k : ℝ) / ε) ^ 2) :=
        mul_le_mul hs_le' hm₂_le' (Nat.cast_nonneg _) (by positivity)
      have h2 := mul_le_mul h1 hm₂_le' (Nat.cast_nonneg _) (by positivity)
      calc (s : ℝ) * (m₂ : ℝ) * (m₂ : ℝ)
          ≤ C_dim * ((k : ℝ) / ε) ^ 2 * (5000000 * ((k : ℝ) / ε) ^ 2) *
              (5000000 * ((k : ℝ) / ε) ^ 2) := h2
        _ = (C_dim * 5000000 * 5000000) * ((k : ℝ) / ε) ^ 6 := by ring
    have ht2 : (s : ℝ) * (m₂ : ℝ) * (s : ℝ) ≤
        (C_dim * 5000000 * C_dim) * ((k : ℝ) / ε) ^ 6 := by
      have h1 : (s : ℝ) * (m₂ : ℝ) ≤
          (C_dim * ((k : ℝ) / ε) ^ 2) * (5000000 * ((k : ℝ) / ε) ^ 2) :=
        mul_le_mul hs_le' hm₂_le' (Nat.cast_nonneg _) (by positivity)
      have h2 := mul_le_mul h1 hs_le' (Nat.cast_nonneg _) (by positivity)
      calc (s : ℝ) * (m₂ : ℝ) * (s : ℝ)
          ≤ C_dim * ((k : ℝ) / ε) ^ 2 * (5000000 * ((k : ℝ) / ε) ^ 2) *
              (C_dim * ((k : ℝ) / ε) ^ 2) := h2
        _ = (C_dim * 5000000 * C_dim) * ((k : ℝ) / ε) ^ 6 := by ring
    have hcoeff : C_dim * 5000000 * 5000000 + C_dim * 5000000 * C_dim ≤ C_time := by
      norm_num [C_dim, C_time]
    have hsum := mul_le_mul_of_nonneg_right hcoeff (show (0 : ℝ) ≤ ((k : ℝ) / ε) ^ 6 by positivity)
    linarith
  · -- Accuracy bound with probability `≥ 2 / 3`.
    intro A
    by_cases hlt : d < k ∨ n < k
    · have hfull : { ω : Ω | rankKResidualSq A k ≤ rankKResidualSq (S ω * A * T ω) k ∧
          rankKResidualSq (S ω * A * T ω) k ≤ (1 + ε) * rankKResidualSq A k } = Set.univ := by
        ext ω
        obtain ⟨h1, h2⟩ := rankKResidualSq_mul_eq_zero_of_lt A (S ω) (T ω) hlt
        simp [h1, h2]
      rw [hfull, probReal_univ]; norm_num
    push Not at hlt
    obtain ⟨hkd, _hkn⟩ := hlt
    classical
    -- Finite counting bounds for each of the 4 independent PCP stages.
    have h11 : (11 / 12 : ℝ) = 1 - δ₀ := by norm_num [δ₀]
    have hcard_S2 : ∀ {c : ℕ} (M : Matrix (Fin n) (Fin c) ℝ),
        (11 / 12 : ℝ) * (Fintype.card Ω_S2 : ℝ) ≤
          ((Finset.univ.filter fun ω : Ω_S2 ↦ IsColumnPCP M η 0 k (S2_fn ω)).card : ℝ) := by
      intro c M
      have hp := countSketch_isColumnPCP_explicit hk hη0 hη1 hδ0 (by norm_num [δ₀]) hm₂_ge M
      have hcs : countSketchMeasure m₂ n =
          (((Fintype.card Ω_S2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Ω_S2))).map S2_fn :=
        countSketchMeasure_eq_map hm₂_pos
      rw [hcs, ← h11] at hp
      exact uniformFin_card_ge_of_map_real S2_fn { X | IsColumnPCP M η 0 k X } hp
    have hcard_S1 : ∀ {c : ℕ} (M : Matrix (Fin m₂) (Fin c) ℝ),
        (11 / 12 : ℝ) * (Fintype.card Ω_S1 : ℝ) ≤
          ((Finset.univ.filter fun ω : Ω_S1 ↦ IsColumnPCP M η 0 k (S1_fn ω)).card : ℝ) := by
      intro c M
      have hp := denseJL_isColumnPCP_explicit hk hη0 hη1 hδ0 hδ1 hs_ge M
      rw [denseJLMeasure_eq_map_bool s m₂, ← h11] at hp
      exact uniformFin_card_ge_of_map_real S1_fn { X | IsColumnPCP M η 0 k X } hp
    have hcard_T2 : ∀ {c : ℕ} (M : Matrix (Fin d) (Fin c) ℝ),
        (11 / 12 : ℝ) * (Fintype.card Ω_T2 : ℝ) ≤
          ((Finset.univ.filter fun ω : Ω_T2 ↦ IsColumnPCP M η 0 k (T2_fn ω)).card : ℝ) := by
      intro c M
      have hp := countSketch_isColumnPCP_explicit hk hη0 hη1 hδ0 (by norm_num [δ₀]) hm₂_ge M
      have hcs : countSketchMeasure m₂ d =
          (((Fintype.card Ω_T2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Ω_T2))).map T2_fn :=
        countSketchMeasure_eq_map hm₂_pos
      rw [hcs, ← h11] at hp
      exact uniformFin_card_ge_of_map_real T2_fn { X | IsColumnPCP M η 0 k X } hp
    have hcard_T1 : ∀ {c : ℕ} (M : Matrix (Fin m₂) (Fin c) ℝ),
        (11 / 12 : ℝ) * (Fintype.card Ω_T1 : ℝ) ≤
          ((Finset.univ.filter fun ω : Ω_T1 ↦ IsColumnPCP M η 0 k (T1_fn ω)).card : ℝ) := by
      intro c M
      have hp := denseJL_isColumnPCP_explicit hk hη0 hη1 hδ0 hδ1 hs_ge M
      rw [denseJLMeasure_eq_map_bool s m₂, ← h11] at hp
      exact uniformFin_card_ge_of_map_real T1_fn { X | IsColumnPCP M η 0 k X } hp
    -- Define the 4-stage good predicate `Good : Ω → Prop`.
    let Good : Ω → Prop := fun ω ↦
      IsColumnPCP A η 0 k (S2_fn ω.1.1) ∧
      IsColumnPCP (S2_fn ω.1.1 * A) η 0 k (S1_fn ω.1.2) ∧
      IsColumnPCP ((S ω * A)ᵀ) η 0 k (T2_fn ω.2.1) ∧
      IsColumnPCP (T2_fn ω.2.1 * (S ω * A)ᵀ) η 0 k (T1_fn ω.2.2)
    have hGood_imp : ∀ ω : Ω, Good ω →
        rankKResidualSq A k ≤ rankKResidualSq (S ω * A * T ω) k ∧
        rankKResidualSq (S ω * A * T ω) k ≤ (1 + ε) * rankKResidualSq A k := by
      intro ω ⟨hS2, hS1, hT2, hT1⟩
      have hS_pcp : IsColumnPCP A (ε / 9) 0 k (S1_fn ω.1.2 * S2_fn ω.1.1) :=
        isColumnPCP_mono_eps hη_comp (pcp_comp hη0.le (by linarith) hS2 hS1)
      have hε3_0 : 0 < ε / 3 := by positivity
      have hε3_1 : ε / 3 ≤ 1 := by linarith
      have hS_pcp' : IsColumnPCP A ((ε / 3) / 3) 0 k (S1_fn ω.1.2 * S2_fn ω.1.1) := by
        simpa [show (ε / 3) / 3 = ε / 9 by ring] using hS_pcp
      have hleft := lem_one_side_rescaled hε3_0 hε3_1 hkd hS_pcp'
      dsimp only at hleft
      have hS_eq : S ω = (Real.sqrt (1 - (ε / 3) / 3))⁻¹ • (S1_fn ω.1.2 * S2_fn ω.1.1) := by
        simp [S, α, show (ε / 3) / 3 = ε / 9 by ring]
      rw [← hS_eq] at hleft
      have hT_pcp : IsColumnPCP ((S ω * A)ᵀ) (ε / 9) 0 k (T1_fn ω.2.2 * T2_fn ω.2.1) :=
        isColumnPCP_mono_eps hη_comp (pcp_comp hη0.le (by linarith) hT2 hT1)
      have hT_pcp' : IsColumnPCP ((S ω * A)ᵀ) ((ε / 3) / 3) 0 k (T1_fn ω.2.2 * T2_fn ω.2.1) := by
        simpa [show (ε / 3) / 3 = ε / 9 by ring] using hT_pcp
      have hright := lem_one_side_rescaled hε3_0 hε3_1 hs_ge_k hT_pcp'
      dsimp only at hright
      have hT_eq : (Real.sqrt (1 - (ε / 3) / 3))⁻¹ • (T1_fn ω.2.2 * T2_fn ω.2.1) * (S ω * A)ᵀ =
          (S ω * A * T ω)ᵀ := by
        simp only [T, α, show (ε / 3) / 3 = ε / 9 by ring, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_transpose]
      rw [hT_eq, rankKResidualSq_transpose, rankKResidualSq_transpose] at hright
      constructor
      · exact hleft.1.trans hright.1
      · calc rankKResidualSq (S ω * A * T ω) k
            ≤ (1 + ε / 3) * rankKResidualSq (S ω * A) k := hright.2
          _ ≤ (1 + ε / 3) * ((1 + ε / 3) * rankKResidualSq A k) :=
              mul_le_mul_of_nonneg_left hleft.2 (by positivity)
          _ ≤ (1 + ε) * rankKResidualSq A k := by
              have hnn := rankKResidualSq_nonneg A k
              have hfac : (1 + ε / 3) * (1 + ε / 3) ≤ 1 + ε := by nlinarith
              nlinarith
    -- Iterated finite counting: `|Good| ≥ (11/12)⁴ * |Ω| ≥ (2/3) * |Ω|`.
    have hcount_good : (2 / 3 : ℝ) * (Fintype.card Ω : ℝ) ≤
        ((Finset.univ.filter Good).card : ℝ) := by
      have hsum_eq : ((Finset.univ.filter Good).card : ℝ) =
          ∑ ωS2 : Ω_S2, ∑ ωS1 : Ω_S1, ∑ ωT2 : Ω_T2, ∑ ωT1 : Ω_T1,
            if Good ((ωS2, ωS1), (ωT2, ωT1)) then (1 : ℝ) else 0 := by
        rw [Finset.card_filter, Nat.cast_sum]
        simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ωS2 _ ↦ Finset.sum_congr rfl fun ωS1 _ ↦ ?_
        rw [Fintype.sum_prod_type]
      rw [hsum_eq]
      have h4 : ∀ (ωS2 : Ω_S2) (ωS1 : Ω_S1) (ωT2 : Ω_T2),
          IsColumnPCP A η 0 k (S2_fn ωS2) →
          IsColumnPCP (S2_fn ωS2 * A) η 0 k (S1_fn ωS1) →
          IsColumnPCP ((S ((ωS2, ωS1), (ωT2, Classical.arbitrary Ω_T1)) * A)ᵀ) η 0 k (T2_fn ωT2) →
          (11 / 12 : ℝ) * (Fintype.card Ω_T1 : ℝ) ≤
            ∑ ωT1 : Ω_T1, if Good ((ωS2, ωS1), (ωT2, ωT1)) then (1 : ℝ) else 0 := by
        intro ωS2 ωS1 ωT2 h1 h2 h3
        have hS_indep : ∀ ωT1 : Ω_T1,
            S ((ωS2, ωS1), (ωT2, ωT1)) = S ((ωS2, ωS1), (ωT2, Classical.arbitrary Ω_T1)) :=
          fun _ ↦ rfl
        have hrew : (∑ ωT1 : Ω_T1, if Good ((ωS2, ωS1), (ωT2, ωT1)) then (1 : ℝ) else 0) =
            ((Finset.univ.filter fun ωT1 : Ω_T1 ↦
              IsColumnPCP (T2_fn ωT2 *
                (S ((ωS2, ωS1), (ωT2, Classical.arbitrary Ω_T1)) * A)ᵀ) η 0 k (T1_fn ωT1)).card :
              ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun ωT1 _ ↦ ?_
          have hiff : Good ((ωS2, ωS1), (ωT2, ωT1)) ↔
              IsColumnPCP (T2_fn ωT2 *
                (S ((ωS2, ωS1), (ωT2, Classical.arbitrary Ω_T1)) * A)ᵀ) η 0 k (T1_fn ωT1) := by
            simp only [Good, hS_indep ωT1, h1, h2, h3, true_and]
          simp [hiff]
        rw [hrew]
        exact hcard_T1 _
      have h3 : ∀ (ωS2 : Ω_S2) (ωS1 : Ω_S1),
          IsColumnPCP A η 0 k (S2_fn ωS2) →
          IsColumnPCP (S2_fn ωS2 * A) η 0 k (S1_fn ωS1) →
          (11 / 12 : ℝ) ^ 2 * (Fintype.card Ω_T2 : ℝ) * (Fintype.card Ω_T1 : ℝ) ≤
            ∑ ωT2 : Ω_T2, ∑ ωT1 : Ω_T1,
              if Good ((ωS2, ωS1), (ωT2, ωT1)) then (1 : ℝ) else 0 := by
        intro ωS2 ωS1 h1 h2
        let SA_mat : Matrix (Fin s) (Fin d) ℝ := α • (S1_fn ωS1 * S2_fn ωS2) * A
        let G3 : Finset Ω_T2 := Finset.univ.filter fun ωT2 ↦ IsColumnPCP (SA_matᵀ) η 0 k (T2_fn ωT2)
        calc (11 / 12 : ℝ) ^ 2 * (Fintype.card Ω_T2 : ℝ) * (Fintype.card Ω_T1 : ℝ)
            = ((11 / 12 : ℝ) * (Fintype.card Ω_T2 : ℝ)) *
                ((11 / 12 : ℝ) * (Fintype.card Ω_T1 : ℝ)) := by ring
          _ ≤ (G3.card : ℝ) * ((11 / 12 : ℝ) * (Fintype.card Ω_T1 : ℝ)) :=
              mul_le_mul_of_nonneg_right (hcard_T2 SA_matᵀ) (by positivity)
          _ = ∑ _ωT2 ∈ G3, (11 / 12 : ℝ) * (Fintype.card Ω_T1 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ ωT2 ∈ G3, ∑ ωT1 : Ω_T1,
                if Good ((ωS2, ωS1), (ωT2, ωT1)) then (1 : ℝ) else 0 :=
              Finset.sum_le_sum fun ωT2 hωT2 ↦
                h4 ωS2 ωS1 ωT2 h1 h2 (Finset.mem_filter.mp hωT2).2
          _ ≤ ∑ ωT2 : Ω_T2, ∑ ωT1 : Ω_T1,
                if Good ((ωS2, ωS1), (ωT2, ωT1)) then (1 : ℝ) else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G3) fun _ _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
      have h2 : ∀ ωS2 : Ω_S2, IsColumnPCP A η 0 k (S2_fn ωS2) →
          (11 / 12 : ℝ) ^ 3 * (Fintype.card Ω_S1 : ℝ) *
              (Fintype.card Ω_T2 : ℝ) * (Fintype.card Ω_T1 : ℝ) ≤
            ∑ ωS1 : Ω_S1, ∑ ωT2 : Ω_T2, ∑ ωT1 : Ω_T1,
              if Good ((ωS2, ωS1), (ωT2, ωT1)) then (1 : ℝ) else 0 := by
        intro ωS2 h1
        let G2 : Finset Ω_S1 :=
          Finset.univ.filter fun ωS1 ↦ IsColumnPCP (S2_fn ωS2 * A) η 0 k (S1_fn ωS1)
        calc (11 / 12 : ℝ) ^ 3 * (Fintype.card Ω_S1 : ℝ) *
              (Fintype.card Ω_T2 : ℝ) * (Fintype.card Ω_T1 : ℝ)
            = ((11 / 12 : ℝ) * (Fintype.card Ω_S1 : ℝ)) *
                ((11 / 12 : ℝ) ^ 2 * (Fintype.card Ω_T2 : ℝ) * (Fintype.card Ω_T1 : ℝ)) := by ring
          _ ≤ (G2.card : ℝ) *
                ((11 / 12 : ℝ) ^ 2 * (Fintype.card Ω_T2 : ℝ) * (Fintype.card Ω_T1 : ℝ)) :=
              mul_le_mul_of_nonneg_right (hcard_S1 (S2_fn ωS2 * A)) (by positivity)
          _ = ∑ _ωS1 ∈ G2,
                (11 / 12 : ℝ) ^ 2 * (Fintype.card Ω_T2 : ℝ) * (Fintype.card Ω_T1 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ ωS1 ∈ G2, ∑ ωT2 : Ω_T2, ∑ ωT1 : Ω_T1,
                if Good ((ωS2, ωS1), (ωT2, ωT1)) then (1 : ℝ) else 0 :=
              Finset.sum_le_sum fun ωS1 hωS1 ↦ h3 ωS2 ωS1 h1 (Finset.mem_filter.mp hωS1).2
          _ ≤ ∑ ωS1 : Ω_S1, ∑ ωT2 : Ω_T2, ∑ ωT1 : Ω_T1,
                if Good ((ωS2, ωS1), (ωT2, ωT1)) then (1 : ℝ) else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G2) fun _ _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
      let G1 : Finset Ω_S2 := Finset.univ.filter fun ωS2 ↦ IsColumnPCP A η 0 k (S2_fn ωS2)
      have hcard_prod : (Fintype.card Ω : ℝ) = (Fintype.card Ω_S2 : ℝ) * (Fintype.card Ω_S1 : ℝ) *
          (Fintype.card Ω_T2 : ℝ) * (Fintype.card Ω_T1 : ℝ) := by
        dsimp [Ω]; simp only [Fintype.card_prod, Nat.cast_mul]; ring
      calc (2 / 3 : ℝ) * (Fintype.card Ω : ℝ)
          ≤ (11 / 12 : ℝ) ^ 4 * (Fintype.card Ω : ℝ) :=
            mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
        _ = ((11 / 12 : ℝ) * (Fintype.card Ω_S2 : ℝ)) *
              ((11 / 12 : ℝ) ^ 3 * (Fintype.card Ω_S1 : ℝ) *
                (Fintype.card Ω_T2 : ℝ) * (Fintype.card Ω_T1 : ℝ)) := by rw [hcard_prod]; ring
        _ ≤ (G1.card : ℝ) *
              ((11 / 12 : ℝ) ^ 3 * (Fintype.card Ω_S1 : ℝ) *
                (Fintype.card Ω_T2 : ℝ) * (Fintype.card Ω_T1 : ℝ)) :=
            mul_le_mul_of_nonneg_right (hcard_S2 A) (by positivity)
        _ = ∑ _ωS2 ∈ G1,
              (11 / 12 : ℝ) ^ 3 * (Fintype.card Ω_S1 : ℝ) *
                (Fintype.card Ω_T2 : ℝ) * (Fintype.card Ω_T1 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ωS2 ∈ G1, ∑ ωS1 : Ω_S1, ∑ ωT2 : Ω_T2, ∑ ωT1 : Ω_T1,
              if Good ((ωS2, ωS1), (ωT2, ωT1)) then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun ωS2 hωS2 ↦ h2 ωS2 (Finset.mem_filter.mp hωS2).2
        _ ≤ ∑ ωS2 : Ω_S2, ∑ ωS1 : Ω_S1, ∑ ωT2 : Ω_T2, ∑ ωT1 : Ω_T1,
              if Good ((ωS2, ωS1), (ωT2, ωT1)) then (1 : ℝ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G1) fun _ _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    have hP_good : P.real (Finset.univ.filter Good : Finset Ω) =
        ((Finset.univ.filter Good).card : ℝ) / (Fintype.card Ω : ℝ) := by
      rw [Measure.real, smul_apply, smul_eq_mul,
        Measure.count_apply_finset' MeasurableSet.of_discrete, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_inv_mul]
    have hsub : ((Finset.univ.filter Good : Finset Ω) : Set Ω) ⊆
        { ω | rankKResidualSq A k ≤ rankKResidualSq (S ω * A * T ω) k ∧
              rankKResidualSq (S ω * A * T ω) k ≤ (1 + ε) * rankKResidualSq A k } := by
      intro ω hω
      exact hGood_imp ω (Finset.mem_filter.mp hω).2
    have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    calc (2 / 3 : ℝ)
        ≤ ((Finset.univ.filter Good).card : ℝ) / (Fintype.card Ω : ℝ) :=
          (le_div_iff₀ hcard_pos).mpr hcount_good
      _ = P.real (Finset.univ.filter Good : Finset Ω) := hP_good.symm
      _ ≤ P.real { ω | rankKResidualSq A k ≤ rankKResidualSq (S ω * A * T ω) k ∧
            rankKResidualSq (S ω * A * T ω) k ≤ (1 + ε) * rankKResidualSq A k } :=
          measureReal_mono hsub

/-! ### Unconditional non-degenerate joint-hypothesis witnesses for Section 3 -/

/-- Non-degenerate witness for **Theorem 3.7** (`thm_bilinear_upper_bound`) on a full-rank
`4 × 4` matrix `A = diag(3, 2, 1, 1)` at `k = 2`, `ε = 1 / 4`, where `‖A - A₂‖_F² = 2 > 0`
and `nnz(A) = 4`. -/
theorem thm_bilinear_upper_bound_witness :
    let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![3, 2, 1, 1]
    0 < rankKResidualSq A 2 ∧ matrixNnz A = 4 ∧
      ∃ (s : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (_ : IsProbabilityMeasure P)
        (S : Ω → Matrix (Fin s) (Fin 4) ℝ) (T : Ω → Matrix (Fin 4) (Fin s) ℝ),
        (2 / 3 : ℝ) ≤ P.real { ω |
          rankKResidualSq A 2 ≤ rankKResidualSq (S ω * A * T ω) 2 ∧
          rankKResidualSq (S ω * A * T ω) 2 ≤ (5 / 4 : ℝ) * rankKResidualSq A 2 } := by
  intro A
  obtain ⟨C_dim, C_time, _, _, hthm⟩ := thm_bilinear_upper_bound
  obtain ⟨s, _m₂, Ω, mΩ, P, hP, S, T, _, _, _, _, hacc⟩ :=
    hthm (n := 4) (d := 4) (k := 2) (by omega) (ε := 1 / 4) (by norm_num) (by norm_num)
  have hres_pos : 0 < rankKResidualSq A 2 := by
    by_contra hle
    push Not at hle
    have h0 : rankKResidualSq A 2 = 0 := le_antisymm hle (rankKResidualSq_nonneg A 2)
    have hdet : A.det ≠ 0 := by
      simp [A, Matrix.det_diagonal, Fin.prod_univ_four]
    have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
    obtain ⟨P, hP_proj, hP_eq⟩ := exists_orthProjRank_residual_eq A (by omega : 2 ≤ 4)
    rw [h0] at hP_eq
    open scoped Matrix.Norms.Frobenius in
    have hnorm0 : ‖A * (1 - P)‖ = 0 := by nlinarith [norm_nonneg (A * (1 - P))]
    have hmul0 : A * (1 - P) = 0 := norm_eq_zero.mp hnorm0
    have h1P : (1 - P : Matrix (Fin 4) (Fin 4) ℝ) = 0 := by
      have hinv : A⁻¹ * (A * (1 - P)) = 1 - P := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
      rw [← hinv, hmul0, Matrix.mul_zero]
    have hP1 : P = 1 := (sub_eq_zero.mp h1P).symm
    have hP_rank : P.rank = 4 := by
      rw [hP1, Matrix.rank_one, Fintype.card_fin]
    have := hP_proj.2.2
    omega
  have hnnz : matrixNnz A = 4 := by
    classical
    have hfilt : (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ A p.1 p.2 ≠ 0) =
        {(0, 0), (1, 1), (2, 2), (3, 3)} := by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [A]
    rw [matrixNnz, show @Finset.filter _ (fun p : Fin 4 × Fin 4 ↦ A p.1 p.2 ≠ 0)
        (Classical.decPred _) Finset.univ =
        (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ A p.1 p.2 ≠ 0) from
        Finset.filter_congr_decidable _ _ _, hfilt]
    decide
  refine ⟨hres_pos, hnnz, s, Ω, mΩ, P, hP, S, T, ?_⟩
  have h54 : (1 : ℝ) + 1 / 4 = 5 / 4 := by norm_num
  simpa only [h54] using hacc A

private theorem measurable_rankKResidual_ub {m n : ℕ} (k : ℕ) :
    Measurable fun A : Matrix (Fin m) (Fin n) ℝ ↦ rankKResidual A k := by
  have hsing : ∀ idx : Fin (min m n),
      Measurable fun G : Matrix (Fin m) (Fin n) ℝ ↦ singVal G idx := by
    intro idx
    let e := TauCeti.matrixVecMeasurableEquiv (m := Fin m) (n := Fin n) (α := ℝ) 2
    have he_entry : ∀ (w : EuclideanSpace ℝ (Fin n × Fin m)) (i : Fin m) (j : Fin n),
        (e.symm w) i j = w (j, i) := by
      intro w i j
      have hw := e.apply_symm_apply w
      have hji := congrFun (congrArg WithLp.ofLp hw) (j, i)
      simp only [e, TauCeti.matrixVecMeasurableEquiv_apply, Matrix.vec] at hji
      exact hji
    have hcont : Continuous fun v : EuclideanSpace ℝ (Fin n × Fin m) ↦ singVal (e.symm v) idx := by
      refine Metric.continuous_iff.mpr fun v η hη ↦ ⟨η, hη, fun w hwv ↦ ?_⟩
      have hlip := abs_singVal_sub_le_spectralOpNorm (e.symm w) (e.symm v) idx
      have hop_le : spectralOpNorm (e.symm w - e.symm v) ≤ ‖w - v‖ := by
        rw [spectralOpNorm_eq_opNorm_toEuclideanLin]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
        change ‖Matrix.toEuclideanLin (e.symm w - e.symm v) x‖ ≤ ‖w - v‖ * ‖x‖
        have hsq : ‖Matrix.toEuclideanLin (e.symm w - e.symm v) x‖ ^ 2 ≤
            (‖w - v‖ * ‖x‖) ^ 2 := by
          rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            Matrix.sub_apply, he_entry, Real.norm_eq_abs, sq_abs]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
            (fun j ↦ (w - v) (j, i)) (fun j ↦ x j)
          simpa [PiLp.sub_apply] using hcs
        nlinarith [norm_nonneg (Matrix.toEuclideanLin (e.symm w - e.symm v) x),
          mul_nonneg (norm_nonneg (w - v)) (norm_nonneg x)]
      have hdist : spectralOpNorm (e.symm w - e.symm v) ≤ dist w v := by
        rwa [dist_eq_norm]
      simpa [Real.dist_eq] using (hlip.trans hdist).trans_lt hwv
    have hcomp : (fun G : Matrix (Fin m) (Fin n) ℝ ↦ singVal G idx) =
        (fun v : EuclideanSpace ℝ (Fin n × Fin m) ↦ singVal (e.symm v) idx) ∘ ⇑e := by
      ext G; simp
    rw [hcomp]
    exact hcont.measurable.comp e.measurable
  simp_rw [rankKResidual_eq_sqrt, rankKResidualSq_eq_sum]
  refine Real.continuous_sqrt.measurable.comp (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  split_ifs
  · exact (hsing i).pow_const 2
  · exact measurable_const

/-- Non-degenerate witness showing the hypotheses of **Theorem 3.1** (`thm_lower_bound`) and
**Theorem 3.3** (`thm_lower_bound_one_side`) are jointly satisfiable on a nontrivial matrix
dimension `n ≥ C₀ k / ε²` (using the identity bilinear/linear sketch with `s = t = n`,
`s_lin = n²`, and exact residual computation `alg _ M = rankKResidual M k`). -/
theorem thm_lower_bound_joint_witness :
    ∃ (C₀ c₁ : ℝ), 0 < C₀ ∧ 0 < c₁ ∧
      ∀ {n k : ℕ}, 1 ≤ k → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 3 →
        C₀ * (k : ℝ) / ε ^ 2 ≤ (n : ℝ) →
        c₁ * (k : ℝ) / ε ^ 2 ≤ (n : ℝ) ∧ c₁ * (k : ℝ) ^ 2 / ε ^ 2 ≤ ((n * n : ℕ) : ℝ) := by
  obtain ⟨C₀b, c₁b, hC0b, hc1b, hbi⟩ := thm_lower_bound
  obtain ⟨C₀l, c₁l, hC0l, hc1l, hlin⟩ := thm_lower_bound_one_side
  refine ⟨max C₀b C₀l, min c₁b c₁l, by positivity, by positivity, ?_⟩
  intro n k hk ε hε0 hε1 hn
  have hnb : C₀b * (k : ℝ) / ε ^ 2 ≤ (n : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg k))
      (inv_nonneg.mpr (sq_nonneg ε))).trans (by simpa [div_eq_mul_inv] using hn)
  have hnl : C₀l * (k : ℝ) / ε ^ 2 ≤ (n : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg k))
      (inv_nonneg.mpr (sq_nonneg ε))).trans (by simpa [div_eq_mul_inv] using hn)
  -- Bilinear witness on `Unit` with `S = T = 1` and exact decoder `M ↦ rankKResidual M k`.
  have hbi_res := hbi (Ω := Unit) (P := Measure.dirac ()) (n := n) (k := k) (s := n) (t := n)
    hk hε0 hε1 hnb
    (fun _ ↦ 1) measurable_const (fun _ ↦ 1) measurable_const
    (fun _ _ M ↦ rankKResidual M k) ((measurable_rankKResidual_ub k).comp measurable_snd)
    fun A ↦ by
      have hset : { _ω : Unit |
          (1 - ε) * rankKResidual A k ≤ rankKResidual (1 * A * 1) k ∧
          rankKResidual (1 * A * 1) k ≤ (1 + ε) * rankKResidual A k } = Set.univ := by
        ext _
        have hnn := rankKResidual_nonneg A k
        simp only [Matrix.one_mul, Matrix.mul_one, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact ⟨by nlinarith, by nlinarith⟩
      rw [hset, probReal_univ]; norm_num
  -- General linear sketch witness on `Unit` with identity vectorization.
  let e : Fin (n * n) ≃ Fin n × Fin n := finProdFinEquiv.symm
  let S_id : Matrix (Fin (n * n)) (Fin n × Fin n) ℝ :=
    Matrix.of fun a p ↦ if e a = p then 1 else 0
  let unvec : (Fin (n * n) → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
    fun v r c ↦ v (e.symm (r, c))
  have hunvec_eq : ∀ A : Matrix (Fin n) (Fin n) ℝ, unvec (sketchApply S_id A) = A := by
    intro A; ext r c
    simp only [unvec, sketchApply_apply, S_id, Matrix.of_apply, Equiv.apply_symm_apply]
    rw [Finset.sum_eq_single (r, c)]
    · simp
    · intro p _ hne; simp [Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hunvec_meas : Measurable unvec := by
    refine Measurable.of_eval fun r ↦ Measurable.of_eval fun c ↦ ?_
    exact measurable_pi_apply (e.symm (r, c))
  have hlin_res := hlin (Ω := Unit) (P := Measure.dirac ()) (n := n) (k := k) (s := n * n)
    hk hε0 hε1 hnl
    (fun _ ↦ S_id) measurable_const
    (fun _ v ↦ rankKResidual (unvec v) k)
    (((measurable_rankKResidual_ub k).comp hunvec_meas).comp measurable_snd)
    fun A ↦ by
      have hset : { _ω : Unit |
          (1 - ε) * rankKResidual A k ≤ rankKResidual (unvec (sketchApply S_id A)) k ∧
          rankKResidual (unvec (sketchApply S_id A)) k ≤ (1 + ε) * rankKResidual A k } =
          Set.univ := by
        ext _
        have hnn := rankKResidual_nonneg A k
        simp only [hunvec_eq A, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact ⟨by nlinarith, by nlinarith⟩
      rw [hset, probReal_univ]; norm_num
  constructor
  · exact le_trans (by gcongr; exact min_le_left _ _) hbi_res.1
  · exact le_trans (by gcongr; exact min_le_right _ _) hlin_res

end

end Papers.arxiv_2408_08494
