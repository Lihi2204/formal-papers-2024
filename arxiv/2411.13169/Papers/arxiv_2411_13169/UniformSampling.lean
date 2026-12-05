module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Wang, Li Shen, Zerui Tao, Yan Sun,
   Guodong Zheng, Dacheng Tao, "A Unified Analysis for Finite Weight Averaging",
   arXiv:2411.13169 (v1), https://arxiv.org/abs/2411.13169. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13169.Defs
public import Mathlib.Probability.UniformOn

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform Sampling With Replacement Over Finite Datasets

Product probability measure and trajectory-indexing infrastructure for `T`-step uniform sampling
with replacement from a dataset of size `n`, used throughout the convex and non-convex stability
analyses of *A Unified Analysis for Finite Weight Averaging* (`arXiv:2411.13169v1`) under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2411.13169».unifIdxMeasure`,
  `Papers.«arxiv-2411.13169».integral_unifIdxMeasure`,
  `Papers.«arxiv-2411.13169».integral_unifIdxMeasure_snoc`,
  `Papers.«arxiv-2411.13169».unifIdxMeasure_prob_hit_le`: finite-horizon uniform-with-replacement
  product measure on `Fin T → Fin n`, single-step `Fin.snoc` expectation splitting, and hitting-time
  union bound.
* `Papers.«arxiv-2411.13169».extendIdx`,
  `Papers.«arxiv-2411.13169».integral_unifIdxMeasure_comp_restrict`,
  `Papers.«arxiv-2411.13169».integral_unifIdxMeasure_lift`: canonical zero-padded extension of
  `Fin T → Fin n` to `ℕ → Fin n` and prefix marginalization identities.
* `Papers.«arxiv-2411.13169».isUniformlyStable_unifIdx_of_integral_abs_sub_le`,
  `Papers.«arxiv-2411.13169».generalization_in_expectation_unifIdx`: bridge from expected
  absolute loss differences under `unifIdxMeasure n T` to `IsUniformlyStable` and expected
  generalization error `genError`.

## Source correspondence

Corresponds to `preliminary.tex:50-52, 91-112` and
`appendix.tex:95-115` (`arXiv:2411.13169v1`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2411_13169

section UniformMeasure

/-- Uniform product probability measure over `T` i.i.d. draws from `Fin n`
(`ProbabilityTheory.uniformOn Set.univ`). -/
def unifIdxMeasure (n T : ℕ) : Measure (Fin T → Fin n) :=
  Measure.pi (fun _ : Fin T ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin n)))

theorem unifIdxMeasure_def (n T : ℕ) :
    unifIdxMeasure n T =
      Measure.pi (fun _ : Fin T ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))) := by rfl

/-- For `n > 0`, `unifIdxMeasure n T` is a probability measure. -/
theorem isProbabilityMeasure_unifIdxMeasure (n T : ℕ) [NeZero n] :
    IsProbabilityMeasure (unifIdxMeasure n T) := by
  rw [unifIdxMeasure_def]
  exact Measure.pi.instIsProbabilityMeasure _

/-- Exact singleton mass `(n⁻¹)^T` under `unifIdxMeasure n T`. -/
theorem unifIdxMeasure_singleton (n T : ℕ) (ω : Fin T → Fin n) :
    unifIdxMeasure n T {ω} = ((n : ℝ≥0∞)⁻¹) ^ T := by
  rw [unifIdxMeasure_def]
  have hpi : {ω} = Set.univ.pi (fun t ↦ ({ω t} : Set (Fin n))) := by
    ext x; simp [funext_iff]
  rw [hpi, Measure.pi_pi]
  have h_single : ∀ t : Fin T,
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin n)) {ω t} = (n : ℝ≥0∞)⁻¹ := fun t ↦ by
    rw [ProbabilityTheory.uniformOn_univ]
    simp
  simp [h_single, Finset.prod_const]

/-- Bochner integral against `unifIdxMeasure n T` equals the uniform average over
`Fin T → Fin n`. -/
theorem integral_unifIdxMeasure (n T : ℕ) [NeZero n] (g : (Fin T → Fin n) → ℝ) :
    ∫ ω : Fin T → Fin n, g ω ∂(unifIdxMeasure n T) =
      ((n : ℝ) ^ T)⁻¹ * ∑ ω : Fin T → Fin n, g ω := by
  have : IsProbabilityMeasure (unifIdxMeasure n T) := isProbabilityMeasure_unifIdxMeasure n T
  rw [integral_fintype Integrable.of_finite]
  simp only [measureReal_def, unifIdxMeasure_singleton, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, inv_pow, smul_eq_mul, ← Finset.mul_sum]

/-- Single-step expectation splitting: separating the final coordinate `(Fin t → Fin n) × Fin n`
via `Fin.snoc`. -/
theorem integral_unifIdxMeasure_snoc (n t : ℕ) [NeZero n]
    (g : (Fin (t + 1) → Fin n) → ℝ) :
    ∫ ω : Fin (t + 1) → Fin n, g ω ∂(unifIdxMeasure n (t + 1)) =
      (n : ℝ)⁻¹ * ∑ j : Fin n, ∫ ω' : Fin t → Fin n, g (Fin.snoc ω' j) ∂(unifIdxMeasure n t) := by
  rw [integral_unifIdxMeasure]
  let e : (Fin t → Fin n) × Fin n ≃ (Fin (t + 1) → Fin n) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun ω ↦ (Fin.init ω, ω (Fin.last t))
      left_inv := fun ⟨ω', j⟩ ↦ by ext <;> simp [Fin.init_snoc]
      right_inv := fun ω ↦ Fin.snoc_init_self ω }
  have hsum : ∑ ω : Fin (t + 1) → Fin n, g ω =
      ∑ j : Fin n, ∑ ω' : Fin t → Fin n, g (Fin.snoc ω' j) := by
    rw [← Equiv.sum_comp e g, Fintype.sum_prod_type_right]
    rfl
  rw [hsum]
  have h_rhs :
      (n : ℝ)⁻¹ * ∑ j : Fin n, ∫ ω' : Fin t → Fin n, g (Fin.snoc ω' j) ∂(unifIdxMeasure n t) =
        ((n : ℝ) ^ (t + 1))⁻¹ * ∑ j : Fin n, ∑ ω' : Fin t → Fin n, g (Fin.snoc ω' j) := by
    simp_rw [integral_unifIdxMeasure, ← Finset.mul_sum]
    rw [← mul_assoc, pow_succ', mul_inv, mul_comm]
  exact h_rhs.symm

/-- Union bound for hitting a differing index `i₀ : Fin n` within the first `t₀` steps. -/
theorem unifIdxMeasure_prob_hit_le {n T : ℕ} [NeZero n] (i₀ : Fin n) (t₀ : ℕ) :
    (unifIdxMeasure n T).real {ω : Fin T → Fin n | ∃ s : Fin T, (s : ℕ) < t₀ ∧ ω s = i₀} ≤
      (t₀ : ℝ) / (n : ℝ) := by
  have : IsProbabilityMeasure (unifIdxMeasure n T) := isProbabilityMeasure_unifIdxMeasure n T
  let S_idx : Finset (Fin T) := Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < t₀)
  have h_sub : {ω : Fin T → Fin n | ∃ s : Fin T, (s : ℕ) < t₀ ∧ ω s = i₀} ⊆
      ⋃ s ∈ S_idx, {ω : Fin T → Fin n | ω s = i₀} := by
    intro ω ⟨s, hs1, hs2⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs1⟩) hs2
  have h_single : ∀ s : Fin T,
      (unifIdxMeasure n T).real {ω : Fin T → Fin n | ω s = i₀} = (n : ℝ)⁻¹ := fun s ↦ by
    have h_ind : (unifIdxMeasure n T).real {ω : Fin T → Fin n | ω s = i₀} =
        ∫ ω : Fin T → Fin n,
          Set.indicator {ω : Fin T → Fin n | ω s = i₀} (1 : (Fin T → Fin n) → ℝ) ω
          ∂(unifIdxMeasure n T) := by
      rw [integral_indicator_one (MeasurableSet.of_discrete)]
    rw [h_ind, integral_unifIdxMeasure]
    have hcard :
        ∑ ω : Fin T → Fin n,
          Set.indicator {ω : Fin T → Fin n | ω s = i₀} (1 : (Fin T → Fin n) → ℝ) ω =
        (n : ℝ) ^ (T - 1) := by
      have h_filt :
          (∑ ω : Fin T → Fin n,
            Set.indicator {ω : Fin T → Fin n | ω s = i₀} (1 : (Fin T → Fin n) → ℝ) ω) =
          (((Finset.univ : Finset (Fin T → Fin n)).filter (fun ω ↦ ω s = i₀)).card : ℝ) := by
        simp [Set.indicator_apply]
      rw [h_filt]
      let e : {ω : Fin T → Fin n // ω s = i₀} ≃
          (Fin (s : ℕ) → Fin n) × (Fin (T - 1 - (s : ℕ)) → Fin n) :=
        { toFun := fun ω ↦
            (fun k ↦ ω.1 ⟨(k : ℕ), by omega⟩,
             fun k ↦ ω.1 ⟨(s : ℕ) + 1 + (k : ℕ), by omega⟩)
          invFun := fun p ↦
            ⟨fun j ↦ if h1 : (j : ℕ) < (s : ℕ) then p.1 ⟨(j : ℕ), h1⟩
              else if h2 : j = s then i₀ else p.2 ⟨(j : ℕ) - ((s : ℕ) + 1), by omega⟩,
              by simp⟩
          left_inv := fun ⟨ω, hω⟩ ↦ by
            ext1; funext j
            by_cases h1 : (j : ℕ) < (s : ℕ)
            · simp [h1]
            · by_cases h2 : j = s
              · simp [h2, hω]
              · have hlt : (s : ℕ) + 1 + ((j : ℕ) - ((s : ℕ) + 1)) = (j : ℕ) := by omega
                simp [h1, h2, hlt]
          right_inv := fun ⟨p₁, p₂⟩ ↦ by
            ext1 <;> funext k
            · simp [k.isLt]
            · have h1 : ¬ ((s : ℕ) + 1 + (k : ℕ) < (s : ℕ)) := by omega
              have h2 : (⟨(s : ℕ) + 1 + (k : ℕ), by omega⟩ : Fin T) ≠ s := by
                intro h; simp [Fin.ext_iff] at h; omega
              simp [h1, h2] }
      have h_card_nat : ((Finset.univ : Finset (Fin T → Fin n)).filter (fun ω ↦ ω s = i₀)).card =
          n ^ (T - 1) := by
        rw [← Fintype.card_coe]
        rw [Fintype.card_congr ((Equiv.subtypeEquivRight (by
          intro ω; simp)).trans e), Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← pow_add]
        congr 1; omega
      rw [h_card_nat]; push_cast; rfl
    rw [hcard]
    have hT : 1 ≤ T := lt_of_le_of_lt (Nat.zero_le _) s.isLt
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hpow : (n : ℝ) ^ T = (n : ℝ) * (n : ℝ) ^ (T - 1) := by
      rw [← pow_succ', show T - 1 + 1 = T by omega]
    rw [hpow]
    field_simp
  calc (unifIdxMeasure n T).real {ω : Fin T → Fin n | ∃ s : Fin T, (s : ℕ) < t₀ ∧ ω s = i₀}
      ≤ (unifIdxMeasure n T).real (⋃ s ∈ S_idx, {ω : Fin T → Fin n | ω s = i₀}) :=
        measureReal_mono h_sub (MeasureTheory.measure_ne_top _ _)
    _ ≤ ∑ s ∈ S_idx, (unifIdxMeasure n T).real {ω : Fin T → Fin n | ω s = i₀} :=
        measureReal_biUnion_finset_le S_idx _
    _ = (S_idx.card : ℝ) * (n : ℝ)⁻¹ := by
        simp [h_single, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (t₀ : ℝ) * (n : ℝ)⁻¹ := by
        gcongr
        have h_card_le : S_idx.card ≤ t₀ := by
          have hinj : ∀ s₁ ∈ S_idx, ∀ s₂ ∈ S_idx, (s₁ : ℕ) = (s₂ : ℕ) → s₁ = s₂ :=
            fun _ _ _ _ h ↦ Fin.ext h
          calc S_idx.card
              ≤ (Finset.range t₀).card := Finset.card_le_card_of_injOn (fun s ↦ (s : ℕ))
                (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hs).2)
                (fun s₁ hs₁ s₂ hs₂ h ↦ hinj s₁ hs₁ s₂ hs₂ h)
            _ = t₀ := Finset.card_range t₀
        exact_mod_cast h_card_le
    _ = (t₀ : ℝ) / (n : ℝ) := div_eq_mul_inv _ _

/-- Extend a finite sample-index tuple `ω : Fin T → Fin n` to `ℕ → Fin n` by zero-padding. -/
def extendIdx {n T : ℕ} [NeZero n] (ω : Fin T → Fin n) (t : ℕ) : Fin n :=
  if h : t < T then ω ⟨t, h⟩ else 0

theorem extendIdx_def {n T : ℕ} [NeZero n] (ω : Fin T → Fin n) (t : ℕ) :
    extendIdx ω t = if h : t < T then ω ⟨t, h⟩ else 0 := by rfl

@[simp] theorem extendIdx_apply {n T : ℕ} [NeZero n] (ω : Fin T → Fin n) (t : ℕ) :
    extendIdx ω t = if h : t < T then ω ⟨t, h⟩ else 0 := by rfl

/-- On coordinates `t < T`, `extendIdx ω t` evaluates to `ω ⟨t, ht⟩`. -/
theorem extendIdx_apply_lt {n T : ℕ} [NeZero n] (ω : Fin T → Fin n) {t : ℕ} (ht : t < T) :
    extendIdx ω t = ω ⟨t, ht⟩ := by
  rw [extendIdx_def]; split_ifs; rfl

/-- Prefix invariance of `extendIdx` under `Fin.snoc` for `s < t`. -/
theorem extendIdx_snoc_lt {n t : ℕ} [NeZero n] (ω' : Fin t → Fin n) (j : Fin n)
    {s : ℕ} (hs : s < t) : extendIdx (Fin.snoc ω' j) s = extendIdx ω' s := by
  rw [extendIdx_apply_lt _ (Nat.lt_succ_of_lt hs), extendIdx_apply_lt _ hs]
  exact Fin.snoc_castSucc (α := fun _ ↦ Fin n) j ω' ⟨s, hs⟩

/-- Final-coordinate evaluation of `extendIdx (Fin.snoc ω' j) t`. -/
theorem extendIdx_snoc_last {n t : ℕ} [NeZero n] (ω' : Fin t → Fin n) (j : Fin n) :
    extendIdx (Fin.snoc ω' j) t = j := by
  rw [extendIdx_apply_lt _ (Nat.lt_succ_self t)]
  exact Fin.snoc_last (α := fun _ ↦ Fin n) j ω'

/-- Marginal expectation identity for `(ω 0, ..., ω (t - 1))` under `unifIdxMeasure n T`. -/
theorem integral_unifIdxMeasure_comp_restrict {n t T : ℕ} [NeZero n] (htT : t ≤ T)
    (g : (Fin t → Fin n) → ℝ) :
    ∫ ω : Fin T → Fin n,
        g (fun s : Fin t ↦ ω ⟨(s : ℕ), lt_of_lt_of_le s.isLt htT⟩) ∂(unifIdxMeasure n T) =
      ∫ ω' : Fin t → Fin n, g ω' ∂(unifIdxMeasure n t) := by
  rw [integral_unifIdxMeasure, integral_unifIdxMeasure]
  let e : (Fin T → Fin n) ≃ (Fin t → Fin n) × (Fin (T - t) → Fin n) :=
    { toFun := fun ω ↦
        (fun s ↦ ω ⟨(s : ℕ), lt_of_lt_of_le s.isLt htT⟩, fun s ↦ ω ⟨t + (s : ℕ), by omega⟩)
      invFun := fun p s ↦
        if h : (s : ℕ) < t then p.1 ⟨(s : ℕ), h⟩ else p.2 ⟨(s : ℕ) - t, by omega⟩
      left_inv := fun ω ↦ by
        funext s; by_cases h : (s : ℕ) < t
        · simp [h]
        · simp [h, show t + ((s : ℕ) - t) = (s : ℕ) by omega]
      right_inv := fun ⟨p₁, p₂⟩ ↦ by
        ext1 <;> funext s <;> [simp [s.isLt]; simp [show ¬ (t + (s : ℕ) < t) by omega]] }
  have hsum : ∑ ω : Fin T → Fin n,
        g (fun s : Fin t ↦ ω ⟨(s : ℕ), lt_of_lt_of_le s.isLt htT⟩) =
      ((n : ℝ) ^ (T - t)) * ∑ ω' : Fin t → Fin n, g ω' := by
    rw [← Equiv.sum_comp e.symm, show ∑ p : (Fin t → Fin n) × (Fin (T - t) → Fin n),
        g (fun s : Fin t ↦ (e.symm p) ⟨(s : ℕ), lt_of_lt_of_le s.isLt htT⟩) =
      ∑ p : (Fin t → Fin n) × (Fin (T - t) → Fin n), g p.1 from
        Finset.sum_congr rfl fun p _ ↦ by congr 1; funext s; simp [e, s.isLt],
      Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul, mul_comm, Nat.cast_pow]
  rw [hsum, show (n : ℝ) ^ T = (n : ℝ) ^ t * (n : ℝ) ^ (T - t) by
    rw [← pow_add, Nat.add_sub_of_le htT], mul_inv]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne n)]

/-- Expectation invariance across horizons `t ≤ m` for observables compatible with `Fin.snoc`. -/
theorem integral_unifIdxMeasure_lift {n : ℕ} [NeZero n]
    (g : ∀ t : ℕ, (Fin t → Fin n) → ℝ) {t : ℕ}
    (hg_compat : ∀ m, t ≤ m → ∀ (ω' : Fin m → Fin n) (j : Fin n),
      g (m + 1) (Fin.snoc ω' j) = g m ω') :
    ∀ m : ℕ, t ≤ m →
      ∫ ω : Fin m → Fin n, g m ω ∂(unifIdxMeasure n m) =
        ∫ ω : Fin t → Fin n, g t ω ∂(unifIdxMeasure n t) := by
  intro m htm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htm
  induction d with
  | zero => simp
  | succ d ih =>
    have hle : t ≤ t + d := Nat.le_add_right t d
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    rw [← Nat.add_assoc, integral_unifIdxMeasure_snoc]
    simp_rw [hg_compat (t + d) hle]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hn_pos.ne', one_mul]; exact ih hle

/-- An expected absolute loss difference bound under `unifIdxMeasure n T` implies
`IsUniformlyStable`. -/
theorem isUniformlyStable_unifIdx_of_integral_abs_sub_le {E Z : Type*} {n T : ℕ} [NeZero n]
    {A : (Fin n → Z) → (Fin T → Fin n) → E} {F : E → Z → ℝ} {ε : ℝ}
    (h : ∀ S S' : Fin n → Z, DifferInAtMostOne S S' → ∀ z : Z,
      ∫ ω, |F (A S ω) z - F (A S' ω) z| ∂(unifIdxMeasure n T) ≤ ε) :
    IsUniformlyStable A (unifIdxMeasure n T) F ε := by
  have : IsProbabilityMeasure (unifIdxMeasure n T) := isProbabilityMeasure_unifIdxMeasure n T
  rw [isUniformlyStable_iff]
  intro S S' hdiff z
  exact (integral_mono Integrable.of_finite Integrable.of_finite fun _ ↦ le_abs_self _).trans
    (h S S' hdiff z)

/-- Expected generalization error bound `|𝔼_{S ~ Dⁿ, ω} [genError D F S (A S ω)]| ≤ ε` under
`unifIdxMeasure n T` from `IsUniformlyStable` and joint integrability. -/
theorem generalization_in_expectation_unifIdx {E Z : Type*} [MeasurableSpace Z]
    {n T : ℕ} [NeZero n] (D : Measure Z) [IsProbabilityMeasure D]
    (A : (Fin n → Z) → (Fin T → Fin n) → E) (F : E → Z → ℝ) {ε : ℝ}
    (hstab : IsUniformlyStable A (unifIdxMeasure n T) F ε)
    (h_int : Integrable (fun p : ((Fin n → Z) × Z) × (Fin T → Fin n) ↦ F (A p.1.1 p.2) p.1.2)
      (((Measure.pi (fun _ : Fin n ↦ D)).prod D).prod (unifIdxMeasure n T)))
    (h_int_diag : ∀ i : Fin n,
      Integrable (fun p : (Fin n → Z) × (Fin T → Fin n) ↦ F (A p.1 p.2) (p.1 i))
        ((Measure.pi (fun _ : Fin n ↦ D)).prod (unifIdxMeasure n T))) :
    |∫ S : Fin n → Z, ∫ ω : Fin T → Fin n, genError D F S (A S ω) ∂(unifIdxMeasure n T)
        ∂(Measure.pi (fun _ : Fin n ↦ D))| ≤ ε := by
  have : IsProbabilityMeasure (unifIdxMeasure n T) := isProbabilityMeasure_unifIdxMeasure n T
  exact generalization_in_expectation (NeZero.pos n) D (unifIdxMeasure n T) A F hstab h_int
    h_int_diag

end UniformMeasure

end Papers.arxiv_2411_13169
