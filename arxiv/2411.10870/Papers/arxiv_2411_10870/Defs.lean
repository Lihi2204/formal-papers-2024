module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyang Xun, David Zuckerman, "Near-Optimal
   Averaging Samplers and Matrix Samplers", arXiv:2411.10870, https://arxiv.org/abs/2411.10870.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.Code.ListDecoding
public import CslibFrontier.Probability.Extractor.Basic
public import CslibFrontier.Probability.MinEntropy
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.Analysis.CStarAlgebra.Matrix
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Averaging Samplers and Matrix Samplers

This module defines the fundamental mathematical objects studied in Xun and Zuckerman's
*"Near-Optimal Averaging Samplers and Matrix Samplers"* (`arXiv:2411.10870`):

- Averaging samplers (`IsAveragingSampler`) and strong averaging samplers
  (`IsStrongAveragingSampler`).
- Spectral-norm matrix samplers (`IsMatrixSampler`) using Mathlib's `Matrix.Norms.L2Operator`.
- General normed-space samplers (`IsNormedClassSampler`, `IsNormedSampler`) and their equivalence
  with matrix samplers when `V = Matrix (Fin d) (Fin d) ℂ`.
- Min-entropy (`minEntropy`, `IsMinEntropySource`) and randomness extractors (`IsExtractor`,
  `IsStrongExtractor`), directly re-exporting the canonical `CslibFrontier` definitions.
- Almost `ℓ`-wise independent distributions and generators (`IsAlmostLWiseIndependent`,
  `IsAlmostLWiseGenerator`).
- Combinatorial list-decodable codes (`IsListDecodableCode`, `IsStrictListDecodableCode`) and
  their bridge to `Cslib.Code.IsListDecodable`.
- Explicit constructive sampler composition operators (`strongCompose`, `seedCompose`,
  `padSampler`, `hermitianDilation`, `extractorOfSampler`).
-/

public section

namespace Papers.arxiv_2411_10870

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-! ### Uniform Probability and Empirical Averages -/

/-- The probability of an event `S` under the uniform distribution on `n`-bit strings. -/
@[expose] noncomputable def uniformProb {n : ℕ} (S : Set (BitString n)) : ℝ :=
  ((PMF.uniformOfFintype (BitString n)).toOuterMeasure S).toReal

/-- The uniform probability of an event equals its cardinality divided by `2 ^ n`. -/
theorem uniformProb_eq_card_div {n : ℕ} (S : Set (BitString n)) [DecidablePred (· ∈ S)] :
    uniformProb S = (#(univ.filter fun x : BitString n => x ∈ S) : ℝ) / (2 : ℝ) ^ n := by
  unfold uniformProb
  rw [toOuterMeasure_uniformOfFintype_toReal]
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
    rw [BitString.card]; push_cast; rfl
  rw [hcard]

/-- Uniform probability is nonnegative. -/
theorem uniformProb_nonneg {n : ℕ} (S : Set (BitString n)) : 0 ≤ uniformProb S :=
  ENNReal.toReal_nonneg

/-- Uniform probability is at most `1`. -/
theorem uniformProb_le_one {n : ℕ} (S : Set (BitString n)) : uniformProb S ≤ 1 := by
  unfold uniformProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using toOuterMeasure_le_one _ S)

/-- Complement law for uniform probability. -/
theorem uniformProb_add_compl {n : ℕ} (S : Set (BitString n)) :
    uniformProb S + uniformProb Sᶜ = 1 :=
  toOuterMeasure_toReal_add_compl _ S

/-- `1 - δ ≤ uniformProb S` is equivalent to `uniformProb Sᶜ ≤ δ`. -/
theorem one_sub_le_uniformProb_iff {n : ℕ} {S : Set (BitString n)} {δ : ℝ} :
    1 - δ ≤ uniformProb S ↔ uniformProb Sᶜ ≤ δ := by
  have h := uniformProb_add_compl S
  constructor <;> intro h' <;> linarith

/-- Monotonicity of uniform probability. -/
theorem uniformProb_mono {n : ℕ} {S T : Set (BitString n)} (h : S ⊆ T) :
    uniformProb S ≤ uniformProb T := by
  unfold uniformProb
  exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono h)

/-- Union bound for uniform probability. -/
theorem uniformProb_union_le {n : ℕ} (S T : Set (BitString n)) :
    uniformProb (S ∪ T) ≤ uniformProb S + uniformProb T := by
  unfold uniformProb
  exact ENNReal.toReal_le_add (MeasureTheory.measure_union_le S T)
    (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)

/-- Finite union bound for uniform probability. -/
theorem uniformProb_biUnion_le {n : ℕ} {ι : Type*} (I : Finset ι)
    (S : ι → Set (BitString n)) :
    uniformProb (⋃ i ∈ I, S i) ≤ ∑ i ∈ I, uniformProb (S i) := by
  classical
  induction I using Finset.induction with
  | empty =>
    simp [uniformProb]
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (uniformProb_union_le _ _).trans (by linarith)

/-- Uniform probability of the universal event is `1`. -/
@[simp] theorem uniformProb_univ {n : ℕ} :
    uniformProb (Set.univ : Set (BitString n)) = 1 := by
  simp [uniformProb]

/-- Uniform probability of the empty event is `0`. -/
@[simp] theorem uniformProb_empty {n : ℕ} :
    uniformProb (∅ : Set (BitString n)) = 0 := by
  simp [uniformProb]

/-- Pushforward of uniform probability under a deterministic map `G : BitString n → α`. -/
theorem uniformProb_preimage_eq_map {n : ℕ} {α : Type*} [Finite α]
    (G : BitString n → α) (S : Set α) :
    uniformProb (G ⁻¹' S) =
      (((PMF.uniformOfFintype (BitString n)).map G).toOuterMeasure S).toReal := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  unfold uniformProb
  rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
  have hmap (z : α) :
      (((PMF.uniformOfFintype (BitString n)).map G) z).toReal =
        ∑ x ∈ univ.filter (fun x : BitString n => G x = z),
          ((PMF.uniformOfFintype (BitString n)) x).toReal := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
      split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxz : G x = z
    · simp [hxz]
    · simp [hxz, Ne.symm hxz]
  symm
  simp_rw [hmap]
  rw [← Finset.sum_fiberwise_of_maps_to (g := G) (t := (univ : Finset α)) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs with hz
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hxz : G x = z := (mem_filter.mp hx).2
    have hx' : x ∈ G ⁻¹' S := by simpa [Set.mem_preimage, hxz] using hz
    simp [hx']
  · symm
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxz : G x = z := (mem_filter.mp hx).2
    have hx' : x ∉ G ⁻¹' S := by simpa [Set.mem_preimage, hxz] using hz
    simp [hx']

/-- Uniform probability of a product event on `BitString (n₁ + n₂)` via `fstBits` and `sndBits`. -/
theorem uniformProb_append_eq_avg {n₁ n₂ : ℕ} (S : Set (BitString (n₁ + n₂))) :
    uniformProb S =
      (∑ x₁ : BitString n₁, uniformProb {x₂ : BitString n₂ | Fin.append x₁ x₂ ∈ S}) /
        (2 : ℝ) ^ n₁ := by
  classical
  let e : BitString n₁ × BitString n₂ ≃ BitString (n₁ + n₂) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun x => (fstBits x, sndBits x)
      left_inv := fun p => Prod.ext (fstBits_append p.1 p.2) (sndBits_append p.1 p.2)
      right_inv := fun x => append_fstBits_sndBits x }
  rw [uniformProb_eq_card_div]
  simp_rw [uniformProb_eq_card_div]
  rw [← Finset.sum_div, div_div, ← pow_add, add_comm n₂ n₁]
  congr 1
  norm_cast
  have hbij :
      #(univ.filter fun x : BitString (n₁ + n₂) => x ∈ S) =
        #(univ.filter fun p : BitString n₁ × BitString n₂ => e p ∈ S) := by
    refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      simpa using hx
    · intro x₁ _ x₂ _ h
      exact e.symm.injective h
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      exact ⟨e p, by simp [hp], e.symm_apply_apply p⟩
  rw [hbij]
  have hsum :
      #(univ.filter fun p : BitString n₁ × BitString n₂ => e p ∈ S) =
        ∑ x₁ : BitString n₁, #(univ.filter fun x₂ : BitString n₂ => Fin.append x₁ x₂ ∈ S) := by
    have hbiu :
        (univ.filter fun p : BitString n₁ × BitString n₂ => e p ∈ S) =
          (univ : Finset (BitString n₁)).biUnion fun x₁ =>
            (univ.filter fun x₂ : BitString n₂ => Fin.append x₁ x₂ ∈ S).image (x₁, ·) := by
      ext ⟨x₁, x₂⟩
      simp [e]
    rw [hbiu, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [mem_image, mem_filter, mem_univ, true_and] at hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := hp₁
      obtain ⟨_, _, h⟩ := hp₂
      exact hab (congrArg Prod.fst h).symm
  exact hsum

/-- Empirical average of a real-valued sequence indexed by `Fin t`. -/
@[expose] noncomputable def avgReal {t : ℕ} (g : Fin t → ℝ) : ℝ :=
  (∑ i : Fin t, g i) / (t : ℝ)

/-- Uniform expectation of a real-valued function on `BitString m`. -/
@[expose] noncomputable def expectUniform {m : ℕ} (f : BitString m → ℝ) : ℝ :=
  (∑ x : BitString m, f x) / (2 : ℝ) ^ m

/-- Empirical average of a vector-valued sequence indexed by `Fin t`. -/
@[expose] noncomputable def avgVec {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {t : ℕ} (g : Fin t → V) : V :=
  ((t : ℝ)⁻¹) • ∑ i : Fin t, g i

/-- Uniform expectation of a vector-valued function on `BitString m`. -/
@[expose] noncomputable def expectUniformVec {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {m : ℕ} (f : BitString m → V) : V :=
  (((2 : ℝ) ^ m)⁻¹) • ∑ x : BitString m, f x

/-- Empirical average of a matrix-valued sequence indexed by `Fin t`. -/
@[expose] noncomputable def avgMatrix {t d : ℕ}
    (A : Fin t → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ((t : ℝ)⁻¹) • ∑ i : Fin t, A i

/-- Uniform expectation of a matrix-valued function on `BitString m`. -/
@[expose] noncomputable def expectUniformMatrix {m d : ℕ}
    (f : BitString m → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (((2 : ℝ) ^ m)⁻¹) • ∑ x : BitString m, f x

/-- `avgReal` equals the sum of entries divided by `t`. -/
theorem avgReal_eq_sum_div {t : ℕ} (g : Fin t → ℝ) :
    avgReal g = (∑ i : Fin t, g i) / (t : ℝ) :=
  rfl

/-- `expectUniform` equals the sum over `BitString m` divided by `2 ^ m`. -/
theorem expectUniform_eq_sum_div {m : ℕ} (f : BitString m → ℝ) :
    expectUniform f = (∑ x : BitString m, f x) / (2 : ℝ) ^ m :=
  rfl

/-- `avgMatrix` equals `(t : ℝ)⁻¹ • ∑ i, A i`. -/
theorem avgMatrix_eq_smul_sum {t d : ℕ} (A : Fin t → Matrix (Fin d) (Fin d) ℂ) :
    avgMatrix A = ((t : ℝ)⁻¹) • ∑ i : Fin t, A i :=
  rfl

/-- `expectUniformMatrix` equals `((2 : ℝ) ^ m)⁻¹ • ∑ x, f x`. -/
theorem expectUniformMatrix_eq_smul_sum {m d : ℕ}
    (f : BitString m → Matrix (Fin d) (Fin d) ℂ) :
    expectUniformMatrix f = (((2 : ℝ) ^ m)⁻¹) • ∑ x : BitString m, f x :=
  rfl

/-- Uniform expectation splits across subtraction. -/
theorem expectUniform_sub {m : ℕ} (f g : BitString m → ℝ) :
    expectUniform (fun x => f x - g x) = expectUniform f - expectUniform g := by
  simp [expectUniform, Finset.sum_sub_distrib, sub_div]

/-- Uniform expectation is monotone in pointwise inequalities. -/
theorem expectUniform_mono {m : ℕ} {f g : BitString m → ℝ} (h : ∀ x, f x ≤ g x) :
    expectUniform f ≤ expectUniform g := by
  unfold expectUniform
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

/-- Conjugate transpose commutes with `expectUniformMatrix`. -/
theorem expectUniformMatrix_conjTranspose {m d : ℕ}
    (f : BitString m → Matrix (Fin d) (Fin d) ℂ) :
    (expectUniformMatrix f)ᴴ = expectUniformMatrix (fun x => (f x)ᴴ) := by
  simp [expectUniformMatrix, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]

/-- `avgVec` on `ℝ` agrees with `avgReal`. -/
theorem avgVec_real_eq {t : ℕ} (g : Fin t → ℝ) : avgVec g = avgReal g := by
  simp [avgVec, avgReal, div_eq_inv_mul]

/-- `expectUniformVec` on `ℝ` agrees with `expectUniform`. -/
theorem expectUniformVec_real_eq {m : ℕ} (f : BitString m → ℝ) :
    expectUniformVec f = expectUniform f := by
  simp [expectUniformVec, expectUniform, div_eq_inv_mul]

/-- `avgVec` on `Matrix (Fin d) (Fin d) ℂ` agrees with `avgMatrix`. -/
theorem avgVec_matrix_eq {t d : ℕ} (A : Fin t → Matrix (Fin d) (Fin d) ℂ) :
    avgVec A = avgMatrix A :=
  rfl

/-- `expectUniformVec` on `Matrix (Fin d) (Fin d) ℂ` agrees with `expectUniformMatrix`. -/
theorem expectUniformVec_matrix_eq {m d : ℕ}
    (f : BitString m → Matrix (Fin d) (Fin d) ℂ) :
    expectUniformVec f = expectUniformMatrix f :=
  rfl

/-- Uniform expectation of a `[0, 1]`-valued function lies in `[0, 1]`. -/
theorem expectUniform_mem_unit {m : ℕ} {f : BitString m → ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ expectUniform f ∧ expectUniform f ≤ 1 := by
  unfold expectUniform
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun x _ => (hf x).1) hpos.le
  · rw [div_le_one hpos]
    calc ∑ x : BitString m, f x
        ≤ ∑ _x : BitString m, (1 : ℝ) := Finset.sum_le_sum fun x _ => (hf x).2
      _ = (2 : ℝ) ^ m := by simp

/-- Uniform expectation is linear. -/
theorem expectUniform_const_mul {m : ℕ} (c : ℝ) (f : BitString m → ℝ) :
    expectUniform (fun x => c * f x) = c * expectUniform f := by
  simp [expectUniform, ← Finset.mul_sum, mul_div_assoc]

/-- Uniform expectation of a constant function equals that constant. -/
theorem expectUniform_const {m : ℕ} (c : ℝ) :
    expectUniform (fun _ : BitString m => c) = c := by
  unfold expectUniform
  rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul]
  push_cast
  have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp

/-- Centering a function by its uniform expectation yields expectation `0`. -/
theorem expectUniform_sub_self {m : ℕ} (f : BitString m → ℝ) :
    expectUniform (fun x => f x - expectUniform f) = 0 := by
  rw [expectUniform_sub, expectUniform_const, sub_self]

/-- Uniform expectation is additive. -/
theorem expectUniform_add {m : ℕ} (f g : BitString m → ℝ) :
    expectUniform (fun x => f x + g x) = expectUniform f + expectUniform g := by
  simp [expectUniform, Finset.sum_add_distrib, add_div]

/-- Uniform expectation of a finite sum of functions. -/
theorem expectUniform_sum {m : ℕ} {ι : Type*} (I : Finset ι) (f : ι → BitString m → ℝ) :
    expectUniform (fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, expectUniform (f i) := by
  simp [expectUniform, Finset.sum_comm (s := univ) (t := I), Finset.sum_div]

/-- `avgReal` of a constant function equals that constant when `t ≠ 0`. -/
theorem avgReal_const {t : ℕ} (ht : t ≠ 0) (c : ℝ) :
    avgReal (fun _ : Fin t => c) = c := by
  unfold avgReal
  have ht' : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht
  simp [ht']

/-- `avgReal` splits across subtraction. -/
theorem avgReal_sub {t : ℕ} (f g : Fin t → ℝ) :
    avgReal (fun i => f i - g i) = avgReal f - avgReal g := by
  simp [avgReal, Finset.sum_sub_distrib, sub_div]

/-- Norm of `avgMatrix` is bounded by `1` if every summand has norm at most `1`. -/
theorem norm_avgMatrix_le_one {t d : ℕ} (ht : t ≠ 0)
    {A : Fin t → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, ‖A i‖ ≤ 1) :
    ‖avgMatrix A‖ ≤ 1 := by
  unfold avgMatrix
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht'.le)]
  calc (t : ℝ)⁻¹ * ‖∑ i : Fin t, A i‖
      ≤ (t : ℝ)⁻¹ * ∑ i : Fin t, ‖A i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr ht'.le)
    _ ≤ (t : ℝ)⁻¹ * ∑ _i : Fin t, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hA i) (inv_nonneg.mpr ht'.le)
    _ = 1 := by simp [ht'.ne']

/-- Norm of `expectUniformMatrix` is bounded by `1` if every value has norm at most `1`. -/
theorem norm_expectUniformMatrix_le_one {m d : ℕ}
    {f : BitString m → Matrix (Fin d) (Fin d) ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖expectUniformMatrix f‖ ≤ 1 := by
  unfold expectUniformMatrix
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  calc ((2 : ℝ) ^ m)⁻¹ * ‖∑ x : BitString m, f x‖
      ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ x : BitString m, ‖f x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hpos.le)
    _ ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ _x : BitString m, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hf x) (inv_nonneg.mpr hpos.le)
    _ = 1 := by simp [hpos.ne']

/-! ### Sampler Definitions -/

/-- A `(δ, ε)` averaging sampler for domain `{0,1}^m` with `t` samples using `n` random bits. -/
@[expose] def IsAveragingSampler {n m t : ℕ}
    (samp : BitString n → Fin t → BitString m) (δ ε : ℝ) : Prop :=
  ∀ f : BitString m → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
    1 - δ ≤ uniformProb {x | |avgReal (fun i => f (samp x i)) - expectUniform f| ≤ ε}

/-- A strong `(δ, ε)` averaging sampler for domain `{0,1}^m` with `t` samples using `n` random
bits: the guarantee holds for any sequence of `t` functions `f₁, ..., fₜ : {0,1}^m → [0, 1]`. -/
@[expose] def IsStrongAveragingSampler {n m t : ℕ}
    (samp : BitString n → Fin t → BitString m) (δ ε : ℝ) : Prop :=
  ∀ f : Fin t → BitString m → ℝ, (∀ i x, 0 ≤ f i x ∧ f i x ≤ 1) →
    1 - δ ≤ uniformProb {x | |avgReal (fun i => f i (samp x i) - expectUniform (f i))| ≤ ε}

/-- A strong averaging sampler is in particular an averaging sampler. -/
theorem IsStrongAveragingSampler.isAveragingSampler {n m t : ℕ} (ht : t ≠ 0)
    {samp : BitString n → Fin t → BitString m} {δ ε : ℝ}
    (h : IsStrongAveragingSampler samp δ ε) :
    IsAveragingSampler samp δ ε := by
  intro f hf
  have hs := h (fun _ => f) (fun _ x => hf x)
  refine hs.trans_eq (congrArg uniformProb ?_)
  ext x
  simp [avgReal_sub, avgReal_const ht]

/-- Monotonicity of averaging samplers in `δ` and `ε`. -/
theorem IsAveragingSampler.mono {n m t : ℕ} {samp : BitString n → Fin t → BitString m}
    {δ δ' ε ε' : ℝ} (h : IsAveragingSampler samp δ ε) (hδ : δ ≤ δ') (hε : ε ≤ ε') :
    IsAveragingSampler samp δ' ε' := by
  intro f hf
  calc 1 - δ' ≤ 1 - δ := by linarith
    _ ≤ uniformProb {x | |avgReal (fun i => f (samp x i)) - expectUniform f| ≤ ε} := h f hf
    _ ≤ uniformProb {x | |avgReal (fun i => f (samp x i)) - expectUniform f| ≤ ε'} :=
        uniformProb_mono fun x hx => le_trans hx hε

/-- Monotonicity of strong averaging samplers in `δ` and `ε`. -/
theorem IsStrongAveragingSampler.mono {n m t : ℕ} {samp : BitString n → Fin t → BitString m}
    {δ δ' ε ε' : ℝ} (h : IsStrongAveragingSampler samp δ ε) (hδ : δ ≤ δ') (hε : ε ≤ ε') :
    IsStrongAveragingSampler samp δ' ε' := by
  intro f hf
  calc 1 - δ' ≤ 1 - δ := by linarith
    _ ≤ uniformProb {x | |avgReal (fun i => f i (samp x i) - expectUniform (f i))| ≤ ε} :=
        h f hf
    _ ≤ uniformProb {x | |avgReal (fun i => f i (samp x i) - expectUniform (f i))| ≤ ε'} :=
        uniformProb_mono fun x hx => le_trans hx hε

/-- A `d`-dimensional `(δ, ε)` matrix sampler for domain `{0,1}^m` with `t` samples using `n`
random bits, measured in the spectral (ℓ² operator) norm on `ℂ^{d × d}`. -/
@[expose] def IsMatrixSampler {n m t : ℕ} (d : ℕ)
    (samp : BitString n → Fin t → BitString m) (δ ε : ℝ) : Prop :=
  ∀ f : BitString m → Matrix (Fin d) (Fin d) ℂ, (∀ x, ‖f x‖ ≤ 1) →
    1 - δ ≤ uniformProb {x | ‖avgMatrix (fun i => f (samp x i)) - expectUniformMatrix f‖ ≤ ε}

/-- Monotonicity of matrix samplers in `δ` and `ε`. -/
theorem IsMatrixSampler.mono {n m t d : ℕ} {samp : BitString n → Fin t → BitString m}
    {δ δ' ε ε' : ℝ} (h : IsMatrixSampler d samp δ ε) (hδ : δ ≤ δ') (hε : ε ≤ ε') :
    IsMatrixSampler d samp δ' ε' := by
  intro f hf
  calc 1 - δ' ≤ 1 - δ := by linarith
    _ ≤ uniformProb {x | ‖avgMatrix (fun i => f (samp x i)) - expectUniformMatrix f‖ ≤ ε} :=
        h f hf
    _ ≤ uniformProb {x | ‖avgMatrix (fun i => f (samp x i)) - expectUniformMatrix f‖ ≤ ε'} :=
        uniformProb_mono fun x hx => le_trans hx hε

/-- A `(V, F)`-sampler for a normed real vector space `V` and a function class
`F ⊆ {f : {0,1}^m → V}`. -/
@[expose] def IsNormedClassSampler {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {n m t : ℕ} (F : Set (BitString m → V))
    (samp : BitString n → Fin t → BitString m) (δ ε : ℝ) : Prop :=
  ∀ f ∈ F,
    1 - δ ≤ uniformProb {x | ‖avgVec (fun i => f (samp x i)) - expectUniformVec f‖ ≤ ε}

/-- A `V`-sampler for a normed real vector space `V`, i.e., a `(V, F)`-sampler for the unit-ball
class `F = {f : {0,1}^m → V | ∀ x, ‖f x‖ ≤ 1}`. -/
@[expose] def IsNormedSampler {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {n m t : ℕ} (samp : BitString n → Fin t → BitString m) (δ ε : ℝ) : Prop :=
  IsNormedClassSampler {f : BitString m → V | ∀ x, ‖f x‖ ≤ 1} samp δ ε

/-- A `d`-dimensional matrix sampler is precisely a `(ℂ^{d × d}, ‖·‖₂)`-sampler. -/
theorem isMatrixSampler_iff_isNormedSampler {n m t d : ℕ}
    (samp : BitString n → Fin t → BitString m) (δ ε : ℝ) :
    IsMatrixSampler d samp δ ε ↔
      IsNormedSampler (V := Matrix (Fin d) (Fin d) ℂ) samp δ ε := by
  constructor <;> intro h f hf
  · simpa only [avgVec_matrix_eq, expectUniformVec_matrix_eq] using h f hf
  · simpa only [avgVec_matrix_eq, expectUniformVec_matrix_eq] using h f hf

/-! ### Extractors, Almost `ℓ`-wise Independence, and List-Decodable Codes -/

/-- Min-entropy of a discrete distribution (re-exporting `Cslib.Probability.PMF.minEntropy`). -/
noncomputable abbrev minEntropy := @Cslib.Probability.PMF.minEntropy

/-- An `(n, k)`-source: a distribution on `BitString n` with min-entropy at least `k`. -/
@[expose] def IsMinEntropySource (n : ℕ) (k : ℝ) (X : PMF (BitString n)) : Prop :=
  k ≤ minEntropy X

/-- A `(k, ε)` randomness extractor (re-exporting `Cslib.Probability.IsExtractor`). -/
abbrev IsExtractor := @Cslib.Probability.IsExtractor

/-- A strong `(k, ε)` randomness extractor (re-exporting `Cslib.Probability.IsStrongExtractor`). -/
abbrev IsStrongExtractor := @Cslib.Probability.IsStrongExtractor

/-- Swapping `(s, ext x s)` and `(ext x s, s)` preserves the strong-extractor statistical
distance, matching the paper's `(Ext(X, Y), Y) ≈_ε U_{m+d}` convention. -/
theorem isStrongExtractor_iff_swap {n d m : ℕ} (ext : BitString n → BitString d → BitString m)
    (k ε : ℝ) :
    IsStrongExtractor ext k ε ↔
      ∀ source : PMF (BitString n), IsMinEntropySource n k source →
        dist (source.bind fun x => (PMF.uniformOfFintype (BitString d)).map fun s => (ext x s, s))
          (PMF.uniformOfFintype (BitString m × BitString d)) ≤ ε := by
  have hswap_unif :
      (PMF.uniformOfFintype (BitString d × BitString m)).map Prod.swap =
        PMF.uniformOfFintype (BitString m × BitString d) :=
    uniformOfFintype_map_equiv (Equiv.prodComm (BitString d) (BitString m))
  have hswap_dist (source : PMF (BitString n)) :
      dist (source.bind fun x => (PMF.uniformOfFintype (BitString d)).map fun s => (ext x s, s))
          (PMF.uniformOfFintype (BitString m × BitString d)) =
        dist (source.bind fun x => (PMF.uniformOfFintype (BitString d)).map fun s => (s, ext x s))
          (PMF.uniformOfFintype (BitString d × BitString m)) := by
    let p := source.bind fun x => (PMF.uniformOfFintype (BitString d)).map fun s => (s, ext x s)
    let q := PMF.uniformOfFintype (BitString d × BitString m)
    have hmap :
        p.map Prod.swap =
          source.bind (fun x =>
            (PMF.uniformOfFintype (BitString d)).map fun s => (ext x s, s)) := by
      simp only [p, PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.swap_prod_mk]
    rw [← hmap, ← hswap_unif]
    refine le_antisymm (dist_map_le p q Prod.swap) ?_
    have hback := dist_map_le (p.map Prod.swap) (q.map Prod.swap) Prod.swap
    have hswap_id : Prod.swap ∘ (Prod.swap : BitString d × BitString m → _) = id := by
      funext ⟨_, _⟩; rfl
    rw [PMF.map_comp, PMF.map_comp, hswap_id, PMF.map_id, PMF.map_id] at hback
    exact hback
  constructor <;> intro h source hsource
  · rw [hswap_dist]; exact h source hsource
  · rw [← hswap_dist]; exact h source hsource

/-- A distribution on `(BitString m)^t` is `γ`-almost `ℓ`-wise independent if every marginal on
at most `ℓ` coordinates is within statistical distance `γ` of uniform. -/
@[expose] def IsAlmostLWiseIndependent {m t : ℕ} (ℓ : ℕ) (γ : ℝ)
    (D : PMF (Fin t → BitString m)) : Prop :=
  ∀ S : Finset (Fin t), S.card ≤ ℓ →
    dist (D.map S.restrict) (PMF.uniformOfFintype (S → BitString m)) ≤ γ

/-- A deterministic generator `G : BitString n → Fin t → BitString m` produces a `γ`-almost
`ℓ`-wise independent sequence on a uniform `n`-bit seed. -/
@[expose] def IsAlmostLWiseGenerator {n m t : ℕ} (ℓ : ℕ) (γ : ℝ)
    (G : BitString n → Fin t → BitString m) : Prop :=
  IsAlmostLWiseIndependent ℓ γ ((PMF.uniformOfFintype (BitString n)).map G)

/-- Combinatorial `(ρ, L)` list-decodability of an encoding map `ecc : {0,1}^n → ({0,1}^m)^t`:
every received word has at most `L` messages within Hamming distance `≤ ρ t`. -/
@[expose] def IsListDecodableCode {n m t : ℕ}
    (ecc : BitString n → Fin t → BitString m) (ρ L : ℝ) : Prop :=
  ∀ r : Fin t → BitString m,
    (#(univ.filter fun x : BitString n => (hammingDist (ecc x) r : ℝ) ≤ ρ * (t : ℝ)) : ℝ) ≤ L

/-- Strict-radius `(ρ, L)` list-decodability: every received word has at most `L` messages
strictly within Hamming distance `< ρ t`. -/
@[expose] def IsStrictListDecodableCode {n m t : ℕ}
    (ecc : BitString n → Fin t → BitString m) (ρ L : ℝ) : Prop :=
  ∀ r : Fin t → BitString m,
    (#(univ.filter fun x : BitString n => (hammingDist (ecc x) r : ℝ) < ρ * (t : ℝ)) : ℝ) ≤ L

/-- For an injective code with integer list size `L`, `IsListDecodableCode` is equivalent to
`Cslib.Code.IsListDecodable` on `Set.range ecc`. -/
theorem isListDecodableCode_iff_cslib {n m t : ℕ}
    {ecc : BitString n → Fin t → BitString m} (hinj : Function.Injective ecc)
    (ρ : ℝ) (L : ℕ) :
    IsListDecodableCode ecc ρ (L : ℝ) ↔
      Cslib.Code.IsListDecodable (Set.range ecc) ρ L := by
  classical
  have hrange : (Set.range ecc : Set (Fin t → BitString m)) =
      ((univ.image ecc : Finset (Fin t → BitString m)) : Set (Fin t → BitString m)) := by
    ext y; simp
  rw [hrange, Cslib.Code.isListDecodable_finset_iff]
  have hcard (r : Fin t → BitString m) :
      #(univ.filter fun x : BitString n => (hammingDist (ecc x) r : ℝ) ≤ ρ * (t : ℝ)) =
        #((univ.image ecc).filter fun c => (hammingDist c r : ℝ) ≤ ρ * Fintype.card (Fin t)) := by
    rw [Fintype.card_fin]
    refine Finset.card_bij (fun x _ => ecc x) ?_ ?_ ?_
    · intro x hx
      exact mem_filter.mpr ⟨mem_image.mpr ⟨x, mem_univ x, rfl⟩, (mem_filter.mp hx).2⟩
    · intro x₁ _ x₂ _ heq
      exact hinj heq
    · intro c hc
      obtain ⟨x, _, rfl⟩ := mem_image.mp (mem_filter.mp hc).1
      exact ⟨x, mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hc).2⟩, rfl⟩
  constructor <;> intro h r
  · have hr := h r
    rw [← hcard r]
    exact_mod_cast hr
  · have hr := h r
    rw [hcard r]
    exact_mod_cast hr

/-! ### Explicit Constructive Operators -/

/-- Sub-sampling composition of an outer sampler `sampOut` (with `2 ^ d₁` samples) and an inner
sampler `sampIn` on domain `BitString d₁`. -/
@[expose] def strongCompose {n₁ n₂ d₁ m t₂ : ℕ}
    (sampOut : BitString n₁ → Fin (2 ^ d₁) → BitString m)
    (sampIn : BitString n₂ → Fin t₂ → BitString d₁) :
    BitString (n₁ + n₂) → Fin t₂ → BitString m :=
  fun x i => sampOut (fstBits x) (BitString.equivFin d₁ (sampIn (sndBits x) i))

/-- Evaluating `strongCompose` on a concatenated seed `Fin.append x₁ x₂`. -/
theorem strongCompose_append {n₁ n₂ d₁ m t₂ : ℕ}
    (sampOut : BitString n₁ → Fin (2 ^ d₁) → BitString m)
    (sampIn : BitString n₂ → Fin t₂ → BitString d₁)
    (x₁ : BitString n₁) (x₂ : BitString n₂) (i : Fin t₂) :
    strongCompose sampOut sampIn (Fin.append x₁ x₂) i =
      sampOut x₁ (BitString.equivFin d₁ (sampIn x₂ i)) := by
  simp [strongCompose, fstBits_append, sndBits_append]

/-- Seed-sampling composition of an outer sampler `sampOut` (using `n₁` random bits) and an inner
sampler `sampIn` outputting seeds in `BitString n₁`. -/
@[expose] def seedCompose {n₁ n₂ m t₁ t₂ : ℕ}
    (sampOut : BitString n₁ → Fin t₁ → BitString m)
    (sampIn : BitString n₂ → Fin t₂ → BitString n₁) :
    BitString n₂ → Fin (t₂ * t₁) → BitString m :=
  fun x idx =>
    let p := finProdFinEquiv.symm idx
    sampOut (sampIn x p.1) p.2

/-- The empirical matrix average along `seedCompose` equals the outer average of inner averages. -/
theorem avgMatrix_seedCompose {n₁ n₂ m t₁ t₂ d : ℕ}
    (sampOut : BitString n₁ → Fin t₁ → BitString m)
    (sampIn : BitString n₂ → Fin t₂ → BitString n₁)
    (f : BitString m → Matrix (Fin d) (Fin d) ℂ) (x₂ : BitString n₂) :
    avgMatrix (fun idx : Fin (t₂ * t₁) => f (seedCompose sampOut sampIn x₂ idx)) =
      ((t₂ : ℝ)⁻¹) • ∑ i : Fin t₂, avgMatrix (fun j : Fin t₁ => f (sampOut (sampIn x₂ i) j)) := by
  unfold avgMatrix seedCompose
  have hsum :
      ∑ idx : Fin (t₂ * t₁), f (sampOut (sampIn x₂ (finProdFinEquiv.symm idx).1)
          (finProdFinEquiv.symm idx).2) =
        ∑ i : Fin t₂, ∑ j : Fin t₁, f (sampOut (sampIn x₂ i) j) := by
    rw [← Fintype.sum_prod_type']
    exact Equiv.sum_comp finProdFinEquiv.symm
      (fun p : Fin t₂ × Fin t₁ => f (sampOut (sampIn x₂ p.1) p.2))
  rw [hsum, ← Finset.smul_sum, smul_smul]
  congr 1
  push_cast
  rw [mul_inv]

/-- Cyclic wrap-around padding of a `t`-sample sampler (`t ≠ 0`) to `2 ^ k` samples, used to feed
arbitrary-sample-count samplers into bit-string-indexed compositions. -/
@[expose] def wrapToPowTwo {n m t : ℕ} (ht : t ≠ 0) (k : ℕ)
    (samp : BitString n → Fin t → BitString m) :
    BitString n → Fin (2 ^ k) → BitString m :=
  fun x j => samp x ⟨j.val % t, Nat.mod_lt _ (Nat.pos_of_ne_zero ht)⟩

/-- Viewing a `2 ^ d`-sample sampler as a seeded extractor
`BitString n → BitString d → BitString m`. -/
@[expose] def extractorOfSampler {n m d : ℕ}
    (samp : BitString n → Fin (2 ^ d) → BitString m) :
    BitString n → BitString d → BitString m :=
  fun x s => samp x (BitString.equivFin d s)

/-- Evaluating `extractorOfSampler` on `(BitString.equivFin d).symm i` recovers sample `i`. -/
theorem extractorOfSampler_equivFin_symm {n m d : ℕ}
    (samp : BitString n → Fin (2 ^ d) → BitString m)
    (x : BitString n) (i : Fin (2 ^ d)) :
    extractorOfSampler samp x ((BitString.equivFin d).symm i) = samp x i := by
  simp [extractorOfSampler]

/-- The `2 d × 2 d` Hermitian dilation `[[0, A], [Aᴴ, 0]]` of a complex `d × d` matrix `A`. -/
@[expose] def hermitianDilation {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (d + d)) (Fin (d + d)) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 A Aᴴ 0)

/-- The Hermitian dilation of any complex matrix is Hermitian. -/
theorem hermitianDilation_isHermitian {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (hermitianDilation A).IsHermitian := by
  rw [Matrix.IsHermitian, hermitianDilation, Matrix.conjTranspose_reindex]
  congr 1
  rw [Matrix.fromBlocks_conjTranspose]
  simp

/-- Hermitian dilation is additive. -/
theorem hermitianDilation_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    hermitianDilation (A + B) = hermitianDilation A + hermitianDilation B := by
  ext i j
  simp only [hermitianDilation, Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.conjTranspose_add]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

/-- Hermitian dilation is subtractive. -/
theorem hermitianDilation_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    hermitianDilation (A - B) = hermitianDilation A - hermitianDilation B := by
  ext i j
  simp only [hermitianDilation, Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.conjTranspose_sub]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

/-- Hermitian dilation commutes with real scalar multiplication. -/
theorem hermitianDilation_smul_real {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    hermitianDilation (c • A) = c • hermitianDilation A := by
  ext i j
  simp only [hermitianDilation, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.conjTranspose_smul, star_trivial]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

/-- Hermitian dilation commutes with finite sums. -/
theorem hermitianDilation_sum {d : ℕ} {ι : Type*} (I : Finset ι)
    (A : ι → Matrix (Fin d) (Fin d) ℂ) :
    hermitianDilation (∑ i ∈ I, A i) = ∑ i ∈ I, hermitianDilation (A i) := by
  classical
  induction I using Finset.induction with
  | empty =>
    simp [hermitianDilation]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hermitianDilation_add, ih]

/-- Hermitian dilation commutes with `avgMatrix`. -/
theorem hermitianDilation_avgMatrix {t d : ℕ} (A : Fin t → Matrix (Fin d) (Fin d) ℂ) :
    hermitianDilation (avgMatrix A) = avgMatrix (fun i => hermitianDilation (A i)) := by
  rw [avgMatrix, avgMatrix, hermitianDilation_smul_real, hermitianDilation_sum]

/-- Hermitian dilation commutes with `expectUniformMatrix`. -/
theorem hermitianDilation_expectUniformMatrix {m d : ℕ}
    (f : BitString m → Matrix (Fin d) (Fin d) ℂ) :
    hermitianDilation (expectUniformMatrix f) =
      expectUniformMatrix (fun x => hermitianDilation (f x)) := by
  rw [expectUniformMatrix, expectUniformMatrix, hermitianDilation_smul_real, hermitianDilation_sum]

/-- The square of `hermitianDilation A` is block-diagonal with blocks `A * Aᴴ` and `Aᴴ * A`. -/
theorem hermitianDilation_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    hermitianDilation A * hermitianDilation A =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (A * Aᴴ) 0 0 (Aᴴ * A)) := by
  ext i j
  simp only [hermitianDilation, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
    simp [Matrix.mul_apply]

/-- Conjugating `hermitianDilation A` by the block-sign involution `diag(I, -I)` negates it. -/
theorem hermitianDilation_conj_diagSign {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    let J : Matrix (Fin (d + d)) (Fin (d + d)) ℂ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 0 0 (-1))
    J * hermitianDilation A * J = -hermitianDilation A := by
  intro J
  dsimp only [J, hermitianDilation]
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.neg_mul, Matrix.mul_neg, add_zero, zero_add, neg_zero]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.neg_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

end Papers.arxiv_2411_10870
