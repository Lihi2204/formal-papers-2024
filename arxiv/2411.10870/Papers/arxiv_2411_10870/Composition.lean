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

public import Papers.arxiv_2411_10870.Defs
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sampler Composition, Matrix Norms, and Reductions

This module proves the structural composition and reduction lemmas of `arXiv:2411.10870`:

- `sampler_concatenation` (`prop:concatenation`) and `strong_composition` (`lem:new_NZ`):
  sub-sampling composition of averaging samplers and strong averaging samplers.
- `matrix_composition` (`lem:matrix_composition`): sub-sampling composition of matrix samplers.
- `seed_matrix_composition` (`lem:another_matrix_composition`): seed-sampling composition of an
  outer matrix sampler with an inner averaging sampler.
- `wrapToPowTwo_isMatrixSampler` / `wrapToPowTwo_isAveragingSampler`: cyclic wrap-around padding
  from arbitrary sample count `t ≥ 1` to `2 ^ k` samples with error at most `2 * t / 2 ^ k`.
- `norm_bound_complex` (`prop:norm_bound_complex`):
  `max_{i,j} ‖A i j‖ ≤ ‖A‖ ≤ d * max_{i,j} ‖A i j‖`.
- `sampler_implies_matrix_sampler_repaired` and `sampler_implies_matrix_sampler_counterexample`
  (`lem:sampler_implies_matrix_sampler`): concrete counterexample showing literal `(2 d² δ, 2 d ε)`
  fails at `d = 1` (since `Re(f_{ij}), Im(f_{ij}) ∈ [-1, 1]`, not `[0, 1]`), together with the
  sharp repaired bound `(2 d² δ, 2 √2 d ε)` (and `(2 d² δ, 4 d ε)`).
- `norm_hermitianDilation` and `hermitian_implies_general` (`lem:Hermitian_implies_general`):
  reducing `d`-dimensional matrix samplers to `2 d`-dimensional Hermitian matrix samplers.
-/

public section

namespace Papers.arxiv_2411_10870

open Cslib Cslib.BitString Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-! ### Sub-sampling Composition (`prop:concatenation`, `lem:new_NZ`, `lem:matrix_composition`) -/

/-- **Strong Composition (`lem:new_NZ`)**: composing a `(δ, ε)` averaging sampler `sampOut` (with
`2 ^ d₁` samples) and a strong `(δ', ε')` averaging sampler `sampIn` (on domain `BitString d₁`)
yields a strong `(δ + δ', ε + ε')` averaging sampler with `t₂` samples and `n₁ + n₂` random bits. -/
theorem strong_composition {n₁ n₂ d₁ m t₂ : ℕ} (ht₂ : t₂ ≠ 0)
    {sampOut : BitString n₁ → Fin (2 ^ d₁) → BitString m}
    {sampIn : BitString n₂ → Fin t₂ → BitString d₁} {δ ε δ' ε' : ℝ}
    (hout : IsAveragingSampler sampOut δ ε)
    (hin : IsStrongAveragingSampler sampIn δ' ε') :
    IsStrongAveragingSampler (strongCompose sampOut sampIn) (δ + δ') (ε + ε') := by
  intro f hf
  rw [one_sub_le_uniformProb_iff]
  let fAvg : BitString m → ℝ := fun z => avgReal (fun i => f i z)
  have hfAvg : ∀ z, 0 ≤ fAvg z ∧ fAvg z ≤ 1 := by
    intro z
    have ht₂pos : (0 : ℝ) < t₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht₂)
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun i _ => (hf i z).1) ht₂pos.le
    · dsimp only [fAvg]
      rw [avgReal_eq_sum_div, div_le_one ht₂pos]
      calc ∑ i : Fin t₂, f i z ≤ ∑ _i : Fin t₂, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => (hf i z).2
        _ = (t₂ : ℝ) := by simp
  have houter := one_sub_le_uniformProb_iff.mp (hout fAvg hfAvg)
  let badOut : Set (BitString n₁) :=
    {x₁ | ε < |avgReal (fun j => fAvg (sampOut x₁ j)) - expectUniform fAvg|}
  have hbadOut : uniformProb badOut ≤ δ := by
    refine le_trans (uniformProb_mono fun x₁ hx₁ => ?_) houter
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx₁ ⊢
    exact hx₁
  let E : Set (BitString (n₁ + n₂)) :=
    {x | ε + ε' < |avgReal (fun i =>
      f i (strongCompose sampOut sampIn x i) - expectUniform (f i))|}
  have hcompl_eq :
      {x : BitString (n₁ + n₂) |
        |avgReal (fun i => f i (strongCompose sampOut sampIn x i) - expectUniform (f i))| ≤
          ε + ε'}ᶜ = E := by
    ext x
    simp [E]
  rw [hcompl_eq, uniformProb_append_eq_avg]
  have hinner (x₁ : BitString n₁) :
      uniformProb {x₂ : BitString n₂ | Fin.append x₁ x₂ ∈ E} ≤
        if x₁ ∈ badOut then 1 else δ' := by
    split_ifs with hx₁
    · exact uniformProb_le_one _
    · have hx₁_good : |avgReal (fun j => fAvg (sampOut x₁ j)) - expectUniform fAvg| ≤ ε := by
        simpa [badOut] using hx₁
      let g : Fin t₂ → BitString d₁ → ℝ := fun i y => f i (sampOut x₁ (BitString.equivFin d₁ y))
      have hg : ∀ i y, 0 ≤ g i y ∧ g i y ≤ 1 := fun i y => hf i _
      have hin_g := one_sub_le_uniformProb_iff.mp (hin g hg)
      have havg_eq :
          avgReal (fun j => fAvg (sampOut x₁ j)) =
            avgReal (fun i => expectUniform (g i)) := by
        simp only [avgReal_eq_sum_div, fAvg, expectUniform_eq_sum_div, g]
        rw [← Finset.sum_div, Finset.sum_comm]
        push_cast
        rw [div_div, mul_comm ((t₂ : ℝ)) ((2 : ℝ) ^ d₁), ← div_div, ← Finset.sum_div]
        have hinner (i : Fin t₂) :
            ∑ x : Fin (2 ^ d₁), f i (sampOut x₁ x) =
              ∑ y : BitString d₁, f i (sampOut x₁ (BitString.equivFin d₁ y)) :=
          (Equiv.sum_comp (BitString.equivFin d₁) (fun j => f i (sampOut x₁ j))).symm
        simp_rw [hinner]
      have hexp_eq :
          expectUniform fAvg = avgReal (fun i => expectUniform (f i)) := by
        simp only [expectUniform_eq_sum_div, fAvg, avgReal_eq_sum_div]
        rw [← Finset.sum_div, Finset.sum_comm, div_div, mul_comm ((t₂ : ℝ)) ((2 : ℝ) ^ m),
          ← div_div, ← Finset.sum_div]
      refine le_trans (uniformProb_mono fun x₂ hx₂ => ?_) hin_g
      simp only [Set.mem_ofPred_eq, E, strongCompose_append, Set.mem_compl_iff, not_le] at hx₂ ⊢
      have htri :
          |avgReal (fun i => f i (sampOut x₁ (BitString.equivFin d₁ (sampIn x₂ i))) -
              expectUniform (f i))| ≤
            |avgReal (fun i => g i (sampIn x₂ i) - expectUniform (g i))| +
              |avgReal (fun j => fAvg (sampOut x₁ j)) - expectUniform fAvg| := by
        rw [havg_eq, hexp_eq]
        have hdecomp :
            avgReal (fun i => f i (sampOut x₁ (BitString.equivFin d₁ (sampIn x₂ i))) -
                expectUniform (f i)) =
              avgReal (fun i => g i (sampIn x₂ i) - expectUniform (g i)) +
                (avgReal (fun i => expectUniform (g i)) -
                  avgReal (fun i => expectUniform (f i))) := by
          simp only [avgReal_eq_sum_div, g, Finset.sum_sub_distrib, sub_div]
          ring
        rw [hdecomp]
        exact abs_add_le _ _
      linarith
  calc (∑ x₁ : BitString n₁, uniformProb {x₂ | Fin.append x₁ x₂ ∈ E}) / (2 : ℝ) ^ n₁
      ≤ (∑ x₁ : BitString n₁, (if x₁ ∈ badOut then (1 : ℝ) else δ')) / (2 : ℝ) ^ n₁ := by
        gcongr with x₁
        exact hinner x₁
    _ ≤ (∑ x₁ : BitString n₁, ((if x₁ ∈ badOut then (1 : ℝ) else 0) + δ')) / (2 : ℝ) ^ n₁ := by
        gcongr with x₁
        split_ifs
        · have hδ' : 0 ≤ δ' := by
            have := hin (fun _ _ => 0) (fun _ _ => ⟨le_rfl, zero_le_one⟩)
            have hle := uniformProb_le_one
              {x : BitString n₂ | |avgReal (fun _ : Fin t₂ => (0 : ℝ) -
                expectUniform (fun _ : BitString d₁ => 0))| ≤ ε'}
            linarith
          linarith
        · linarith
    _ = uniformProb badOut + δ' := by
        classical
        rw [Finset.sum_add_distrib, add_div, uniformProb_eq_card_div]
        have h1 :
            (∑ x₁ : BitString n₁, if x₁ ∈ badOut then (1 : ℝ) else 0) =
              (#(univ.filter fun x₁ : BitString n₁ => x₁ ∈ badOut) : ℝ) := by
          simp [Finset.sum_boole]
        have h2 :
            (∑ _x₁ : BitString n₁, δ') / (2 : ℝ) ^ n₁ = δ' := by
          rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul]
          push_cast
          have hpos : (2 : ℝ) ^ n₁ ≠ 0 := by positivity
          field_simp
        rw [h1, h2]
    _ ≤ δ + δ' := by linarith

/-- **Sampler Concatenation (`prop:concatenation`)**: composing a `(δ, ε)` averaging sampler
`sampOut` (with `2 ^ d₁` samples) and a `(δ', ε')` averaging sampler `sampIn` (on domain
`BitString d₁`) yields a `(δ + δ', ε + ε')` averaging sampler using `n₁ + n₂` random bits and
`t₂` samples. -/
theorem sampler_concatenation {n₁ n₂ d₁ m t₂ : ℕ}
    {sampOut : BitString n₁ → Fin (2 ^ d₁) → BitString m}
    {sampIn : BitString n₂ → Fin t₂ → BitString d₁} {δ ε δ' ε' : ℝ}
    (hout : IsAveragingSampler sampOut δ ε)
    (hin : IsAveragingSampler sampIn δ' ε') :
    IsAveragingSampler (strongCompose sampOut sampIn) (δ + δ') (ε + ε') := by
  intro f hf
  rw [one_sub_le_uniformProb_iff]
  have houter := one_sub_le_uniformProb_iff.mp (hout f hf)
  let badOut : Set (BitString n₁) :=
    {x₁ | ε < |avgReal (fun j => f (sampOut x₁ j)) - expectUniform f|}
  have hbadOut : uniformProb badOut ≤ δ := by
    refine le_trans (uniformProb_mono fun x₁ hx₁ => ?_) houter
    simpa [badOut] using hx₁
  let E : Set (BitString (n₁ + n₂)) :=
    {x | ε + ε' < |avgReal (fun i => f (strongCompose sampOut sampIn x i)) - expectUniform f|}
  have hcompl_eq :
      {x : BitString (n₁ + n₂) |
        |avgReal (fun i => f (strongCompose sampOut sampIn x i)) - expectUniform f| ≤
          ε + ε'}ᶜ = E := by
    ext x
    simp [E]
  rw [hcompl_eq, uniformProb_append_eq_avg]
  have hinner (x₁ : BitString n₁) :
      uniformProb {x₂ : BitString n₂ | Fin.append x₁ x₂ ∈ E} ≤
        if x₁ ∈ badOut then 1 else δ' := by
    split_ifs with hx₁
    · exact uniformProb_le_one _
    · have hx₁_good : |avgReal (fun j => f (sampOut x₁ j)) - expectUniform f| ≤ ε := by
        simpa [badOut] using hx₁
      let g : BitString d₁ → ℝ := fun y => f (sampOut x₁ (BitString.equivFin d₁ y))
      have hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := fun y => hf _
      have hin_g := one_sub_le_uniformProb_iff.mp (hin g hg)
      have hexp_g : expectUniform g = avgReal (fun j => f (sampOut x₁ j)) := by
        simp only [expectUniform_eq_sum_div, avgReal_eq_sum_div, g]
        congr 1
        · exact Equiv.sum_comp (BitString.equivFin d₁) (fun j => f (sampOut x₁ j))
        · push_cast; rfl
      refine le_trans (uniformProb_mono fun x₂ hx₂ => ?_) hin_g
      simp only [Set.mem_ofPred_eq, E, strongCompose_append, Set.mem_compl_iff, not_le] at hx₂ ⊢
      have htri :
          |avgReal (fun i => g (sampIn x₂ i)) - expectUniform f| ≤
            |avgReal (fun i => g (sampIn x₂ i)) - expectUniform g| +
              |expectUniform g - expectUniform f| := by
        have : avgReal (fun i => g (sampIn x₂ i)) - expectUniform f =
            (avgReal (fun i => g (sampIn x₂ i)) - expectUniform g) +
              (expectUniform g - expectUniform f) := by ring
        rw [this]
        exact abs_add_le _ _
      rw [← hexp_g] at hx₁_good
      linarith
  have hδ' : 0 ≤ δ' := by
    have h0 := hin (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)
    have hle := uniformProb_le_one
      {x : BitString n₂ | |avgReal (fun _ : Fin t₂ => (0 : ℝ)) -
        expectUniform (fun _ : BitString d₁ => 0)| ≤ ε'}
    linarith
  calc (∑ x₁ : BitString n₁, uniformProb {x₂ | Fin.append x₁ x₂ ∈ E}) / (2 : ℝ) ^ n₁
      ≤ (∑ x₁ : BitString n₁, (if x₁ ∈ badOut then (1 : ℝ) else δ')) / (2 : ℝ) ^ n₁ := by
        gcongr with x₁; exact hinner x₁
    _ ≤ (∑ x₁ : BitString n₁, ((if x₁ ∈ badOut then (1 : ℝ) else 0) + δ')) / (2 : ℝ) ^ n₁ := by
        gcongr with x₁; split_ifs <;> linarith
    _ = uniformProb badOut + δ' := by
        classical
        rw [Finset.sum_add_distrib, add_div, uniformProb_eq_card_div]
        have h1 :
            (∑ x₁ : BitString n₁, if x₁ ∈ badOut then (1 : ℝ) else 0) =
              (#(univ.filter fun x₁ : BitString n₁ => x₁ ∈ badOut) : ℝ) := by
          simp [Finset.sum_boole]
        have h2 : (∑ _x₁ : BitString n₁, δ') / (2 : ℝ) ^ n₁ = δ' := by
          rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul]
          push_cast
          have hpos : (2 : ℝ) ^ n₁ ≠ 0 := by positivity
          field_simp
        rw [h1, h2]
    _ ≤ δ + δ' := by linarith

/-- **Matrix Composition (`lem:matrix_composition`)**: composing a `d`-dimensional `(δ₁, ε₁)`
matrix sampler `sampOut` (with `2 ^ d₁` samples) and a `d`-dimensional `(δ₂, ε₂)` matrix sampler
`sampIn` (on domain `BitString d₁`) yields a `d`-dimensional `(δ₁ + δ₂, ε₁ + ε₂)` matrix sampler
with `t₂` samples and `n₁ + n₂` random bits. -/
theorem matrix_composition {n₁ n₂ d₁ m t₂ d : ℕ}
    {sampOut : BitString n₁ → Fin (2 ^ d₁) → BitString m}
    {sampIn : BitString n₂ → Fin t₂ → BitString d₁} {δ₁ ε₁ δ₂ ε₂ : ℝ}
    (hout : IsMatrixSampler d sampOut δ₁ ε₁)
    (hin : IsMatrixSampler d sampIn δ₂ ε₂) :
    IsMatrixSampler d (strongCompose sampOut sampIn) (δ₁ + δ₂) (ε₁ + ε₂) := by
  intro f hf
  rw [one_sub_le_uniformProb_iff]
  have houter := one_sub_le_uniformProb_iff.mp (hout f hf)
  let badOut : Set (BitString n₁) :=
    {x₁ | ε₁ < ‖avgMatrix (fun j => f (sampOut x₁ j)) - expectUniformMatrix f‖}
  have hbadOut : uniformProb badOut ≤ δ₁ := by
    refine le_trans (uniformProb_mono fun x₁ hx₁ => ?_) houter
    simpa [badOut] using hx₁
  let E : Set (BitString (n₁ + n₂)) :=
    {x | ε₁ + ε₂ <
      ‖avgMatrix (fun i => f (strongCompose sampOut sampIn x i)) - expectUniformMatrix f‖}
  have hcompl_eq :
      {x : BitString (n₁ + n₂) |
        ‖avgMatrix (fun i => f (strongCompose sampOut sampIn x i)) - expectUniformMatrix f‖ ≤
          ε₁ + ε₂}ᶜ = E := by
    ext x
    simp [E]
  rw [hcompl_eq, uniformProb_append_eq_avg]
  have hinner (x₁ : BitString n₁) :
      uniformProb {x₂ : BitString n₂ | Fin.append x₁ x₂ ∈ E} ≤
        if x₁ ∈ badOut then 1 else δ₂ := by
    split_ifs with hx₁
    · exact uniformProb_le_one _
    · have hx₁_good : ‖avgMatrix (fun j => f (sampOut x₁ j)) - expectUniformMatrix f‖ ≤ ε₁ := by
        simpa [badOut] using hx₁
      let g : BitString d₁ → Matrix (Fin d) (Fin d) ℂ :=
        fun y => f (sampOut x₁ (BitString.equivFin d₁ y))
      have hg : ∀ y, ‖g y‖ ≤ 1 := fun y => hf _
      have hin_g := one_sub_le_uniformProb_iff.mp (hin g hg)
      have hexp_g : expectUniformMatrix g = avgMatrix (fun j => f (sampOut x₁ j)) := by
        simp only [expectUniformMatrix_eq_smul_sum, avgMatrix_eq_smul_sum, g]
        congr 1
        · push_cast; rfl
        · exact Equiv.sum_comp (BitString.equivFin d₁) (fun j => f (sampOut x₁ j))
      refine le_trans (uniformProb_mono fun x₂ hx₂ => ?_) hin_g
      simp only [Set.mem_ofPred_eq, E, strongCompose_append, Set.mem_compl_iff, not_le] at hx₂ ⊢
      have htri :
          ‖avgMatrix (fun i => g (sampIn x₂ i)) - expectUniformMatrix f‖ ≤
            ‖avgMatrix (fun i => g (sampIn x₂ i)) - expectUniformMatrix g‖ +
              ‖expectUniformMatrix g - expectUniformMatrix f‖ := by
        have : avgMatrix (fun i => g (sampIn x₂ i)) - expectUniformMatrix f =
            (avgMatrix (fun i => g (sampIn x₂ i)) - expectUniformMatrix g) +
              (expectUniformMatrix g - expectUniformMatrix f) := by abel
        rw [this]
        exact norm_add_le _ _
      rw [← hexp_g] at hx₁_good
      linarith
  have hδ₂ : 0 ≤ δ₂ := by
    have h0 := hin (fun _ => 0) (fun _ => by simp)
    have hle := uniformProb_le_one
      {x : BitString n₂ |
        ‖avgMatrix (fun _ : Fin t₂ => (0 : Matrix (Fin d) (Fin d) ℂ)) -
          expectUniformMatrix (fun _ : BitString d₁ => (0 : Matrix (Fin d) (Fin d) ℂ))‖ ≤ ε₂}
    linarith
  calc (∑ x₁ : BitString n₁, uniformProb {x₂ | Fin.append x₁ x₂ ∈ E}) / (2 : ℝ) ^ n₁
      ≤ (∑ x₁ : BitString n₁, (if x₁ ∈ badOut then (1 : ℝ) else δ₂)) / (2 : ℝ) ^ n₁ := by
        gcongr with x₁; exact hinner x₁
    _ ≤ (∑ x₁ : BitString n₁, ((if x₁ ∈ badOut then (1 : ℝ) else 0) + δ₂)) / (2 : ℝ) ^ n₁ := by
        gcongr with x₁; split_ifs <;> linarith
    _ = uniformProb badOut + δ₂ := by
        classical
        rw [Finset.sum_add_distrib, add_div, uniformProb_eq_card_div]
        have h1 :
            (∑ x₁ : BitString n₁, if x₁ ∈ badOut then (1 : ℝ) else 0) =
              (#(univ.filter fun x₁ : BitString n₁ => x₁ ∈ badOut) : ℝ) := by
          simp [Finset.sum_boole]
        have h2 : (∑ _x₁ : BitString n₁, δ₂) / (2 : ℝ) ^ n₁ = δ₂ := by
          rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul]
          push_cast
          have hpos : (2 : ℝ) ^ n₁ ≠ 0 := by positivity
          field_simp
        rw [h1, h2]
    _ ≤ δ₁ + δ₂ := by linarith

/-- **Seed-Sampling Composition (`lem:another_matrix_composition`)**: composing an outer
`d`-dimensional `(δ₁, ε₁)` matrix sampler `sampOut` (using `n₁` random bits and `t₁` samples)
with an inner `(δ₂, ε₂)` averaging sampler `sampIn` (on domain `BitString n₁` with `t₂` samples
and `n₂` random bits) yields a `d`-dimensional `(δ₂, 2 * δ₁ + 2 * ε₂ + ε₁)` matrix sampler with
`t₂ * t₁` samples and `n₂` random bits. -/
theorem seed_matrix_composition {n₁ n₂ m t₁ t₂ d : ℕ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0)
    {sampOut : BitString n₁ → Fin t₁ → BitString m}
    {sampIn : BitString n₂ → Fin t₂ → BitString n₁} {δ₁ ε₁ δ₂ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁)
    (hout : IsMatrixSampler d sampOut δ₁ ε₁)
    (hin : IsAveragingSampler sampIn δ₂ ε₂) :
    IsMatrixSampler d (seedCompose sampOut sampIn) δ₂ (2 * δ₁ + 2 * ε₂ + ε₁) := by
  classical
  intro f hf
  let hfInd : BitString n₁ → ℝ := fun x₁ =>
    if ε₁ < ‖avgMatrix (fun j => f (sampOut x₁ j)) - expectUniformMatrix f‖ then 1 else 0
  have hInd_range : ∀ x₁, 0 ≤ hfInd x₁ ∧ hfInd x₁ ≤ 1 := fun x₁ => by
    dsimp only [hfInd]; split_ifs <;> norm_num
  have hInd_exp : expectUniform hfInd ≤ δ₁ := by
    have h1 := one_sub_le_uniformProb_iff.mp (hout f hf)
    have h2 :
        expectUniform hfInd =
          uniformProb {x₁ | ‖avgMatrix (fun j => f (sampOut x₁ j)) -
            expectUniformMatrix f‖ ≤ ε₁}ᶜ := by
      rw [expectUniform_eq_sum_div, uniformProb_eq_card_div]
      congr 1
      simp only [hfInd, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Finset.sum_boole]
    rw [h2]
    exact h1
  have hpoint (x₁ : BitString n₁) :
      ‖avgMatrix (fun j => f (sampOut x₁ j)) - expectUniformMatrix f‖ ≤
        2 * hfInd x₁ + ε₁ := by
    dsimp only [hfInd]
    split_ifs with hbad
    · have h1 := norm_avgMatrix_le_one ht₁ (fun j => hf (sampOut x₁ j))
      have h2 := norm_expectUniformMatrix_le_one hf
      have h3 := norm_sub_le (avgMatrix (fun j => f (sampOut x₁ j))) (expectUniformMatrix f)
      linarith
    · push Not at hbad
      linarith
  have hin_h := hin hfInd hInd_range
  refine hin_h.trans (uniformProb_mono fun x₂ hx₂ => ?_)
  simp only [Set.mem_ofPred_eq] at hx₂ ⊢
  have havg_h : avgReal (fun i => hfInd (sampIn x₂ i)) ≤ δ₁ + ε₂ := by
    have hle := (abs_le.mp hx₂).2
    linarith
  have ht₁pos : (0 : ℝ) < t₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht₁)
  have ht₂pos : (0 : ℝ) < t₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht₂)
  have hrew :
      avgMatrix (fun idx : Fin (t₂ * t₁) => f (seedCompose sampOut sampIn x₂ idx)) -
          expectUniformMatrix f =
        ((t₂ : ℝ)⁻¹) • ∑ i : Fin t₂,
          (avgMatrix (fun j => f (sampOut (sampIn x₂ i) j)) - expectUniformMatrix f) := by
    rw [avgMatrix_seedCompose, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ ht₂pos.ne', one_smul]
  rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht₂pos.le)]
  calc (t₂ : ℝ)⁻¹ * ‖∑ i : Fin t₂,
          (avgMatrix (fun j => f (sampOut (sampIn x₂ i) j)) - expectUniformMatrix f)‖
      ≤ (t₂ : ℝ)⁻¹ * ∑ i : Fin t₂,
          ‖avgMatrix (fun j => f (sampOut (sampIn x₂ i) j)) - expectUniformMatrix f‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr ht₂pos.le)
    _ ≤ (t₂ : ℝ)⁻¹ * ∑ i : Fin t₂, (2 * hfInd (sampIn x₂ i) + ε₁) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpoint _)
          (inv_nonneg.mpr ht₂pos.le)
    _ = 2 * avgReal (fun i => hfInd (sampIn x₂ i)) + ε₁ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, avgReal_eq_sum_div]
        field_simp [ht₂pos.ne']
    _ ≤ 2 * (δ₁ + ε₂) + ε₁ := by linarith
    _ = 2 * δ₁ + 2 * ε₂ + ε₁ := by ring

/-! ### Cyclic Wrap-Around Padding to Power-of-Two Sample Count -/

/-- The discrepancy between a cyclic `2 ^ k`-sample wrap-around average and the original
`t`-sample average of norm-`≤ 1` vectors is at most `2 * t / 2 ^ k`. -/
theorem norm_avgMatrix_wrapToPowTwo_sub_le {n m t d : ℕ} (ht : t ≠ 0) (k : ℕ)
    (samp : BitString n → Fin t → BitString m)
    (f : BitString m → Matrix (Fin d) (Fin d) ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) (x : BitString n) :
    ‖avgMatrix (fun j : Fin (2 ^ k) => f (wrapToPowTwo ht k samp x j)) -
        avgMatrix (fun i : Fin t => f (samp x i))‖ ≤
      2 * (t : ℝ) / (2 : ℝ) ^ k := by
  set N : ℕ := 2 ^ k
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
  set q : ℕ := N / t
  set r : ℕ := N % t
  have hdiv : q * t + r = N := by
    rw [mul_comm]; exact Nat.div_add_mod N t
  have hr_lt : r < t := Nat.mod_lt N (Nat.pos_of_ne_zero ht)
  let S : Matrix (Fin d) (Fin d) ℂ := ∑ i : Fin t, f (samp x i)
  let R : Matrix (Fin d) (Fin d) ℂ :=
    ∑ j : Fin r, f (samp x ⟨j.val, lt_trans j.isLt hr_lt⟩)
  have hsum :
      ∑ j : Fin N, f (wrapToPowTwo ht k samp x j) = (q : ℝ) • S + R := by
    have hsplit :
        ∑ j : Fin N, f (wrapToPowTwo ht k samp x j) =
          (∑ j : Fin (q * t), f (samp x ⟨j.val % t, Nat.mod_lt _ (Nat.pos_of_ne_zero ht)⟩)) +
            (∑ j : Fin r, f (samp x ⟨(q * t +
              j.val) % t, Nat.mod_lt _ (Nat.pos_of_ne_zero ht)⟩)) := by
      let heq : Fin (q * t + r) ≃ Fin N := finCongr hdiv
      rw [← Equiv.sum_comp heq, Fin.sum_univ_add]
      rfl
    rw [hsplit]
    congr 1
    · have hprod :
          ∑ j : Fin (q * t), f (samp x ⟨j.val % t, Nat.mod_lt _ (Nat.pos_of_ne_zero ht)⟩) =
            ∑ p : Fin q × Fin t, f (samp x p.2) := by
        rw [← Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin q × Fin t => f (samp x p.2))]
        refine Finset.sum_congr rfl fun j _ => rfl
      rw [hprod, Fintype.sum_prod_type]
      change ∑ _x : Fin q, S = (q : ℝ) • S
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      ext
      simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (lt_trans j.isLt hr_lt)]
  have hdiff :
      avgMatrix (fun j : Fin N => f (wrapToPowTwo ht k samp x j)) -
          avgMatrix (fun i : Fin t => f (samp x i)) =
        (((N : ℝ)⁻¹) • R) - (((r : ℝ) / (N : ℝ)) • avgMatrix (fun i => f (samp x i))) := by
    rw [avgMatrix_eq_smul_sum, avgMatrix_eq_smul_sum, hsum, smul_add]
    have h1 : (((N : ℝ)⁻¹) • ((q : ℝ) • S)) - (((t : ℝ)⁻¹) • S) =
        -(((r : ℝ) / (N : ℝ)) • (((t : ℝ)⁻¹) • S)) := by
      rw [smul_smul, ← sub_smul, smul_smul, ← neg_smul]
      congr 1
      have hdivR : (q : ℝ) * (t : ℝ) + (r : ℝ) = (N : ℝ) := by exact_mod_cast hdiv
      field_simp [hNpos.ne', htpos.ne']
      linarith
    rw [add_sub_right_comm, h1]
    abel
  rw [hdiff]
  have hnormR : ‖R‖ ≤ (r : ℝ) := by
    calc ‖R‖ ≤ ∑ j : Fin r, ‖f (samp x ⟨j.val, lt_trans j.isLt hr_lt⟩)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin r, (1 : ℝ) := Finset.sum_le_sum fun j _ => hf _
      _ = (r : ℝ) := by simp
  have hnormAvg : ‖avgMatrix (fun i => f (samp x i))‖ ≤ 1 :=
    norm_avgMatrix_le_one ht (fun i => hf _)
  calc ‖(((N : ℝ)⁻¹) • R) -
          (((r : ℝ) / (N : ℝ)) • avgMatrix (fun i => f (samp x i)))‖
      ≤ ‖(((N : ℝ)⁻¹) • R)‖ +
          ‖(((r : ℝ) / (N : ℝ)) • avgMatrix (fun i => f (samp x i)))‖ :=
        norm_sub_le _ _
    _ = (N : ℝ)⁻¹ * ‖R‖ + ((r : ℝ) / (N : ℝ)) * ‖avgMatrix (fun i => f (samp x i))‖ := by
        rw [norm_smul, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le),
          Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg r) hNpos.le)]
    _ ≤ (N : ℝ)⁻¹ * (r : ℝ) + ((r : ℝ) / (N : ℝ)) * 1 := by
        gcongr
    _ = 2 * (r : ℝ) / (N : ℝ) := by ring
    _ ≤ 2 * (t : ℝ) / (2 : ℝ) ^ k := by
        have hr_le : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr_lt.le
        have hNR : (N : ℝ) = (2 : ℝ) ^ k := by simp [N]
        rw [hNR]
        gcongr

/-- Wrapping a `d`-dimensional `(δ, ε)` matrix sampler with `t ≠ 0` samples to `2 ^ k` samples
produces a `d`-dimensional `(δ, ε + 2 * t / 2 ^ k)` matrix sampler using the same randomness. -/
theorem wrapToPowTwo_isMatrixSampler {n m t d : ℕ} (ht : t ≠ 0) (k : ℕ)
    {samp : BitString n → Fin t → BitString m} {δ ε : ℝ}
    (hsamp : IsMatrixSampler d samp δ ε) :
    IsMatrixSampler d (wrapToPowTwo ht k samp) δ (ε + 2 * (t : ℝ) / (2 : ℝ) ^ k) := by
  intro f hf
  refine (hsamp f hf).trans (uniformProb_mono fun x hx => ?_)
  simp only [Set.mem_ofPred_eq] at hx ⊢
  have h1 := norm_avgMatrix_wrapToPowTwo_sub_le ht k samp f hf x
  have h2 :
      avgMatrix (fun j : Fin (2 ^ k) => f (wrapToPowTwo ht k samp x j)) -
          expectUniformMatrix f =
        (avgMatrix (fun j : Fin (2 ^ k) => f (wrapToPowTwo ht k samp x j)) -
          avgMatrix (fun i : Fin t => f (samp x i))) +
        (avgMatrix (fun i : Fin t => f (samp x i)) - expectUniformMatrix f) := by
    abel
  rw [h2]
  exact (norm_add_le _ _).trans (by linarith)

/-! ### Matrix Spectral Norm Bounds (`prop:norm_bound_complex`) -/

/-- Every matrix entry has norm bounded by the spectral norm: `‖A i j‖ ≤ ‖A‖`. -/
theorem norm_entry_le_l2_opNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    ‖A i j‖ ≤ ‖A‖ := by
  let L := (Matrix.toEuclideanLin (𝕜 := ℂ) ≪≫ₗ LinearMap.toContinuousLinearMap) A
  have he_j : ‖EuclideanSpace.single j (1 : ℂ)‖ = 1 := by simp
  have hmul : ‖L (EuclideanSpace.single j (1 : ℂ))‖ ≤ ‖A‖ := by
    have h := ContinuousLinearMap.le_opNorm L (EuclideanSpace.single j (1 : ℂ))
    rwa [he_j, mul_one, ← Matrix.l2_opNorm_def] at h
  have hcoord : ‖A i j‖ ≤ ‖L (EuclideanSpace.single j (1 : ℂ))‖ := by
    have h1 := PiLp.norm_apply_le (L (EuclideanSpace.single j (1 : ℂ))) i
    have hval : (L (EuclideanSpace.single j (1 : ℂ))).ofLp i = A i j := by
      change (A *ᵥ (EuclideanSpace.single j (1 : ℂ)).ofLp) i = A i j
      simp [Matrix.mulVec, dotProduct]
    rwa [hval] at h1
  exact hcoord.trans hmul

/-- **Entry-to-Spectral Norm Bounds (`prop:norm_bound_complex`)**: for any complex `d × d` matrix
`A` (`d ≥ 1`) with `r = max_{i, j} ‖A i j‖`, its spectral norm satisfies `r ≤ ‖A‖ ≤ d * r`. -/
theorem norm_bound_complex {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) {r : ℝ}
    (hr_ge : ∀ i j, ‖A i j‖ ≤ r) (hr_nonneg : 0 ≤ r) :
    (∀ i j, ‖A i j‖ ≤ ‖A‖) ∧ ‖A‖ ≤ (d : ℝ) * r := by
  refine ⟨fun i j => norm_entry_le_l2_opNorm A i j, ?_⟩
  rw [Matrix.l2_opNorm_def]
  let L := (Matrix.toEuclideanLin (𝕜 := ℂ) ≪≫ₗ LinearMap.toContinuousLinearMap) A
  refine ContinuousLinearMap.opNorm_le_bound L (mul_nonneg (Nat.cast_nonneg d) hr_nonneg)
    fun v => ?_
  have hv_sq : ∑ j : Fin d, ‖v.ofLp j‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hcoord (i : Fin d) :
      ‖(L v).ofLp i‖ ^ 2 ≤ (d : ℝ) * r ^ 2 * ‖v‖ ^ 2 := by
    have h1 : ‖(L v).ofLp i‖ ≤ r * ∑ j : Fin d, ‖v.ofLp j‖ := by
      calc ‖(L v).ofLp i‖ = ‖∑ j : Fin d, A i j * v.ofLp j‖ := rfl
        _ ≤ ∑ j : Fin d, ‖A i j * v.ofLp j‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin d, r * ‖v.ofLp j‖ := Finset.sum_le_sum fun j _ => by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hr_ge i j) (norm_nonneg _)
        _ = r * ∑ j : Fin d, ‖v.ofLp j‖ := by rw [← Finset.mul_sum]
    have hcs : (∑ j : Fin d, ‖v.ofLp j‖) ^ 2 ≤ (d : ℝ) * ∑ j : Fin d, ‖v.ofLp j‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin d))
        (fun _ => (1 : ℝ)) (fun j => ‖v.ofLp j‖)
      simpa using h
    calc ‖(L v).ofLp i‖ ^ 2
        ≤ (r * ∑ j : Fin d, ‖v.ofLp j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = r ^ 2 * (∑ j : Fin d, ‖v.ofLp j‖) ^ 2 := by ring
      _ ≤ r ^ 2 * ((d : ℝ) * ∑ j : Fin d, ‖v.ofLp j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg r)
      _ = (d : ℝ) * r ^ 2 * ‖v‖ ^ 2 := by rw [hv_sq]; ring
  have hsum_sq : ‖L v‖ ^ 2 ≤ ((d : ℝ) * r * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc ∑ i : Fin d, ‖(L v).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin d, ((d : ℝ) * r ^ 2 * ‖v‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => hcoord i
      _ = ((d : ℝ) * r * ‖v‖) ^ 2 := by simp; ring
  have hnonneg : 0 ≤ (d : ℝ) * r * ‖v‖ := by positivity
  nlinarith [norm_nonneg (L v)]

/-- Explicit `sup'` formulation of `prop:norm_bound_complex` for `d ≥ 1`. -/
theorem norm_bound_complex_max {d : ℕ} (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℂ) :
    let r : ℝ := (univ : Finset (Fin d × Fin d)).sup'
      ⟨(⟨0, hd⟩, ⟨0, hd⟩), mem_univ _⟩ (fun p => ‖A p.1 p.2‖)
    r ≤ ‖A‖ ∧ ‖A‖ ≤ (d : ℝ) * r := by
  intro r
  have hr_ge : ∀ i j, ‖A i j‖ ≤ r := fun i j =>
    Finset.le_sup' (f := fun p : Fin d × Fin d => ‖A p.1 p.2‖) (mem_univ (i, j))
  have hr_nonneg : 0 ≤ r := (norm_nonneg (A ⟨0, hd⟩ ⟨0, hd⟩)).trans (hr_ge ⟨0, hd⟩ ⟨0, hd⟩)
  have ⟨h1, h2⟩ := norm_bound_complex A hr_ge hr_nonneg
  refine ⟨?_, h2⟩
  exact Finset.sup'_le _ _ fun p _ => h1 p.1 p.2

/-! ### Averaging Samplers Imply Matrix Samplers (`lem:sampler_implies_matrix_sampler`) -/

/-- **Repaired `lem:sampler_implies_matrix_sampler`**: every `(δ, ε)` averaging sampler is a
`d`-dimensional `(2 * d ^ 2 * δ, 2 * √2 * d * ε)` matrix sampler.

Because `‖f(x)‖ ≤ 1` yields `Re(f(x)_{ij}), Im(f(x)_{ij}) ∈ [-1, 1]` rather than `[0, 1]`,
rescaling `(· + 1) / 2` to `[0, 1]` incurs a factor of `2` per coordinate, giving entrywise
error `√((2 ε)² + (2 ε)²) = 2 √2 ε` and spectral-norm error `2 √2 d ε`. See
`sampler_implies_matrix_sampler_counterexample` for a refutation of the literal `(2 d² δ, 2 d ε)`
bound. -/
theorem sampler_implies_matrix_sampler_repaired {n m t : ℕ} (ht : t ≠ 0) (d : ℕ)
    {samp : BitString n → Fin t → BitString m} {δ ε : ℝ} (hε : 0 ≤ ε)
    (h : IsAveragingSampler samp δ ε) :
    IsMatrixSampler d samp (2 * (d : ℝ) ^ 2 * δ) (2 * Real.sqrt 2 * (d : ℝ) * ε) := by
  classical
  intro f hf
  rw [one_sub_le_uniformProb_iff]
  let reF : Fin d → Fin d → BitString m → ℝ := fun i j z => ((f z i j).re + 1) / 2
  let imF : Fin d → Fin d → BitString m → ℝ := fun i j z => ((f z i j).im + 1) / 2
  have hentry (i j : Fin d) (z : BitString m) : ‖f z i j‖ ≤ 1 :=
    (norm_entry_le_l2_opNorm (f z) i j).trans (hf z)
  have hre_range (i j : Fin d) (z : BitString m) : 0 ≤ reF i j z ∧ reF i j z ≤ 1 := by
    have h1 := (Complex.abs_re_le_norm (f z i j)).trans (hentry i j z)
    rw [abs_le] at h1
    dsimp only [reF]
    constructor <;> linarith
  have him_range (i j : Fin d) (z : BitString m) : 0 ≤ imF i j z ∧ imF i j z ≤ 1 := by
    have h1 := (Complex.abs_im_le_norm (f z i j)).trans (hentry i j z)
    rw [abs_le] at h1
    dsimp only [imF]
    constructor <;> linarith
  let badRe : Fin d × Fin d → Set (BitString n) := fun p =>
    {x | ε < |avgReal (fun k => reF p.1 p.2 (samp x k)) - expectUniform (reF p.1 p.2)|}
  let badIm : Fin d × Fin d → Set (BitString n) := fun p =>
    {x | ε < |avgReal (fun k => imF p.1 p.2 (samp x k)) - expectUniform (imF p.1 p.2)|}
  have hbadRe (p : Fin d × Fin d) : uniformProb (badRe p) ≤ δ := by
    refine le_trans (uniformProb_mono fun x hx => ?_)
      (one_sub_le_uniformProb_iff.mp (h (reF p.1 p.2) (hre_range p.1 p.2)))
    simpa [badRe] using hx
  have hbadIm (p : Fin d × Fin d) : uniformProb (badIm p) ≤ δ := by
    refine le_trans (uniformProb_mono fun x hx => ?_)
      (one_sub_le_uniformProb_iff.mp (h (imF p.1 p.2) (him_range p.1 p.2)))
    simpa [badIm] using hx
  have hsub :
      {x : BitString n |
        ‖avgMatrix (fun k => f (samp x k)) - expectUniformMatrix f‖ ≤
          2 * Real.sqrt 2 * (d : ℝ) * ε}ᶜ ⊆
        (⋃ p ∈ (univ : Finset (Fin d × Fin d)), badRe p) ∪
          (⋃ p ∈ (univ : Finset (Fin d × Fin d)), badIm p) := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, mem_univ, exists_prop, true_and, not_or, not_exists,
      badRe, badIm, Set.mem_ofPred_eq, not_lt] at hnot
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
    have hentry_err (i j : Fin d) :
        ‖(avgMatrix (fun k => f (samp x k)) - expectUniformMatrix f) i j‖ ≤
          2 * Real.sqrt 2 * ε := by
      have hre_id :
          ((avgMatrix (fun k => f (samp x k)) - expectUniformMatrix f) i j).re =
            2 * (avgReal (fun k => reF i j (samp x k)) - expectUniform (reF i j)) := by
        simp only [avgMatrix_eq_smul_sum, expectUniformMatrix_eq_smul_sum, avgReal_eq_sum_div,
          expectUniform_eq_sum_div, reF,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Complex.sub_re,
          Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.re_sum]
        have hsum1 :
            ∑ k : Fin t, ((f (samp x k) i j).re + 1) / 2 =
              ((∑ k : Fin t, (f (samp x k) i j).re) + (t : ℝ)) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
        have hsum2 :
            ∑ z : BitString m, ((f z i j).re + 1) / 2 =
              ((∑ z : BitString m, (f z i j).re) + (2 : ℝ) ^ m) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            BitString.card, nsmul_eq_mul, mul_one]; push_cast; rfl
        rw [hsum1, hsum2]
        have ht' : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht
        have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [ht', h2m]
        ring
      have him_id :
          ((avgMatrix (fun k => f (samp x k)) - expectUniformMatrix f) i j).im =
            2 * (avgReal (fun k => imF i j (samp x k)) - expectUniform (imF i j)) := by
        simp only [avgMatrix_eq_smul_sum, expectUniformMatrix_eq_smul_sum, avgReal_eq_sum_div,
          expectUniform_eq_sum_div, imF,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Complex.sub_im,
          Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, Complex.im_sum]
        have hsum1 :
            ∑ k : Fin t, ((f (samp x k) i j).im + 1) / 2 =
              ((∑ k : Fin t, (f (samp x k) i j).im) + (t : ℝ)) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
        have hsum2 :
            ∑ z : BitString m, ((f z i j).im + 1) / 2 =
              ((∑ z : BitString m, (f z i j).im) + (2 : ℝ) ^ m) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            BitString.card, nsmul_eq_mul, mul_one]; push_cast; rfl
        rw [hsum1, hsum2]
        have ht' : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht
        have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [ht', h2m]
        ring
      have hre_bd : |((avgMatrix (fun k => f (samp x k)) - expectUniformMatrix f) i j).re| ≤
          2 * ε := by
        rw [hre_id, abs_mul, abs_of_pos two_pos]
        exact mul_le_mul_of_nonneg_left (hnot.1 (i, j)) zero_le_two
      have him_bd : |((avgMatrix (fun k => f (samp x k)) - expectUniformMatrix f) i j).im| ≤
          2 * ε := by
        rw [him_id, abs_mul, abs_of_pos two_pos]
        exact mul_le_mul_of_nonneg_left (hnot.2 (i, j)) zero_le_two
      have hsq :
          ‖(avgMatrix (fun k => f (samp x k)) - expectUniformMatrix f) i j‖ ^ 2 ≤
            (2 * Real.sqrt 2 * ε) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre_sq : ((avgMatrix (fun k => f (samp x k)) - expectUniformMatrix f) i j).re ^ 2 ≤
            (2 * ε) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hre_bd 2
        have him_sq : ((avgMatrix (fun k => f (samp x k)) - expectUniformMatrix f) i j).im ^ 2 ≤
            (2 * ε) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) him_bd 2
        have hsq2 : (2 * Real.sqrt 2 * ε) ^ 2 = 2 * (2 * ε) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
          ring
        rw [hsq2]
        nlinarith
      have hbound_nn : 0 ≤ 2 * Real.sqrt 2 * ε := by positivity
      nlinarith [norm_nonneg ((avgMatrix (fun k => f (samp x k)) - expectUniformMatrix f) i j),
        hbound_nn]
    have hspec := (norm_bound_complex (avgMatrix (fun k => f (samp x k)) - expectUniformMatrix f)
      hentry_err (by positivity)).2
    linarith
  calc uniformProb {x | ‖avgMatrix (fun k => f (samp x k)) - expectUniformMatrix f‖ ≤
          2 * Real.sqrt 2 * (d : ℝ) * ε}ᶜ
      ≤ uniformProb ((⋃ p ∈ (univ : Finset (Fin d × Fin d)), badRe p) ∪
          (⋃ p ∈ (univ : Finset (Fin d × Fin d)), badIm p)) := uniformProb_mono hsub
    _ ≤ uniformProb (⋃ p ∈ (univ : Finset (Fin d × Fin d)), badRe p) +
          uniformProb (⋃ p ∈ (univ : Finset (Fin d × Fin d)), badIm p) :=
        uniformProb_union_le _ _
    _ ≤ (∑ p : Fin d × Fin d, uniformProb (badRe p)) +
          (∑ p : Fin d × Fin d, uniformProb (badIm p)) :=
        add_le_add (uniformProb_biUnion_le _ _) (uniformProb_biUnion_le _ _)
    _ ≤ (∑ _p : Fin d × Fin d, δ) + (∑ _p : Fin d × Fin d, δ) :=
        add_le_add (Finset.sum_le_sum fun p _ => hbadRe p) (Finset.sum_le_sum fun p _ => hbadIm p)
    _ = 2 * (d : ℝ) ^ 2 * δ := by
        simp [Fintype.card_prod, Fintype.card_fin]
        ring

/-- Convenience corollary with rational error factor `4 * d * ε`. -/
theorem sampler_implies_matrix_sampler_four {n m t : ℕ} (ht : t ≠ 0) (d : ℕ)
    {samp : BitString n → Fin t → BitString m} {δ ε : ℝ} (hε : 0 ≤ ε)
    (h : IsAveragingSampler samp δ ε) :
    IsMatrixSampler d samp (2 * (d : ℝ) ^ 2 * δ) (4 * (d : ℝ) * ε) := by
  refine (sampler_implies_matrix_sampler_repaired ht d hε h).mono le_rfl ?_
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]; norm_num
  have hdn : (0 : ℝ) ≤ (d : ℝ) * ε := mul_nonneg (Nat.cast_nonneg d) hε
  nlinarith

/-- Concrete cyclic half-circle / full-domain sampler on `n = 5` random bits, `m = 4` domain bits,
`t = 16` samples, refuting the literal `(2 d² δ, 2 d ε)` statement of
`lem:sampler_implies_matrix_sampler` at `d = 1`, `δ = 3 / 16`, `ε = 101 / 320`. -/
private def halfCircleMixSampler : BitString 5 → Fin 16 → BitString 4 :=
  fun x j =>
    let idx := (BitString.equivFin 5 x).val
    if idx < 16 then
      (BitString.equivFin 4).symm ⟨(idx + j.val % 8) % 16, Nat.mod_lt _ (by omega)⟩
    else
      (BitString.equivFin 4).symm j

/-- Key combinatorial lemma for the half-circle counterexample: on `ℤ / 16 ℤ`, any sequence `P`
satisfying antisymmetry `P (k + 8) = -P k` and `2`-Lipschitz steps `|P (k + 1) - P k| ≤ 2` has at
most `6` indices with `|P k| > 101 / 20`. -/
private lemma card_exceed_halfCircle_le_six (P : Fin 16 → ℝ)
    (hanti : ∀ k : Fin 16, P ⟨(k.val + 8) % 16, Nat.mod_lt _ (by omega)⟩ = -P k)
    (hstep : ∀ k : Fin 16, |P ⟨(k.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ - P k| ≤ 2) :
    #(univ.filter fun k : Fin 16 => (101 : ℝ) / 20 < |P k|) ≤ 6 := by
  classical
  have hstep_n (a : Fin 16) (n : ℕ) :
      |P ⟨(a.val + n) % 16, Nat.mod_lt _ (by omega)⟩ - P a| ≤ 2 * (n : ℝ) := by
    induction n with
    | zero => simp [Nat.mod_eq_of_lt a.isLt]
    | succ n ih =>
      have h1 := hstep ⟨(a.val + n) % 16, Nat.mod_lt _ (by omega)⟩
      have hmod : ((a.val + n) % 16 + 1) % 16 = (a.val + (n + 1)) % 16 := by omega
      simp only [hmod] at h1
      have htri := abs_add_le
        (P ⟨(a.val + (n + 1)) % 16, Nat.mod_lt _ (by omega)⟩ -
          P ⟨(a.val + n) % 16, Nat.mod_lt _ (by omega)⟩)
        (P ⟨(a.val + n) % 16, Nat.mod_lt _ (by omega)⟩ - P a)
      rw [sub_add_sub_cancel] at htri
      push_cast
      linarith
  by_cases hex : ∃ a : Fin 16, (101 : ℝ) / 20 < |P a|
  · obtain ⟨a0, ha0⟩ := hex
    obtain ⟨a, ha⟩ : ∃ a : Fin 16, (101 : ℝ) / 20 < P a := by
      rcases lt_or_ge (P a0) 0 with hneg | hnonneg
      · refine ⟨⟨(a0.val + 8) % 16, Nat.mod_lt _ (by omega)⟩, ?_⟩
        rw [hanti a0]
        rw [abs_of_neg hneg] at ha0
        exact ha0
      · exact ⟨a0, by rwa [abs_of_nonneg hnonneg] at ha0⟩
    let posS : Finset (Fin 16) := univ.filter fun k => (101 : ℝ) / 20 < P k
    let negS : Finset (Fin 16) := univ.filter fun k => P k < -(101 : ℝ) / 20
    have ha_pos : a ∈ posS := mem_filter.mpr ⟨mem_univ _, ha⟩
    have hcard_eq : #negS = #posS := by
      refine Finset.card_bij (fun k _ => ⟨(k.val + 8) % 16, Nat.mod_lt _ (by omega)⟩) ?_ ?_ ?_
      · intro k hk
        simp only [negS, posS, mem_filter, mem_univ, true_and] at hk ⊢
        rw [hanti k]; linarith
      · intro k₁ _ k₂ _ heq
        ext; have := congrArg Fin.val heq; dsimp at this; omega
      · intro k hk
        refine ⟨⟨(k.val + 8) % 16, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
        · simp only [negS, posS, mem_filter, mem_univ, true_and] at hk ⊢
          rw [hanti k]; linarith
        · ext; simp; omega
    have hpos_le_three : #posS ≤ 3 := by
      by_contra hgt
      push Not at hgt
      have hdist (p q : Fin 16) (hp : p ∈ posS) (hq : q ∈ posS) :
          (p.val + 16 - q.val) % 16 ≤ 2 ∨ (q.val + 16 - p.val) % 16 ≤ 2 := by
        have hp' : (101 : ℝ) / 20 < P p := (mem_filter.mp hp).2
        have hq' : (101 : ℝ) / 20 < P q := (mem_filter.mp hq).2
        have hq8 : P ⟨(q.val + 8) % 16, Nat.mod_lt _ (by omega)⟩ < -(101 : ℝ) / 20 := by
          rw [hanti q]; linarith
        have hp8 : P ⟨(p.val + 8) % 16, Nat.mod_lt _ (by omega)⟩ < -(101 : ℝ) / 20 := by
          rw [hanti p]; linarith
        by_contra hfar
        push Not at hfar
        set d := (p.val + 16 - q.val) % 16
        have hd_ge : 3 ≤ d := by omega
        have hd_le : d ≤ 13 := by omega
        rcases le_or_gt d 8 with hle8 | hgt8
        · have hm : 8 - d ≤ 5 := by omega
          have hstep' := hstep_n p (8 - d)
          have hmod : (p.val + (8 - d)) % 16 = (q.val + 8) % 16 := by omega
          simp only [hmod] at hstep'
          have hgap : (101 : ℝ) / 10 <
              |P ⟨(q.val + 8) % 16, Nat.mod_lt _ (by omega)⟩ - P p| := by
            rw [abs_of_neg (by linarith)]; linarith
          have hmR : ((8 - d : ℕ) : ℝ) ≤ 5 := by exact_mod_cast hm
          linarith
        · have hm : d - 8 ≤ 5 := by omega
          have hstep' := hstep_n q (d - 8)
          have hmod : (q.val + (d - 8)) % 16 = (p.val + 8) % 16 := by omega
          simp only [hmod] at hstep'
          have hgap : (101 : ℝ) / 10 <
              |P ⟨(p.val + 8) % 16, Nat.mod_lt _ (by omega)⟩ - P q| := by
            rw [abs_of_neg (by linarith)]; linarith
          have hmR : ((d - 8 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast hm
          linarith
      let e : Fin 16 → Fin 16 := fun p => ⟨(p.val + 16 - a.val + 2) % 16, Nat.mod_lt _ (by omega)⟩
      have he_inj : Function.Injective e := by
        intro p₁ p₂ heq
        ext; have := congrArg Fin.val heq; dsimp [e] at this; omega
      let S : Finset (Fin 16) := posS.image e
      have hScard : 4 ≤ #S := by rw [Finset.card_image_of_injective _ he_inj]; exact hgt
      have hSsub : ∀ x ∈ S, x.val ≤ 4 := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
        have hd := hdist p a hp ha_pos
        dsimp only [e]
        omega
      have hSdiam : ∀ x ∈ S, ∀ y ∈ S, x.val ≤ y.val + 2 := by
        intro x hx y hy
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
        have hpx := hSsub (e p) (mem_image_of_mem e hp)
        have hqy := hSsub (e q) (mem_image_of_mem e hq)
        have hd := hdist p q hp hq
        dsimp only [e] at hpx hqy ⊢
        omega
      have hSnonempty : S.Nonempty := Finset.card_pos.mp (by omega)
      let m := S.min' hSnonempty
      have hm_mem : m ∈ S := Finset.min'_mem S hSnonempty
      have hS_in_three : S ⊆ {m, ⟨(m.val + 1) % 16, Nat.mod_lt _ (by omega)⟩,
          ⟨(m.val + 2) % 16, Nat.mod_lt _ (by omega)⟩} := by
        intro x hx
        have h1 : m.val ≤ x.val := Finset.min'_le S x hx
        have h2 : x.val ≤ m.val + 2 := hSdiam x hx m hm_mem
        have hm4 : m.val ≤ 4 := hSsub m hm_mem
        simp only [mem_insert, mem_singleton]
        have hcases : x.val = m.val ∨ x.val = m.val + 1 ∨ x.val = m.val + 2 := by omega
        rcases hcases with h | h | h
        · left; ext; exact h
        · right; left; ext; simp; omega
        · right; right; ext; simp; omega
      have hle3 : #S ≤ 3 :=
        (Finset.card_le_card hS_in_three).trans (by
          exact (Finset.card_insert_le _ _).trans
            (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))))
      omega
    have hunion :
        (univ.filter fun k : Fin 16 => (101 : ℝ) / 20 < |P k|) ⊆ posS ∪ negS := by
      intro k hk
      simp only [mem_filter, mem_univ, true_and, mem_union, posS, negS] at hk ⊢
      rcases lt_abs.mp hk with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    calc #(univ.filter fun k : Fin 16 => (101 : ℝ) / 20 < |P k|)
        ≤ #(posS ∪ negS) := Finset.card_le_card hunion
      _ ≤ #posS + #negS := Finset.card_union_le _ _
      _ ≤ 6 := by omega
  · push Not at hex
    have hemp : (univ.filter fun k : Fin 16 => (101 : ℝ) / 20 < |P k|) = ∅ := by
      ext k
      simp [not_lt.mpr (hex k)]
    rw [hemp]
    simp

/-- **Counterexample to literal `lem:sampler_implies_matrix_sampler`**: at `d = 1`, `m = 4`,
`n = 5`, `t = 16`, `δ = 3 / 16`, `ε = 101 / 320` (satisfying the standing assumption
`0 < δ ≤ ε < 1`), there exists a `(δ, ε)` averaging sampler that is NOT a `d`-dimensional
`(2 * d ^ 2 * δ, 2 * d * ε)` matrix sampler. -/
theorem sampler_implies_matrix_sampler_counterexample :
    ∃ (n m t d : ℕ) (samp : BitString n → Fin t → BitString m) (δ ε : ℝ),
      0 < δ ∧ δ ≤ ε ∧ ε < 1 ∧ 0 < d ∧ 0 < m ∧ 0 < t ∧
      IsAveragingSampler samp δ ε ∧
      ¬ IsMatrixSampler d samp (2 * (d : ℝ) ^ 2 * δ) (2 * (d : ℝ) * ε) := by
  classical
  refine ⟨5, 4, 16, 1, halfCircleMixSampler, 3 / 16, 101 / 320,
    by norm_num, by norm_num, by norm_num, by omega, by omega, by omega, ?_, ?_⟩
  · -- Prove `halfCircleMixSampler` is a `(3/16, 101/320)` averaging sampler.
    intro f hf
    rw [one_sub_le_uniformProb_iff, uniformProb_eq_card_div]
    let g : Fin 16 → ℝ := fun k => f ((BitString.equivFin 4).symm k)
    let P : Fin 16 → ℝ := fun k =>
      (∑ j : Fin 8, g ⟨(k.val + j.val) % 16, Nat.mod_lt _ (by omega)⟩) -
        (∑ j : Fin 8, g ⟨(k.val + 8 + j.val) % 16, Nat.mod_lt _ (by omega)⟩)
    have hanti (k : Fin 16) :
        P ⟨(k.val + 8) % 16, Nat.mod_lt _ (by omega)⟩ = -P k := by
      dsimp only [P]
      have h1 :
          ∑ j : Fin 8, g ⟨((k.val + 8) % 16 + j.val) % 16, Nat.mod_lt _ (by omega)⟩ =
            ∑ j : Fin 8, g ⟨(k.val + 8 + j.val) % 16, Nat.mod_lt _ (by omega)⟩ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; ext; dsimp; omega
      have h2 :
          ∑ j : Fin 8, g ⟨((k.val + 8) % 16 + 8 + j.val) % 16, Nat.mod_lt _ (by omega)⟩ =
            ∑ j : Fin 8, g ⟨(k.val + j.val) % 16, Nat.mod_lt _ (by omega)⟩ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; ext; dsimp; omega
      rw [h1, h2]; ring
    have hstep (k : Fin 16) :
        |P ⟨(k.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ - P k| ≤ 2 := by
      have hshift (s : ℕ) :
          (∑ j : Fin 8, g ⟨(s + 1 + j.val) % 16, Nat.mod_lt _ (by omega)⟩) -
              (∑ j : Fin 8, g ⟨(s + j.val) % 16, Nat.mod_lt _ (by omega)⟩) =
            g ⟨(s + 8) % 16, Nat.mod_lt _ (by omega)⟩ - g ⟨s % 16, Nat.mod_lt _ (by omega)⟩ := by
        rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
        have hm (c : ℕ) : (s + 1 + c) % 16 = (s + (c + 1)) % 16 := by omega
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
        norm_num [hm]
        ring
      have hdiff :
          P ⟨(k.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ - P k =
            2 * (g ⟨(k.val + 8) % 16, Nat.mod_lt _ (by omega)⟩ - g k) := by
        dsimp only [P]
        have ha1 :
            ∑ j : Fin 8, g ⟨((k.val + 1) % 16 + j.val) % 16, Nat.mod_lt _ (by omega)⟩ =
              ∑ j : Fin 8, g ⟨(k.val + 1 + j.val) % 16, Nat.mod_lt _ (by omega)⟩ := by
          refine Finset.sum_congr rfl fun j _ => ?_; congr 1; ext; dsimp; omega
        have ha2 :
            ∑ j : Fin 8, g ⟨((k.val + 1) % 16 + 8 + j.val) % 16, Nat.mod_lt _ (by omega)⟩ =
              ∑ j : Fin 8, g ⟨((k.val + 8) + 1 + j.val) % 16, Nat.mod_lt _ (by omega)⟩ := by
          refine Finset.sum_congr rfl fun j _ => ?_; congr 1; ext; dsimp; omega
        rw [ha1, ha2]
        have hs1 := hshift k.val
        have hs2 := hshift (k.val + 8)
        have hm1 : (⟨(k.val + 8 + 8) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = k := by
          ext; dsimp; omega
        have hm2 : (⟨k.val % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = k := by
          ext; exact Nat.mod_eq_of_lt k.isLt
        rw [hm1] at hs2
        rw [hm2] at hs1
        linarith
      rw [hdiff, abs_mul, abs_of_pos two_pos]
      have h1 := hf ((BitString.equivFin 4).symm ⟨(k.val + 8) % 16, Nat.mod_lt _ (by omega)⟩)
      have h2 := hf ((BitString.equivFin 4).symm k)
      have habs : |g ⟨(k.val + 8) % 16, Nat.mod_lt _ (by omega)⟩ - g k| ≤ 1 := by
        rw [abs_le]; dsimp only [g]; constructor <;> linarith
      linarith
    have hcard_le := card_exceed_halfCircle_le_six P hanti hstep
    have hsum_full (k : Fin 16) :
        (∑ j : Fin 8, g ⟨(k.val + j.val) % 16, Nat.mod_lt _ (by omega)⟩) +
          (∑ j : Fin 8, g ⟨(k.val + 8 + j.val) % 16, Nat.mod_lt _ (by omega)⟩) =
          ∑ z : BitString 4, f z := by
      have h1 :
          (∑ j : Fin 8, g ⟨(k.val + j.val) % 16, Nat.mod_lt _ (by omega)⟩) +
            (∑ j : Fin 8, g ⟨(k.val + 8 + j.val) % 16, Nat.mod_lt _ (by omega)⟩) =
            ∑ j : Fin 16, g ⟨(k.val + j.val) % 16, Nat.mod_lt _ (by omega)⟩ := by
        let e16 : Fin (8 + 8) ≃ Fin 16 := finCongr rfl
        rw [← Equiv.sum_comp e16, Fin.sum_univ_add]
        refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
        congr 1; ext; dsimp [e16]; omega
      rw [h1]
      let eShift : Fin 16 ≃ BitString 4 :=
        { toFun := fun j => (BitString.equivFin 4).symm ⟨(k.val +
          j.val) % 16, Nat.mod_lt _ (by omega)⟩
          invFun := fun z => ⟨((BitString.equivFin 4 z).val +
            16 - k.val) % 16, Nat.mod_lt _ (by omega)⟩
          left_inv := fun j => by
            ext; simp only [Equiv.apply_symm_apply]; omega
          right_inv := fun z => by
            apply (BitString.equivFin 4).injective
            ext; simp only [Equiv.apply_symm_apply]; omega }
      exact Equiv.sum_comp eShift f
    have hbad_card :
        #(univ.filter fun x : BitString 5 =>
          x ∈ {x | |avgReal (fun j => f (halfCircleMixSampler x j)) - expectUniform f| ≤
            101 / 320}ᶜ) ≤ 6 := by
      refine le_trans (Finset.card_le_card_of_injOn
        (fun x => ⟨(BitString.equivFin 5 x).val % 16, Nat.mod_lt _ (by omega)⟩) ?_ ?_) hcard_le
      · intro x hx
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, Set.mem_compl_iff,
          Set.mem_ofPred_eq, not_le] at hx ⊢
        set idx := (BitString.equivFin 5 x).val
        by_cases hlt : idx < 16
        · let k : Fin 16 := ⟨idx, hlt⟩
          have havg :
              avgReal (fun j : Fin 16 => f (halfCircleMixSampler x j)) =
                (∑ j : Fin 8, g ⟨(k.val + j.val) % 16, Nat.mod_lt _ (by omega)⟩) / 8 := by
            rw [avgReal_eq_sum_div]
            unfold halfCircleMixSampler
            have hite : ∀ j : Fin 16,
                (if idx < 16 then
                  (BitString.equivFin 4).symm ⟨(idx + j.val % 8) % 16, Nat.mod_lt _ (by omega)⟩
                else (BitString.equivFin 4).symm j) =
                  (BitString.equivFin 4).symm ⟨(idx + j.val % 8) % 16, Nat.mod_lt _ (by omega)⟩ :=
              fun _ => by simp [hlt]
            simp_rw [show (BitString.equivFin 5 x).val = idx from rfl, hite]
            let e16 : Fin (8 + 8) ≃ Fin 16 := finCongr rfl
            rw [← Equiv.sum_comp e16, Fin.sum_univ_add]
            have ha :
                ∑ j : Fin 8, f ((BitString.equivFin 4).symm
                    ⟨(idx + (e16 (Fin.castAdd 8 j)).val % 8) % 16, Nat.mod_lt _ (by omega)⟩) =
                  ∑ j : Fin 8, g ⟨(k.val + j.val) % 16, Nat.mod_lt _ (by omega)⟩ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              dsimp only [g, k, e16]; congr 2; ext; dsimp; omega
            have hb :
                ∑ j : Fin 8, f ((BitString.equivFin 4).symm
                    ⟨(idx + (e16 (Fin.natAdd 8 j)).val % 8) % 16, Nat.mod_lt _ (by omega)⟩) =
                  ∑ j : Fin 8, g ⟨(k.val + j.val) % 16, Nat.mod_lt _ (by omega)⟩ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              dsimp only [g, k, e16]; congr 2; ext; dsimp; omega
            rw [ha, hb]; norm_num; ring
          have hexp :
              expectUniform f =
                ((∑ j : Fin 8, g ⟨(k.val + j.val) % 16, Nat.mod_lt _ (by omega)⟩) +
                  (∑ j : Fin 8, g ⟨(k.val + 8 + j.val) % 16, Nat.mod_lt _ (by omega)⟩)) / 16 := by
            rw [expectUniform_eq_sum_div, ← hsum_full k]; norm_num
          have hdiff :
              avgReal (fun j : Fin 16 => f (halfCircleMixSampler x j)) - expectUniform f =
                P k / 16 := by
            rw [havg, hexp]; dsimp only [P]; ring
          have hk_eq : (⟨idx % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = k := by
            ext; exact Nat.mod_eq_of_lt hlt
          rw [hk_eq]
          rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)] at hx
          linarith
        · have havg :
              avgReal (fun j : Fin 16 => f (halfCircleMixSampler x j)) = expectUniform f := by
            rw [avgReal_eq_sum_div, expectUniform_eq_sum_div]
            unfold halfCircleMixSampler
            have hite : ∀ j : Fin 16,
                (if idx < 16 then
                  (BitString.equivFin 4).symm ⟨(idx + j.val % 8) % 16, Nat.mod_lt _ (by omega)⟩
                else (BitString.equivFin 4).symm j) = (BitString.equivFin 4).symm j :=
              fun _ => by simp [hlt]
            simp_rw [show (BitString.equivFin 5 x).val = idx from rfl, hite]
            have hsum : ∑ j : Fin 16, f ((BitString.equivFin 4).symm j) =
                ∑ z : BitString 4, f z := Equiv.sum_comp (BitString.equivFin 4).symm f
            rw [hsum]
            norm_num
          rw [havg, sub_self, abs_zero] at hx
          linarith
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, Set.mem_compl_iff,
          Set.mem_ofPred_eq, not_le] at hx₁ hx₂
        have hlt1 : (BitString.equivFin 5 x₁).val < 16 := by
          by_contra hge
          have havg : avgReal (fun j : Fin 16 => f (halfCircleMixSampler x₁ j)) =
              expectUniform f := by
            rw [avgReal_eq_sum_div, expectUniform_eq_sum_div]
            unfold halfCircleMixSampler
            simp only [hge, ↓reduceIte]
            have hsum : ∑ j : Fin 16, f ((BitString.equivFin 4).symm j) =
                ∑ z : BitString 4, f z := Equiv.sum_comp (BitString.equivFin 4).symm f
            rw [hsum]
            norm_num
          rw [havg, sub_self, abs_zero] at hx₁; linarith
        have hlt2 : (BitString.equivFin 5 x₂).val < 16 := by
          by_contra hge
          have havg : avgReal (fun j : Fin 16 => f (halfCircleMixSampler x₂ j)) =
              expectUniform f := by
            rw [avgReal_eq_sum_div, expectUniform_eq_sum_div]
            unfold halfCircleMixSampler
            simp only [hge, ↓reduceIte]
            have hsum : ∑ j : Fin 16, f ((BitString.equivFin 4).symm j) =
                ∑ z : BitString 4, f z := Equiv.sum_comp (BitString.equivFin 4).symm f
            rw [hsum]
            norm_num
          rw [havg, sub_self, abs_zero] at hx₂; linarith
        apply (BitString.equivFin 5).injective
        ext
        have hv := congrArg Fin.val heq
        dsimp at hv
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
        exact hv
    have hbad_real :
        (#(univ.filter fun x : BitString 5 =>
          x ∈ {x | |avgReal (fun j => f (halfCircleMixSampler x j)) - expectUniform f| ≤
            101 / 320}ᶜ) : ℝ) ≤ 6 := by
      exact_mod_cast hbad_card
    have hpow5 : (2 : ℝ) ^ (5 : ℕ) = 32 := by norm_num
    rw [hpow5]
    linarith
  · -- Refute `IsMatrixSampler 1 halfCircleMixSampler (2 * 1^2 * 3/16) (2 * 1 * 101/320)`.
    intro hmat
    let ζ : ℂ := Complex.exp (Complex.I * ((Real.pi / 8 : ℝ) : ℂ))
    let f : BitString 4 → Matrix (Fin 1) (Fin 1) ℂ := fun z =>
      Matrix.of fun _ _ => ζ ^ (BitString.equivFin 4 z).val
    have hζ_norm : ‖ζ‖ = 1 := by
      dsimp only [ζ]
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hf_norm (z : BitString 4) : ‖f z‖ ≤ 1 := by
      have h1 := (norm_bound_complex (f z) (r := 1) (fun _ _ => by
        simp [f, norm_pow, hζ_norm]) zero_le_one).2
      simpa using h1
    have hζ8 : ζ ^ 8 = -1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : ((8 : ℕ) : ℂ) * (Complex.I * ((Real.pi / 8 : ℝ) : ℂ)) = Real.pi * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_pi_mul_I]
    have hζ16 : ζ ^ 16 = 1 := by
      rw [show (16 : ℕ) = 8 * 2 from rfl, pow_mul, hζ8]; norm_num
    have hζ_ne_one : ζ ≠ 1 := by
      intro h1
      have := congrArg (· ^ 8) h1
      rw [one_pow, hζ8] at this
      norm_num at this
    have hexp_zero : expectUniformMatrix f = 0 := by
      ext i j
      fin_cases i; fin_cases j
      simp only [expectUniformMatrix_eq_smul_sum, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.zero_apply, Complex.real_smul, f, Matrix.of_apply]
      have hsum : ∑ z : BitString 4, ζ ^ (BitString.equivFin 4 z).val = 0 := by
        rw [Equiv.sum_comp (BitString.equivFin 4) (fun k : Fin (2 ^ 4) => ζ ^ k.val),
          Fin.sum_univ_eq_sum_range]
        have h := geom_sum_mul ζ 16
        rw [hζ16, sub_self] at h
        exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hζ_ne_one)
      rw [hsum, mul_zero]
    have hspec := one_sub_le_uniformProb_iff.mp (hmat f hf_norm)
    rw [uniformProb_eq_card_div] at hspec
    have h16_bad :
        16 ≤ #(univ.filter fun x : BitString 5 =>
          x ∈ {x | ‖avgMatrix (fun j => f (halfCircleMixSampler x j)) -
            expectUniformMatrix f‖ ≤ 2 * (1 : ℝ) * (101 / 320)}ᶜ) := by
      have hsub : (univ.image fun k : Fin 16 =>
          (BitString.equivFin 5).symm ⟨k.val, by omega⟩) ⊆
          (univ.filter fun x : BitString 5 =>
            x ∈ {x | ‖avgMatrix (fun j => f (halfCircleMixSampler x j)) -
              expectUniformMatrix f‖ ≤ 2 * (1 : ℝ) * (101 / 320)}ᶜ) := by
        intro x hx
        obtain ⟨k, _, rfl⟩ := mem_image.mp hx
        simp only [mem_filter, mem_univ, true_and, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
        rw [hexp_zero, sub_zero]
        have hentry :
            (avgMatrix (fun j : Fin 16 =>
              f (halfCircleMixSampler ((BitString.equivFin 5).symm ⟨k.val, by omega⟩) j))) 0 0 =
              ((8 : ℝ)⁻¹ : ℂ) * ζ ^ k.val * ∑ j : Fin 8, ζ ^ j.val := by
          simp only [avgMatrix_eq_smul_sum, halfCircleMixSampler, Equiv.apply_symm_apply, k.isLt,
            ↓reduceIte, Matrix.smul_apply, Matrix.sum_apply, f, Matrix.of_apply, Complex.real_smul]
          let e16 : Fin (8 + 8) ≃ Fin 16 := finCongr rfl
          rw [← Equiv.sum_comp e16, Fin.sum_univ_add]
          have hpow (a : ℕ) : ζ ^ (a % 16) = ζ ^ a := by
            conv_rhs => rw [← Nat.div_add_mod a 16, pow_add, pow_mul, hζ16, one_pow, one_mul]
          have ha :
              ∑ j : Fin 8, ζ ^ ((k.val + (e16 (Fin.castAdd 8 j)).val % 8) % 16) =
                ζ ^ k.val * ∑ j : Fin 8, ζ ^ j.val := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hpow, show (e16 (Fin.castAdd 8 j)).val % 8 = j.val from Nat.mod_eq_of_lt j.isLt,
              pow_add]
          have hb :
              ∑ j : Fin 8, ζ ^ ((k.val + (e16 (Fin.natAdd 8 j)).val % 8) % 16) =
                ζ ^ k.val * ∑ j : Fin 8, ζ ^ j.val := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hpow, show (e16 (Fin.natAdd 8 j)).val % 8 = j.val by
              simp [e16, Nat.mod_eq_of_lt j.isLt], pow_add]
          rw [ha, hb]
          push_cast
          ring
        have hnorm_ge :
            ‖(avgMatrix (fun j : Fin 16 =>
              f (halfCircleMixSampler ((BitString.equivFin 5).symm ⟨k.val, by omega⟩) j))) 0 0‖ ≤
              ‖avgMatrix (fun j : Fin 16 =>
                f (halfCircleMixSampler ((BitString.equivFin 5).symm ⟨k.val, by omega⟩) j))‖ :=
          norm_entry_le_l2_opNorm _ 0 0
        have hgeom8 : (ζ - 1) * ∑ j : Fin 8, ζ ^ j.val = -2 := by
          have h := geom_sum_mul ζ 8
          rw [Fin.sum_univ_eq_sum_range, mul_comm, h, hζ8]
          ring
        have hnorm_geom : ‖ζ - 1‖ * ‖∑ j : Fin 8, ζ ^ j.val‖ = 2 := by
          rw [← norm_mul, hgeom8]; norm_num
        have hnorm_sub_le : ‖ζ - 1‖ ≤ Real.pi / 8 := by
          have hsub_eq : ζ - 1 =
              Complex.exp (Complex.I * ((Real.pi / 16 : ℝ) : ℂ)) *
                (Complex.exp (Complex.I * ((Real.pi / 16 : ℝ) : ℂ)) -
                  Complex.exp (-(Complex.I * ((Real.pi / 16 : ℝ) : ℂ)))) := by
            dsimp only [ζ]
            rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
            congr 1
            congr 1
            push_cast
            ring
          rw [hsub_eq, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
          have hsin :
              Complex.exp (((Real.pi / 16 : ℝ) : ℂ) * Complex.I) -
                  Complex.exp (-(((Real.pi / 16 : ℝ) : ℂ) * Complex.I)) =
                2 * Complex.I * (Real.sin (Real.pi / 16) : ℂ) := by
            rw [Complex.exp_mul_I, Complex.exp_neg, Complex.exp_mul_I]
            have hinv :
                (Complex.cos (Real.pi / 16 : ℝ) + Complex.sin (Real.pi / 16 : ℝ) * Complex.I)⁻¹ =
                  Complex.cos (Real.pi / 16 : ℝ) - Complex.sin (Real.pi / 16 : ℝ) * Complex.I := by
              symm
              refine eq_inv_of_mul_eq_one_left ?_
              have hsc := Complex.cos_sq_add_sin_sq ((Real.pi / 16 : ℝ) : ℂ)
              linear_combination hsc - Complex.sin ((Real.pi / 16 : ℝ) : ℂ) ^ 2 * Complex.I_sq
            rw [hinv, ← Complex.ofReal_sin]
            ring
          rw [hsin, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
              (by linarith [Real.pi_pos]))]
          have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
          rw [h2]
          have hsin_le := Real.sin_le (by positivity : (0 : ℝ) ≤ Real.pi / 16)
          linarith
        have hnorm_sum_gt : 101 / 20 < ‖∑ j : Fin 8, ζ ^ j.val‖ := by
          have hpi : Real.pi < 3.15 := Real.pi_lt_d2
          have h1 : 2 / (Real.pi / 8) ≤ ‖∑ j : Fin 8, ζ ^ j.val‖ := by
            rw [div_le_iff₀ (by positivity)]
            calc (2 : ℝ) = ‖ζ - 1‖ * ‖∑ j : Fin 8, ζ ^ j.val‖ := hnorm_geom.symm
              _ ≤ (Real.pi / 8) * ‖∑ j : Fin 8, ζ ^ j.val‖ :=
                mul_le_mul_of_nonneg_right hnorm_sub_le (norm_nonneg _)
              _ = ‖∑ j : Fin 8, ζ ^ j.val‖ * (Real.pi / 8) := mul_comm _ _
          have h2 : (101 : ℝ) / 20 < 2 / (Real.pi / 8) := by
            rw [lt_div_iff₀ (by positivity)]
            linarith
          linarith
        have hval_gt : 2 * (1 : ℝ) * (101 / 320) <
            ‖(avgMatrix (fun j : Fin 16 =>
              f (halfCircleMixSampler ((BitString.equivFin 5).symm ⟨k.val,
                by omega⟩) j))) 0 0‖ := by
          rw [hentry, norm_mul, norm_mul, norm_pow, hζ_norm, one_pow, mul_one,
            norm_inv, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
          linarith
        exact hval_gt.trans_le hnorm_ge
      calc 16 = #(univ.image fun k : Fin 16 => (BitString.equivFin 5).symm ⟨k.val, by omega⟩) := by
            rw [Finset.card_image_of_injective _ (fun k₁ k₂ h => by
              have hfin := (BitString.equivFin 5).symm.injective h
              have hval : k₁.val = k₂.val := congrArg (fun z : Fin (2 ^ 5) => z.val) hfin
              exact Fin.ext hval)]
            simp
        _ ≤ _ := Finset.card_le_card hsub
    have h16_real :
        (16 : ℝ) ≤ #(univ.filter fun x : BitString 5 =>
          x ∈ {x | ‖avgMatrix (fun j => f (halfCircleMixSampler x j)) -
            expectUniformMatrix f‖ ≤ 2 * (1 : ℝ) * (101 / 320)}ᶜ) := by
      exact_mod_cast h16_bad
    push_cast at hspec
    have hpow5 : (2 : ℝ) ^ (5 : ℕ) = 32 := by norm_num
    rw [hpow5] at hspec
    linarith

/-! ### Hermitian Dilation Reduction (`lem:Hermitian_implies_general`) -/

/-- The spectral norm of the `2 d × 2 d` Hermitian dilation `[[0, A], [Aᴴ, 0]]` equals `‖A‖`. -/
theorem norm_hermitianDilation {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖hermitianDilation A‖ = ‖A‖ := by
  have hsq : ‖hermitianDilation A‖ ^ 2 = ‖A‖ ^ 2 := by
    have hcs := Matrix.l2_opNorm_conjTranspose_mul_self (hermitianDilation A)
    have hherm : (hermitianDilation A)ᴴ = hermitianDilation A :=
      hermitianDilation_isHermitian A
    rw [hherm, hermitianDilation_sq] at hcs
    have hA : ‖Aᴴ * A‖ = ‖A‖ ^ 2 := by
      rw [Matrix.l2_opNorm_conjTranspose_mul_self, sq]
    have hA' : ‖A * Aᴴ‖ = ‖A‖ ^ 2 := by
      have := Matrix.l2_opNorm_conjTranspose_mul_self Aᴴ
      rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at this
      rw [this, sq]
    rw [← sq] at hcs
    rw [← hcs]
    let B : Matrix (Fin (d + d)) (Fin (d + d)) ℂ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (A * Aᴴ) 0 0 (Aᴴ * A))
    let LB := (Matrix.toEuclideanLin (𝕜 := ℂ) ≪≫ₗ LinearMap.toContinuousLinearMap) B
    let L1 := (Matrix.toEuclideanLin (𝕜 := ℂ) ≪≫ₗ LinearMap.toContinuousLinearMap) (A * Aᴴ)
    let L2 := (Matrix.toEuclideanLin (𝕜 := ℂ) ≪≫ₗ LinearMap.toContinuousLinearMap) (Aᴴ * A)
    apply le_antisymm
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound LB (sq_nonneg ‖A‖) fun v => ?_
      let v₁ : EuclideanSpace ℂ (Fin d) :=
        WithLp.toLp 2 fun i => v.ofLp (finSumFinEquiv (Sum.inl i))
      let v₂ : EuclideanSpace ℂ (Fin d) :=
        WithLp.toLp 2 fun i => v.ofLp (finSumFinEquiv (Sum.inr i))
      have hv_split : ‖v‖ ^ 2 = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by
        simp only [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      have hBv_split : ‖LB v‖ ^ 2 = ‖L1 v₁‖ ^ 2 + ‖L2 v₂‖ ^ 2 := by
        simp only [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          congr 2
          change ∑ k : Fin (d + d), B (finSumFinEquiv (Sum.inl i)) k * v.ofLp k =
            ∑ j : Fin d, (A * Aᴴ) i j * v₁.ofLp j
          rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
          simp only [B, v₁, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
            Finset.sum_const_zero, add_zero]
        · refine Finset.sum_congr rfl fun i _ => ?_
          congr 2
          change ∑ k : Fin (d + d), B (finSumFinEquiv (Sum.inr i)) k * v.ofLp k =
            ∑ j : Fin d, (Aᴴ * A) i j * v₂.ofLp j
          rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
          simp only [B, v₂, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
            Finset.sum_const_zero, zero_add]
      have h1 : ‖L1 v₁‖ ≤ ‖A‖ ^ 2 * ‖v₁‖ := by
        have h := ContinuousLinearMap.le_opNorm L1 v₁
        rwa [← Matrix.l2_opNorm_def, hA'] at h
      have h2 : ‖L2 v₂‖ ≤ ‖A‖ ^ 2 * ‖v₂‖ := by
        have h := ContinuousLinearMap.le_opNorm L2 v₂
        rwa [← Matrix.l2_opNorm_def, hA] at h
      have hsq_le : ‖LB v‖ ^ 2 ≤ (‖A‖ ^ 2 * ‖v‖) ^ 2 := by
        rw [hBv_split, mul_pow, hv_split, mul_add]
        have h1' := pow_le_pow_left₀ (norm_nonneg _) h1 2
        have h2' := pow_le_pow_left₀ (norm_nonneg _) h2 2
        rw [mul_pow] at h1' h2'
        linarith
      have hnonneg : 0 ≤ ‖A‖ ^ 2 * ‖v‖ := by positivity
      nlinarith [norm_nonneg (LB v), hnonneg]
    · rw [← hA, Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound L2 (norm_nonneg _) fun v₂ => ?_
      let v : EuclideanSpace ℂ (Fin (d + d)) :=
        WithLp.toLp 2 fun k => match finSumFinEquiv.symm k with
          | Sum.inl _ => 0
          | Sum.inr i => v₂.ofLp i
      have hv_norm : ‖v‖ = ‖v₂‖ := by
        simp only [EuclideanSpace.norm_eq]
        congr 1
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        simp only [v, Equiv.symm_apply_apply, norm_zero, zero_pow two_ne_zero,
          Finset.sum_const_zero, zero_add]
      have hBv_norm : ‖LB v‖ = ‖L2 v₂‖ := by
        simp only [EuclideanSpace.norm_eq]
        congr 1
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        have hzero :
            ∑ i : Fin d, ‖(LB v).ofLp (finSumFinEquiv (Sum.inl i))‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hval : (LB v).ofLp (finSumFinEquiv (Sum.inl i)) = 0 := by
            change ∑ k : Fin (d + d), B (finSumFinEquiv (Sum.inl i)) k * v.ofLp k = 0
            rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
            simp only [B, v, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
              Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
              mul_zero, Finset.sum_const_zero, add_zero]
          rw [hval]; simp
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2
        change ∑ k : Fin (d + d), B (finSumFinEquiv (Sum.inr i)) k * v.ofLp k =
          ∑ j : Fin d, (Aᴴ * A) i j * v₂.ofLp j
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        simp only [B, v, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, zero_add]
      rw [← hBv_norm, ← hv_norm]
      exact ContinuousLinearMap.le_opNorm LB v
  nlinarith [norm_nonneg (hermitianDilation A), norm_nonneg A]

/-- **Hermitian-to-General Reduction (`lem:Hermitian_implies_general`)**: if `samp` satisfies the
`2 d`-dimensional `(δ, ε)` matrix-sampler property on all Hermitian-valued functions `g` with
`‖g x‖ ≤ 1`, then `samp` is a `d`-dimensional `(δ, ε)` matrix sampler. -/
theorem hermitian_implies_general {n m t d : ℕ}
    {samp : BitString n → Fin t → BitString m} {δ ε : ℝ}
    (h : ∀ g : BitString m → Matrix (Fin (d + d)) (Fin (d + d)) ℂ,
      (∀ x, (g x).IsHermitian ∧ ‖g x‖ ≤ 1) →
      1 - δ ≤ uniformProb {x | ‖avgMatrix (fun i => g (samp x i)) - expectUniformMatrix g‖ ≤ ε}) :
    IsMatrixSampler d samp δ ε := by
  intro f hf
  let g : BitString m → Matrix (Fin (d + d)) (Fin (d + d)) ℂ := fun z => hermitianDilation (f z)
  have hg : ∀ z, (g z).IsHermitian ∧ ‖g z‖ ≤ 1 := fun z =>
    ⟨hermitianDilation_isHermitian (f z), by rw [norm_hermitianDilation]; exact hf z⟩
  have hres := h g hg
  refine hres.trans_eq (congrArg uniformProb ?_)
  ext x
  simp only [Set.mem_ofPred_eq, g, ← hermitianDilation_avgMatrix,
    ← hermitianDilation_expectUniformMatrix, ← hermitianDilation_sub, norm_hermitianDilation]

end Papers.arxiv_2411_10870
