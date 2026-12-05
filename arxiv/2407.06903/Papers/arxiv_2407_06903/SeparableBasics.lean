/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Vilkas, "Left-continuous random walk
   on $\mathbb{Z}$ and the parity of its hitting times", arXiv:2407.06903,
   https://arxiv.org/abs/2407.06903, DOI: https://doi.org/10.1007/s10959-025-01440-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Separable Integer-Valued Distributions and Basic Obstructions (`arXiv:2407.06903`)

Formalization of the separability theory from Section 4 of Timo Vilkas,
*Left-continuous random walk on $\mathbb{Z}$ and the parity of its hitting times*,
`arXiv:2407.06903` (`left-continuous_RW.tex`, lines 399–413).

## Main declarations

All declarations live in namespace `Papers.«arxiv-2407.06903»`:

- **Separable distributions**:
  - `IsSeparableMeasure`, `IsSeparable`, `isSeparableMeasure_def`, `isSeparable_def`,
    `isSeparable_iff`.
  - `isSeparableMeasure_of_exists_indepFun`, `isSeparable_of_exists_indepFun`,
    `isSeparable_iff_exists_indepFun`, `isSeparable_iff_of_identDistrib`.
  - `MeasureTheory.Measure.infinitePi` realization helpers:
    `measurePreserving_pair_infinitePi`, `hasLaw_add_infinitePi`,
    `identDistrib_add_infinitePi_of_conv`, `measurePreserving_evenOddAdd_infinitePi`.
- **Non-separable example $\mathrm{Bin}(2, 1/2) - 1$**:
  - `binTwoHalfShifted`, `binTwoHalfShifted_def`, `unifSignedHalf`, `unifSignedHalf_def`,
    `instIsProbabilityMeasureBinTwoHalfShifted`, `instIsProbabilityMeasureUnifSignedHalf`.
  - Exact PMF values `binTwoHalfShifted_eq_sum_dirac`, `binTwoHalfShifted_neg_one`,
    `binTwoHalfShifted_zero`, `binTwoHalfShifted_one`, `binTwoHalfShifted_singleton_of_ne`.
  - Real separability `map_cast_binTwoHalfShifted_eq_conv`,
    `exists_iid_realization_binTwoHalfShifted`.
  - Integer non-separability `not_isSeparableMeasure_binTwoHalfShifted`,
    `not_isSeparable_binTwoHalfShifted`.
- **Fubini dichotomy for i.i.d. real summands with integer sum**:
  - `ae_mem_int_or_half_add_int_of_add_mem_int`.

## Source correspondence

* `left-continuous_RW.tex`, Section 4, lines 399–413
  (Definition `\label{sep}`, the lattice dichotomy for i.i.d. real summands with an integer sum,
  and the non-separable $\mathrm{Bin}(2, 1/2) - 1$ example).
-/

public section

namespace Papers.arxiv_2407_06903

open MeasureTheory ProbabilityTheory

open scoped MeasureTheory ENNReal

/-! ### Separable distributions -/

section Separability

/-- An integer-valued measure `μ` is *separable* if it is the convolution square `ν ∗ ν` of
some probability measure `ν` on `ℤ`. -/
def IsSeparableMeasure (μ : Measure ℤ) : Prop :=
  ∃ ν : Measure ℤ, IsProbabilityMeasure ν ∧ ν ∗ ν = μ

/-- An integer-valued random variable `X` under `P` has a *separable* distribution if its law
`P.map X` is the convolution square `ν ∗ ν` of a probability measure `ν` on `ℤ`. -/
def IsSeparable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℤ) : Prop :=
  IsSeparableMeasure (P.map X)

/-- Unfolding characterization of `IsSeparableMeasure`. -/
theorem isSeparableMeasure_def (μ : Measure ℤ) :
    IsSeparableMeasure μ ↔ ∃ ν : Measure ℤ, IsProbabilityMeasure ν ∧ ν ∗ ν = μ :=
  Iff.rfl

/-- Unfolding characterization of `IsSeparable`. -/
theorem isSeparable_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℤ) :
    IsSeparable P X ↔ IsSeparableMeasure (P.map X) :=
  Iff.rfl

/-- Characterization of `IsSeparable` directly as a convolution square of a probability law on
`ℤ`. -/
theorem isSeparable_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℤ) :
    IsSeparable P X ↔ ∃ ν : Measure ℤ, IsProbabilityMeasure ν ∧ ν ∗ ν = P.map X :=
  Iff.rfl

/-- Separability of a random variable depends only on its distribution. -/
theorem isSeparable_iff_of_identDistrib {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X₁ : Ω₁ → ℤ} {X₂ : Ω₂ → ℤ}
    (h : IdentDistrib X₁ X₂ P₁ P₂) :
    IsSeparable P₁ X₁ ↔ IsSeparable P₂ X₂ := by
  simp only [isSeparable_def, h.map_eq]

private lemma isProbabilityMeasure_of_identDistrib_left {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    {P' : Measure Ω'} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω' → E} {g : Ω → E} (h : IdentDistrib f g P' P) :
    IsProbabilityMeasure P' := by
  refine ⟨?_⟩
  have h1 : P' Set.univ = (P'.map f) Set.univ := by
    rw [Measure.map_apply_of_aemeasurable h.aemeasurable_fst MeasurableSet.univ, Set.preimage_univ]
  have h2 : P Set.univ = (P.map g) Set.univ := by
    rw [Measure.map_apply_of_aemeasurable h.aemeasurable_snd MeasurableSet.univ, Set.preimage_univ]
  rw [h1, h.map_eq, ← h2, measure_univ]

/-- If a measure `μ` on `ℤ` equals the law of the sum `Y₁ + Y₂` of two i.i.d. integer-valued
random variables on a probability space `(Ω', P')`, then `μ` is separable. -/
theorem isSeparableMeasure_of_exists_indepFun {μ : Measure ℤ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y₁ Y₂ : Ω' → ℤ} (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (hindep : IndepFun Y₁ Y₂ P') (hident : IdentDistrib Y₁ Y₂ P' P')
    (hsum : P'.map (Y₁ + Y₂) = μ) :
    IsSeparableMeasure μ := by
  refine ⟨P'.map Y₁, inferInstance, ?_⟩
  calc
    (P'.map Y₁) ∗ (P'.map Y₁) = (P'.map Y₁) ∗ (P'.map Y₂) := by rw [hident.map_eq]
    _ = P'.map (Y₁ + Y₂) := (hindep.map_add_eq_map_conv_map hY₁ hY₂).symm
    _ = μ := hsum

/-- If an integer-valued random variable `X` on `(Ω, P)` has the same distribution as `Y₁ + Y₂`
for two i.i.d. integer-valued random variables `Y₁, Y₂` on an arbitrary measurable space
`(Ω', P')`, then `X` has a separable distribution. -/
theorem isSeparable_of_exists_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℤ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {Y₁ Y₂ : Ω' → ℤ}
    (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (hindep : IndepFun Y₁ Y₂ P') (hident : IdentDistrib Y₁ Y₂ P' P')
    (hsum : IdentDistrib (Y₁ + Y₂) X P' P) :
    IsSeparable P X := by
  have hP' : IsProbabilityMeasure P' := isProbabilityMeasure_of_identDistrib_left hsum
  exact isSeparableMeasure_of_exists_indepFun hY₁ hY₂ hindep hident hsum.map_eq

/-- A measurable integer-valued random variable `X` on a probability space `(Ω, P)` has a
separable distribution if and only if there exist i.i.d. integer-valued random variables `Y₁, Y₂` on
`ℤ × ℤ` whose sum has the same distribution as `X`. -/
theorem isSeparable_iff_exists_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℤ} (hX : Measurable X) :
    IsSeparable P X ↔
      ∃ (P' : Measure (ℤ × ℤ)) (Y₁ Y₂ : ℤ × ℤ → ℤ),
        Measurable Y₁ ∧ Measurable Y₂ ∧ IndepFun Y₁ Y₂ P' ∧
          IdentDistrib Y₁ Y₂ P' P' ∧ IdentDistrib (Y₁ + Y₂) X P' P := by
  constructor
  · rintro ⟨ν, hν, hconv⟩
    refine ⟨ν.prod ν, Prod.fst, Prod.snd, measurable_fst, measurable_snd, ?_, ?_, ?_⟩
    · simpa using indepFun_prod (μ := ν) (ν := ν) measurable_id measurable_id
    · exact ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, by simp⟩
    · refine ⟨(measurable_fst.add measurable_snd).aemeasurable, hX.aemeasurable, ?_⟩
      have hind : IndepFun (Prod.fst : ℤ × ℤ → ℤ) Prod.snd (ν.prod ν) := by
        simpa using indepFun_prod (μ := ν) (ν := ν) measurable_id measurable_id
      rw [hind.map_add_eq_map_conv_map measurable_fst measurable_snd]
      simpa using hconv
  · rintro ⟨P', Y₁, Y₂, hY₁, hY₂, hindep, hident, hsum⟩
    exact isSeparable_of_exists_indepFun hY₁ hY₂ hindep hident hsum

/-! ### `Measure.infinitePi` realization helpers -/

/-- Under the i.i.d. sequence law `Measure.infinitePi (fun _ : ℕ ↦ ν)`, any two distinct
coordinates `(ω i, ω j)` form a measure-preserving projection onto `ν.prod ν`. -/
theorem measurePreserving_pair_infinitePi (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {i j : ℕ} (hij : i ≠ j) :
    MeasurePreserving (fun ω : ℕ → ℤ ↦ (ω i, ω j))
      (Measure.infinitePi fun _ : ℕ ↦ ν) (ν.prod ν) where
  measurable := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  map_eq := Measure.infinitePi_map_eval_prod hij

/-- Under `Measure.infinitePi (fun _ : ℕ ↦ ν)`, the sum `ω i + ω j` of two distinct coordinates
has law `ν ∗ ν`. -/
theorem hasLaw_add_infinitePi (ν : Measure ℤ) [IsProbabilityMeasure ν] {i j : ℕ} (hij : i ≠ j) :
    HasLaw (fun ω : ℕ → ℤ ↦ ω i + ω j) (ν ∗ ν) (Measure.infinitePi fun _ : ℕ ↦ ν) where
  aemeasurable := ((measurable_pi_apply i).add (measurable_pi_apply j)).aemeasurable
  map_eq := by
    have hpair : Measurable (fun ω : ℕ → ℤ ↦ (ω i, ω j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    have hcomp : (fun ω : ℕ → ℤ ↦ ω i + ω j) =
        (fun p : ℤ × ℤ ↦ p.1 + p.2) ∘ (fun ω : ℕ → ℤ ↦ (ω i, ω j)) := rfl
    rw [hcomp, ← Measure.map_map measurable_add hpair,
      (measurePreserving_pair_infinitePi ν hij).map_eq]
    rfl

/-- If `ν ∗ ν = P.map X`, then the sum `ω i + ω j` of two distinct coordinates under
`Measure.infinitePi (fun _ : ℕ ↦ ν)` is identically distributed with `X` under `P`. -/
theorem identDistrib_add_infinitePi_of_conv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℤ} (hX : Measurable X) {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : ν ∗ ν = P.map X) {i j : ℕ} (hij : i ≠ j) :
    IdentDistrib (fun ω : ℕ → ℤ ↦ ω i + ω j) X (Measure.infinitePi fun _ : ℕ ↦ ν) P where
  aemeasurable_fst := ((measurable_pi_apply i).add (measurable_pi_apply j)).aemeasurable
  aemeasurable_snd := hX.aemeasurable
  map_eq := (hasLaw_add_infinitePi ν hij).map_eq.trans hν

private def natPairEquivNat : ℕ × Fin 2 ≃ ℕ where
  toFun p := 2 * p.1 + p.2.1
  invFun n := (n / 2, ⟨n % 2, Nat.mod_lt n (by decide)⟩)
  left_inv := by
    rintro ⟨n, ⟨j, hj⟩⟩
    ext <;> dsimp <;> omega
  right_inv n := by
    dsimp
    omega

/-- Grouping adjacent pairs of coordinates `(ω (2 * n), ω (2 * n + 1))` and summing them pushes
the i.i.d. sequence law `Measure.infinitePi (fun _ ↦ ν)` forward to the i.i.d. sequence law
`Measure.infinitePi (fun _ ↦ ν ∗ ν)`. -/
theorem measurePreserving_evenOddAdd_infinitePi (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun (ω : ℕ → ℤ) (n : ℕ) ↦ ω (2 * n) + ω (2 * n + 1))
      (Measure.infinitePi fun _ : ℕ ↦ ν) (Measure.infinitePi fun _ : ℕ ↦ ν ∗ ν) := by
  refine ⟨by fun_prop, ?_⟩
  let e := natPairEquivNat
  let φ₁ : (ℕ → ℤ) → (ℕ × Fin 2 → ℤ) := (MeasurableEquiv.piCongrLeft (fun _ ↦ ℤ) e).symm
  let φ₂ : (ℕ × Fin 2 → ℤ) → (ℕ → Fin 2 → ℤ) := MeasurableEquiv.curry ℕ (Fin 2) ℤ
  let φ₃ : (ℕ → Fin 2 → ℤ) → (ℕ → ℤ) := fun f n ↦ f n 0 + f n 1
  have hcomp : (fun (ω : ℕ → ℤ) (n : ℕ) ↦ ω (2 * n) + ω (2 * n + 1)) = φ₃ ∘ φ₂ ∘ φ₁ := by
    ext ω n
    simp [φ₁, φ₂, φ₃, e, natPairEquivNat, MeasurableEquiv.piCongrLeft,
      MeasurableEquiv.curry, Equiv.piCongrLeft_symm_apply]
  have hφ₁ : Measurable φ₁ := by fun_prop
  have hφ₂ : Measurable φ₂ := by fun_prop
  have hφ₃ : Measurable φ₃ := by fun_prop
  have hmap1 : (Measure.infinitePi fun _ : ℕ ↦ ν).map φ₁ =
      Measure.infinitePi fun _ : ℕ × Fin 2 ↦ ν := by
    have h0 := Measure.infinitePi_map_piCongrLeft (fun _ : ℕ ↦ ν) e
    exact ((MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℤ) e)).mp h0).symm
  have hmap2 : (Measure.infinitePi fun _ : ℕ × Fin 2 ↦ ν).map φ₂ =
      Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : Fin 2 ↦ ν := by
    simpa [φ₂] using Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin 2) ↦ ν)
  have hpair : (Measure.infinitePi fun _ : Fin 2 ↦ ν).map (fun g : Fin 2 → ℤ ↦ g 0 + g 1) =
      ν ∗ ν := by
    have hpair_meas : Measurable (fun g : Fin 2 → ℤ ↦ (g 0, g 1)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    have hcomp' : (fun g : Fin 2 → ℤ ↦ g 0 + g 1) =
        (fun p : ℤ × ℤ ↦ p.1 + p.2) ∘ (fun g : Fin 2 → ℤ ↦ (g 0, g 1)) := rfl
    rw [hcomp', ← Measure.map_map measurable_add hpair_meas,
      Measure.infinitePi_map_eval_prod (by decide : (0 : Fin 2) ≠ 1)]
    rfl
  rw [hcomp, ← Measure.map_map hφ₃ (hφ₂.comp hφ₁), ← Measure.map_map hφ₂ hφ₁, hmap1, hmap2]
  have hmap3 := Measure.infinitePi_map_pi (fun _ : ℕ ↦ Measure.infinitePi fun _ : Fin 2 ↦ ν)
    (f := fun (_ : ℕ) (g : Fin 2 → ℤ) ↦ g 0 + g 1) (fun _ ↦ by fun_prop)
  rw [hmap3]
  simp only [hpair]

end Separability

/-! ### Non-separable example $\mathrm{Bin}(2, 1/2) - 1$ -/

section BinTwoHalfShifted

/-- The shifted binomial distribution $\mathrm{Bin}(2, 1/2) - 1$ on `ℤ`, supported on
`{-1, 0, 1}` with weights `1/4, 1/2, 1/4`. -/
noncomputable def binTwoHalfShifted : Measure ℤ :=
  (ProbabilityTheory.binomial 2 ⟨1 / 2, by norm_num, by norm_num⟩).map
    fun k : ℕ ↦ (k : ℤ) - 1

/-- Unfolding identity for `binTwoHalfShifted`. -/
theorem binTwoHalfShifted_def :
    binTwoHalfShifted =
      (ProbabilityTheory.binomial 2 ⟨1 / 2, by norm_num, by norm_num⟩).map
        fun k : ℕ ↦ (k : ℤ) - 1 := by
  rfl

/-- The symmetric Rademacher distribution on `{-1/2, 1/2} ⊂ ℝ`. -/
noncomputable def unifSignedHalf : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 / 2 : ℝ) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 2 : ℝ)

/-- Unfolding identity for `unifSignedHalf`. -/
theorem unifSignedHalf_def :
    unifSignedHalf =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 / 2 : ℝ) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 2 : ℝ) := by
  rfl

/-- `binTwoHalfShifted` is a probability measure on `ℤ`. -/
instance instIsProbabilityMeasureBinTwoHalfShifted : IsProbabilityMeasure binTwoHalfShifted := by
  rw [binTwoHalfShifted_def]
  infer_instance

/-- `unifSignedHalf` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUnifSignedHalf : IsProbabilityMeasure unifSignedHalf := by
  refine ⟨?_⟩
  rw [unifSignedHalf_def]
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

/-- Explicit Dirac decomposition of `binTwoHalfShifted`. -/
theorem binTwoHalfShifted_eq_sum_dirac :
    binTwoHalfShifted =
      (1 / 4 : ℝ≥0∞) • Measure.dirac (-1 : ℤ) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℤ) +
        (1 / 4 : ℝ≥0∞) • Measure.dirac (1 : ℤ) := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hbin : ProbabilityTheory.binomial 2 p =
      (1 / 4 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 +
        (1 / 4 : ℝ≥0∞) • Measure.dirac 2 := by
    rw [binomial_eq_sum_dirac]
    have hIic : (Finset.Iic 2 : Finset ℕ) = {0, 1, 2} := by decide
    rw [hIic]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
      zero_ne_one, or_self, not_false_eq_true, Finset.sum_singleton, OfNat.one_ne_ofNat]
    have h0 : ENNReal.ofReal ((Nat.choose 2 0 : ℝ) * (p : ℝ) ^ 0 * (1 - p) ^ (2 - 0)) =
        (1 / 4 : ℝ≥0∞) := by
      simp only [p]
      norm_num
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    have h1 : ENNReal.ofReal ((Nat.choose 2 1 : ℝ) * (p : ℝ) ^ 1 * (1 - p) ^ (2 - 1)) =
        (1 / 2 : ℝ≥0∞) := by
      simp only [p]
      norm_num
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    have h2 : ENNReal.ofReal ((Nat.choose 2 2 : ℝ) * (p : ℝ) ^ 2 * (1 - p) ^ (2 - 2)) =
        (1 / 4 : ℝ≥0∞) := by
      simp only [p]
      norm_num
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    rw [h0, h1, h2, add_assoc]
  have hf : Measurable (fun k : ℕ ↦ (k : ℤ) - 1) := Measurable.of_discrete
  rw [binTwoHalfShifted_def,
    show (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) = p from rfl, hbin,
    Measure.map_add _ _ hf, Measure.map_add _ _ hf,
    Measure.map_smul _ hf.aemeasurable, Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable,
    Measure.map_dirac' hf, Measure.map_dirac' hf, Measure.map_dirac' hf]
  norm_num

/-- PMF of `binTwoHalfShifted` at `-1` is `1/4`. -/
@[simp]
theorem binTwoHalfShifted_neg_one : binTwoHalfShifted {-1} = 1 / 4 := by
  rw [binTwoHalfShifted_eq_sum_dirac]
  simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

/-- PMF of `binTwoHalfShifted` at `0` is `1/2`. -/
@[simp]
theorem binTwoHalfShifted_zero : binTwoHalfShifted {0} = 1 / 2 := by
  rw [binTwoHalfShifted_eq_sum_dirac]
  simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

/-- PMF of `binTwoHalfShifted` at `1` is `1/4`. -/
@[simp]
theorem binTwoHalfShifted_one : binTwoHalfShifted {1} = 1 / 4 := by
  rw [binTwoHalfShifted_eq_sum_dirac]
  simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

/-- PMF of `binTwoHalfShifted` vanishes outside `{-1, 0, 1}`. -/
theorem binTwoHalfShifted_singleton_of_ne {n : ℤ}
    (hm1 : n ≠ -1) (h0 : n ≠ 0) (h1 : n ≠ 1) :
    binTwoHalfShifted {n} = 0 := by
  rw [binTwoHalfShifted_eq_sum_dirac]
  simp [Measure.dirac_apply' _ (measurableSet_singleton _), hm1, h0, h1]

private lemma conv_smul_right_real (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] (s : ℝ≥0∞) :
    μ ∗ (s • ν) = s • (μ ∗ ν) := by
  rw [Measure.conv_comm, Measure.conv_smul_left, Measure.conv_comm]

/-- Pushing `binTwoHalfShifted` forward to `ℝ` yields the convolution square
`unifSignedHalf ∗ unifSignedHalf`. -/
theorem map_cast_binTwoHalfShifted_eq_conv :
    binTwoHalfShifted.map (Int.cast : ℤ → ℝ) = unifSignedHalf ∗ unifSignedHalf := by
  have hcast : Measurable (Int.cast : ℤ → ℝ) := Measurable.of_discrete
  have hL : binTwoHalfShifted.map (Int.cast : ℤ → ℝ) =
      (1 / 4 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
        (1 / 4 : ℝ≥0∞) • Measure.dirac (1 : ℝ) := by
    rw [binTwoHalfShifted_eq_sum_dirac,
      Measure.map_add _ _ hcast, Measure.map_add _ _ hcast,
      Measure.map_smul _ hcast.aemeasurable, Measure.map_smul _ hcast.aemeasurable,
      Measure.map_smul _ hcast.aemeasurable,
      Measure.map_dirac' hcast, Measure.map_dirac' hcast, Measure.map_dirac' hcast]
    norm_num
  have hR : unifSignedHalf ∗ unifSignedHalf =
      (1 / 4 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
        (1 / 4 : ℝ≥0∞) • Measure.dirac (1 : ℝ) := by
    rw [unifSignedHalf_def, Measure.add_conv, Measure.conv_add, Measure.conv_add]
    simp only [Measure.conv_smul_left, conv_smul_right_real, Measure.dirac_conv_dirac, smul_smul]
    have hneg : (-1 / 2 : ℝ) + (-1 / 2 : ℝ) = -1 := by norm_num
    have hmid1 : (-1 / 2 : ℝ) + (1 / 2 : ℝ) = 0 := by norm_num
    have hmid2 : (1 / 2 : ℝ) + (-1 / 2 : ℝ) = 0 := by norm_num
    have hpos : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
    have hquarter : (1 / 4 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) / 2 := by
      rw [one_div, one_div, div_eq_mul_inv,
        ← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inr two_ne_zero)]
      norm_num
    have hmul : (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = (1 / 4 : ℝ≥0∞) := by
      rw [hquarter]
      simp only [div_eq_mul_inv, one_mul]
    have hadd : (1 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
      rw [hquarter, ENNReal.add_halves]
    rw [hneg, hmid1, hmid2, hpos, hmul]
    calc
      (1 / 4 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 4 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
          ((1 / 4 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 4 : ℝ≥0∞) • Measure.dirac (1 : ℝ))
        = (1 / 4 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) +
            ((1 / 4 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 4 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) +
            (1 / 4 : ℝ≥0∞) • Measure.dirac (1 : ℝ) := by abel
      _ = (1 / 4 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) +
            ((1 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞)) • Measure.dirac (0 : ℝ) +
            (1 / 4 : ℝ≥0∞) • Measure.dirac (1 : ℝ) := by rw [← add_smul]
      _ = _ := by rw [hadd]
  exact hL.trans hR.symm

/-- Explicit realization of `binTwoHalfShifted` (viewed on `ℝ`) as the sum of two i.i.d.
`unifSignedHalf` random variables `(Prod.fst, Prod.snd)` on `unifSignedHalf.prod unifSignedHalf`. -/
theorem exists_iid_realization_binTwoHalfShifted :
    IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (unifSignedHalf.prod unifSignedHalf) ∧
    IdentDistrib (Prod.fst : ℝ × ℝ → ℝ) Prod.snd
      (unifSignedHalf.prod unifSignedHalf) (unifSignedHalf.prod unifSignedHalf) ∧
    IdentDistrib (Prod.fst + Prod.snd) (Int.cast : ℤ → ℝ)
      (unifSignedHalf.prod unifSignedHalf) binTwoHalfShifted := by
  have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (unifSignedHalf.prod unifSignedHalf) := by
    simpa using indepFun_prod (μ := unifSignedHalf) (ν := unifSignedHalf)
      measurable_id measurable_id
  refine ⟨hind, ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, by simp⟩,
    ⟨(measurable_fst.add measurable_snd).aemeasurable, Measurable.of_discrete.aemeasurable, ?_⟩⟩
  rw [hind.map_add_eq_map_conv_map measurable_fst measurable_snd]
  simp [map_cast_binTwoHalfShifted_eq_conv]

private lemma mul_singleton_le_conv_add {α : Type*} [AddCommMonoid α] [MeasurableSpace α]
    [MeasurableAdd₂ α] [MeasurableSingletonClass α] (ν : Measure α) [SFinite ν] (a : α) :
    ν {a} * ν {a} ≤ (ν ∗ ν) {a + a} := by
  rw [Measure.conv, Measure.map_apply measurable_add (measurableSet_singleton (a + a)),
    ← Measure.prod_prod]
  refine measure_mono ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [Set.mem_singleton_iff] at hx hy
  simp [hx, hy]

/-- The shifted binomial distribution `binTwoHalfShifted` ($\mathrm{Bin}(2, 1/2) - 1$) is NOT
separable over `ℤ`. -/
theorem not_isSeparableMeasure_binTwoHalfShifted : ¬ IsSeparableMeasure binTwoHalfShifted := by
  rintro ⟨ν, hν, hconv⟩
  have hzero : ∀ a : ℤ, a ≠ 0 → ν {a} = 0 := by
    intro a ha
    have hm1 : 2 * a ≠ -1 := by omega
    have h0 : 2 * a ≠ 0 := by omega
    have h1 : 2 * a ≠ 1 := by omega
    have hle : ν {a} * ν {a} ≤ 0 := by
      calc
        ν {a} * ν {a} ≤ (ν ∗ ν) {a + a} := mul_singleton_le_conv_add ν a
        _ = binTwoHalfShifted {2 * a} := by rw [hconv, two_mul]
        _ = 0 := binTwoHalfShifted_singleton_of_ne hm1 h0 h1
    have hmul0 : ν {a} * ν {a} = 0 := nonpos_iff_eq_zero.mp hle
    exact mul_self_eq_zero.mp hmul0
  have hcompl : ν ({0}ᶜ : Set ℤ) = 0 := by
    have heq : ({0}ᶜ : Set ℤ) = ⋃ a : {x : ℤ // x ≠ 0}, {(a.1 : ℤ)} := by
      ext x
      simp
    rw [heq]
    exact measure_iUnion_null fun a ↦ hzero a.1 a.2
  have h0_one : ν {0} = 1 :=
    (prob_compl_eq_zero_iff (measurableSet_singleton (0 : ℤ))).mp hcompl
  have hcontr : (1 : ℝ≥0∞) ≤ 1 / 2 := by
    calc
      (1 : ℝ≥0∞) = ν {0} * ν {0} := by rw [h0_one, mul_one]
      _ ≤ (ν ∗ ν) {0 + 0} := mul_singleton_le_conv_add ν 0
      _ = binTwoHalfShifted {0} := by rw [hconv, add_zero]
      _ = 1 / 2 := binTwoHalfShifted_zero
  have hlt : (1 / 2 : ℝ≥0∞) < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
  exact absurd hcontr (not_le_of_gt hlt)

/-- Any integer-valued random variable distributed as `binTwoHalfShifted` fails to be separable. -/
theorem not_isSeparable_binTwoHalfShifted : ¬ IsSeparable binTwoHalfShifted id := by
  rw [isSeparable_def, Measure.map_id]
  exact not_isSeparableMeasure_binTwoHalfShifted

end BinTwoHalfShifted

/-! ### Fubini dichotomy for i.i.d. real summands with integer sum -/

section FubiniDichotomy

/-- **Fubini dichotomy**: if `Y₁, Y₂ : Ω → ℝ` are i.i.d. real-valued random variables on a
probability space `(Ω, P)` whose sum `Y₁ + Y₂` is almost surely integer-valued, then either
`Y₁ ∈ ℤ` with probability `1` or `Y₁ ∈ ℤ + 1/2` with probability `1`. -/
theorem ae_mem_int_or_half_add_int_of_add_mem_int {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y₁ Y₂ : Ω → ℝ}
    (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (hindep : IndepFun Y₁ Y₂ P) (hident : IdentDistrib Y₁ Y₂ P P)
    (hsum : ∀ᵐ ω ∂P, ∃ k : ℤ, Y₁ ω + Y₂ ω = (k : ℝ)) :
    P {ω | ∃ k : ℤ, Y₁ ω = (k : ℝ)} = 1 ∨
      P {ω | ∃ k : ℤ, Y₁ ω = (k : ℝ) + 1 / 2} = 1 := by
  let μ : Measure ℝ := P.map Y₁
  have hprod : P.map (fun ω ↦ (Y₁ ω, Y₂ ω)) = μ.prod μ := by
    rw [hindep.map_prod_eq_prod_map_map hY₁.aemeasurable hY₂.aemeasurable, ← hident.map_eq]
  let S : Set (ℝ × ℝ) := {p | ∃ k : ℤ, p.1 + p.2 = (k : ℝ)}
  have hSm : MeasurableSet S := by
    have hpre : S = (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
      ext p
      simp [S, eq_comm]
    rw [hpre]
    exact (Set.countable_range (Int.cast : ℤ → ℝ)).measurableSet.preimage measurable_add
  have hprod_compl : (μ.prod μ) Sᶜ = 0 := by
    rw [← hprod, Measure.map_apply (hY₁.prodMk hY₂) hSm.compl]
    exact ae_iff.mp hsum
  have hae_sec : ∀ᵐ x ∂μ, μ (Prod.mk x ⁻¹' Sᶜ) = 0 :=
    (Measure.measure_prod_null hSm.compl).mp hprod_compl
  have hne : NeZero μ := ⟨IsProbabilityMeasure.ne_zero μ⟩
  obtain ⟨x₀, hx₀⟩ := hae_sec.exists
  let T : Set ℝ := Prod.mk x₀ ⁻¹' S
  have hTm : MeasurableSet T := hSm.preimage measurable_prodMk_left
  have hTc : μ Tᶜ = 0 := hx₀
  have hT_eq : T = ⋃ k : ℤ, {(k : ℝ) - x₀} := by
    ext y
    simp only [T, S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by ring⟩
  have h_exists_atom : ∃ k₀ : ℤ, μ {(k₀ : ℝ) - x₀} ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hμT : μ T = 0 := by
      rw [hT_eq]
      exact measure_iUnion_null hnone
    have htot := measure_add_measure_compl hTm (μ := μ)
    rw [hμT, hTc, measure_univ, zero_add] at htot
    exact zero_ne_one htot
  obtain ⟨k₀, hk₀⟩ := h_exists_atom
  let a : ℝ := (k₀ : ℝ) - x₀
  have ha_ne : μ {a} ≠ 0 := hk₀
  have haa_in : (a, a) ∈ S := by
    by_contra hnot
    have hsub : {a} ×ˢ {a} ⊆ Sᶜ := by
      rintro ⟨u, v⟩ ⟨hu, hv⟩
      simp only [Set.mem_singleton_iff] at hu hv
      rwa [hu, hv]
    have hmul0 : μ {a} * μ {a} = 0 := nonpos_iff_eq_zero.mp <| calc
      μ {a} * μ {a} = (μ.prod μ) ({a} ×ˢ {a}) := (Measure.prod_prod _ _).symm
      _ ≤ (μ.prod μ) Sᶜ := measure_mono hsub
      _ = 0 := hprod_compl
    exact ha_ne (mul_self_eq_zero.mp hmul0)
  obtain ⟨m, hm⟩ := haa_in
  have hx₀_eq : x₀ = (k₀ : ℝ) - a := by simp [a]
  rcases Int.even_or_odd' m with ⟨n, rfl | rfl⟩
  · left
    have ha_int : a = (n : ℝ) := by
      push_cast at hm
      linarith
    have hx₀_int : x₀ = ((k₀ - n : ℤ) : ℝ) := by
      rw [hx₀_eq, ha_int]
      push_cast
      ring
    have hset : T = {y : ℝ | ∃ k : ℤ, y = (k : ℝ)} := by
      ext y
      simp only [T, S, Set.mem_preimage, Set.mem_ofPred_eq, hx₀_int]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k - (k₀ - n), ?_⟩
        push_cast
        linarith
      · rintro ⟨k, rfl⟩
        refine ⟨k + (k₀ - n), ?_⟩
        push_cast
        ring
    have hm_int : MeasurableSet {y : ℝ | ∃ k : ℤ, y = (k : ℝ)} := by
      rw [← hset]
      exact hTm
    have hcompl_int : μ ({y : ℝ | ∃ k : ℤ, y = (k : ℝ)}ᶜ) = 0 := by
      rw [← hset]
      exact hTc
    have hμ_int : μ {y : ℝ | ∃ k : ℤ, y = (k : ℝ)} = 1 :=
      (prob_compl_eq_zero_iff hm_int).mp hcompl_int
    change P (Y₁ ⁻¹' {y : ℝ | ∃ k : ℤ, y = (k : ℝ)}) = 1
    rw [← Measure.map_apply hY₁ hm_int]
    exact hμ_int
  · right
    have ha_half : a = (n : ℝ) + 1 / 2 := by
      push_cast at hm
      linarith
    have hx₀_half : x₀ = ((k₀ - n - 1 : ℤ) : ℝ) + 1 / 2 := by
      rw [hx₀_eq, ha_half]
      push_cast
      ring
    have hset : T = {y : ℝ | ∃ k : ℤ, y = (k : ℝ) + 1 / 2} := by
      ext y
      simp only [T, S, Set.mem_preimage, Set.mem_ofPred_eq, hx₀_half]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k - (k₀ - n), ?_⟩
        push_cast
        linarith
      · rintro ⟨k, rfl⟩
        refine ⟨k + (k₀ - n), ?_⟩
        push_cast
        ring
    have hm_half : MeasurableSet {y : ℝ | ∃ k : ℤ, y = (k : ℝ) + 1 / 2} := by
      rw [← hset]
      exact hTm
    have hcompl_half : μ ({y : ℝ | ∃ k : ℤ, y = (k : ℝ) + 1 / 2}ᶜ) = 0 := by
      rw [← hset]
      exact hTc
    have hμ_half : μ {y : ℝ | ∃ k : ℤ, y = (k : ℝ) + 1 / 2} = 1 :=
      (prob_compl_eq_zero_iff hm_half).mp hcompl_half
    change P (Y₁ ⁻¹' {y : ℝ | ∃ k : ℤ, y = (k : ℝ) + 1 / 2}) = 1
    rw [← Measure.map_apply hY₁ hm_half]
    exact hμ_half

end FubiniDichotomy

end Papers.arxiv_2407_06903
