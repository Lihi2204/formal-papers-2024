

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On the class of almost
   subadditive weight functions", arXiv:2401.10933, https://arxiv.org/abs/2401.10933, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128682. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10933.AlmostSubadditive
public import Papers.arxiv_2401_10933.DyadicExamples
public import Papers.arxiv_2401_10933.SeqGrowthCriterion

/-!
# Explicit Counterexamples and Main Theorems on Almost Subadditive Weight Functions

Main results of Gerhard Schindl's article *On the class of almost subadditive weight functions*:
explicit uncountable families of pairwise non-equivalent non-quasianalytic and quasianalytic
Braun–Meise–Taylor (BMT) weight functions `ω_M` admitting no equivalent almost subadditive weight
function, the negative resolution of Abanin and Tien's open question, and concrete intended-domain
non-vacuity and joint-consistency witnesses across Gevrey and dyadic weights.

## Main results

* `Ultradifferentiable.abanin_example_thm_family`, `Ultradifferentiable.abanin_example_thm`:
  uncountable pairwise non-equivalent `nqDyadicSeq A₀` (`A₀ > 2`) with normalized
  non-quasianalytic BMT weights `ω_M`, `0 < γ(ω_M) < 1`, and no almost subadditive equivalents.
* `Ultradifferentiable.abanin_example_thm1_case_a_family`,
  `Ultradifferentiable.abanin_example_thm1_case_a_three_halves`,
  `Ultradifferentiable.abanin_example_thm1_case_a`,
  `Ultradifferentiable.abanin_example_thm1_case_b`,
  `Ultradifferentiable.hasOmega5_assocWeightFun_qaCaseBSeq`,
  `Ultradifferentiable.abanin_example_thm1_case_c`,
  `Ultradifferentiable.abanin_example_thm1`: quasianalytic BMT weights `ω_M` without almost
  subadditive equivalents across Cases (a) `μ_k / k → 0`, (b) `μ_k / k → +∞` (`(ω_5)`), and (c)
  `liminf μ_k / k = 0`, `limsup μ_k / k = +∞`.
* `Ultradifferentiable.neg_abanin_tien_question_normalized`,
  `Ultradifferentiable.neg_abanin_tien_question`: negative answer to Abanin–Tien's question.
* `Ultradifferentiable.gevreyWeight_half_witness`, `Ultradifferentiable.gevreyWeight_two_witness`,
  `Ultradifferentiable.nqDyadicSeq_three_witness`,
  `Ultradifferentiable.qaCaseASeq_three_halves_witness`, `Ultradifferentiable.qaCaseBSeq_witness`,
  `Ultradifferentiable.qaCaseCSeq_witness`: intended-domain non-vacuity witnesses.

## Source correspondence

Section 1 (lines 110–118), Section 3.2 (`\label{Abaninexamplethm}`, lines 418–607), and Section
3.3 (`\label{Abaninexamplethm1}`, lines 643–731) of
`Comparisonweightfunction.tex`.

-/

open Filter Topology Asymptotics
open Ultradifferentiable

namespace Papers.arxiv_2401_10933

namespace Ultradifferentiable

@[expose] public section

/-! ### Uncountability, growth-index obstructions, and family separation helpers -/

private lemma uncountable_Ioo_real {a b : ℝ} (hab : a < b) : Uncountable (Set.Ioo a b) := by
  refine not_countable_iff.mp fun hc ↦ ?_
  have hvol : MeasureTheory.volume (Set.Ioo a b) = 0 :=
    Set.Countable.measure_zero hc.to_set MeasureTheory.volume
  rw [Real.volume_Ioo] at hvol
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hvol

private lemma uncountable_of_Ioo_subset {a b : ℝ} {s : Set ℝ} (hab : a < b)
    (hs : Set.Ioo a b ⊆ s) : Uncountable s :=
  have : Uncountable (Set.Ioo a b) := uncountable_Ioo_real hab
  (Set.inclusion_injective hs).uncountable

private lemma uncountable_image_of_injOn {α β : Type*} {f : α → β} {s : Set α}
    (hs : Uncountable s) (hinj : Set.InjOn f s) : Uncountable (f '' s) :=
  let _ := hs
  Function.Injective.uncountable (f := fun x : s ↦ (⟨f x.1, Set.mem_image_of_mem f x.2⟩ : f '' s))
    fun x y hxy ↦ Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val hxy))

private lemma not_exists_weightEquiv_isAlmostSubadditive_of_growthIndex_lt_one {ω : ℝ → ℝ}
    (hω : IsWeightFun ω) (hlt : growthIndex ω < 1) :
    ¬ ∃ τ : ℝ → ℝ, IsWeightFun τ ∧ WeightEquiv τ ω ∧ IsAlmostSubadditive τ := by
  rintro ⟨τ, hτ, heq, hasub⟩
  have h1 : 1 ≤ growthIndex τ := hτ.one_le_growthIndex_of_isAlmostSubadditive hasub
  rw [heq.growthIndex_eq hτ hω] at h1
  exact hlt.not_ge h1

private lemma stepII_dyadic_properties {M : ℕ → ℝ} (hM : IsLCWeightSeq M)
    (hβ3 : HasBeta3 M) (hmg : HasSeqModerateGrowth M)
    (hlim : ∀ ℓ : ℕ, 2 ≤ ℓ →
      Filter.liminf (fun j : ℕ ↦ ENNReal.ofReal (weightQuot M (ℓ * j) / weightQuot M j))
        atTop ≤ ENNReal.ofReal ((ℓ : ℝ) ^ schindlBeta)) :
    IsNormalizedWeightFun (assocWeightFun M) ∧ IsBMTWeight (assocWeightFun M) ∧
      0 < growthIndex (assocWeightFun M) ∧ growthIndex (assocWeightFun M) < 1 ∧
      (¬ ∃ τ : ℝ → ℝ, IsWeightFun τ ∧ WeightEquiv τ (assocWeightFun M) ∧
        IsAlmostSubadditive τ) ∧ ¬ IsAlmostSubadditive (assocWeightFun M) := by
  obtain ⟨hbmt, hnorm, hpos, hlt⟩ := hM.isBMTWeight_and_growthIndex_lt_one_of_stepII
    hβ3 hmg schindlBeta_pos schindlBeta_lt_one hlim
  have hno := not_exists_weightEquiv_isAlmostSubadditive_of_growthIndex_lt_one
    hbmt.isWeightFun hlt
  exact ⟨hnorm, hbmt, hpos, hlt, hno,
    fun hasub ↦ hno ⟨_, hbmt.isWeightFun, WeightEquiv.refl _, hasub⟩⟩

private lemma qa_stepII_pack {M : ℕ → ℝ} (hM : IsLCWeightSeq M) (hβ3 : HasBeta3 M)
    (hmg : HasSeqModerateGrowth M) (hqa : IsQuasianalyticSeq M)
    (hlim : ∀ ℓ : ℕ, 2 ≤ ℓ →
      Filter.liminf (fun j : ℕ ↦ ENNReal.ofReal (weightQuot M (ℓ * j) / weightQuot M j))
        atTop ≤ ENNReal.ofReal ((ℓ : ℝ) ^ schindlBeta)) :
    IsLCWeightSeq M ∧ HasSeqModerateGrowth M ∧ HasBeta3 M ∧ IsQuasianalyticSeq M ∧
      IsNormalizedWeightFun (assocWeightFun M) ∧ IsBMTWeight (assocWeightFun M) ∧
      IsQuasianalyticWeightFun (assocWeightFun M) ∧
      0 < growthIndex (assocWeightFun M) ∧ growthIndex (assocWeightFun M) < 1 ∧
      (¬ ∃ τ : ℝ → ℝ, IsWeightFun τ ∧ WeightEquiv τ (assocWeightFun M) ∧
        IsAlmostSubadditive τ) := by
  obtain ⟨hnorm, hbmt, hpos, hlt, hno, -⟩ := stepII_dyadic_properties hM hβ3 hmg hlim
  have hqaW : IsQuasianalyticWeightFun (assocWeightFun M) := by
    rwa [isQuasianalyticWeightFun_iff, hM.isNonQuasianalyticWeightFun_assocWeightFun_iff,
      ← isQuasianalyticSeq_iff]
  exact ⟨hM, hmg, hβ3, hqa, hnorm, hbmt, hqaW, hpos, hlt, hno⟩

private lemma pairwise_nonEquiv_and_injOn {F : ℝ → ℕ → ℝ} {S : Set ℝ}
    (hLC : ∀ A ∈ S, IsLCWeightSeq (F A)) (hmg : ∀ A ∈ S, HasSeqModerateGrowth (F A))
    (hunb : ∀ A₁ ∈ S, ∀ A₂ ∈ S, A₁ < A₂ →
      ∀ K : ℝ, ∃ k ≥ 1, K < weightQuot (F A₂) k / weightQuot (F A₁) k) :
    (∀ A₁ ∈ S, ∀ A₂ ∈ S, A₁ ≠ A₂ →
      ¬ SeqEquiv (F A₁) (F A₂) ∧
      ¬ WeightEquiv (assocWeightFun (F A₁)) (assocWeightFun (F A₂))) ∧ Set.InjOn F S := by
  have hlt : ∀ {A₁ A₂ : ℝ}, A₁ ∈ S → A₂ ∈ S → A₁ < A₂ →
      (¬ SeqEquiv (F A₁) (F A₂) ∧ ¬ SeqEquiv (F A₂) (F A₁)) ∧
      ¬ WeightEquiv (assocWeightFun (F A₁)) (assocWeightFun (F A₂)) := fun hA₁ hA₂ h12 ↦
    ⟨(hLC _ hA₁).not_seqEquiv_of_unbounded_quot_div (hLC _ hA₂) (hmg _ hA₂)
        (hunb _ hA₁ _ hA₂ h12),
      (hLC _ hA₁).not_weightEquiv_assocWeightFun_of_unbounded_quot_div (hLC _ hA₂)
        (hmg _ hA₁) (hmg _ hA₂) (hunb _ hA₁ _ hA₂ h12)⟩
  have hpair : ∀ A₁ ∈ S, ∀ A₂ ∈ S, A₁ ≠ A₂ →
      ¬ SeqEquiv (F A₁) (F A₂) ∧
      ¬ WeightEquiv (assocWeightFun (F A₁)) (assocWeightFun (F A₂)) := fun A₁ hA₁ A₂ hA₂ hne ↦ by
    rcases lt_or_gt_of_ne hne with h12 | h21
    · exact ⟨(hlt hA₁ hA₂ h12).1.1, (hlt hA₁ hA₂ h12).2⟩
    · exact ⟨(hlt hA₂ hA₁ h21).1.2, fun heq ↦ (hlt hA₂ hA₁ h21).2 heq.symm⟩
  refine ⟨hpair, fun A₁ hA₁ A₂ hA₂ hEq ↦ ?_⟩
  by_contra hne
  exact (hpair A₁ hA₁ A₂ hA₂ hne).1 (hEq ▸ SeqEquiv.refl (hLC A₁ hA₁).pos)

/-! ### Non-quasianalytic BMT weights without almost subadditive equivalents -/

/-- For any `A₀ > 2`, `nqDyadicSeq A₀` on `[A₀, +∞)` yields uncountably many pairwise
non-equivalent `M ∈ ℒ𝒞` and normalized non-quasianalytic BMT weights `ω_M` with `0 < γ(ω_M) < 1`,
none equivalent to an almost subadditive weight. -/
theorem abanin_example_thm_family {A₀ : ℝ} (hA₀ : 2 < A₀) :
    Uncountable ((fun A ↦ nqDyadicSeq A₀ A) '' Set.Ici A₀) ∧
      (∀ A ∈ Set.Ici A₀,
        IsLCWeightSeq (nqDyadicSeq A₀ A) ∧ IsNonQuasianalyticSeq (nqDyadicSeq A₀ A) ∧
        IsNormalizedWeightFun (assocWeightFun (nqDyadicSeq A₀ A)) ∧
        IsBMTWeight (assocWeightFun (nqDyadicSeq A₀ A)) ∧
        IsNonQuasianalyticWeightFun (assocWeightFun (nqDyadicSeq A₀ A)) ∧
        0 < growthIndex (assocWeightFun (nqDyadicSeq A₀ A)) ∧
        growthIndex (assocWeightFun (nqDyadicSeq A₀ A)) < 1 ∧
        (¬ ∃ τ : ℝ → ℝ, IsWeightFun τ ∧ WeightEquiv τ (assocWeightFun (nqDyadicSeq A₀ A)) ∧
          IsAlmostSubadditive τ) ∧
        ¬ IsAlmostSubadditive (assocWeightFun (nqDyadicSeq A₀ A))) ∧
      (∀ A₁ ∈ Set.Ici A₀, ∀ A₂ ∈ Set.Ici A₀, A₁ ≠ A₂ →
        ¬ SeqEquiv (nqDyadicSeq A₀ A₁) (nqDyadicSeq A₀ A₂) ∧
        ¬ WeightEquiv (assocWeightFun (nqDyadicSeq A₀ A₁))
          (assocWeightFun (nqDyadicSeq A₀ A₂))) := by
  have h1_lt : ∀ A ∈ Set.Ici A₀, 1 < A := fun A hA ↦ (by linarith : (1 : ℝ) < A₀).trans_le hA
  obtain ⟨hpair, hinj⟩ := pairwise_nonEquiv_and_injOn (F := nqDyadicSeq A₀) (S := Set.Ici A₀)
    (fun A hA ↦ isLCWeightSeq_nqDyadicSeq A₀ (h1_lt A hA))
    (fun A hA ↦ hasSeqModerateGrowth_nqDyadicSeq A₀ (h1_lt A hA))
    (fun A₁ hA₁ A₂ _ h12 ↦ exists_gt_weightQuot_div_nqDyadicSeq A₀ (h1_lt A₁ hA₁) h12)
  refine ⟨uncountable_image_of_injOn (uncountable_of_Ioo_subset (lt_add_one A₀)
    (fun _ hx ↦ hx.1.le)) hinj, fun A hA ↦ ?_, hpair⟩
  have hA1 : 1 < A := h1_lt A hA
  have hM := isLCWeightSeq_nqDyadicSeq A₀ hA1
  have hnqM := isNonQuasianalyticSeq_nqDyadicSeq hA₀ hA
  obtain ⟨hnorm, hbmt, hpos, hlt, hno, hno_self⟩ := stepII_dyadic_properties hM
    (hasBeta3_nqDyadicSeq A₀ hA1) (hasSeqModerateGrowth_nqDyadicSeq A₀ hA1)
    (fun _ hℓ ↦ liminf_weightQuot_nqDyadicSeq_le A₀ hA1 hℓ)
  exact ⟨hM, hnqM, hnorm, hbmt, hM.isNonQuasianalyticWeightFun_assocWeightFun_iff.mpr hnqM,
    hpos, hlt, hno, hno_self⟩

/-- Uncountably many pairwise non-equivalent `M ∈ ℒ𝒞` with pairwise non-equivalent normalized
non-quasianalytic BMT weights `ω_M` admitting no equivalent almost subadditive weight. -/
theorem abanin_example_thm :
    ∃ 𝒮 : Set (ℕ → ℝ), Uncountable 𝒮 ∧
      (∀ M ∈ 𝒮,
        IsLCWeightSeq M ∧ IsNonQuasianalyticSeq M ∧
        IsNormalizedWeightFun (assocWeightFun M) ∧ IsBMTWeight (assocWeightFun M) ∧
        IsNonQuasianalyticWeightFun (assocWeightFun M) ∧
        (¬ ∃ τ : ℝ → ℝ, IsWeightFun τ ∧ WeightEquiv τ (assocWeightFun M) ∧
          IsAlmostSubadditive τ)) ∧
      (∀ M₁ ∈ 𝒮, ∀ M₂ ∈ 𝒮, M₁ ≠ M₂ →
        ¬ SeqEquiv M₁ M₂ ∧ ¬ WeightEquiv (assocWeightFun M₁) (assocWeightFun M₂)) := by
  obtain ⟨hunc, hmem, hpair⟩ := abanin_example_thm_family (A₀ := 3) (by norm_num)
  refine ⟨(fun A ↦ nqDyadicSeq 3 A) '' Set.Ici 3, hunc, ?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨hM, hnqM, hnorm, hbmt, hnqW, -, -, hno, -⟩ := hmem A hA
    exact ⟨hM, hnqM, hnorm, hbmt, hnqW, hno⟩
  · rintro _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩ hne
    exact hpair A₁ hA₁ A₂ hA₂ fun hEq ↦ hne (congrArg (nqDyadicSeq 3) hEq)

/-! ### Quasianalytic BMT weights without almost subadditive equivalents -/

private lemma qaCaseA_family_on {S : Set ℝ} (hS : S ⊆ Set.Ioo (1 : ℝ) 2)
    (hunc : Uncountable S) :
    Uncountable ((fun A ↦ qaCaseASeq A) '' S) ∧
      (∀ A ∈ S,
        IsLCWeightSeq (qaCaseASeq A) ∧ IsQuasianalyticSeq (qaCaseASeq A) ∧
        IsNormalizedWeightFun (assocWeightFun (qaCaseASeq A)) ∧
        IsBMTWeight (assocWeightFun (qaCaseASeq A)) ∧
        IsQuasianalyticWeightFun (assocWeightFun (qaCaseASeq A)) ∧
        0 < growthIndex (assocWeightFun (qaCaseASeq A)) ∧
        growthIndex (assocWeightFun (qaCaseASeq A)) < 1 ∧
        (¬ ∃ τ : ℝ → ℝ, IsWeightFun τ ∧ WeightEquiv τ (assocWeightFun (qaCaseASeq A)) ∧
          IsAlmostSubadditive τ) ∧
        Tendsto (fun k : ℕ ↦ weightQuot (qaCaseASeq A) k / (k : ℝ)) atTop (𝓝 0)) ∧
      (∀ A₁ ∈ S, ∀ A₂ ∈ S, A₁ ≠ A₂ →
        ¬ SeqEquiv (qaCaseASeq A₁) (qaCaseASeq A₂) ∧
        ¬ WeightEquiv (assocWeightFun (qaCaseASeq A₁))
          (assocWeightFun (qaCaseASeq A₂))) := by
  obtain ⟨hpair, hinj⟩ := pairwise_nonEquiv_and_injOn (F := qaCaseASeq) (S := S)
    (fun A hA ↦ isLCWeightSeq_qaCaseASeq (hS hA).1)
    (fun A hA ↦ hasSeqModerateGrowth_qaCaseASeq (hS hA).1)
    (fun A₁ hA₁ A₂ _ h12 ↦ exists_gt_weightQuot_div_qaCaseASeq (hS hA₁).1 h12)
  refine ⟨uncountable_image_of_injOn hunc hinj, fun A hA ↦ ?_, hpair⟩
  obtain ⟨hA1, hA2⟩ := hS hA
  obtain ⟨hM, -, -, hqaM, hnorm, hbmt, hqaW, hpos, hlt, hno⟩ := qa_stepII_pack
    (isLCWeightSeq_qaCaseASeq hA1) (hasBeta3_qaCaseASeq hA1)
    (hasSeqModerateGrowth_qaCaseASeq hA1) (isQuasianalyticSeq_qaCaseASeq hA1 hA2)
    (fun _ hℓ ↦ liminf_weightQuot_qaCaseASeq_le hA1 hℓ)
  exact ⟨hM, hqaM, hnorm, hbmt, hqaW, hpos, hlt, hno, tendsto_weightQuot_div_qaCaseASeq hA1 hA2⟩

/-- For `1 < A₀ < 2`, `qaCaseASeq` on `(1, A₀]` gives uncountably many pairwise non-equivalent
`M ∈ ℒ𝒞` and quasianalytic normalized BMT weights `ω_M` (`0 < γ < 1`, no almost subadditive
equivalents, `μ_k / k → 0`). -/
theorem abanin_example_thm1_case_a_family {A₀ : ℝ} (hA₀1 : 1 < A₀) (hA₀2 : A₀ < 2) :
    Uncountable ((fun A ↦ qaCaseASeq A) '' Set.Ioc 1 A₀) ∧
      (∀ A ∈ Set.Ioc 1 A₀,
        IsLCWeightSeq (qaCaseASeq A) ∧ IsQuasianalyticSeq (qaCaseASeq A) ∧
        IsNormalizedWeightFun (assocWeightFun (qaCaseASeq A)) ∧
        IsBMTWeight (assocWeightFun (qaCaseASeq A)) ∧
        IsQuasianalyticWeightFun (assocWeightFun (qaCaseASeq A)) ∧
        0 < growthIndex (assocWeightFun (qaCaseASeq A)) ∧
        growthIndex (assocWeightFun (qaCaseASeq A)) < 1 ∧
        (¬ ∃ τ : ℝ → ℝ, IsWeightFun τ ∧ WeightEquiv τ (assocWeightFun (qaCaseASeq A)) ∧
          IsAlmostSubadditive τ) ∧
        Tendsto (fun k : ℕ ↦ weightQuot (qaCaseASeq A) k / (k : ℝ)) atTop (𝓝 0)) ∧
      (∀ A₁ ∈ Set.Ioc 1 A₀, ∀ A₂ ∈ Set.Ioc 1 A₀, A₁ ≠ A₂ →
        ¬ SeqEquiv (qaCaseASeq A₁) (qaCaseASeq A₂) ∧
        ¬ WeightEquiv (assocWeightFun (qaCaseASeq A₁))
          (assocWeightFun (qaCaseASeq A₂))) :=
  qaCaseA_family_on (fun _ hA ↦ ⟨hA.1, hA.2.trans_lt hA₀2⟩)
    (uncountable_of_Ioo_subset hA₀1 Set.Ioo_subset_Ioc_self)

/-- Concrete Case (a) corollary for `qaCaseASeq (3 / 2)`: quasianalytic normalized BMT weight
`ω_M` with `0 < γ(ω_M) < 1`, no equivalent almost subadditive weight, and `μ_k / k → 0`. -/
theorem abanin_example_thm1_case_a_three_halves :
    IsLCWeightSeq (qaCaseASeq (3 / 2)) ∧ IsQuasianalyticSeq (qaCaseASeq (3 / 2)) ∧
      IsNormalizedWeightFun (assocWeightFun (qaCaseASeq (3 / 2))) ∧
      IsBMTWeight (assocWeightFun (qaCaseASeq (3 / 2))) ∧
      IsQuasianalyticWeightFun (assocWeightFun (qaCaseASeq (3 / 2))) ∧
      0 < growthIndex (assocWeightFun (qaCaseASeq (3 / 2))) ∧
      growthIndex (assocWeightFun (qaCaseASeq (3 / 2))) < 1 ∧
      (¬ ∃ τ : ℝ → ℝ, IsWeightFun τ ∧ WeightEquiv τ (assocWeightFun (qaCaseASeq (3 / 2))) ∧
        IsAlmostSubadditive τ) ∧
      Tendsto (fun k : ℕ ↦ weightQuot (qaCaseASeq (3 / 2)) k / (k : ℝ)) atTop (𝓝 0) :=
  (abanin_example_thm1_case_a_family (A₀ := 3 / 2) (by norm_num) (by norm_num)).2.1
    (3 / 2) ⟨by norm_num, le_rfl⟩

/-- Quasianalytic Case (a): uncountably many pairwise non-equivalent `M ∈ ℒ𝒞` with normalized
quasianalytic BMT weights `ω_M` having no almost subadditive equivalents and `μ_k / k → 0`. -/
theorem abanin_example_thm1_case_a :
    ∃ 𝒮 : Set (ℕ → ℝ), Uncountable 𝒮 ∧
      (∀ M ∈ 𝒮,
        IsLCWeightSeq M ∧ IsQuasianalyticSeq M ∧
        IsNormalizedWeightFun (assocWeightFun M) ∧ IsBMTWeight (assocWeightFun M) ∧
        IsQuasianalyticWeightFun (assocWeightFun M) ∧
        (¬ ∃ τ : ℝ → ℝ, IsWeightFun τ ∧ WeightEquiv τ (assocWeightFun M) ∧
          IsAlmostSubadditive τ) ∧
        Tendsto (fun k : ℕ ↦ weightQuot M k / (k : ℝ)) atTop (𝓝 0)) ∧
      (∀ M₁ ∈ 𝒮, ∀ M₂ ∈ 𝒮, M₁ ≠ M₂ →
        ¬ SeqEquiv M₁ M₂ ∧ ¬ WeightEquiv (assocWeightFun M₁) (assocWeightFun M₂)) := by
  obtain ⟨hunc, hmem, hpair⟩ :=
    qaCaseA_family_on (Set.Subset.refl _) (uncountable_Ioo_real one_lt_two)
  refine ⟨(fun A ↦ qaCaseASeq A) '' Set.Ioo 1 2, hunc, ?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨hM, hqaM, hnorm, hbmt, hqaW, -, -, hno, hlim⟩ := hmem A hA
    exact ⟨hM, hqaM, hnorm, hbmt, hqaW, hno, hlim⟩
  · rintro _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩ hne
    exact hpair A₁ hA₁ A₂ hA₂ fun hEq ↦ hne (congrArg qaCaseASeq hEq)

/-- `assocWeightFun qaCaseBSeq` satisfies `(ω_5)` (`ω_M(t) = o(t)`) despite quasianalyticity. -/
theorem hasOmega5_assocWeightFun_qaCaseBSeq : HasOmega5 (assocWeightFun qaCaseBSeq) :=
  isLCWeightSeq_qaCaseBSeq.hasOmega5_assocWeightFun_iff_tendsto_div_factorial.mpr
    (isLCWeightSeq_qaCaseBSeq.tendsto_div_factorial_iff_tendsto_quot_div.mpr
      tendsto_weightQuot_div_qaCaseBSeq)

/-- Quasianalytic Case (b): `M ∈ ℒ𝒞` with normalized quasianalytic BMT weight `ω_M`, no
equivalent almost subadditive weight, and `μ_k / k → +∞`. -/
theorem abanin_example_thm1_case_b :
    ∃ M : ℕ → ℝ, IsLCWeightSeq M ∧ IsQuasianalyticSeq M ∧
      IsNormalizedWeightFun (assocWeightFun M) ∧ IsBMTWeight (assocWeightFun M) ∧
      IsQuasianalyticWeightFun (assocWeightFun M) ∧
      (¬ ∃ τ : ℝ → ℝ, IsWeightFun τ ∧ WeightEquiv τ (assocWeightFun M) ∧
        IsAlmostSubadditive τ) ∧
      Tendsto (fun k : ℕ ↦ weightQuot M k / (k : ℝ)) atTop atTop := by
  obtain ⟨hM, -, -, hqaM, hnorm, hbmt, hqaW, -, -, hno⟩ := qa_stepII_pack
    isLCWeightSeq_qaCaseBSeq hasBeta3_qaCaseBSeq hasSeqModerateGrowth_qaCaseBSeq
    isQuasianalyticSeq_qaCaseBSeq (fun _ hℓ ↦ liminf_weightQuot_qaCaseBSeq_le hℓ)
  exact ⟨qaCaseBSeq, hM, hqaM, hnorm, hbmt, hqaW, hno, tendsto_weightQuot_div_qaCaseBSeq⟩

/-- Quasianalytic Case (c): `M ∈ ℒ𝒞` with normalized quasianalytic BMT weight `ω_M`, no
equivalent almost subadditive weight, `liminf μ_k / k = 0`, and `limsup μ_k / k = +∞`. -/
theorem abanin_example_thm1_case_c :
    ∃ M : ℕ → ℝ, IsLCWeightSeq M ∧ IsQuasianalyticSeq M ∧
      IsNormalizedWeightFun (assocWeightFun M) ∧ IsBMTWeight (assocWeightFun M) ∧
      IsQuasianalyticWeightFun (assocWeightFun M) ∧
      (¬ ∃ τ : ℝ → ℝ, IsWeightFun τ ∧ WeightEquiv τ (assocWeightFun M) ∧
        IsAlmostSubadditive τ) ∧
      Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal (weightQuot M k / (k : ℝ))) atTop = 0 ∧
      Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal (weightQuot M k / (k : ℝ))) atTop = ⊤ := by
  obtain ⟨hM, -, -, hqaM, hnorm, hbmt, hqaW, -, -, hno⟩ := qa_stepII_pack
    isLCWeightSeq_qaCaseCSeq hasBeta3_qaCaseCSeq hasSeqModerateGrowth_qaCaseCSeq
    isQuasianalyticSeq_qaCaseCSeq (fun _ hℓ ↦ liminf_weightQuot_qaCaseCSeq_le hℓ)
  exact ⟨qaCaseCSeq, hM, hqaM, hnorm, hbmt, hqaW, hno, liminf_weightQuot_div_qaCaseCSeq,
    limsup_weightQuot_div_qaCaseCSeq⟩

/-- Normalized quasianalytic BMT weights `ω_M` without almost subadditive equivalents across
Cases (a) `μ_k / k → 0` (uncountable), (b) `μ_k / k → +∞`, and (c) mixed `0`/`+∞`. -/
theorem abanin_example_thm1 :
    (∃ 𝒮 : Set (ℕ → ℝ), Uncountable 𝒮 ∧
      (∀ M ∈ 𝒮, IsLCWeightSeq M ∧ IsQuasianalyticSeq M ∧
        IsNormalizedWeightFun (assocWeightFun M) ∧ IsBMTWeight (assocWeightFun M) ∧
        IsQuasianalyticWeightFun (assocWeightFun M) ∧
        (¬ ∃ τ : ℝ → ℝ, IsWeightFun τ ∧ WeightEquiv τ (assocWeightFun M) ∧
          IsAlmostSubadditive τ) ∧
        Tendsto (fun k : ℕ ↦ weightQuot M k / (k : ℝ)) atTop (𝓝 0)) ∧
      (∀ M₁ ∈ 𝒮, ∀ M₂ ∈ 𝒮, M₁ ≠ M₂ →
        ¬ SeqEquiv M₁ M₂ ∧ ¬ WeightEquiv (assocWeightFun M₁) (assocWeightFun M₂))) ∧
    (∃ M : ℕ → ℝ, IsLCWeightSeq M ∧ IsQuasianalyticSeq M ∧
      IsNormalizedWeightFun (assocWeightFun M) ∧ IsBMTWeight (assocWeightFun M) ∧
      IsQuasianalyticWeightFun (assocWeightFun M) ∧
      (¬ ∃ τ : ℝ → ℝ, IsWeightFun τ ∧ WeightEquiv τ (assocWeightFun M) ∧
        IsAlmostSubadditive τ) ∧
      Tendsto (fun k : ℕ ↦ weightQuot M k / (k : ℝ)) atTop atTop) ∧
    (∃ M : ℕ → ℝ, IsLCWeightSeq M ∧ IsQuasianalyticSeq M ∧
      IsNormalizedWeightFun (assocWeightFun M) ∧ IsBMTWeight (assocWeightFun M) ∧
      IsQuasianalyticWeightFun (assocWeightFun M) ∧
      (¬ ∃ τ : ℝ → ℝ, IsWeightFun τ ∧ WeightEquiv τ (assocWeightFun M) ∧
        IsAlmostSubadditive τ) ∧
      Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal (weightQuot M k / (k : ℝ))) atTop = 0 ∧
      Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal (weightQuot M k / (k : ℝ))) atTop = ⊤) :=
  ⟨abanin_example_thm1_case_a, abanin_example_thm1_case_b, abanin_example_thm1_case_c⟩

/-- Negative resolution of Abanin–Tien's open question for normalized non-quasianalytic BMT
weights. -/
theorem neg_abanin_tien_question_normalized :
    ¬ ∀ ω : ℝ → ℝ, IsBMTWeight ω → IsNormalizedWeightFun ω → IsNonQuasianalyticWeightFun ω →
      ∃ σ : ℝ → ℝ, IsWeightFun σ ∧ WeightEquiv ω σ ∧ IsAlmostSubadditive σ := by
  intro h
  obtain ⟨-, hmem, -⟩ := abanin_example_thm_family (A₀ := 3) (by norm_num)
  obtain ⟨-, -, hnorm, hbmt, hnq, -, -, hno, -⟩ := hmem 3 le_rfl
  obtain ⟨σ, hσ, heq, hasub⟩ := h (assocWeightFun (nqDyadicSeq 3 3)) hbmt hnorm hnq
  exact hno ⟨σ, hσ, heq.symm, hasub⟩

/-- Negative resolution of Abanin–Tien's open question: some non-quasianalytic BMT weight `ω`
admits no asymptotically equivalent almost subadditive weight `σ`. -/
theorem neg_abanin_tien_question :
    ¬ ∀ ω : ℝ → ℝ, IsBMTWeight ω → IsNonQuasianalyticWeightFun ω →
      ∃ σ : ℝ → ℝ, IsWeightFun σ ∧ WeightEquiv ω σ ∧ IsAlmostSubadditive σ :=
  fun h ↦ neg_abanin_tien_question_normalized fun ω hBMT _ hnq ↦ h ω hBMT hnq

/-! ### Explicit intended-domain non-vacuity and joint-consistency witnesses -/

/-- Joint consistency witness on `gevreyWeight (1 / 2)`: quasianalytic BMT weight with
`γ(ω_{1/2}) = 1 / 2 < 1`, `1 ∈ ℐ_{ω_{1/2}}`, and no equivalent almost subadditive weight. -/
theorem gevreyWeight_half_witness :
    IsBMTWeight (gevreyWeight (1 / 2)) ∧ IsWeightFun (gevreyWeight (1 / 2)) ∧
      IsQuasianalyticWeightFun (gevreyWeight (1 / 2)) ∧
      growthIndex (gevreyWeight (1 / 2)) = ENNReal.ofReal (1 / 2) ∧
      growthIndex (gevreyWeight (1 / 2)) ≠ ⊤ ∧ growthIndex (gevreyWeight (1 / 2)) < 1 ∧
      Uncountable (abaninInterval (gevreyWeight (1 / 2))) ∧
      (1 : ℝ) ∈ abaninInterval (gevreyWeight (1 / 2)) ∧
      (¬ ∃ τ : ℝ → ℝ, IsWeightFun τ ∧ WeightEquiv τ (gevreyWeight (1 / 2)) ∧
        IsAlmostSubadditive τ) := by
  have hbmt := isBMTWeight_gevreyWeight (s := 1 / 2) (by norm_num)
  have hidx := growthIndex_gevreyWeight (s := 1 / 2) (by norm_num)
  have hlt1 : growthIndex (gevreyWeight (1 / 2)) < 1 := by
    rw [hidx, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]; norm_num
  have hfin : growthIndex (gevreyWeight (1 / 2)) ≠ ⊤ := (hlt1.trans ENNReal.one_lt_top).ne
  have hmem1 : (1 : ℝ) ∈ abaninInterval (gevreyWeight (1 / 2)) := by
    rw [mem_abaninInterval_iff, hidx, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]; norm_num
  exact ⟨hbmt, hbmt.isWeightFun,
    (isQuasianalyticWeightFun_gevreyWeight_iff (s := 1 / 2) (by norm_num)).mpr (by norm_num),
    hidx, hfin, hlt1, (abanin_main_thm hbmt.isWeightFun hfin).1, hmem1,
    fun ⟨τ, hτ, heq, hasub⟩ ↦ not_exists_isAlmostSubadditive_weightEquiv_gevreyWeight
      (s := 1 / 2) (by norm_num) (by norm_num) ⟨τ, hτ, hasub, heq⟩⟩

/-- Joint consistency witness on `gevreyWeight 2`: non-quasianalytic, strongly non-quasianalytic,
subadditive BMT weight with `γ(ω_2) = 2 ≠ ⊤` and `1 / 4 ∈ ℐ_{ω_2}`. -/
theorem gevreyWeight_two_witness :
    IsBMTWeight (gevreyWeight 2) ∧ IsWeightFun (gevreyWeight 2) ∧
      IsNonQuasianalyticWeightFun (gevreyWeight 2) ∧ HasStrongNonQuasianalytic (gevreyWeight 2) ∧
      IsSubadditiveWeight (gevreyWeight 2) ∧ IsAlmostSubadditive (gevreyWeight 2) ∧
      growthIndex (gevreyWeight 2) = ENNReal.ofReal 2 ∧ growthIndex (gevreyWeight 2) ≠ ⊤ ∧
      Uncountable (abaninInterval (gevreyWeight 2)) ∧
      (1 / 4 : ℝ) ∈ abaninInterval (gevreyWeight 2) ∧
      (¬ ∃ σ : ℝ → ℝ, IsWeightFun σ ∧
        WeightEquiv σ (rpowWeight (gevreyWeight 2) (1 / 4)) ∧ IsAlmostSubadditive σ) := by
  have hbmt := isBMTWeight_gevreyWeight (s := 2) (by norm_num)
  have hidx := growthIndex_gevreyWeight (s := 2) (by norm_num)
  have hfin : growthIndex (gevreyWeight 2) ≠ ⊤ := by rw [hidx]; exact ENNReal.ofReal_ne_top
  have hmem : (1 / 4 : ℝ) ∈ abaninInterval (gevreyWeight 2) := by
    rw [mem_abaninInterval_iff, hidx, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]; norm_num
  obtain ⟨hunc, hfam, -⟩ := abanin_main_thm hbmt.isWeightFun hfin
  exact ⟨hbmt, hbmt.isWeightFun,
    (isNonQuasianalyticWeightFun_gevreyWeight_iff (s := 2) (by norm_num)).mpr (by norm_num),
    hasStrongNonQuasianalytic_gevreyWeight (s := 2) (by norm_num),
    isSubadditiveWeight_gevreyWeight (s := 2) (by norm_num),
    isAlmostSubadditive_gevreyWeight (s := 2) (by norm_num),
    hidx, hfin, hunc, hmem, (hfam (1 / 4) hmem).2.2.1⟩

/-- Non-quasianalytic witness `nqDyadicSeq 3 3`: verifies `ℒ𝒞`, `(mg)`, `(β_3)`, `(nq)`,
normalized non-quasianalytic BMT weight, `0 < γ < 1`, and no almost subadditive equivalent. -/
theorem nqDyadicSeq_three_witness :
    IsLCWeightSeq (nqDyadicSeq 3 3) ∧ HasSeqModerateGrowth (nqDyadicSeq 3 3) ∧
      HasBeta3 (nqDyadicSeq 3 3) ∧ IsNonQuasianalyticSeq (nqDyadicSeq 3 3) ∧
      IsNormalizedWeightFun (assocWeightFun (nqDyadicSeq 3 3)) ∧
      IsBMTWeight (assocWeightFun (nqDyadicSeq 3 3)) ∧
      IsNonQuasianalyticWeightFun (assocWeightFun (nqDyadicSeq 3 3)) ∧
      0 < growthIndex (assocWeightFun (nqDyadicSeq 3 3)) ∧
      growthIndex (assocWeightFun (nqDyadicSeq 3 3)) < 1 ∧
      (¬ ∃ τ : ℝ → ℝ, IsWeightFun τ ∧ WeightEquiv τ (assocWeightFun (nqDyadicSeq 3 3)) ∧
        IsAlmostSubadditive τ) := by
  obtain ⟨-, hmem, -⟩ := abanin_example_thm_family (A₀ := 3) (by norm_num)
  obtain ⟨hM, hnqM, hnorm, hbmt, hnqW, hpos, hlt, hno, -⟩ := hmem 3 le_rfl
  exact ⟨hM, hasSeqModerateGrowth_nqDyadicSeq 3 (by norm_num),
    hasBeta3_nqDyadicSeq 3 (by norm_num), hnqM, hnorm, hbmt, hnqW, hpos, hlt, hno⟩

/-- Quasianalytic Case (a) witness `qaCaseASeq (3 / 2)`: verifies `ℒ𝒞`, `(mg)`, `(β_3)`,
quasianalyticity, normalized BMT weight with `0 < γ < 1`, no almost subadditive equivalent, and
`μ_k / k → 0`. -/
theorem qaCaseASeq_three_halves_witness :
    IsLCWeightSeq (qaCaseASeq (3 / 2)) ∧ HasSeqModerateGrowth (qaCaseASeq (3 / 2)) ∧
      HasBeta3 (qaCaseASeq (3 / 2)) ∧ IsQuasianalyticSeq (qaCaseASeq (3 / 2)) ∧
      IsNormalizedWeightFun (assocWeightFun (qaCaseASeq (3 / 2))) ∧
      IsBMTWeight (assocWeightFun (qaCaseASeq (3 / 2))) ∧
      IsQuasianalyticWeightFun (assocWeightFun (qaCaseASeq (3 / 2))) ∧
      0 < growthIndex (assocWeightFun (qaCaseASeq (3 / 2))) ∧
      growthIndex (assocWeightFun (qaCaseASeq (3 / 2))) < 1 ∧
      (¬ ∃ τ : ℝ → ℝ, IsWeightFun τ ∧ WeightEquiv τ (assocWeightFun (qaCaseASeq (3 / 2))) ∧
        IsAlmostSubadditive τ) ∧
      Tendsto (fun k : ℕ ↦ weightQuot (qaCaseASeq (3 / 2)) k / (k : ℝ)) atTop (𝓝 0) := by
  obtain ⟨hM, hqaM, hnorm, hbmt, hqaW, hpos, hlt, hno, hlim⟩ :=
    abanin_example_thm1_case_a_three_halves
  exact ⟨hM, hasSeqModerateGrowth_qaCaseASeq (by norm_num), hasBeta3_qaCaseASeq (by norm_num),
    hqaM, hnorm, hbmt, hqaW, hpos, hlt, hno, hlim⟩

/-- Quasianalytic Case (b) witness `qaCaseBSeq`: verifies `ℒ𝒞`, `(mg)`, `(β_3)`, quasianalyticity,
`(ω_5)`, normalized BMT weight with `0 < γ < 1`, no almost subadditive equivalent, and
`μ_k / k → +∞`. -/
theorem qaCaseBSeq_witness :
    IsLCWeightSeq qaCaseBSeq ∧ HasSeqModerateGrowth qaCaseBSeq ∧
      HasBeta3 qaCaseBSeq ∧ IsQuasianalyticSeq qaCaseBSeq ∧
      IsNormalizedWeightFun (assocWeightFun qaCaseBSeq) ∧ IsBMTWeight (assocWeightFun qaCaseBSeq) ∧
      IsQuasianalyticWeightFun (assocWeightFun qaCaseBSeq) ∧ HasOmega5 (assocWeightFun qaCaseBSeq) ∧
      0 < growthIndex (assocWeightFun qaCaseBSeq) ∧ growthIndex (assocWeightFun qaCaseBSeq) < 1 ∧
      (¬ ∃ τ : ℝ → ℝ, IsWeightFun τ ∧ WeightEquiv τ (assocWeightFun qaCaseBSeq) ∧
        IsAlmostSubadditive τ) ∧
      Tendsto (fun k : ℕ ↦ weightQuot qaCaseBSeq k / (k : ℝ)) atTop atTop := by
  obtain ⟨hM, hmg, hβ3, hqaM, hnorm, hbmt, hqaW, hpos, hlt, hno⟩ := qa_stepII_pack
    isLCWeightSeq_qaCaseBSeq hasBeta3_qaCaseBSeq hasSeqModerateGrowth_qaCaseBSeq
    isQuasianalyticSeq_qaCaseBSeq (fun _ hℓ ↦ liminf_weightQuot_qaCaseBSeq_le hℓ)
  exact ⟨hM, hmg, hβ3, hqaM, hnorm, hbmt, hqaW, hasOmega5_assocWeightFun_qaCaseBSeq, hpos, hlt,
    hno, tendsto_weightQuot_div_qaCaseBSeq⟩

/-- Quasianalytic Case (c) witness `qaCaseCSeq`: verifies `ℒ𝒞`, `(mg)`, `(β_3)`, quasianalyticity,
normalized BMT weight with `0 < γ < 1`, no almost subadditive equivalent, `liminf μ_k / k = 0`,
and `limsup μ_k / k = +∞`. -/
theorem qaCaseCSeq_witness :
    IsLCWeightSeq qaCaseCSeq ∧ HasSeqModerateGrowth qaCaseCSeq ∧
      HasBeta3 qaCaseCSeq ∧ IsQuasianalyticSeq qaCaseCSeq ∧
      IsNormalizedWeightFun (assocWeightFun qaCaseCSeq) ∧ IsBMTWeight (assocWeightFun qaCaseCSeq) ∧
      IsQuasianalyticWeightFun (assocWeightFun qaCaseCSeq) ∧
      0 < growthIndex (assocWeightFun qaCaseCSeq) ∧ growthIndex (assocWeightFun qaCaseCSeq) < 1 ∧
      (¬ ∃ τ : ℝ → ℝ, IsWeightFun τ ∧ WeightEquiv τ (assocWeightFun qaCaseCSeq) ∧
        IsAlmostSubadditive τ) ∧
      Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal (weightQuot qaCaseCSeq k / (k : ℝ))) atTop = 0 ∧
      Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal (weightQuot qaCaseCSeq k / (k : ℝ))) atTop = ⊤ := by
  obtain ⟨hM, hmg, hβ3, hqaM, hnorm, hbmt, hqaW, hpos, hlt, hno⟩ := qa_stepII_pack
    isLCWeightSeq_qaCaseCSeq hasBeta3_qaCaseCSeq hasSeqModerateGrowth_qaCaseCSeq
    isQuasianalyticSeq_qaCaseCSeq (fun _ hℓ ↦ liminf_weightQuot_qaCaseCSeq_le hℓ)
  exact ⟨hM, hmg, hβ3, hqaM, hnorm, hbmt, hqaW, hpos, hlt, hno, liminf_weightQuot_div_qaCaseCSeq,
    limsup_weightQuot_div_qaCaseCSeq⟩

end

end Ultradifferentiable

end Papers.arxiv_2401_10933
