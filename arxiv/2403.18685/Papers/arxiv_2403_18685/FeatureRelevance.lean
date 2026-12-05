module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo Sosa-Cabrera, "Representatividad
   Muestral en la Incertidumbre Sim\'etrica Multivariada para la Selecci\'on de Atributos",
   arXiv:2403.18685 (v1), https://arxiv.org/abs/2403.18685v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18685.InformationMeasures
public import Mathlib.Probability.Independence.Conditional

/-!
# Feature Relevance, Markov Blankets, and Redundancy

Formalization of Chapter 2, Section 2.2 of Gustavo Sosa-Cabrera (`arXiv:2403.18685v1`): discrete
conditional probability equality (`CondProbEq`) and bridges to `CondIndepFun` and conditional
information gain, feature relevance trichotomy, refutation and Yu--Liu repair of the Markov
blanket formula, redundancy preservation, and `exists_joint_featureRelevance_witness`.

## Source correspondence
In `Capitulo02.tex` (`arXiv:2403.18685v1`, lines 203--284):
- Lines 230--264 (, `def:relevancia:debil`, `def:irrelevancia`):
  `complementFinset`, `IsStronglyRelevant`, `IsWeaklyRelevant`, `IsIrrelevant`,
  `relevance_trichotomy`, `isWeaklyRelevant_iff_exists_subset`, `isStronglyRelevant_iff_*`,
  `isWeaklyRelevant_{condEntropyBits,infoGainBits}_eq`,
  `isIrrelevant_{condEntropyBits,infoGainBits}_eq`.
- Lines 268--284 (, `def:redundancia`): `IsLiteralMarkovBlanket`,
  `IsMarkovBlanket`, `condEntropyBits_eq_zero_of_isLiteralMarkovBlanket`,
  `not_isStronglyRelevant_of_isMarkovBlanket`, `not_isLiteralMarkovBlanket_of_indepFairCoins`,
  `isMarkovBlanket_iff_withoutClass_of_condProbEq_full`, `IsRedundantIn`,
  `condProbEq_of_isRedundantIn`, `isRedundantIn_{condEntropyBits,infoGainBits}_eq`.

## Formalization Notes
- `Capitulo02.tex` lines 269--273 (`arXiv:2403.18685v1`, ): conditioning
  on $A$ instead of $(A_i, M_i)$ and omitting $C$ forces $H(A - M_i - \{A_i\} \mid M_i) = 0$
  (`condEntropyBits_eq_zero_of_isLiteralMarkovBlanket`) and fails on independent fair coins
  (`not_isLiteralMarkovBlanket_of_indepFairCoins`). The repaired Yu--Liu blanket `IsMarkovBlanket`
  tests $(A - M_i - \{A_i\}, C) \perp A_i \mid M_i$.
-/

public section
namespace Papers.arxiv_2403_18685

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Set

section SubTuplesAndCondProbEq

/-- Restriction of a feature family `X : ∀ i : ι, Ω → α i` to a finite subset `S : Finset ι`. -/
def subTuple {Ω ι : Type*} {α : ι → Type*} (X : ∀ i : ι, Ω → α i) (S : Finset ι) (ω : Ω) :
    (j : S) → α j.1 := fun j ↦ X j.1 ω

/-- Definitional unfolding of `subTuple`. -/
lemma subTuple_def {Ω ι : Type*} {α : ι → Type*} (X : ∀ i : ι, Ω → α i) (S : Finset ι) :
    subTuple X S = fun ω (j : S) ↦ X j.1 ω := (rfl)

/-- Coordinate evaluation of `subTuple`. -/
@[simp] theorem subTuple_apply {Ω ι : Type*} {α : ι → Type*} (X : ∀ i : ι, Ω → α i)
    (S : Finset ι) (ω : Ω) (j : S) : subTuple X S ω j = X j.1 ω := (rfl)

/-- A sub-tuple of measurable feature maps is measurable. -/
theorem measurable_subTuple {Ω ι : Type*} [MeasurableSpace Ω] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {X : ∀ i : ι, Ω → α i} (hX : ∀ i, Measurable (X i))
    (S : Finset ι) : Measurable (subTuple X S) := Measurable.of_eval fun j : S ↦ hX j.1

/-- A sub-tuple of a.e.-measurable feature maps is a.e.-measurable. -/
theorem aemeasurable_subTuple {Ω ι : Type*} [MeasurableSpace Ω] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {X : ∀ i : ι, Ω → α i} {P : Measure Ω}
    (hX : ∀ i, AEMeasurable (X i) P) (S : Finset ι) : AEMeasurable (subTuple X S) P :=
  AEMeasurable.of_eval fun j ↦ hX j.1

/-- Measurable equivalence splitting a feature coordinate `i ∈ G` off from `G.erase i`. -/
def subTupleEraseEquiv {ι : Type*} [DecidableEq ι] (α : ι → Type*)
    [∀ j, MeasurableSpace (α j)] (G : Finset ι) {i : ι} (hi : i ∈ G) :
    (∀ j : G, α j.1) ≃ᵐ α i × (∀ j : ↥(G.erase i), α j.1) where
  toFun x := (x ⟨i, hi⟩, fun j ↦ x ⟨j.1, Finset.mem_of_mem_erase j.2⟩)
  invFun p j := if h : j.1 = i then h ▸ p.1 else p.2 ⟨j.1, Finset.mem_erase.2 ⟨h, j.2⟩⟩
  left_inv x := by ext ⟨j, hj⟩; dsimp only; split_ifs with h; { subst h; rfl }; rfl
  right_inv p := by ext1; { simp }; ext ⟨j, hj⟩; simp [Finset.ne_of_mem_erase hj]
  measurable_toFun :=
    (measurable_pi_apply _).prodMk (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  measurable_invFun := Measurable.of_eval fun ⟨j, hj⟩ ↦ by
    dsimp only; by_cases h : j = i; · subst h; simpa using measurable_fst
    simp only [Equiv.coe_fn_symm_mk, dite_eq_right h]
    exact (measurable_pi_apply _).comp measurable_snd

/-- Measurable equivalence partitioning `S` into `S \ M` and `M` whenever `M ⊆ S`. -/
def subTuplePartitionEquiv {ι : Type*} [DecidableEq ι] (α : ι → Type*)
    [∀ j, MeasurableSpace (α j)] {M S : Finset ι} (hMS : M ⊆ S) :
    (∀ j : S, α j.1) ≃ᵐ (∀ j : ↥(S \ M), α j.1) × (∀ j : M, α j.1) where
  toFun x := (fun j ↦ x ⟨j.1, Finset.sdiff_subset j.2⟩, fun j ↦ x ⟨j.1, hMS j.2⟩)
  invFun p j := if hjM : j.1 ∈ M then p.2 ⟨j.1, hjM⟩
    else p.1 ⟨j.1, Finset.mem_sdiff.2 ⟨j.2, hjM⟩⟩
  left_inv x := by ext ⟨j, hj⟩; dsimp only; split_ifs <;> rfl
  right_inv p := by
    ext1; { ext ⟨j, hj⟩; simp [(Finset.mem_sdiff.1 hj).2] }; ext ⟨j, hj⟩; simp [hj]
  measurable_toFun := (Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  measurable_invFun := Measurable.of_eval fun ⟨j, hj⟩ ↦ by
    dsimp only; by_cases hjM : j ∈ M
    · simp only [Equiv.coe_fn_symm_mk, dite_eq_left hjM]
      exact (measurable_pi_apply _).comp measurable_snd
    · simp only [Equiv.coe_fn_symm_mk, dite_eq_right hjM]
      exact (measurable_pi_apply _).comp measurable_fst

private lemma condEntropyBits_subTuple_erase {Ω ι γ : Type*} {α : ι → Type*}
    [MeasurableSpace Ω] [DecidableEq ι] [∀ j, Fintype (α j)] [∀ j, MeasurableSpace (α j)]
    [∀ j, MeasurableSingletonClass (α j)] [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {X : ∀ j : ι, Ω → α j} {C : Ω → γ} {P : Measure Ω}
    (hX : ∀ j, AEMeasurable (X j) P) (hC : AEMeasurable C P) {G : Finset ι} {i : ι}
    (hi : i ∈ G) : condEntropyBits C (fun ω ↦ (X i ω, subTuple X (G.erase i) ω)) P =
      condEntropyBits C (subTuple X G) P :=
  condEntropyBits_comp_equiv_right (subTupleEraseEquiv α G hi) hC (aemeasurable_subTuple hX G)

section CondProbBasic
variable {Ω β δ η : Type*} [MeasurableSpace Ω]

/-- Discrete conditional probability $P(U \mid V, W) = P(U \mid W)$ on $\{V = v, W = w\}$. -/
def CondProbEq (U : Ω → β) (V : Ω → δ) (W : Ω → η) (P : Measure Ω) : Prop :=
  ∀ u v w, P.real (V ⁻¹' {v} ∩ W ⁻¹' {w}) ≠ 0 →
    P.real (U ⁻¹' {u} ∩ (V ⁻¹' {v} ∩ W ⁻¹' {w})) / P.real (V ⁻¹' {v} ∩ W ⁻¹' {w}) =
      P.real (U ⁻¹' {u} ∩ W ⁻¹' {w}) / P.real (W ⁻¹' {w})

/-- Definitional unfolding of `CondProbEq`. -/
lemma condProbEq_def (U : Ω → β) (V : Ω → δ) (W : Ω → η) (P : Measure Ω) :
    CondProbEq U V W P = (∀ u v w, P.real (V ⁻¹' {v} ∩ W ⁻¹' {w}) ≠ 0 →
      P.real (U ⁻¹' {u} ∩ (V ⁻¹' {v} ∩ W ⁻¹' {w})) / P.real (V ⁻¹' {v} ∩ W ⁻¹' {w}) =
        P.real (U ⁻¹' {u} ∩ W ⁻¹' {w}) / P.real (W ⁻¹' {w})) := (rfl)

/-- Cleared-denominator characterization of `CondProbEq` for any finite measure. -/
theorem condProbEq_iff_mul {U : Ω → β} {V : Ω → δ} {W : Ω → η} {P : Measure Ω}
    [IsFiniteMeasure P] : CondProbEq U V W P ↔ ∀ u v w,
      P.real (U ⁻¹' {u} ∩ (V ⁻¹' {v} ∩ W ⁻¹' {w})) * P.real (W ⁻¹' {w}) =
        P.real (U ⁻¹' {u} ∩ W ⁻¹' {w}) * P.real (V ⁻¹' {v} ∩ W ⁻¹' {w}) :=
  let hW {v w} (h : P.real (V ⁻¹' {v} ∩ W ⁻¹' {w}) ≠ 0) : P.real (W ⁻¹' {w}) ≠ 0 :=
    fun h0 ↦ h (measureReal_mono_null inter_subset_right h0)
  ⟨fun h u v w ↦ if h0 : P.real (V ⁻¹' {v} ∩ W ⁻¹' {w}) = 0 then
      by simp [h0, measureReal_mono_null inter_subset_right h0]
    else (div_eq_div_iff h0 (hW h0)).1 (h u v w h0),
    fun h u v w hVW ↦ (div_eq_div_iff hVW (hW hVW)).2 (h u v w)⟩

/-- Symmetry of `CondProbEq` in its first two random-variable arguments. -/
theorem condProbEq_symm {U : Ω → β} {V : Ω → δ} {W : Ω → η} {P : Measure Ω}
    [IsFiniteMeasure P] : CondProbEq U V W P ↔ CondProbEq V U W P := by
  rw [condProbEq_iff_mul, condProbEq_iff_mul]
  exact ⟨fun h v u w ↦ by rw [inter_left_comm (V ⁻¹' {v}), h u v w, mul_comm],
    fun h u v w ↦ by rw [inter_left_comm (U ⁻¹' {u}), h v u w, mul_comm]⟩
end CondProbBasic

private lemma measureReal_preimage_inter {Ω β : Type*} [MeasurableSpace Ω] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {U : Ω → β} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (s : Set β) [DecidablePred (· ∈ s)]
    (E : Set Ω) (hE : NullMeasurableSet E P) :
    P.real (U ⁻¹' s ∩ E) = ∑ u ∈ Finset.univ.filter (· ∈ s), P.real (U ⁻¹' {u} ∩ E) := by
  have hd : Set.Pairwise ((Finset.univ.filter (· ∈ s) : Finset β) : Set β)
      (Function.onFun (AEDisjoint P) fun u ↦ U ⁻¹' {u} ∩ E) := fun _ _ _ _ hne ↦
    Disjoint.aedisjoint (disjoint_left.2 fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1))
  rw [show U ⁻¹' s ∩ E = ⋃ u ∈ Finset.univ.filter (· ∈ s), (U ⁻¹' {u} ∩ E) by ext; simp,
    Measure.real, measure_biUnion_finset₀ hd fun u _ ↦ (hU.nullMeasurable
      (measurableSet_singleton u)).inter hE, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]; rfl

/-- Post-composition in the first argument preserves `CondProbEq`. -/
theorem condProbEq_comp_left {Ω β β' δ η : Type*} [MeasurableSpace Ω] [Finite β]
    [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace δ]
    [MeasurableSingletonClass δ] [MeasurableSpace η] [MeasurableSingletonClass η]
    {U : Ω → β} {V : Ω → δ} {W : Ω → η} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) (f : β → β')
    (h : CondProbEq U V W P) : CondProbEq (f ∘ U) V W P := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  rw [condProbEq_iff_mul] at h ⊢; intro y v w
  rw [show (f ∘ U) ⁻¹' {y} = U ⁻¹' (f ⁻¹' {y}) from rfl, measureReal_preimage_inter hU (f ⁻¹' {y})
      _ ((hV.nullMeasurable (measurableSet_singleton v)).inter (hW.nullMeasurable
        (measurableSet_singleton w))),
    measureReal_preimage_inter hU (f ⁻¹' {y}) _ (hW.nullMeasurable (measurableSet_singleton w)),
    Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ ↦ h u v w

/-- Post-composition by a bijection on the conditioning variable preserves `CondProbEq`. -/
theorem condProbEq_comp_equiv_cond {Ω β δ η η' : Type*} [MeasurableSpace Ω] {U : Ω → β}
    {V : Ω → δ} {W : Ω → η} {P : Measure Ω} (e : η ≃ η') (h : CondProbEq U V W P) :
    CondProbEq U V (e ∘ W) P := fun u v w' hVW ↦ by
  rw [show (e ∘ W) ⁻¹' {w'} = W ⁻¹' {e.symm w'} by ext; simp [e.eq_symm_apply]] at hVW ⊢
  exact h u v _ hVW

/-- Post-composition by a bijection on the second variable preserves `CondProbEq`. -/
theorem condProbEq_comp_equiv_right {Ω β δ δ' η : Type*} [MeasurableSpace Ω] {U : Ω → β}
    {V : Ω → δ} {W : Ω → η} {P : Measure Ω} (e : δ ≃ δ') (h : CondProbEq U V W P) :
    CondProbEq U (e ∘ V) W P := fun u v' w hVW ↦ by
  rw [show (e ∘ V) ⁻¹' {v'} = V ⁻¹' {e.symm v'} by ext; simp [e.eq_symm_apply]] at hVW ⊢
  exact h u _ w hVW

private lemma prod_preimage_inter_sets {Ω β₁ β₂ δ η : Type*} (U₁ : Ω → β₁) (U₂ : Ω → β₂)
    (V : Ω → δ) (W : Ω → η) (u₁ : β₁) (u₂ : β₂) (v : δ) (w : η) :
    ((fun ω ↦ (U₁ ω, U₂ ω)) ⁻¹' {(u₁, u₂)} ∩ (V ⁻¹' {v} ∩ W ⁻¹' {w}) = U₂ ⁻¹' {u₂} ∩ (V ⁻¹' {v} ∩
        (fun ω ↦ (U₁ ω, W ω)) ⁻¹' {(u₁, w)})) ∧ ((fun ω ↦ (U₁ ω, U₂ ω)) ⁻¹' {(u₁, u₂)} ∩
        W ⁻¹' {w} = U₂ ⁻¹' {u₂} ∩ (fun ω ↦ (U₁ ω, W ω)) ⁻¹' {(u₁, w)}) ∧ (V ⁻¹' {v} ∩ (fun ω ↦
        (U₁ ω, W ω)) ⁻¹' {(u₁, w)} = U₁ ⁻¹' {u₁} ∩ (V ⁻¹' {v} ∩ W ⁻¹' {w})) ∧ ((fun ω ↦ (U₁ ω,
        W ω)) ⁻¹' {(u₁, w)} = U₁ ⁻¹' {u₁} ∩ W ⁻¹' {w}) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext ω <;>
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Prod.mk.injEq] <;> tauto

/-- Weak union property: `CondProbEq (U₁, U₂) V W P` implies `CondProbEq U₂ V (U₁, W) P`. -/
theorem condProbEq_weak_union {Ω β₁ β₂ δ η : Type*} [MeasurableSpace Ω] [Finite β₁]
    [MeasurableSpace β₁] [MeasurableSingletonClass β₁] [Finite β₂] [MeasurableSpace β₂]
    [MeasurableSingletonClass β₂] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    [MeasurableSpace η] [MeasurableSingletonClass η] {U₁ : Ω → β₁} {U₂ : Ω → β₂} {V : Ω → δ}
    {W : Ω → η} {P : Measure Ω} [IsFiniteMeasure P] (hU₁ : AEMeasurable U₁ P)
    (hU₂ : AEMeasurable U₂ P) (hV : AEMeasurable V P) (hW : AEMeasurable W P)
    (h : CondProbEq (fun ω ↦ (U₁ ω, U₂ ω)) V W P) :
    CondProbEq U₂ V (fun ω ↦ (U₁ ω, W ω)) P := by
  have h1 : CondProbEq U₁ V W P := condProbEq_comp_left (hU₁.prodMk hU₂) hV hW Prod.fst h
  rw [condProbEq_iff_mul] at h h1 ⊢; intro u₂ v ⟨u₁, w⟩
  obtain ⟨hs1, hs2, hs3, hs4⟩ := prod_preimage_inter_sets U₁ U₂ V W u₁ u₂ v w
  have hm := h (u₁, u₂) v w; rw [hs1, hs2] at hm
  exact if hW0 : P.real (W ⁻¹' {w}) = 0 then by
    simp [measureReal_mono_null ((inter_subset_right.trans inter_subset_right).trans
      (hs4 ▸ inter_subset_right)) hW0,
      measureReal_mono_null (inter_subset_right.trans (hs4 ▸ inter_subset_right)) hW0]
  else mul_right_cancel₀ hW0 (by
    rw [mul_right_comm, congrArg P.real hs4, hm, hs3, mul_assoc _ _ (P.real (W ⁻¹' {w})),
      h1 u₁ v w]; ring)

/-- Contraction: `CondProbEq U₁ V W P` and `CondProbEq U₂ V (U₁, W) P` yield `(U₁, U₂)`. -/
theorem condProbEq_contraction {Ω β₁ β₂ δ η : Type*} [MeasurableSpace Ω]
    {U₁ : Ω → β₁} {U₂ : Ω → β₂} {V : Ω → δ} {W : Ω → η} {P : Measure Ω} [IsFiniteMeasure P]
    (h1 : CondProbEq U₁ V W P) (h2 : CondProbEq U₂ V (fun ω ↦ (U₁ ω, W ω)) P) :
    CondProbEq (fun ω ↦ (U₁ ω, U₂ ω)) V W P := by
  rw [condProbEq_iff_mul] at h1 h2 ⊢; rintro ⟨u₁, u₂⟩ v w
  obtain ⟨hs1, hs2, hs3, hs4⟩ := prod_preimage_inter_sets U₁ U₂ V W u₁ u₂ v w; rw [hs1, hs2]
  exact if h0 : P.real (U₁ ⁻¹' {u₁} ∩ W ⁻¹' {w}) = 0 then by
    simp [measureReal_mono_null ((inter_subset_right.trans inter_subset_right).trans hs4.subset)
      h0, measureReal_mono_null (inter_subset_right.trans hs4.subset) h0]
  else mul_right_cancel₀ h0 (by
    have hW := congrArg P.real hs4
    rw [mul_right_comm, ← hW, h2 u₂ v (u₁, w), hs3, mul_assoc, h1 u₁ v w, ← hW]; ring)

section CondProbInfo
variable {Ω β δ η : Type*} [MeasurableSpace Ω] [Fintype β] [MeasurableSpace β]
  [MeasurableSingletonClass β] [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
  [Fintype η] [MeasurableSpace η] [MeasurableSingletonClass η] {U : Ω → β} {V : Ω → δ}
  {W : Ω → η} {P : Measure Ω} [IsProbabilityMeasure P]

/-- `CondProbEq U V W P` holds iff conditional information gain $I(U; V \mid W) = 0$. -/
theorem condProbEq_iff_condInfoGainBits_eq_zero (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) : CondProbEq U V W P ↔ condInfoGainBits U V W P = 0 :=
  condProbEq_iff_mul.trans (condInfoGainBits_eq_zero_iff hU hV hW).symm

/-- `CondProbEq U V W P` holds iff $H(U \mid V, W) = H(U \mid W)$. -/
theorem condProbEq_iff_condEntropyBits_eq (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) : CondProbEq U V W P ↔
      condEntropyBits U (fun ω ↦ (V ω, W ω)) P = condEntropyBits U W P := by
  rw [condProbEq_iff_condInfoGainBits_eq_zero hU hV hW, condInfoGainBits_eq_sub hU hV hW,
    sub_eq_zero, eq_comm]

/-- `CondProbEq U V W P` holds iff $IG(U; V, W) = IG(U; W)$. -/
theorem condProbEq_iff_infoGainBits_eq (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    CondProbEq U V W P ↔ infoGainBits U (fun ω ↦ (V ω, W ω)) P = infoGainBits U W P := by
  rw [condProbEq_iff_condEntropyBits_eq hU hV hW, infoGainBits_def, infoGainBits_def]
  exact ⟨fun h ↦ by rw [h], fun h ↦ by linarith⟩
end CondProbInfo

private lemma condExp_indicator_eq_fiberRatio {Ω η : Type*} [MeasurableSpace Ω] [Finite η]
    [MeasurableSpace η] [MeasurableSingletonClass η] {W : Ω → η} (P : Measure Ω)
    [IsFiniteMeasure P] (hW : Measurable W) {A : Set Ω} (hA : MeasurableSet A) :
    P[A.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap W inferInstance] =ᵐ[P]
      fun ω ↦ P.real (A ∩ W ⁻¹' {W ω}) / P.real (W ⁻¹' {W ω}) := by
  classical
  let _ : Fintype η := Fintype.ofFinite η
  let g : η → ℝ := fun w ↦ P.real (A ∩ W ⁻¹' {w}) / P.real (W ⁻¹' {w})
  have hgM : Measurable g := Measurable.of_discrete
  have hgW : Integrable (g ∘ W) P := Integrable.of_bound
    (hgM.comp hW).stronglyMeasurable.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Function.comp_apply, Real.norm_of_nonneg (div_nonneg measureReal_nonneg
        measureReal_nonneg)]
      exact div_le_one_of_le₀ (measureReal_mono inter_subset_right) measureReal_nonneg)
  have hf : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) P := (integrable_const 1).indicator hA
  refine (ae_eq_condExp_of_forall_setIntegral_eq hW.comap_le hf (fun _ _ _ ↦ hgW.integrableOn)
    (fun _ ⟨B, _, hB⟩ _ ↦ ?_) (hgM.stronglyMeasurable.comp_measurable
      (comap_measurable W)).aestronglyMeasurable).symm
  subst hB; let S : Finset η := Finset.univ.filter (· ∈ B)
  have hd : Set.Pairwise (S : Set η) (Function.onFun Disjoint fun w ↦ W ⁻¹' {w}) :=
    fun _ _ _ _ hne ↦ disjoint_left.2 fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hWm (w) := hW (measurableSet_singleton w)
  rw [show W ⁻¹' B = ⋃ w ∈ S, W ⁻¹' {w} by ext; simp [S],
    integral_biUnion_finset S (fun w _ ↦ hWm w) hd (fun _ _ ↦ hgW.integrableOn),
    integral_biUnion_finset S (fun w _ ↦ hWm w) hd fun _ _ ↦ hf.integrableOn]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [setIntegral_congr_fun (hWm w) (g := fun _ ↦ g w) fun ω hω ↦ by
      dsimp; rw [show W ω = w from hω],
    setIntegral_const, smul_eq_mul, setIntegral_indicator hA, setIntegral_const,
    smul_eq_mul, mul_one, inter_comm (W ⁻¹' {w}) A]
  exact if hw0 : P.real (W ⁻¹' {w}) = 0 then by
    simp [g, hw0, measureReal_mono_null inter_subset_right hw0] else mul_div_cancel₀ _ hw0

/-- Bridge from `CondProbEq` to `CondIndepFun` on a standard Borel finite measure space. -/
theorem condProbEq_iff_condIndepFun {Ω β δ η : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Finite δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    [Finite η] [MeasurableSpace η] [MeasurableSingletonClass η]
    {U : Ω → β} {V : Ω → δ} {W : Ω → η} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    CondProbEq U V W P ↔ U ⟂ᵢ[W, hW; P] V := by
  classical
  let _ : Fintype β := Fintype.ofFinite β; let _ : Fintype δ := Fintype.ofFinite δ
  let _ : Fintype η := Fintype.ofFinite η; let hWs w := hW (measurableSet_singleton w)
  let hce := fun {A} hA ↦ condExp_indicator_eq_fiberRatio P hW (A := A) hA
  let hUs u := hU (measurableSet_singleton u); let hVs v := hV (measurableSet_singleton v)
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul hU hV]
  refine ⟨fun h s t hs ht ↦ ?_, fun h ↦ condProbEq_iff_mul.2 fun u v w ↦ ?_⟩
  · have hst (w : η) : P.real (U ⁻¹' s ∩ V ⁻¹' t ∩ W ⁻¹' {w}) * P.real (W ⁻¹' {w}) =
        P.real (U ⁻¹' s ∩ W ⁻¹' {w}) * P.real (V ⁻¹' t ∩ W ⁻¹' {w}) := by
      have hWw := (hWs w).nullMeasurableSet (μ := P)
      rw [inter_assoc, measureReal_preimage_inter hU.aemeasurable s _ (((hV ht).inter
          (hWs w)).nullMeasurableSet (μ := P)), measureReal_preimage_inter hU.aemeasurable
        s _ hWw, measureReal_preimage_inter hV.aemeasurable t _ hWw, Finset.sum_mul]
      simp_rw [inter_left_comm (U ⁻¹' {_}) (V ⁻¹' t), measureReal_preimage_inter hV.aemeasurable
        t _ (((hUs _).inter (hWs w)).nullMeasurableSet (μ := P)), Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
        rw [inter_left_comm (V ⁻¹' {v})]; exact condProbEq_iff_mul.1 h u v w
    have hnz : ∀ᵐ ω ∂P, P.real (W ⁻¹' {W ω}) ≠ 0 := by
      let Z := Finset.univ.filter (fun w : η ↦ P.real (W ⁻¹' {w}) = 0)
      rw [ae_iff, show {ω | ¬ P.real (W ⁻¹' {W ω}) ≠ 0} = ⋃ w ∈ Z, W ⁻¹' {w} by ext; simp [Z]]
      exact (measure_biUnion_null_iff Z.countable_toSet).2 fun w hw ↦ ((ENNReal.toReal_eq_zero_iff
        _).1 (Finset.mem_filter.1 hw).2).resolve_right (measure_ne_top P _)
    filter_upwards [hce ((hU hs).inter (hV ht)), hce (hU hs), hce (hV ht), hnz] with ω h1 h2 h3 hω
    rw [h1, h2, h3]; field_simp [hω]; exact hst (W ω)
  · exact if hw : P.real (W ⁻¹' {w}) = 0 then by
      simp [measureReal_mono_null (inter_subset_right.trans inter_subset_right) hw,
        measureReal_mono_null inter_subset_right hw]
    else by
      have hw0 : P (W ⁻¹' {w}) ≠ 0 := fun h0 ↦ hw (by simp [Measure.real, h0])
      have hcomb : ∀ᵐ ω ∂P, ω ∈ W ⁻¹' {w} →
          P.real (U ⁻¹' {u} ∩ (V ⁻¹' {v} ∩ W ⁻¹' {w})) * P.real (W ⁻¹' {w}) =
            P.real (U ⁻¹' {u} ∩ W ⁻¹' {w}) * P.real (V ⁻¹' {v} ∩ W ⁻¹' {w}) := by
        filter_upwards [h {u} {v} (measurableSet_singleton u) (measurableSet_singleton v),
          hce ((hUs u).inter (hVs v)), hce (hUs u), hce (hVs v)] with ω hae h1 h2 h3 hmem
        rw [h1, h2, h3, show W ω = w from hmem, inter_assoc] at hae; field_simp [hw] at hae
        exact hae
      by_contra hne
      exact hw0 (measure_mono_null (by intro ω hω h'; exact hne (h' hω)) (ae_iff.1 hcomb))

end SubTuplesAndCondProbEq

section RelevanceDefinitionsAndTrichotomy
variable {Ω ι γ : Type*} {α : ι → Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- Complement attribute subset $S_i = A \setminus \{A_i\}$ in a finite index type `ι`. -/
def complementFinset (i : ι) : Finset ι := Finset.univ.erase i

/-- Definitional unfolding of `complementFinset`. -/
lemma complementFinset_def (i : ι) :
    (complementFinset i : Finset ι) = Finset.univ.erase i := (rfl)

/-- Membership in `complementFinset i` is inequality with `i`. -/
@[simp] theorem mem_complementFinset (i j : ι) : j ∈ complementFinset i ↔ j ≠ i := by
  rw [complementFinset_def]; simp

section RelevanceCore
variable (X : ∀ i : ι, Ω → α i) (C : Ω → γ) (P : Measure Ω)

/-- Strong relevance of feature `i`: $P(C \mid X_i, S_i) \neq P(C \mid S_i)$. -/
def IsStronglyRelevant (i : ι) : Prop := ¬ CondProbEq C (X i) (subTuple X (complementFinset i)) P

/-- Definitional unfolding of `IsStronglyRelevant`. -/
lemma isStronglyRelevant_def (i : ι) :
    IsStronglyRelevant X C P i = ¬ CondProbEq C (X i) (subTuple X (complementFinset i)) P := (rfl)

/-- Equivalence unfolding `IsStronglyRelevant`. -/
@[simp] theorem isStronglyRelevant_iff (i : ι) : IsStronglyRelevant X C P i ↔
    ¬ CondProbEq C (X i) (subTuple X (complementFinset i)) P := Iff.rfl

/-- Weak relevance of `i`: $P(C \mid X_i, S_i) = P(C \mid S_i)$, some $S' \subset S_i$ differs. -/
def IsWeaklyRelevant (i : ι) : Prop := CondProbEq C (X i) (subTuple X (complementFinset i)) P ∧
  ∃ S' ⊂ complementFinset i, ¬ CondProbEq C (X i) (subTuple X S') P

/-- Definitional unfolding of `IsWeaklyRelevant`. -/
lemma isWeaklyRelevant_def (i : ι) : IsWeaklyRelevant X C P i =
    (CondProbEq C (X i) (subTuple X (complementFinset i)) P ∧
      ∃ S' ⊂ complementFinset i, ¬ CondProbEq C (X i) (subTuple X S') P) := (rfl)

/-- Equivalence unfolding `IsWeaklyRelevant`. -/
@[simp] theorem isWeaklyRelevant_iff (i : ι) : IsWeaklyRelevant X C P i ↔
    CondProbEq C (X i) (subTuple X (complementFinset i)) P ∧
      ∃ S' ⊂ complementFinset i, ¬ CondProbEq C (X i) (subTuple X S') P := Iff.rfl

/-- Strict (`S' ⊂ S_i`) and non-strict (`S' ⊆ S_i`) subsets are equivalent in weak relevance. -/
theorem isWeaklyRelevant_iff_exists_subset (i : ι) :
    IsWeaklyRelevant X C P i ↔ CondProbEq C (X i) (subTuple X (complementFinset i)) P ∧
      ∃ S' ⊆ complementFinset i, ¬ CondProbEq C (X i) (subTuple X S') P :=
  ⟨fun ⟨h, S', hss, hne⟩ ↦ ⟨h, S', hss.subset, hne⟩, fun ⟨h, S', hsub, hne⟩ ↦
    ⟨h, S', ssubset_iff_subset_ne.2 ⟨hsub, by rintro rfl; exact hne h⟩, hne⟩⟩

/-- Irrelevance of feature `i`: $P(C \mid X_i, S') = P(C \mid S')$ for all $S' \subseteq S_i$. -/
def IsIrrelevant (i : ι) : Prop :=
  ∀ S' ⊆ complementFinset i, CondProbEq C (X i) (subTuple X S') P

/-- Definitional unfolding of `IsIrrelevant`. -/
lemma isIrrelevant_def (i : ι) : IsIrrelevant X C P i =
    (∀ S' ⊆ complementFinset i, CondProbEq C (X i) (subTuple X S') P) := (rfl)

/-- Equivalence unfolding `IsIrrelevant`. -/
@[simp] theorem isIrrelevant_iff (i : ι) : IsIrrelevant X C P i ↔
    ∀ S' ⊆ complementFinset i, CondProbEq C (X i) (subTuple X S') P := Iff.rfl

/-- Every feature is strongly relevant, weakly relevant, or irrelevant. -/
theorem relevance_trichotomy (i : ι) :
    IsStronglyRelevant X C P i ∨ IsWeaklyRelevant X C P i ∨ IsIrrelevant X C P i := by
  by_cases hf : CondProbEq C (X i) (subTuple X (complementFinset i)) P
  · by_cases hi : ∀ S' ⊆ complementFinset i, CondProbEq C (X i) (subTuple X S') P
    · exact Or.inr (Or.inr hi)
    · push Not at hi
      exact Or.inr (Or.inl ((isWeaklyRelevant_iff_exists_subset X C P i).2 ⟨hf, hi⟩))
  · exact Or.inl hf

/-- Strong relevance and weak relevance are mutually exclusive. -/
theorem not_isStronglyRelevant_and_isWeaklyRelevant (i : ι) :
    ¬ (IsStronglyRelevant X C P i ∧ IsWeaklyRelevant X C P i) := fun ⟨hs, hw⟩ ↦ hs hw.1

/-- Strong relevance and irrelevance are mutually exclusive. -/
theorem not_isStronglyRelevant_and_isIrrelevant (i : ι) :
    ¬ (IsStronglyRelevant X C P i ∧ IsIrrelevant X C P i) :=
  fun ⟨hs, hi⟩ ↦ hs (hi (complementFinset i) Subset.rfl)

/-- Weak relevance and irrelevance are mutually exclusive. -/
theorem not_isWeaklyRelevant_and_isIrrelevant (i : ι) :
    ¬ (IsWeaklyRelevant X C P i ∧ IsIrrelevant X C P i) :=
  fun ⟨⟨_, S', hss, hne⟩, hi⟩ ↦ hne (hi S' hss.subset)

/-- Weak relevance holds iff a feature is neither strongly relevant nor irrelevant. -/
theorem isWeaklyRelevant_iff_not_isStronglyRelevant_and_not_isIrrelevant (i : ι) :
    IsWeaklyRelevant X C P i ↔ ¬ IsStronglyRelevant X C P i ∧ ¬ IsIrrelevant X C P i :=
  ⟨fun hw ↦ ⟨fun hs ↦ not_isStronglyRelevant_and_isWeaklyRelevant X C P i ⟨hs, hw⟩,
    fun hi ↦ not_isWeaklyRelevant_and_isIrrelevant X C P i ⟨hw, hi⟩⟩, fun ⟨hns, hni⟩ ↦ by
    rcases relevance_trichotomy X C P i with hs | hw | hi <;>
      [exact absurd hs hns; exact hw; exact absurd hi hni]⟩
end RelevanceCore

section InfoMeasures
variable [∀ j, Fintype (α j)] [∀ j, MeasurableSpace (α j)] [∀ j, MeasurableSingletonClass (α j)]
  [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
  {X : ∀ j : ι, Ω → α j} {C : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- A feature is strongly relevant iff $I(C; X_i \mid S_i) > 0$. -/
theorem isStronglyRelevant_iff_condInfoGainBits_pos (hX : ∀ j, AEMeasurable (X j) P)
    (hC : AEMeasurable C P) (i : ι) : IsStronglyRelevant X C P i ↔
      0 < condInfoGainBits C (X i) (subTuple X (complementFinset i)) P := by
  rw [isStronglyRelevant_iff, condProbEq_iff_condInfoGainBits_eq_zero hC (hX i)
    (aemeasurable_subTuple hX _)]
  exact ⟨fun h ↦ lt_of_le_of_ne (condInfoGainBits_nonneg hC (hX i)
    (aemeasurable_subTuple hX _)) (Ne.symm h), ne_of_gt⟩

/-- A feature is strongly relevant iff $H(C \mid A) < H(C \mid S_i)$. -/
theorem isStronglyRelevant_iff_condEntropyBits_lt (hX : ∀ j, AEMeasurable (X j) P)
    (hC : AEMeasurable C P) (i : ι) : IsStronglyRelevant X C P i ↔
      condEntropyBits C (subTuple X Finset.univ) P <
        condEntropyBits C (subTuple X (complementFinset i)) P := by
  rw [isStronglyRelevant_iff_condInfoGainBits_pos hX hC i, condInfoGainBits_eq_sub hC (hX i)
    (aemeasurable_subTuple hX _), complementFinset_def,
    condEntropyBits_subTuple_erase hX hC (Finset.mem_univ i), sub_pos]

/-- A feature is strongly relevant iff $IG(C; S_i) < IG(C; A)$. -/
theorem isStronglyRelevant_iff_infoGainBits_lt (hX : ∀ j, AEMeasurable (X j) P)
    (hC : AEMeasurable C P) (i : ι) : IsStronglyRelevant X C P i ↔
      infoGainBits C (subTuple X (complementFinset i)) P <
        infoGainBits C (subTuple X Finset.univ) P := by
  rw [isStronglyRelevant_iff_condEntropyBits_lt hX hC i, infoGainBits_def, infoGainBits_def]
  exact (sub_lt_sub_iff_left (entropyBits C P)).symm

/-- Discarding a weakly relevant feature from $A$ preserves $H(C \mid A) = H(C \mid S_i)$. -/
theorem isWeaklyRelevant_condEntropyBits_eq (hX : ∀ j, AEMeasurable (X j) P)
    (hC : AEMeasurable C P) {i : ι} (hw : IsWeaklyRelevant X C P i) :
    condEntropyBits C (subTuple X Finset.univ) P =
      condEntropyBits C (subTuple X (complementFinset i)) P := by
  rw [← condEntropyBits_subTuple_erase hX hC (Finset.mem_univ i)]
  exact (condProbEq_iff_condEntropyBits_eq hC (hX i) (aemeasurable_subTuple hX _)).1 hw.1

/-- Discarding a weakly relevant feature from $A$ preserves $IG(C; A) = IG(C; S_i)$. -/
theorem isWeaklyRelevant_infoGainBits_eq (hX : ∀ j, AEMeasurable (X j) P) (hC : AEMeasurable C P)
    {i : ι} (hw : IsWeaklyRelevant X C P i) : infoGainBits C (subTuple X Finset.univ) P =
      infoGainBits C (subTuple X (complementFinset i)) P := by
  rw [infoGainBits_def, infoGainBits_def, isWeaklyRelevant_condEntropyBits_eq hX hC hw]

/-- Adding/removing an irrelevant feature preserves $H(C \mid \{i\} \cup S') = H(C \mid S')$. -/
theorem isIrrelevant_condEntropyBits_eq (hX : ∀ j, AEMeasurable (X j) P) (hC : AEMeasurable C P)
    {i : ι} (hi : IsIrrelevant X C P i) {S' : Finset ι} (hS' : S' ⊆ complementFinset i) :
    condEntropyBits C (subTuple X (insert i S')) P = condEntropyBits C (subTuple X S') P := by
  have hsub := condEntropyBits_subTuple_erase hX hC (G := insert i S')
    (Finset.mem_insert_self i S')
  rw [Finset.erase_insert fun hm ↦ (mem_complementFinset i i).1 (hS' hm) rfl] at hsub
  exact hsub.symm.trans ((condProbEq_iff_condEntropyBits_eq hC (hX i)
    (aemeasurable_subTuple hX S')).1 (hi S' hS'))

/-- Adding/removing an irrelevant feature preserves $IG(C; \{i\} \cup S') = IG(C; S')$. -/
theorem isIrrelevant_infoGainBits_eq (hX : ∀ j, AEMeasurable (X j) P) (hC : AEMeasurable C P)
    {i : ι} (hi : IsIrrelevant X C P i) {S' : Finset ι} (hS' : S' ⊆ complementFinset i) :
    infoGainBits C (subTuple X (insert i S')) P = infoGainBits C (subTuple X S') P := by
  rw [infoGainBits_def, infoGainBits_def, isIrrelevant_condEntropyBits_eq hX hC hi hS']
end InfoMeasures
end RelevanceDefinitionsAndTrichotomy

section MarkovBlanketAndRedundancy
variable {Ω ι γ : Type*} {α : ι → Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- Literal Markov blanket formula: $M \subset S_i$ and
$P(A - M - \{A_i\} \mid A, M) = P(A - M - \{A_i\} \mid M)$. -/
def IsLiteralMarkovBlanket (X : ∀ i : ι, Ω → α i) (P : Measure Ω) (i : ι) (M : Finset ι) : Prop :=
  M ⊂ complementFinset i ∧
    CondProbEq (subTuple X (complementFinset i \ M)) (subTuple X Finset.univ) (subTuple X M) P

/-- Definitional unfolding of `IsLiteralMarkovBlanket`. -/
lemma isLiteralMarkovBlanket_def (X : ∀ i : ι, Ω → α i) (P : Measure Ω) (i : ι) (M : Finset ι) :
    IsLiteralMarkovBlanket X P i M = (M ⊂ complementFinset i ∧ CondProbEq
      (subTuple X (complementFinset i \ M)) (subTuple X Finset.univ) (subTuple X M) P) := (rfl)

/-- Equivalence unfolding `IsLiteralMarkovBlanket`. -/
@[simp] theorem isLiteralMarkovBlanket_iff (X : ∀ i : ι, Ω → α i) (P : Measure Ω) (i : ι)
    (M : Finset ι) : IsLiteralMarkovBlanket X P i M ↔ M ⊂ complementFinset i ∧ CondProbEq
      (subTuple X (complementFinset i \ M)) (subTuple X Finset.univ) (subTuple X M) P := Iff.rfl

/-- The literal Markov blanket formula forces $H(A - M - \{i\} \mid M) = 0$. -/
theorem condEntropyBits_eq_zero_of_isLiteralMarkovBlanket [∀ j, Fintype (α j)]
    [∀ j, MeasurableSpace (α j)] [∀ j, MeasurableSingletonClass (α j)]
    {X : ∀ j : ι, Ω → α j} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ j, AEMeasurable (X j) P) {i : ι} {M : Finset ι}
    (hM : IsLiteralMarkovBlanket X P i M) :
    condEntropyBits (subTuple X (complementFinset i \ M)) (subTuple X M) P = 0 :=
  ((condProbEq_iff_condEntropyBits_eq (aemeasurable_subTuple hX _) (aemeasurable_subTuple hX _)
    (aemeasurable_subTuple hX _)).1 hM.2).symm.trans (condEntropyBits_comp_self
    (g := fun (p : (∀ j : ↥(Finset.univ : Finset ι), α j.1) × (∀ j : M, α j.1))
      (j : ↥(complementFinset i \ M)) ↦ p.1 ⟨j.1, Finset.mem_univ j.1⟩)
    (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_fst)
    ((aemeasurable_subTuple hX _).prodMk (aemeasurable_subTuple hX _)))

/-- Repaired Koller--Sahami / Yu--Liu Markov blanket condition: $M \subseteq S_i$ and
$(A \setminus (M \cup \{A_i\}), C) \perp A_i \mid M$. -/
def IsMarkovBlanket (X : ∀ i : ι, Ω → α i) (C : Ω → γ) (P : Measure Ω) (i : ι)
    (M : Finset ι) : Prop := M ⊆ complementFinset i ∧
  CondProbEq (fun ω ↦ (subTuple X (complementFinset i \ M) ω, C ω)) (X i) (subTuple X M) P

/-- Definitional unfolding of `IsMarkovBlanket`. -/
lemma isMarkovBlanket_def (X : ∀ i : ι, Ω → α i) (C : Ω → γ) (P : Measure Ω) (i : ι)
    (M : Finset ι) : IsMarkovBlanket X C P i M = (M ⊆ complementFinset i ∧ CondProbEq
      (fun ω ↦ (subTuple X (complementFinset i \ M) ω, C ω)) (X i) (subTuple X M) P) := (rfl)

/-- Equivalence unfolding `IsMarkovBlanket`. -/
@[simp] theorem isMarkovBlanket_iff (X : ∀ i : ι, Ω → α i) (C : Ω → γ) (P : Measure Ω) (i : ι)
    (M : Finset ι) : IsMarkovBlanket X C P i M ↔ M ⊆ complementFinset i ∧ CondProbEq
      (fun ω ↦ (subTuple X (complementFinset i \ M) ω, C ω)) (X i) (subTuple X M) P := Iff.rfl

section MarkovBlanketProps
variable [∀ j, Finite (α j)] [∀ j, MeasurableSpace (α j)] [∀ j, MeasurableSingletonClass (α j)]
  [Finite γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
  {X : ∀ j : ι, Ω → α j} {C : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]

/-- Under $P(C \mid X_i, S_i) = P(C \mid S_i)$, `IsMarkovBlanket` drops the class variable $C$. -/
theorem isMarkovBlanket_iff_withoutClass_of_condProbEq_full (hX : ∀ j, AEMeasurable (X j) P)
    (hC : AEMeasurable C P) {i : ι} {M : Finset ι}
    (hfull : CondProbEq C (X i) (subTuple X (complementFinset i)) P) :
    IsMarkovBlanket X C P i M ↔ M ⊆ complementFinset i ∧
      CondProbEq (subTuple X (complementFinset i \ M)) (X i) (subTuple X M) P :=
  ⟨fun ⟨hMS, hRC⟩ ↦ ⟨hMS, condProbEq_comp_left ((aemeasurable_subTuple hX _).prodMk hC)
    (hX i) (aemeasurable_subTuple hX _) Prod.fst hRC⟩, fun ⟨hMS, hR⟩ ↦ ⟨hMS,
    condProbEq_contraction hR ((rfl : (fun ω ↦ (subTuple X (complementFinset i \ M) ω,
      subTuple X M ω)) = (subTuplePartitionEquiv α hMS) ∘ subTuple X (complementFinset i)) ▸
      condProbEq_comp_equiv_cond (subTuplePartitionEquiv α hMS).toEquiv hfull)⟩⟩

/-- Any feature admitting a Markov blanket cannot be strongly relevant. -/
theorem not_isStronglyRelevant_of_isMarkovBlanket (hX : ∀ j, AEMeasurable (X j) P)
    (hC : AEMeasurable C P) {i : ι} {M : Finset ι} (hM : IsMarkovBlanket X C P i M) :
    ¬ IsStronglyRelevant X C P i := by
  rw [isStronglyRelevant_iff, not_not]; let e := subTuplePartitionEquiv α hM.1
  exact (funext fun ω ↦ (e.left_inv (subTuple X (complementFinset i) ω)).symm :
      subTuple X (complementFinset i) = e.symm ∘ fun ω ↦
        (subTuple X (complementFinset i \ M) ω, subTuple X M ω)) ▸
    condProbEq_comp_equiv_cond e.symm.toEquiv (condProbEq_weak_union
      (aemeasurable_subTuple hX _) hC (hX i) (aemeasurable_subTuple hX M) hM.2)
end MarkovBlanketProps

private lemma pi_uniformBool_real (E : Set (Fin 3 → Bool)) [DecidablePred (· ∈ E)] :
    (Measure.pi fun _ : Fin 3 ↦ uniformBoolMeasure).real E = ∑ b₀ : Bool, ∑ b₁ : Bool,
      ∑ b₂ : Bool, if ![b₀, b₁, b₂] ∈ E then (8 : ℝ)⁻¹ else 0 := by
  let P₃ : Measure (Fin 3 → Bool) := Measure.pi fun _ ↦ uniformBoolMeasure
  have hsing (ω : Fin 3 → Bool) : (P₃ {ω}).toReal = (8 : ℝ)⁻¹ := by
    rw [Measure.pi_singleton, Fin.prod_univ_three, uniformBoolMeasure_singleton,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
  have hE : P₃.real E = ∑ ω : Fin 3 → Bool, if ω ∈ E then (8 : ℝ)⁻¹ else 0 := by
    conv_lhs => rw [Measure.real, show E = ((Finset.univ.filter (· ∈ E) : Finset _) : Set _) by
      ext; simp, ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P₃ _,
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> first | exact hsing ω | rfl
  let e : Bool × Bool × Bool ≃ (Fin 3 → Bool) := ⟨fun t ↦ ![t.1, t.2.1, t.2.2],
    fun ω ↦ (ω 0, ω 1, ω 2), fun ⟨_, _, _⟩ ↦ rfl, fun ω ↦ funext fun i ↦ by fin_cases i <;> rfl⟩
  rw [hE, ← e.sum_comp]; simp_rw [Fintype.sum_prod_type]; rfl

/-- Counterexample refuting `IsLiteralMarkovBlanket` on three independent fair coins. -/
theorem not_isLiteralMarkovBlanket_of_indepFairCoins :
    let X : ∀ _ : Fin 3, (Fin 3 → Bool) → Bool := fun i ↦ Function.eval i
    let P : Measure (Fin 3 → Bool) := Measure.pi fun _ : Fin 3 ↦ uniformBoolMeasure
    let M : Finset (Fin 3) := {1}
    let C : (Fin 3 → Bool) → Bool := fun ω ↦ ω 1
    M ⊂ complementFinset (0 : Fin 3) ∧
      CondProbEq (subTuple X (complementFinset 0 \ M)) (X 0) (subTuple X M) P ∧
      IsMarkovBlanket X C P 0 M ∧ ¬ IsLiteralMarkovBlanket X P 0 M := by
  classical
  intro X P M C; have hss : M ⊂ complementFinset (0 : Fin 3) := by decide
  have hU (b₀ b₁ b₂) (u : ↥(complementFinset 0 \ M) → Bool) : ![b₀, b₁, b₂] ∈
      subTuple X (complementFinset 0 \ M) ⁻¹' {u} ↔ b₂ = u ⟨2, by decide⟩ :=
    ⟨fun h ↦ congrFun h ⟨2, by decide⟩, fun h ↦ funext fun ⟨j, hj⟩ ↦ by
      fin_cases j <;> first | exact absurd hj (by decide) | exact h⟩
  have hW (b₀ b₁ b₂) (w : ↥M → Bool) : ![b₀, b₁, b₂] ∈ subTuple X M ⁻¹' {w} ↔
      b₁ = w ⟨1, by decide⟩ :=
    ⟨fun h ↦ congrFun h ⟨1, by decide⟩, fun h ↦ funext fun ⟨j, hj⟩ ↦ by
      fin_cases j <;> first | exact absurd hj (by decide) | exact h⟩
  have hcond : CondProbEq (subTuple X (complementFinset 0 \ M)) (X 0) (subTuple X M) P := by
    rw [condProbEq_iff_mul]; intro u v w
    rw [pi_uniformBool_real, pi_uniformBool_real, pi_uniformBool_real, pi_uniformBool_real]
    cases v <;> cases hu : u ⟨2, by decide⟩ <;> cases hw : w ⟨1, by decide⟩ <;>
      simp [hU, hW, hu, hw, X] <;> norm_num
  let UV := fun ω ↦ (subTuple X (complementFinset 0 \ M) ω, C ω)
  have hblanket : IsMarkovBlanket X C P 0 M := ⟨hss.subset, condProbEq_iff_mul.2 fun ⟨u, c⟩ v w ↦
    if hc : c = w ⟨1, by decide⟩ then by
      have h2 : UV ⁻¹' {(u, c)} ∩ subTuple X M ⁻¹' {w} =
          subTuple X (complementFinset 0 \ M) ⁻¹' {u} ∩ subTuple X M ⁻¹' {w} := by
        ext ω; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Prod.mk.injEq, UV, C]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
          fun h ↦ ⟨⟨h.1, (congrFun h.2 ⟨1, by decide⟩).trans hc.symm⟩, h.2⟩⟩
      rw [inter_left_comm, h2, inter_left_comm]; exact (condProbEq_iff_mul.1 hcond) u v w
    else by
      have h0 : UV ⁻¹' {(u, c)} ∩ subTuple X M ⁻¹' {w} = ∅ := eq_empty_iff_forall_notMem.2
        fun ω ⟨h1, h2⟩ ↦ hc ((Prod.ext_iff.1 h1).2.symm.trans (congrFun h2 ⟨1, by decide⟩))
      rw [inter_left_comm _ (X 0 ⁻¹' {v}), h0, inter_empty, measureReal_empty]; simp⟩
  refine ⟨hss, hcond, hblanket, fun hlit ↦ ?_⟩
  have hV (b₀ b₁ b₂) : ![b₀, b₁, b₂] ∈ subTuple X Finset.univ ⁻¹' {fun _ ↦ true} ↔
      b₀ = true ∧ b₁ = true ∧ b₂ = true := ⟨fun h ↦ ⟨congrFun h ⟨0, by decide⟩,
    congrFun h ⟨1, by decide⟩, congrFun h ⟨2, by decide⟩⟩,
    fun ⟨_, _, _⟩ ↦ funext fun ⟨j, _⟩ ↦ by fin_cases j <;> assumption⟩
  have hm := (condProbEq_iff_mul.1 hlit.2) (fun _ ↦ true) (fun _ ↦ true) (fun _ ↦ true)
  rw [pi_uniformBool_real, pi_uniformBool_real, pi_uniformBool_real, pi_uniformBool_real] at hm
  simp [hU, hV, hW] at hm; norm_num at hm

/-- Redundant `i ∈ G`: weakly relevant with a Markov blanket $M \subseteq G \setminus \{i\}$. -/
def IsRedundantIn (X : ∀ i : ι, Ω → α i) (C : Ω → γ) (P : Measure Ω)
    (G : Finset ι) (i : ι) : Prop :=
  i ∈ G ∧ IsWeaklyRelevant X C P i ∧ ∃ M ⊆ G.erase i, IsMarkovBlanket X C P i M

/-- Definitional unfolding of `IsRedundantIn`. -/
lemma isRedundantIn_def (X : ∀ i : ι, Ω → α i) (C : Ω → γ) (P : Measure Ω)
    (G : Finset ι) (i : ι) : IsRedundantIn X C P G i =
      (i ∈ G ∧ IsWeaklyRelevant X C P i ∧ ∃ M ⊆ G.erase i, IsMarkovBlanket X C P i M) := (rfl)

/-- Equivalence unfolding `IsRedundantIn`. -/
@[simp] theorem isRedundantIn_iff (X : ∀ i : ι, Ω → α i) (C : Ω → γ) (P : Measure Ω)
    (G : Finset ι) (i : ι) : IsRedundantIn X C P G i ↔
      i ∈ G ∧ IsWeaklyRelevant X C P i ∧ ∃ M ⊆ G.erase i, IsMarkovBlanket X C P i M := Iff.rfl

/-- Removing a redundant feature `i` from `G` preserves
$P(C \mid X_i, G \setminus \{i\}) = P(C \mid G \setminus \{i\})$. -/
theorem condProbEq_of_isRedundantIn [∀ j, Finite (α j)] [∀ j, MeasurableSpace (α j)]
    [∀ j, MeasurableSingletonClass (α j)] [Finite γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {X : ∀ j : ι, Ω → α j} {C : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : ∀ j, AEMeasurable (X j) P) (hC : AEMeasurable C P)
    {G : Finset ι} {i : ι} (hred : IsRedundantIn X C P G i) :
    CondProbEq C (X i) (subTuple X (G.erase i)) P := by
  rcases hred with ⟨_, _, M, hMG, hM⟩
  have hsub : G.erase i \ M ⊆ complementFinset i \ M := Finset.sdiff_subset_sdiff
    (fun j hj ↦ (mem_complementFinset i j).2 (Finset.ne_of_mem_erase hj)) Subset.rfl
  let e := subTuplePartitionEquiv α hMG
  exact (funext fun ω ↦ (e.left_inv (subTuple X (G.erase i) ω)).symm :
      subTuple X (G.erase i) = e.symm ∘ fun ω ↦
        (subTuple X (G.erase i \ M) ω, subTuple X M ω)) ▸
    condProbEq_comp_equiv_cond e.symm.toEquiv (condProbEq_weak_union
      (aemeasurable_subTuple hX _) hC (hX i) (aemeasurable_subTuple hX M)
      (condProbEq_comp_left ((aemeasurable_subTuple hX _).prodMk hC) (hX i)
        (aemeasurable_subTuple hX M) (Prod.map (fun x (j : ↥(G.erase i \ M)) ↦
          x ⟨j.1, hsub j.2⟩) id) hM.2))

section RedundantInfo
variable [∀ j, Fintype (α j)] [∀ j, MeasurableSpace (α j)] [∀ j, MeasurableSingletonClass (α j)]
  [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
  {X : ∀ j : ι, Ω → α j} {C : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Discarding redundant `i` from `G` preserves $H(C \mid G) = H(C \mid G \setminus \{i\})$. -/
theorem isRedundantIn_condEntropyBits_eq (hX : ∀ j, AEMeasurable (X j) P) (hC : AEMeasurable C P)
    {G : Finset ι} {i : ι} (hred : IsRedundantIn X C P G i) :
    condEntropyBits C (subTuple X G) P = condEntropyBits C (subTuple X (G.erase i)) P := by
  rw [← condEntropyBits_subTuple_erase hX hC hred.1]
  exact (condProbEq_iff_condEntropyBits_eq hC (hX i)
    (aemeasurable_subTuple hX (G.erase i))).1 (condProbEq_of_isRedundantIn hX hC hred)

/-- Discarding redundant `i` from `G` preserves $IG(C; G) = IG(C; G \setminus \{i\})$. -/
theorem isRedundantIn_infoGainBits_eq (hX : ∀ j, AEMeasurable (X j) P) (hC : AEMeasurable C P)
    {G : Finset ι} {i : ι} (hred : IsRedundantIn X C P G i) :
    infoGainBits C (subTuple X G) P = infoGainBits C (subTuple X (G.erase i)) P := by
  rw [infoGainBits_def, infoGainBits_def, isRedundantIn_condEntropyBits_eq hX hC hred]
end RedundantInfo
end MarkovBlanketAndRedundancy

/-- Joint `Fin 4 → Bool` witness inhabiting all relevance, blanket, and redundancy predicates. -/
theorem exists_joint_featureRelevance_witness :
    let X : ∀ _ : Fin 4, (Fin 4 → Bool) → Bool := fun i ↦ Function.eval i
    let C : (Fin 4 → Bool) → Bool × Bool := fun ω ↦ (ω 0, ω 1)
    ∃ P : Measure (Fin 4 → Bool), IsProbabilityMeasure P ∧
      IsStronglyRelevant X C P 0 ∧ IsWeaklyRelevant X C P 1 ∧ IsWeaklyRelevant X C P 2 ∧
      IsIrrelevant X C P 3 ∧ IsMarkovBlanket X C P 2 {1} ∧ IsRedundantIn X C P Finset.univ 2 := by
  classical
  intro X C; let f : (Fin 3 → Bool) → (Fin 4 → Bool) := fun t ↦ ![t 0, t 1, t 1, t 2]
  let P : Measure (Fin 4 → Bool) := (Measure.pi fun _ ↦ uniformBoolMeasure).map f
  have hPp : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_discrete (f := f)).aemeasurable).2 inferInstance
  have hPr (E : Set (Fin 4 → Bool)) : P.real E = ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₃ : Bool,
      if ![b₀, b₁, b₁, b₃] ∈ E then (8 : ℝ)⁻¹ else 0 := by
    rw [Measure.real, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      ← Measure.real, pi_uniformBool_real]; rfl
  have heq (E₁ E₂) (h : ∀ b₀ b₁ b₃, ![b₀, b₁, b₁, b₃] ∈ E₁ ↔ ![b₀, b₁, b₁, b₃] ∈ E₂) :
      P.real E₁ = P.real E₂ := by rw [hPr, hPr]; simp only [Fintype.sum_bool, h]
  have hdet {β δ η : Type} (U : (Fin 4 → Bool) → β) (V : (Fin 4 → Bool) → δ)
      (W : (Fin 4 → Bool) → η) (g : η → δ) (hfg : ∀ b₀ b₁ b₃, V ![b₀, b₁, b₁, b₃] =
        g (W ![b₀, b₁, b₁, b₃])) : CondProbEq U V W P := condProbEq_iff_mul.2 fun u v w ↦
    if hv : v = g w then by
      have he (A) : P.real (A ∩ (V ⁻¹' {v} ∩ W ⁻¹' {w})) = P.real (A ∩ W ⁻¹' {w}) :=
        heq _ _ fun _ _ _ ↦ ⟨fun ⟨hA, _, hw⟩ ↦ ⟨hA, hw⟩,
          fun ⟨hA, hw⟩ ↦ ⟨hA, (hfg _ _ _).trans ((congrArg g hw).trans hv.symm), hw⟩⟩
      rw [he (U ⁻¹' {u}), ← univ_inter (V ⁻¹' {v} ∩ W ⁻¹' {w}), he univ, univ_inter]
    else by
      have h0 : P.real (V ⁻¹' {v} ∩ W ⁻¹' {w}) = 0 := (heq (V ⁻¹' {v} ∩ W ⁻¹' {w}) ∅
        fun _ _ _ ↦ ⟨fun ⟨hv', hw⟩ ↦ hv (hv'.symm.trans ((hfg _ _ _).trans (congrArg g hw))),
          False.elim⟩).trans measureReal_empty
      simp [h0, measureReal_mono_null inter_subset_right h0]
  have hS0 : IsStronglyRelevant X C P 0 := fun h ↦ by
    have hs := (condProbEq_iff_mul.1 h) (true, true) false (fun _ ↦ true)
    have hw (b₀ b₁ b₃ : Bool) : ![b₀, b₁, b₁, b₃] ∈ subTuple X (complementFinset 0) ⁻¹'
        {fun _ ↦ true} ↔ b₁ = true ∧ b₃ = true := ⟨fun w ↦ ⟨congrFun w ⟨1, by decide⟩,
      congrFun w ⟨3, by decide⟩⟩, fun ⟨_, _⟩ ↦ funext fun ⟨j, hj⟩ ↦ by
      fin_cases j <;> first | exact absurd hj (by decide) | assumption⟩
    simp_rw [hPr] at hs; simp [hw, C, X] at hs
  have hweak (j : Fin 4) (hfj : ∀ b₀ b₁ b₃ : Bool, ![b₀, b₁, b₁, b₃] j = b₁) :
      ¬ CondProbEq C (X j) (subTuple X ({0} : Finset (Fin 4))) P := fun h ↦ by
    have hs := (condProbEq_iff_mul.1 h) (true, true) false (fun _ ↦ true)
    have hw0 (b₀ b₁ b₃ : Bool) : ![b₀, b₁, b₁, b₃] ∈ subTuple X ({0} : Finset (Fin 4)) ⁻¹'
        {fun _ ↦ true} ↔ b₀ = true := ⟨fun hw ↦ congrFun hw ⟨0, by decide⟩,
      fun h0 ↦ funext fun ⟨k, hk⟩ ↦ (Finset.mem_singleton.1 hk).symm ▸ h0⟩
    simp_rw [hPr] at hs; simp [hw0, X, hfj, C] at hs
  have h1 : IsWeaklyRelevant X C P 1 := ⟨hdet C (X 1) (subTuple X (complementFinset 1))
    (fun w ↦ w ⟨2, by decide⟩) fun _ _ _ ↦ rfl, {0}, by decide, hweak 1 fun _ _ _ ↦ rfl⟩
  have h2 : IsWeaklyRelevant X C P 2 := ⟨hdet C (X 2) (subTuple X (complementFinset 2))
    (fun w ↦ w ⟨1, by decide⟩) fun _ _ _ ↦ rfl, {0}, by decide, hweak 2 fun _ _ _ ↦ rfl⟩
  have h3 : IsIrrelevant X C P 3 := fun S' hS' ↦ condProbEq_iff_mul.2 fun c v w ↦ by
    have h3n : (3 : Fin 4) ∉ S' := fun hm ↦ (mem_complementFinset 3 3).1 (hS' hm) rfl
    have hE2 (b₀ b₁ b₃ b₃' : Bool) : ![b₀, b₁, b₁, b₃] ∈ subTuple X S' ⁻¹' {w} ↔
        ![b₀, b₁, b₁, b₃'] ∈ subTuple X S' ⁻¹' {w} := (congrArg (· ∈ ({w} : Set _))
      (funext fun ⟨j, hj⟩ ↦ by fin_cases j <;> first | rfl | exact absurd hj h3n :
        subTuple X S' ![b₀, b₁, b₁, b₃] = subTuple X S' ![b₀, b₁, b₁, b₃'])).to_iff
    have hi3 (E) (hE : ∀ b₀ b₁ b₃ b₃', ![b₀, b₁, b₁, b₃] ∈ E ↔ ![b₀, b₁, b₁, b₃'] ∈ E) :
        P.real (E ∩ X 3 ⁻¹' {v}) = (2 : ℝ)⁻¹ * P.real E := by
      simp only [hPr, Finset.mul_sum]; refine Finset.sum_congr rfl fun b₀ _ ↦
        Finset.sum_congr rfl fun b₁ _ ↦ ?_
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, X, Function.eval,
        show ∀ b₃ : Bool, ![b₀, b₁, b₁, b₃] 3 = b₃ from fun _ ↦ rfl, Fintype.sum_bool,
        hE b₀ b₁ true false]
      by_cases hm : ![b₀, b₁, b₁, false] ∈ E <;> cases v <;> simp [hm] <;> norm_num
    rw [show C ⁻¹' {c} ∩ (X 3 ⁻¹' {v} ∩ subTuple X S' ⁻¹' {w}) =
        (C ⁻¹' {c} ∩ subTuple X S' ⁻¹' {w}) ∩ X 3 ⁻¹' {v} by ext; simp; tauto,
      hi3 _ fun _ _ _ _ ↦ and_congr_right fun _ ↦ hE2 _ _ _ _,
      inter_comm (X 3 ⁻¹' {v}), hi3 _ hE2]; ring
  have h2m : IsMarkovBlanket X C P 2 {1} :=
    ⟨by decide, hdet (fun ω ↦ (subTuple X (complementFinset 2 \ {1}) ω, C ω))
      (X 2) (subTuple X {1}) (fun w ↦ w ⟨1, Finset.mem_singleton_self 1⟩) fun _ _ _ ↦ rfl⟩
  exact ⟨P, hPp, hS0, h1, h2, h3, h2m, ⟨Finset.mem_univ 2, h2, {1}, by decide, h2m⟩⟩

end Papers.arxiv_2403_18685
end
