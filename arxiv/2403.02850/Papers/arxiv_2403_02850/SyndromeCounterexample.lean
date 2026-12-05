module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gastón De Boni Rovella, Meryem Benammar,
   Tarik Benaddi, Hugo Meric, "Scalable Syndrome-based Neural Decoders for Bit-Interleaved Coded
   Modulations", arXiv:2403.02850 (v1), https://arxiv.org/abs/2403.02850. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2403_02850.SufficientStatistics

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Counterexample to Unconditional Theorem 2 Under Codeword-Dependent Reliabilities

This module provides a rigorous `PMF`-backed probability-space counterexample demonstrating the
mathematical gap in Theorem 2 (`\label{thm:sufficient_statistic}`, Eq. (15)) and Appendix B
lines 397–400 of De Boni Rovella et al. (`arXiv:2403.02850v1`) when bit-LLR reliabilities
$|\boldsymbol{L}|$ depend on the transmitted codeword $\boldsymbol{C}$ (as noted in Section III-C
line 200).

On the genuine $(2, 1)$ repetition code `repetitionCode21 : BinaryBlockCodeWithPseudoInv 2 1`
with uniform message $U \sim \mathrm{Unif}(\{0,1\})$ and bit-flip noise
$\boldsymbol{W}^b = \boldsymbol{L}^b \oplus \mathrm{encode}(U) \sim \mathrm{Bern}(1/4)^{\otimes 2}$
independent of $U$ (satisfying Theorem 1 Eq. (7) identically), assigning reliability weights
$P(|\boldsymbol{L}| = (1, 1) \mid c_0 = 0) = 2/3$ and
$P(|\boldsymbol{L}| = (1, 1) \mid c_0 = 1) = 1/3$ yields exact `condDistrib` posteriors:
- $P_{\boldsymbol{W}_u^b | |\boldsymbol{L}|, \mathrm{H}\boldsymbol{L}^b, \mathrm{A}\boldsymbol{L}^b}
  ((1) \mid (1,1), (1), (0)) = 1/3$,
- $P_{\boldsymbol{W}_u^b | |\boldsymbol{L}|, \mathrm{H}\boldsymbol{L}^b, \mathrm{A}\boldsymbol{L}^b}
  ((1) \mid (1,1), (1), (1)) = 2/3$,
- $P_{\boldsymbol{W}_u^b | |\boldsymbol{L}|, \mathrm{H}\boldsymbol{L}^b}
  ((1) \mid (1,1), (1)) = 1/2$,

refuting both conditional independence `A ⟂ᵢ[(|L|, H L^b); μ] W_u^b` and the Theorem 2 equality
`∀ᵐ l ∂(μ.map L), condDistrib W_u L μ l = condDistrib W_u RS μ (vecReliability l, ...)`.

## Main declarations

- `Papers.«arxiv-2403.02850».ceJointMeasure`,
  `Papers.«arxiv-2403.02850».ceJointMeasure_fst_eq_uniform`,
  `Papers.«arxiv-2403.02850».ceJointMeasure_bitFlip_indep_and_bernoulli`,
  `Papers.«arxiv-2403.02850».ce_condDistrib_prod_a0`,
  `Papers.«arxiv-2403.02850».ce_condDistrib_prod_a1`,
  `Papers.«arxiv-2403.02850».ce_condDistrib_rs`,
  `Papers.«arxiv-2403.02850».ce_condDistrib_L`,
  `Papers.«arxiv-2403.02850».not_sufficient_statistic_of_codeword_dependent_reliability`,
  `Papers.«arxiv-2403.02850».not_condIndepFun_of_codeword_dependent_reliability`

## Formalization notes

Documents the discrepancy recorded in Section 1 of `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2403_02850

section Counterexample

/-- Finite discrete sample-index space `(U, b, W^b)` for the counterexample. -/
abbrev CEIndex : Type := (Fin 1 → ZMod 2) × Bool × (Fin 2 → ZMod 2)

/-- Unit reliability vector $(1, 1) \in \mathbb{R}^2$ for the counterexample. -/
def ceRelUnit : Fin 2 → ℝ := fun _ ↦ 1

/-- Secondary reliability vector $(2, 2) \in \mathbb{R}^2$ for the counterexample. -/
def ceRelTwo : Fin 2 → ℝ := fun _ ↦ 2

/-- Memoryless $\mathrm{Bern}(1/4)^{\otimes 2}$ bit-flip weight in `ℝ≥0`. -/
noncomputable def ceFlipWeightNN (wB : Fin 2 → ZMod 2) : ℝ≥0 :=
  (if wB 0 = 1 then (1 / 4 : ℝ≥0) else 3 / 4) *
    (if wB 1 = 1 then (1 / 4 : ℝ≥0) else 3 / 4)

/-- Codeword-dependent reliability weight in `ℝ≥0`: $2/3$ vs. $1/3$ depending on $u_0 = c_0$. -/
noncomputable def ceRelWeightNN (u : Fin 1 → ZMod 2) (b : Bool) : ℝ≥0 :=
  if u 0 = 0 then (if b then (2 / 3 : ℝ≥0) else 1 / 3)
  else (if b then (1 / 3 : ℝ≥0) else 2 / 3)

/-- Joint `ℝ≥0` probability weight on `(Fin 1 → ZMod 2) × Bool × (Fin 2 → ZMod 2)`. -/
noncomputable def cePMFFunNN (x : CEIndex) : ℝ≥0 :=
  (1 / 2 : ℝ≥0) * ceRelWeightNN x.1 x.2.1 * ceFlipWeightNN x.2.2

private lemma sum_zmod2_eq {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    ∑ a : ZMod 2, f a = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

private lemma sum_fin1_eq {α : Type*} [AddCommMonoid α] (f : (Fin 1 → ZMod 2) → α) :
    ∑ u : Fin 1 → ZMod 2, f u = f ![0] + f ![1] := by
  let e : ZMod 2 ≃ (Fin 1 → ZMod 2) :=
    { toFun := fun a _ ↦ a
      invFun := fun u ↦ u 0
      left_inv := fun _ ↦ rfl
      right_inv := fun u ↦ funext fun i ↦ by fin_cases i; rfl }
  rw [← e.sum_comp, sum_zmod2_eq]
  congr 1 <;> apply congrArg f <;> ext i <;> fin_cases i <;> rfl

private lemma sum_fin2_eq {α : Type*} [AddCommMonoid α] (f : (Fin 2 → ZMod 2) → α) :
    ∑ w : Fin 2 → ZMod 2, f w = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  let e : ZMod 2 × ZMod 2 ≃ (Fin 2 → ZMod 2) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun w ↦ (w 0, w 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun w ↦ funext fun i ↦ by fin_cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type, sum_zmod2_eq]
  simp_rw [sum_zmod2_eq]
  simp only [e, Equiv.coe_fn_mk, add_assoc]

private lemma sum_bool_eq {α : Type*} [AddCommMonoid α] (f : Bool → α) :
    ∑ b : Bool, f b = f true + f false := by
  rw [show (Finset.univ : Finset Bool) = {true, false} by decide, Finset.sum_pair (by decide)]

private lemma ceFlipWeightNN_sum : ∑ wB : Fin 2 → ZMod 2, ceFlipWeightNN wB = 1 := by
  rw [sum_fin2_eq]; ext; simp [ceFlipWeightNN]; norm_num

private lemma ceRelWeightNN_sum (u : Fin 1 → ZMod 2) : ∑ b : Bool, ceRelWeightNN u b = 1 := by
  rw [sum_bool_eq]; ext; by_cases h : u 0 = 0 <;> simp [ceRelWeightNN, h] <;> norm_num

private lemma cePMFFunNN_sum : ∑ x : CEIndex, cePMFFunNN x = 1 := by
  rw [Fintype.sum_prod_type, sum_fin1_eq]
  have hrow : ∀ u : Fin 1 → ZMod 2,
      (∑ x : Bool × (Fin 2 → ZMod 2), cePMFFunNN (u, x)) = (1 / 2 : ℝ≥0) := by
    intro u
    rw [Fintype.sum_prod_type]
    simp_rw [cePMFFunNN, ← Finset.mul_sum, ceFlipWeightNN_sum, mul_one,
      ← Finset.mul_sum, ceRelWeightNN_sum, mul_one]
  rw [hrow ![0], hrow ![1]]
  ext; norm_num

/-- Discrete joint `PMF` over `(U, b, W^b)` for the counterexample. -/
noncomputable def cePMF : PMF CEIndex :=
  ⟨fun x ↦ (cePMFFunNN x : ℝ≥0∞), by
    have h1 : (∑ x : CEIndex, (cePMFFunNN x : ℝ≥0∞)) = 1 := by exact_mod_cast cePMFFunNN_sum
    simpa only [h1] using hasSum_fintype fun x : CEIndex ↦ (cePMFFunNN x : ℝ≥0∞)⟩

@[simp]
theorem cePMF_apply (x : CEIndex) : cePMF x = (cePMFFunNN x : ℝ≥0∞) := rfl

/-- Embedding `(U, b, W^b) ↦ (U, reconstructVecLLR (encode U + W^b) r_b)` into
`(Fin 1 → ZMod 2) × (Fin 2 → ℝ)`. -/
noncomputable def ceEmbed (x : CEIndex) : (Fin 1 → ZMod 2) × (Fin 2 → ℝ) :=
  (x.1, reconstructVecLLR (repetitionCode21.encode x.1 + x.2.2)
    (if x.2.1 then ceRelUnit else ceRelTwo))

private lemma vecReliability_reconstruct_pos (lB : Fin 2 → ZMod 2) {r : Fin 2 → ℝ}
    (hr : ∀ i, 0 ≤ r i) :
    vecReliability (reconstructVecLLR lB r) = r := by
  ext i
  rw [vecReliability_apply, llrReliability_def, reconstructVecLLR_apply, reconstructLLR_def]
  split_ifs <;> simp [abs_of_nonneg (hr i)]

private lemma vecHardDecision_reconstruct_pos (lB : Fin 2 → ZMod 2) {r : Fin 2 → ℝ}
    (hr : ∀ i, 0 < r i) :
    vecHardDecision (reconstructVecLLR lB r) = lB := by
  ext i
  rw [vecHardDecision_apply, llrHardDecision_def, reconstructVecLLR_apply, reconstructLLR_def]
  have hri : 0 < r i := hr i
  by_cases h1 : lB i = 1
  · simp [h1, hri]
  · have h0 : lB i = 0 := by
      rcases zmod2_eq_zero_or_one (lB i) with h | h
      · exact h
      · exact absurd h h1
    simp [h0, not_lt.mpr hri.le]

private lemma ceRel_pos (b : Bool) (i : Fin 2) : 0 < (if b then ceRelUnit else ceRelTwo) i := by
  cases b <;> norm_num [ceRelUnit, ceRelTwo]

private lemma ceRel_nonneg (b : Bool) (i : Fin 2) :
    0 ≤ (if b then ceRelUnit else ceRelTwo) i :=
  (ceRel_pos b i).le

private lemma vecReliability_ceEmbed (x : CEIndex) :
    vecReliability (ceEmbed x).2 = if x.2.1 then ceRelUnit else ceRelTwo :=
  vecReliability_reconstruct_pos _ (ceRel_nonneg x.2.1)

private lemma vecHardDecision_ceEmbed (x : CEIndex) :
    vecHardDecision (ceEmbed x).2 = repetitionCode21.encode x.1 + x.2.2 :=
  vecHardDecision_reconstruct_pos _ (ceRel_pos x.2.1)

/-- `ceEmbed` is injective on `CEIndex`. -/
theorem ceEmbed_injective : Function.Injective ceEmbed := by
  rintro ⟨u₁, b₁, w₁⟩ ⟨u₂, b₂, w₂⟩ h
  have hu : u₁ = u₂ := congrArg Prod.fst h
  subst hu
  have hl : (ceEmbed (u₁, b₁, w₁)).2 = (ceEmbed (u₁, b₂, w₂)).2 := congrArg Prod.snd h
  have hr := congrArg vecReliability hl
  rw [vecReliability_ceEmbed, vecReliability_ceEmbed] at hr
  have hr0 := congrFun hr 0
  have hb : b₁ = b₂ := by
    cases b₁ <;> cases b₂ <;> simp [ceRelUnit, ceRelTwo] at hr0 ⊢
  subst hb
  have hd := congrArg vecHardDecision hl
  rw [vecHardDecision_ceEmbed, vecHardDecision_ceEmbed] at hd
  have hw : w₁ = w₂ := by
    simpa [zmod2_vec_add_cancel_left] using congrArg (repetitionCode21.encode u₁ + ·) hd
  subst hw; rfl

/-- Joint probability measure `μ` on `Ω = (Fin 1 → ZMod 2) × (Fin 2 → ℝ)` induced by `cePMF`. -/
noncomputable def ceJointMeasure : Measure ((Fin 1 → ZMod 2) × (Fin 2 → ℝ)) :=
  cePMF.toMeasure.map ceEmbed

instance instIsProbabilityMeasureCEJoint : IsProbabilityMeasure ceJointMeasure := by
  unfold ceJointMeasure; infer_instance

private lemma ceJointMeasure_map_singleton {δ : Type*} [MeasurableSpace δ]
    [MeasurableSingletonClass δ] {f : (Fin 1 → ZMod 2) × (Fin 2 → ℝ) → δ}
    (hf : Measurable f) (y : δ) (S : Finset CEIndex)
    (hS : ∀ x : CEIndex, x ∈ S ↔ f (ceEmbed x) = y) :
    (ceJointMeasure.map f) {y} = ∑ x ∈ S, (cePMFFunNN x : ℝ≥0∞) := by
  classical
  rw [ceJointMeasure, Measure.map_map hf Measurable.of_discrete,
    Measure.map_apply (hf.comp Measurable.of_discrete) (measurableSet_singleton y),
    PMF.toMeasure_apply_fintype]
  have hsub : (Finset.univ.filter fun x : CEIndex ↦ f (ceEmbed x) = y) = S := by
    ext x; simp [hS]
  rw [← hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [Set.indicator_apply]

private lemma measure_eq_of_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (h : ∀ a : α, μ {a} = ν {a}) :
    μ = ν := by
  classical
  cases nonempty_fintype α
  ext S _
  let F : Finset α := Finset.univ.filter (· ∈ S)
  have hSF : S = ⋃ a ∈ F, ({a} : Set α) := by ext a; simp [F]
  rw [hSF, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _),
    measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _)]
  exact Finset.sum_congr rfl fun a _ ↦ h a

private lemma ceRel_eq_ceRelUnit_iff (b : Bool) :
    (if b then ceRelUnit else ceRelTwo) = ceRelUnit ↔ b = true := by
  cases b
  · constructor
    · intro h; exfalso; have h0 := congrFun h 0; norm_num [ceRelUnit, ceRelTwo] at h0
    · intro h; exact absurd h (by decide)
  · simp

/-- `U = Prod.fst` has exact uniform distribution `uniformMessageMeasure 1`. -/
theorem ceJointMeasure_fst_eq_uniform :
    ceJointMeasure.map Prod.fst = uniformMessageMeasure 1 := by
  refine measure_eq_of_singleton fun u ↦ ?_
  let S : Finset CEIndex := Finset.univ.map ⟨fun p : Bool × (Fin 2 → ZMod 2) ↦ (u, p.1, p.2),
    fun _ _ h ↦ Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1
      (Prod.mk.inj (Prod.mk.inj h).2).2⟩
  have hS : ∀ x : CEIndex, x ∈ S ↔ (ceEmbed x).1 = u := by
    rintro ⟨u', b, w⟩
    simp only [S, Finset.mem_map, Finset.mem_univ, true_and]
    change (∃ a : Bool × (Fin 2 → ZMod 2), (u, a.1, a.2) = (u', b, w)) ↔ u' = u
    exact ⟨fun ⟨⟨_, _⟩, h⟩ ↦ (Prod.mk.inj h).1.symm, fun hu ↦ ⟨(b, w), hu ▸ rfl⟩⟩
  rw [ceJointMeasure_map_singleton measurable_fst u S hS, Finset.sum_map]
  have hsum_nn : ∑ x : Bool × (Fin 2 → ZMod 2), cePMFFunNN (u, x.1, x.2) = (1 / 2 : ℝ≥0) := by
    rw [Fintype.sum_prod_type, sum_bool_eq]
    simp only [cePMFFunNN, ← Finset.mul_sum, ceFlipWeightNN_sum, mul_one]
    have hrel : ceRelWeightNN u true + ceRelWeightNN u false = 1 := by
      rw [← sum_bool_eq]; exact ceRelWeightNN_sum u
    calc
      (1 / 2 : ℝ≥0) * ceRelWeightNN u true + (1 / 2 : ℝ≥0) * ceRelWeightNN u false
        = (1 / 2 : ℝ≥0) * (ceRelWeightNN u true + ceRelWeightNN u false) := by ring
      _ = 1 / 2 := by rw [hrel, mul_one]
  have hsum_en : (∑ x : Bool × (Fin 2 → ZMod 2), (cePMFFunNN (u, x.1, x.2) : ℝ≥0∞)) =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [← hsum_nn]; push_cast; rfl
  change (∑ x : Bool × (Fin 2 → ZMod 2), (cePMFFunNN (u, x.1, x.2) : ℝ≥0∞)) = _
  rw [hsum_en, uniformMessageMeasure_singleton]
  norm_num

/-- Under `ceJointMeasure`, the bit-flip vector `W_b = L^b + encode U` is independent of `U` and
follows the exact memoryless $\mathrm{Bern}(1/4)^{\otimes 2}$ law. -/
theorem ceJointMeasure_bitFlip_indep_and_bernoulli :
    let U : (Fin 1 → ZMod 2) × (Fin 2 → ℝ) → Fin 1 → ZMod 2 := Prod.fst
    let W_b : (Fin 1 → ZMod 2) × (Fin 2 → ℝ) → Fin 2 → ZMod 2 :=
      fun ω ↦ vecHardDecision ω.2 + repetitionCode21.encode ω.1
    let q : I := ⟨1 / 4, by norm_num⟩
    IndepFun U W_b ceJointMeasure ∧
      ceJointMeasure.map W_b =
        Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.bernoulliMeasure (1 : ZMod 2) 0 q := by
  intro U W_b q
  have hWb_m : Measurable W_b :=
    (measurable_vecHardDecision.comp measurable_snd).add
      (Measurable.of_discrete.comp measurable_fst)
  have hWb_embed : ∀ x : CEIndex, W_b (ceEmbed x) = x.2.2 := by
    intro x
    change vecHardDecision (ceEmbed x).2 + repetitionCode21.encode (ceEmbed x).1 = x.2.2
    rw [vecHardDecision_ceEmbed, show (ceEmbed x).1 = x.1 from rfl,
      add_comm (repetitionCode21.encode x.1)]
    exact zmod2_vec_add_cancel_right x.2.2 (repetitionCode21.encode x.1)
  have hjoint_sing : ∀ (u : Fin 1 → ZMod 2) (w : Fin 2 → ZMod 2),
      (ceJointMeasure.map (fun ω ↦ (U ω, W_b ω))) {(u, w)} =
        ((1 / 2 : ℝ≥0) * ceFlipWeightNN w : ℝ≥0∞) := by
    intro u w
    let S : Finset CEIndex := Finset.univ.map
      ⟨fun b : Bool ↦ (u, b, w), fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1⟩
    have hS : ∀ x : CEIndex, x ∈ S ↔ (U (ceEmbed x), W_b (ceEmbed x)) = (u, w) := by
      rintro ⟨u', b, w'⟩
      simp only [S, Finset.mem_map, Finset.mem_univ, true_and, hWb_embed]
      constructor
      · rintro ⟨b', h⟩
        rcases Prod.mk.inj h with ⟨hu, hbw⟩
        rcases Prod.mk.inj hbw with ⟨hb, hw⟩
        subst hu hb hw; simp [U, ceEmbed]
      · intro h; rcases Prod.mk.inj h with ⟨hu, hw⟩; exact ⟨b, by subst hu hw; rfl⟩
    rw [ceJointMeasure_map_singleton (measurable_fst.prodMk hWb_m) (u, w) S hS, Finset.sum_map]
    simp only [cePMFFunNN]
    change (∑ b : Bool,
        (((1 / 2 : ℝ≥0) * ceRelWeightNN u b * ceFlipWeightNN w : ℝ≥0) : ℝ≥0∞)) = _
    rw [sum_bool_eq, ← ENNReal.coe_add]
    congr 1
    have hrel : ceRelWeightNN u true + ceRelWeightNN u false = 1 := by
      rw [← sum_bool_eq]; exact ceRelWeightNN_sum u
    calc
      (1 / 2 : ℝ≥0) * ceRelWeightNN u true * ceFlipWeightNN w +
          (1 / 2 : ℝ≥0) * ceRelWeightNN u false * ceFlipWeightNN w
        = (1 / 2 : ℝ≥0) * (ceRelWeightNN u true + ceRelWeightNN u false) * ceFlipWeightNN w := by
          ring
      _ = (1 / 2 : ℝ≥0) * ceFlipWeightNN w := by rw [hrel, mul_one]
  have hWb_sing : ∀ w : Fin 2 → ZMod 2,
      (ceJointMeasure.map W_b) {w} = (ceFlipWeightNN w : ℝ≥0∞) := by
    intro w
    let S : Finset CEIndex := Finset.univ.map ⟨fun p : (Fin 1 → ZMod 2) × Bool ↦ (p.1, p.2, w),
      fun _ _ h ↦ Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1⟩
    have hS : ∀ x : CEIndex, x ∈ S ↔ W_b (ceEmbed x) = w := by
      rintro ⟨u', b, w'⟩
      simp only [S, Finset.mem_map, Finset.mem_univ, true_and, hWb_embed]
      constructor
      · rintro ⟨⟨u₁, b₁⟩, h⟩
        rcases Prod.mk.inj h with ⟨hu, hbw⟩
        rcases Prod.mk.inj hbw with ⟨hb, hw⟩
        subst hu hb hw; rfl
      · intro hw; exact ⟨(u', b), by subst hw; rfl⟩
    rw [ceJointMeasure_map_singleton hWb_m w S hS, Finset.sum_map, Fintype.sum_prod_type,
      sum_fin1_eq]
    simp only [sum_bool_eq, cePMFFunNN]
    change ((((1 / 2 : ℝ≥0) * ceRelWeightNN ![0] true * ceFlipWeightNN w +
        (1 / 2 : ℝ≥0) * ceRelWeightNN ![0] false * ceFlipWeightNN w) +
        ((1 / 2 : ℝ≥0) * ceRelWeightNN ![1] true * ceFlipWeightNN w +
        (1 / 2 : ℝ≥0) * ceRelWeightNN ![1] false * ceFlipWeightNN w) : ℝ≥0) : ℝ≥0∞) =
      (ceFlipWeightNN w : ℝ≥0∞)
    have hrow : ∀ u : Fin 1 → ZMod 2,
        (1 / 2 : ℝ≥0) * ceRelWeightNN u true * ceFlipWeightNN w +
          (1 / 2 : ℝ≥0) * ceRelWeightNN u false * ceFlipWeightNN w =
        (1 / 2 : ℝ≥0) * ceFlipWeightNN w := fun u ↦ by
      have hrel : ceRelWeightNN u true + ceRelWeightNN u false = 1 := by
        rw [← sum_bool_eq]; exact ceRelWeightNN_sum u
      calc
        (1 / 2 : ℝ≥0) * ceRelWeightNN u true * ceFlipWeightNN w +
            (1 / 2 : ℝ≥0) * ceRelWeightNN u false * ceFlipWeightNN w
          = (1 / 2 : ℝ≥0) * (ceRelWeightNN u true + ceRelWeightNN u false) * ceFlipWeightNN w := by
            ring
        _ = (1 / 2 : ℝ≥0) * ceFlipWeightNN w := by rw [hrel, mul_one]
    rw [hrow ![0], hrow ![1]]
    congr 1
    calc
      (1 / 2 : ℝ≥0) * ceFlipWeightNN w + (1 / 2 : ℝ≥0) * ceFlipWeightNN w
        = ((1 / 2 : ℝ≥0) + 1 / 2) * ceFlipWeightNN w := by ring
      _ = ceFlipWeightNN w := by
          have : (1 / 2 : ℝ≥0) + 1 / 2 = 1 := NNReal.coe_injective (by norm_num)
          rw [this, one_mul]
  have hpi : ceJointMeasure.map W_b =
      Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.bernoulliMeasure (1 : ZMod 2) 0 q := by
    refine measure_eq_of_singleton fun w ↦ ?_
    rw [hWb_sing w, Measure.pi_singleton, Fin.prod_univ_two, ceFlipWeightNN, ENNReal.coe_mul]
    congr 1 <;>
    · rcases zmod2_eq_zero_or_one (w _) with h | h
      · rw [h, bernoulliMeasure_apply_of_notMem_of_mem q (measurableSet_singleton 0)
          (Set.mem_singleton_iff.not.mpr (by decide)) (Set.mem_singleton 0)]
        simp only [zero_ne_one, ↓reduceIte]
        exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (NNReal.coe_injective (by simp [q]; norm_num))
      · rw [h, bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton 1)
          (Set.mem_singleton 1) (Set.mem_singleton_iff.not.mpr (by decide))]
        simp only [↓reduceIte]
        exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (NNReal.coe_injective (by simp [q]))
  refine ⟨?_, hpi⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable hWb_m.aemeasurable]
  refine measure_eq_of_singleton fun ⟨u, w⟩ ↦ ?_
  have hL : (ceJointMeasure.map (fun ω ↦ (U ω, W_b ω))) ({u} ×ˢ {w}) =
      ((1 / 2 : ℝ≥0) * ceFlipWeightNN w : ℝ≥0∞) := by
    rw [Set.singleton_prod_singleton]; exact hjoint_sing u w
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, ceJointMeasure_fst_eq_uniform, hL,
    hWb_sing w, uniformMessageMeasure_singleton]
  congr 1; simp [one_div, ENNReal.coe_inv]

/-- Counterexample reliability-and-syndrome observable
$(|\boldsymbol{L}|, \mathrm{H}\boldsymbol{L}^b)$. -/
noncomputable def ceRS (ω : (Fin 1 → ZMod 2) × (Fin 2 → ℝ)) :
    (Fin 2 → ℝ) × (Fin 1 → ZMod 2) :=
  (vecReliability ω.2, repetitionCode21.parityCheck (vecHardDecision ω.2))

/-- Counterexample pseudo-inverse observable $\mathrm{A}\boldsymbol{L}^b$. -/
noncomputable def ceA (ω : (Fin 1 → ZMod 2) × (Fin 2 → ℝ)) : Fin 1 → ZMod 2 :=
  repetitionCode21.pseudoInv (vecHardDecision ω.2)

/-- Counterexample information-bit noise observable
$\boldsymbol{W}_u^b = \mathrm{A}(\boldsymbol{L}^b \oplus \mathrm{encode}(U))$. -/
noncomputable def ceWu (ω : (Fin 1 → ZMod 2) × (Fin 2 → ℝ)) : Fin 1 → ZMod 2 :=
  repetitionCode21.messageBitFlipNoise (vecHardDecision ω.2 + repetitionCode21.encode ω.1)

@[simp]
theorem ceRS_apply (ω : (Fin 1 → ZMod 2) × (Fin 2 → ℝ)) :
    ceRS ω = (vecReliability ω.2, repetitionCode21.parityCheck (vecHardDecision ω.2)) := rfl

@[simp]
theorem ceA_apply (ω : (Fin 1 → ZMod 2) × (Fin 2 → ℝ)) :
    ceA ω = repetitionCode21.pseudoInv (vecHardDecision ω.2) := rfl

@[simp]
theorem ceWu_apply (ω : (Fin 1 → ZMod 2) × (Fin 2 → ℝ)) :
    ceWu ω = repetitionCode21.messageBitFlipNoise
      (vecHardDecision ω.2 + repetitionCode21.encode ω.1) := rfl

@[fun_prop]
theorem ce_measurable_RS : Measurable ceRS :=
  (measurable_vecReliability.comp measurable_snd).prodMk
    (Measurable.of_discrete.comp (measurable_vecHardDecision.comp measurable_snd))

@[fun_prop]
theorem ce_measurable_A : Measurable ceA :=
  Measurable.of_discrete.comp (measurable_vecHardDecision.comp measurable_snd)

@[fun_prop]
theorem ce_measurable_Wu : Measurable ceWu :=
  Measurable.of_discrete.comp
    ((measurable_vecHardDecision.comp measurable_snd).add
      (Measurable.of_discrete.comp measurable_fst))

private lemma ce_Wu_embed (x : CEIndex) : ceWu (ceEmbed x) = ![x.2.2 0] := by
  rw [ceWu_apply, show (ceEmbed x).2 = reconstructVecLLR (repetitionCode21.encode x.1 + x.2.2)
    (if x.2.1 then ceRelUnit else ceRelTwo) from rfl,
    show (ceEmbed x).1 = x.1 from rfl, vecHardDecision_reconstruct_pos _ (ceRel_pos x.2.1),
    add_comm (repetitionCode21.encode x.1), zmod2_vec_add_cancel_right,
    BinaryBlockCodeWithPseudoInv.messageBitFlipNoise_def, repetitionCode21_pseudoInv]

private lemma ce_rs_a_mem (a0 : ZMod 2) (x : CEIndex) :
    x ∈ ({ (![a0], true, ![0, 1]), (![a0 + 1], true, ![1, 0]) } : Finset CEIndex) ↔
      (ceRS (ceEmbed x), ceA (ceEmbed x)) = ((ceRelUnit, ![1]), ![a0]) := by
  rcases x with ⟨u, b, w⟩
  simp only [ceRS_apply, ceA_apply, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rw [vecReliability_ceEmbed, vecHardDecision_ceEmbed, ceRel_eq_ceRelUnit_iff,
    repetitionCode21.syndrome_encode_add_eq, repetitionCode21_parityCheck,
    repetitionCode21.pseudoInv_add_noise_eq, repetitionCode21.messageBitFlipNoise_def,
    repetitionCode21_pseudoInv]
  constructor
  · rintro (h | h) <;> rcases h with ⟨rfl, rfl, rfl⟩
    · refine ⟨⟨rfl, ?_⟩, ?_⟩ <;> ext i <;> fin_cases i
      · change (0 : ZMod 2) + 1 = 1; decide
      · change a0 + 0 = a0; simp
    · refine ⟨⟨rfl, ?_⟩, ?_⟩ <;> ext i <;> fin_cases i
      · change (1 : ZMod 2) + 0 = 1; decide
      · change (a0 + 1) + 1 = a0; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · rintro ⟨⟨hb, hs⟩, ha⟩
    subst hb
    have hs' : w 0 + w 1 = 1 := congrFun hs 0
    have ha' : u 0 + w 0 = a0 := congrFun ha 0
    rcases zmod2_eq_zero_or_one (w 0) with hw0 | hw0 <;>
      rcases zmod2_eq_zero_or_one (w 1) with hw1 | hw1
    · exfalso; rw [hw0, hw1] at hs'; revert hs'; decide
    · left
      exact ⟨by ext i; fin_cases i; simpa [hw0] using ha', rfl,
        by ext i; fin_cases i <;> assumption⟩
    · right
      have hu : u = ![a0 + 1] := by
        ext i; fin_cases i
        simpa [hw0, add_assoc, CharTwo.add_self_eq_zero] using congrArg (· + (1 : ZMod 2)) ha'
      exact ⟨hu, rfl, by ext i; fin_cases i <;> assumption⟩
    · exfalso; rw [hw0, hw1] at hs'; revert hs'; decide

private lemma ce_rs_mem (x : CEIndex) :
    x ∈ ({ (![0], true, ![0, 1]), (![1], true, ![1, 0]),
        (![1], true, ![0, 1]), (![0], true, ![1, 0]) } : Finset CEIndex) ↔
      ceRS (ceEmbed x) = (ceRelUnit, ![1]) := by
  rcases x with ⟨u, b, w⟩
  simp only [ceRS_apply, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rw [vecReliability_ceEmbed, vecHardDecision_ceEmbed, ceRel_eq_ceRelUnit_iff,
    repetitionCode21.syndrome_encode_add_eq, repetitionCode21_parityCheck]
  constructor
  · rintro (h | h | h | h) <;> rcases h with ⟨rfl, rfl, rfl⟩ <;>
      exact ⟨rfl, by ext i; fin_cases i; decide⟩
  · rintro ⟨hb, hs⟩
    subst hb
    have hs' : w 0 + w 1 = 1 := congrFun hs 0
    rcases zmod2_eq_zero_or_one (u 0) with hu | hu <;>
      rcases zmod2_eq_zero_or_one (w 0) with hw0 | hw0 <;>
      rcases zmod2_eq_zero_or_one (w 1) with hw1 | hw1
    · exfalso; rw [hw0, hw1] at hs'; revert hs'; decide
    · left; exact ⟨by ext i; fin_cases i; exact hu, rfl, by ext i; fin_cases i <;> assumption⟩
    · right; right; right
      exact ⟨by ext i; fin_cases i; exact hu, rfl, by ext i; fin_cases i <;> assumption⟩
    · exfalso; rw [hw0, hw1] at hs'; revert hs'; decide
    · exfalso; rw [hw0, hw1] at hs'; revert hs'; decide
    · right; right; left
      exact ⟨by ext i; fin_cases i; exact hu, rfl, by ext i; fin_cases i <;> assumption⟩
    · right; left
      exact ⟨by ext i; fin_cases i; exact hu, rfl, by ext i; fin_cases i <;> assumption⟩
    · exfalso; rw [hw0, hw1] at hs'; revert hs'; decide

private lemma ce_condDistrib_prod_aux (a0 : ZMod 2) :
    condDistrib ceWu (fun ω ↦ (ceRS ω, ceA ω)) ceJointMeasure ((ceRelUnit, ![1]), ![a0]) {![1]} =
      (if a0 = 0 then (1 / 3 : ℝ≥0∞) else 2 / 3) ∧
      (ceJointMeasure.map (fun ω ↦ (ceRS ω, ceA ω))) {((ceRelUnit, ![1]), ![a0])} ≠ 0 := by
  have hRSA_m : Measurable (fun ω ↦ (ceRS ω, ceA ω)) := ce_measurable_RS.prodMk ce_measurable_A
  have hne_pair : (![a0], true, (![0, 1] : Fin 2 → ZMod 2)) ≠
      (![a0 + 1], true, ![1, 0]) := by
    rcases zmod2_eq_zero_or_one a0 with rfl | rfl <;> decide
  have hden : (ceJointMeasure.map (fun ω ↦ (ceRS ω, ceA ω))) {((ceRelUnit, ![1]), ![a0])} =
      ((3 / 32 : ℝ≥0) : ℝ≥0∞) := by
    rw [ceJointMeasure_map_singleton hRSA_m ((ceRelUnit, ![1]), ![a0])
        ({ (![a0], true, ![0, 1]), (![a0 + 1], true, ![1, 0]) } : Finset CEIndex) (ce_rs_a_mem a0),
      Finset.sum_pair hne_pair, ← ENNReal.coe_add]
    congr 1; ext
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod2_eq_zero_or_one a0 with rfl | rfl
    · simp [cePMFFunNN, ceRelWeightNN, ceFlipWeightNN]; norm_num
    · simp [cePMFFunNN, ceRelWeightNN, ceFlipWeightNN, h11]; norm_num
  have hden_ne : (ceJointMeasure.map (fun ω ↦ (ceRS ω, ceA ω)))
      {((ceRelUnit, ![1]), ![a0])} ≠ 0 := by
    rw [hden]; simp
  refine ⟨?_, hden_ne⟩
  have hS_num : ∀ x : CEIndex, x ∈ ({ (![a0 + 1], true, ![1, 0]) } : Finset CEIndex) ↔
      ((ceRS (ceEmbed x), ceA (ceEmbed x)), ceWu (ceEmbed x)) =
        (((ceRelUnit, ![1]), ![a0]), ![1]) := fun x ↦ by
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      refine Prod.ext
        ((ce_rs_a_mem a0 _).mp (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) ?_
      rw [ce_Wu_embed]; simp
    · intro h
      rcases Prod.mk.inj h with ⟨hRSA, hW⟩
      have hmem := (ce_rs_a_mem a0 x).mpr hRSA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exfalso
        rw [ce_Wu_embed] at hW
        have h0 : (0 : ZMod 2) = 1 := congrFun hW 0
        revert h0; decide
      · rfl
  rw [condDistrib_apply_of_ne_zero hRSA_m ce_measurable_Wu ((ceRelUnit, ![1]), ![a0]) hden_ne
      {![1]}, Set.singleton_prod_singleton,
    ceJointMeasure_map_singleton (hRSA_m.prodMk ce_measurable_Wu) (((ceRelUnit, ![1]), ![a0]), ![1])
      ({ (![a0 + 1], true, ![1, 0]) } : Finset CEIndex) hS_num,
    Finset.sum_singleton, hden, ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_mul]
  rcases zmod2_eq_zero_or_one a0 with rfl | rfl
  · have hnn : (3 / 32 : ℝ≥0)⁻¹ * cePMFFunNN (![0 + 1], true, ![1, 0]) = 1 / 3 :=
      NNReal.coe_injective (by simp [cePMFFunNN, ceRelWeightNN, ceFlipWeightNN]; norm_num)
    simp only [↓reduceIte, hnn]; norm_num
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hnn : (3 / 32 : ℝ≥0)⁻¹ * cePMFFunNN (![(1 : ZMod 2) + 1], true, ![1, 0]) = 2 / 3 :=
      NNReal.coe_injective (by simp [cePMFFunNN, ceRelWeightNN, ceFlipWeightNN, h11]; norm_num)
    simp only [one_ne_zero, ↓reduceIte, hnn]; norm_num

/-- Conditional probability `P(W_u = ![1] | (|L|, H L^b) = (r0, ![1]), A L^b = ![0]) = 1/3`. -/
theorem ce_condDistrib_prod_a0 :
    condDistrib ceWu (fun ω ↦ (ceRS ω, ceA ω)) ceJointMeasure ((ceRelUnit, ![1]), ![0]) {![1]} =
      1 / 3 ∧
      (ceJointMeasure.map (fun ω ↦ (ceRS ω, ceA ω))) {((ceRelUnit, ![1]), ![0])} ≠ 0 := by
  simpa using ce_condDistrib_prod_aux 0

/-- Conditional probability `P(W_u = ![1] | (|L|, H L^b) = (r0, ![1]), A L^b = ![1]) = 2/3`. -/
theorem ce_condDistrib_prod_a1 :
    condDistrib ceWu (fun ω ↦ (ceRS ω, ceA ω)) ceJointMeasure ((ceRelUnit, ![1]), ![1]) {![1]} =
      2 / 3 ∧
      (ceJointMeasure.map (fun ω ↦ (ceRS ω, ceA ω))) {((ceRelUnit, ![1]), ![1])} ≠ 0 := by
  simpa using ce_condDistrib_prod_aux 1

/-- Marginal conditional probability `P(W_u = ![1] | (|L|, H L^b) = (r0, ![1])) = 1/2`. -/
theorem ce_condDistrib_rs :
    condDistrib ceWu ceRS ceJointMeasure (ceRelUnit, ![1]) {![1]} = 1 / 2 ∧
      (ceJointMeasure.map ceRS) {(ceRelUnit, ![1])} ≠ 0 := by
  have hden : (ceJointMeasure.map ceRS) {(ceRelUnit, ![1])} = ((3 / 16 : ℝ≥0) : ℝ≥0∞) := by
    rw [ceJointMeasure_map_singleton ce_measurable_RS (ceRelUnit, ![1])
        ({ (![0], true, ![0, 1]), (![1], true, ![1, 0]),
           (![1], true, ![0, 1]), (![0], true, ![1, 0]) } : Finset CEIndex) ce_rs_mem,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton,
      ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add]
    congr 1; ext; simp [cePMFFunNN, ceRelWeightNN, ceFlipWeightNN]; norm_num
  have hden_ne : (ceJointMeasure.map ceRS) {(ceRelUnit, ![1])} ≠ 0 := by rw [hden]; simp
  refine ⟨?_, hden_ne⟩
  have hS_num : ∀ x : CEIndex,
      x ∈ ({ (![1], true, ![1, 0]), (![0], true, ![1, 0]) } : Finset CEIndex) ↔
        (ceRS (ceEmbed x), ceWu (ceEmbed x)) = ((ceRelUnit, ![1]), ![1]) := fun x ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl) <;>
        refine Prod.ext ((ce_rs_mem _).mp (by simp))
          (by rw [ce_Wu_embed]; ext i; fin_cases i; decide)
    · intro h
      rcases Prod.mk.inj h with ⟨hRS, hW⟩
      have hmem := (ce_rs_mem x).mpr hRS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exfalso; rw [ce_Wu_embed] at hW; have := congrFun hW 0; revert this; decide
      · left; rfl
      · exfalso; rw [ce_Wu_embed] at hW; have := congrFun hW 0; revert this; decide
      · right; rfl
  rw [condDistrib_apply_of_ne_zero ce_measurable_RS ce_measurable_Wu (ceRelUnit, ![1]) hden_ne,
    Set.singleton_prod_singleton,
    ceJointMeasure_map_singleton (ce_measurable_RS.prodMk ce_measurable_Wu)
      ((ceRelUnit, ![1]), ![1])
      ({ (![1], true, ![1, 0]), (![0], true, ![1, 0]) } : Finset CEIndex) hS_num,
    Finset.sum_pair (by intro h; have := congrFun (congrArg Prod.fst h) 0; revert this; decide),
    hden, ← ENNReal.coe_add, ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_mul]
  have hnn : (3 / 16 : ℝ≥0)⁻¹ *
      (cePMFFunNN (![1], true, ![1, 0]) + cePMFFunNN (![0], true, ![1, 0])) = 1 / 2 :=
    NNReal.coe_injective (by simp [cePMFFunNN, ceRelWeightNN, ceFlipWeightNN]; norm_num)
  rw [hnn]; norm_num

/-- Full-observation conditional probability `P(W_u = ![1] | L = l₀) = 1/3` at
$l_0 = \mathrm{reconstructVecLLR}([0,1], (1,1))$. -/
theorem ce_condDistrib_L :
    let l0 : Fin 2 → ℝ := reconstructVecLLR ![0, 1] ceRelUnit
    condDistrib ceWu Prod.snd ceJointMeasure l0 {![1]} = 1 / 3 ∧
      (ceJointMeasure.map Prod.snd) {l0} ≠ 0 := by
  intro l0
  have hl0_b : vecHardDecision l0 = ![0, 1] :=
    vecHardDecision_reconstruct_pos _ (fun _ ↦ zero_lt_one)
  have hl0_r : vecReliability l0 = ceRelUnit :=
    vecReliability_reconstruct_pos _ (fun _ ↦ zero_le_one)
  have hl0_eq : ∀ x : CEIndex, (ceEmbed x).2 = l0 ↔
      (ceRS (ceEmbed x), ceA (ceEmbed x)) = ((ceRelUnit, ![1]), ![0]) := fun x ↦ by
    simp only [ceRS_apply, ceA_apply]
    constructor
    · intro hx
      rw [hx, hl0_r, hl0_b, repetitionCode21_parityCheck, repetitionCode21_pseudoInv]
      refine Prod.ext (Prod.ext rfl ?_) ?_ <;> ext i <;> fin_cases i <;> decide
    · intro hx
      have hrsa := congrArg (fun p : ((Fin 2 → ℝ) × (Fin 1 → ZMod 2)) × (Fin 1 → ZMod 2) ↦
        reconstructVecLLR (repetitionCode21.syndromePseudoInvEquiv.symm (p.1.2, p.2)) p.1.1) hx
      change reconstructVecLLR (repetitionCode21.syndromePseudoInvEquiv.symm
          (repetitionCode21.syndromePseudoInvEquiv (vecHardDecision (ceEmbed x).2)))
          (vecReliability (ceEmbed x).2) = _ at hrsa
      rw [repetitionCode21.syndromePseudoInvEquiv.symm_apply_apply,
        reconstructVecLLR_vecHardDecision_vecReliability] at hrsa
      calc
        (ceEmbed x).2 = reconstructVecLLR
            (repetitionCode21.syndromePseudoInvEquiv.symm (![1], ![0])) ceRelUnit := hrsa
        _ = l0 := by
            congr 1; rw [← hl0_b]
            apply repetitionCode21.syndromePseudoInvEquiv.injective
            rw [repetitionCode21.syndromePseudoInvEquiv.apply_symm_apply,
              repetitionCode21.syndromePseudoInvEquiv_apply, hl0_b,
              repetitionCode21_parityCheck, repetitionCode21_pseudoInv]
            refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> decide
  have hS_L : ∀ x : CEIndex,
      x ∈ ({ (![0], true, ![0, 1]), (![1], true, ![1, 0]) } : Finset CEIndex) ↔
        (ceEmbed x).2 = l0 := fun x ↦ by
    have h01 : ({ (![(0 : ZMod 2)], true, ![0, 1]), (![(0 : ZMod 2) + 1], true, ![1, 0]) } :
        Finset CEIndex) = { (![0], true, ![0, 1]), (![1], true, ![1, 0]) } := by decide
    rw [hl0_eq x, ← ce_rs_a_mem 0 x, h01]
  have hden : (ceJointMeasure.map Prod.snd) {l0} = ((3 / 32 : ℝ≥0) : ℝ≥0∞) := by
    rw [ceJointMeasure_map_singleton measurable_snd l0
        ({ (![0], true, ![0, 1]), (![1], true, ![1, 0]) } : Finset CEIndex) hS_L,
      Finset.sum_pair (by intro h; have := congrFun (congrArg Prod.fst h) 0; revert this; decide),
      ← ENNReal.coe_add]
    congr 1; ext; simp [cePMFFunNN, ceRelWeightNN, ceFlipWeightNN]; norm_num
  have hden_ne : (ceJointMeasure.map Prod.snd) {l0} ≠ 0 := by rw [hden]; simp
  refine ⟨?_, hden_ne⟩
  have hS_LW : ∀ x : CEIndex, x ∈ ({ (![1], true, ![1, 0]) } : Finset CEIndex) ↔
      ((ceEmbed x).2, ceWu (ceEmbed x)) = (l0, ![1]) := fun x ↦ by
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      refine Prod.ext ((hS_L _).mp (by simp)) ?_
      rw [ce_Wu_embed]; ext i; fin_cases i; decide
    · intro h
      rcases Prod.mk.inj h with ⟨hxL, hxW⟩
      have hmem := (hS_L x).mpr hxL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exfalso; rw [ce_Wu_embed] at hxW; have := congrFun hxW 0; revert this; decide
      · rfl
  rw [condDistrib_apply_of_ne_zero measurable_snd ce_measurable_Wu l0 hden_ne {![1]},
    Set.singleton_prod_singleton,
    ceJointMeasure_map_singleton (measurable_snd.prodMk ce_measurable_Wu) (l0, ![1])
      ({ (![1], true, ![1, 0]) } : Finset CEIndex) hS_LW,
    Finset.sum_singleton, hden, ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_mul]
  have hnn : (3 / 32 : ℝ≥0)⁻¹ * cePMFFunNN (![1], true, ![1, 0]) = 1 / 3 :=
    NNReal.coe_injective (by simp [cePMFFunNN, ceRelWeightNN, ceFlipWeightNN]; norm_num)
  rw [hnn]; norm_num

/-- Counterexample refuting unconditional sufficiency of
$(|\boldsymbol{L}|, \mathrm{H}\boldsymbol{L}^b)$ on `repetitionCode21` when bit-LLR
reliabilities depend on the transmitted codeword. -/
theorem not_sufficient_statistic_of_codeword_dependent_reliability :
    ¬ ∀ᵐ l ∂(ceJointMeasure.map Prod.snd),
        condDistrib ceWu Prod.snd ceJointMeasure l =
          condDistrib ceWu ceRS ceJointMeasure (vecReliability l,
            repetitionCode21.parityCheck (vecHardDecision l)) := by
  intro h
  let l0 : Fin 2 → ℝ := reconstructVecLLR ![0, 1] ceRelUnit
  have hL := ce_condDistrib_L
  have hRS := ce_condDistrib_rs
  have hl0_in : condDistrib ceWu Prod.snd ceJointMeasure l0 =
      condDistrib ceWu ceRS ceJointMeasure (vecReliability l0,
        repetitionCode21.parityCheck (vecHardDecision l0)) := by
    by_contra hne
    have hsub : {l0} ⊆ {l : Fin 2 → ℝ | condDistrib ceWu Prod.snd ceJointMeasure l ≠
        condDistrib ceWu ceRS ceJointMeasure (vecReliability l,
          repetitionCode21.parityCheck (vecHardDecision l))} :=
      fun l hl ↦ by rw [Set.mem_singleton_iff.mp hl]; exact hne
    exact hL.2 (measure_mono_null hsub (ae_iff.mp h))
  have hl0_r : vecReliability l0 = ceRelUnit := by
    dsimp only [l0]; exact vecReliability_reconstruct_pos _ (fun _ ↦ zero_le_one)
  have hl0_b : vecHardDecision l0 = ![0, 1] := by
    dsimp only [l0]; exact vecHardDecision_reconstruct_pos _ (fun _ ↦ zero_lt_one)
  have hl0_s : repetitionCode21.parityCheck (vecHardDecision l0) = ![1] := by
    rw [hl0_b, repetitionCode21_parityCheck]
    ext i; fin_cases i; decide
  have heq := congrArg (fun m : Measure (Fin 1 → ZMod 2) ↦ m {![1]}) hl0_in
  rw [hl0_r, hl0_s, hL.1, hRS.1] at heq
  have hr := congrArg ENNReal.toReal heq
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at hr
  norm_num at hr

/-- Counterexample refuting conditional independence `A ⟂ᵢ[(|L|, H L^b); μ] W_u^b` under
codeword-dependent reliabilities. -/
theorem not_condIndepFun_of_codeword_dependent_reliability :
    ¬ (ceA ⟂ᵢ[ceRS, ce_measurable_RS; ceJointMeasure] ceWu) := by
  intro hCond
  have hae :=
    (sufficient_statistic_condDistrib_iff ce_measurable_RS ce_measurable_A ce_measurable_Wu).mp
      hCond
  have hprod := ce_condDistrib_prod_a0
  have hRS_pt := ce_condDistrib_rs
  have hpt : condDistrib ceWu (fun ω ↦ (ceRS ω, ceA ω)) ceJointMeasure
      ((ceRelUnit, ![1]), ![0]) =
      ((condDistrib ceWu ceRS ceJointMeasure).prodMkRight _) ((ceRelUnit, ![1]), ![0]) := by
    by_contra hne
    have hsub : {((ceRelUnit, ![1]), ![0])} ⊆
        {p : ((Fin 2 → ℝ) × (Fin 1 → ZMod 2)) × (Fin 1 → ZMod 2) |
          condDistrib ceWu (fun ω ↦ (ceRS ω, ceA ω)) ceJointMeasure p ≠
            ((condDistrib ceWu ceRS ceJointMeasure).prodMkRight _) p} :=
      fun p hp ↦ by rw [Set.mem_singleton_iff.mp hp]; exact hne
    exact hprod.2 (measure_mono_null hsub (ae_iff.mp hae))
  have heq := congrArg (fun m : Measure (Fin 1 → ZMod 2) ↦ m {![1]}) hpt
  change condDistrib ceWu (fun ω ↦ (ceRS ω, ceA ω)) ceJointMeasure ((ceRelUnit, ![1]), ![0])
      {![1]} =
      condDistrib ceWu ceRS ceJointMeasure (ceRelUnit, ![1]) {![1]} at heq
  rw [hprod.1, hRS_pt.1] at heq
  have hr := congrArg ENNReal.toReal heq
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at hr
  norm_num at hr

end Counterexample

end Papers.arxiv_2403_02850
