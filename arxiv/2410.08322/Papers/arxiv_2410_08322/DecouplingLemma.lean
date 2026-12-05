module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krumnow, Zoltán Zimborás, Jens
   Eisert, "Extendibility of fermionic states and rigorous ground state approximations of
   interacting fermionic systems", arXiv:2410.08322 (v1), https://arxiv.org/abs/2410.08322.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Papers.arxiv_2410_08322.HolevoBound
public import Papers.arxiv_2410_08322.QuantumDefs
public import Papers.arxiv_2410_08322.SamplingWithoutReplacement

import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Discrete Information Theory, Local-POVM Mutual Information, and the Decoupling Lemma

Information-theoretic foundations and the decoupling lemma (`lm:decoupling_star`) for
*Extendibility of fermionic states and rigorous ground state approximations of interacting
fermionic systems* (`arXiv:2410.08322v1`), proved under standard Lean axioms:

1. Discrete joint distributions, subset mutual information, chain rule, conditional expansion,
   and discrete `ℓ¹` Pinsker inequality.
2. Local-POVM outcome distribution `povmJointProb` and the Holevo mutual-information bound
   `I(X_i : X_{-i}) ≤ log |S|`.
3. Repaired expectation and existence forms of the decoupling lemma together with an explicit
   `Fin 3` counterexample to the literal formulation including `a = b`.
-/

@[expose] public section
noncomputable section

open scoped Matrix Kronecker InnerProductSpace ComplexOrder MatrixOrder BigOperators ENNReal
open MeasureTheory Filter Topology

namespace Papers.arxiv_2410_08322

/-! ### 1. Discrete Joint Distributions, Mutual Information, Chain Rule, and Pinsker -/

section DiscreteInfo

private lemma measurable_top {α β : Type*} [MeasurableSpace β] (f : α → β) :
    @Measurable α β ⊤ _ f := by let _ : MeasurableSpace α := ⊤; exact fun _ _ ↦ trivial

private lemma discrete_top (α : Type*) : @DiscreteMeasurableSpace α ⊤ := by
  let _ : MeasurableSpace α := ⊤; exact ⟨fun _ ↦ trivial⟩

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

/-- Restriction of a configuration `x : V → Ω` to a finite subset `A : Finset V`. -/
def proj {V Ω : Type*} (A : Finset V) (x : V → Ω) : A → Ω := fun i ↦ x i.1

/-- Evaluation of `proj`. -/
@[simp] theorem proj_apply {V Ω : Type*} (A : Finset V) (x : V → Ω) (i : A) :
    proj A x i = x i.1 := rfl

section BasicDefs
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]

/-- Canonical discrete probability measure on `V → Ω` (with `MeasurableSpace.top`) associated to a
real-valued probability mass function `p : (V → Ω) → ℝ`. -/
def jointMeasure (p : (V → Ω) → ℝ) : @Measure (V → Ω) ⊤ :=
  let _ : MeasurableSpace (V → Ω) := ⊤; ∑ x : V → Ω, ENNReal.ofReal (p x) • Measure.dirac x

/-- Definitional expansion of `jointMeasure`. -/
theorem jointMeasure_def (p : (V → Ω) → ℝ) :
    jointMeasure p =
      let _ : MeasurableSpace (V → Ω) := ⊤
      ∑ x : V → Ω, ENNReal.ofReal (p x) • Measure.dirac x := rfl

private lemma jointMeasure_apply_set (p : (V → Ω) → ℝ) (s : Set (V → Ω)) [DecidablePred (· ∈ s)] :
    @DFunLike.coe _ _ _ _ (jointMeasure p) s =
      ∑ x : V → Ω, if x ∈ s then ENNReal.ofReal (p x) else 0 := by
  let _ : MeasurableSpace (V → Ω) := ⊤; have _ := discrete_top (V → Ω)
  rw [jointMeasure_def, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ s <;> simp [hx, Measure.dirac_apply' x trivial]

/-- `jointMeasure p` is a probability measure whenever `p ≥ 0` and `∑ x, p x = 1`. -/
theorem isProbabilityMeasure_jointMeasure {p : (V → Ω) → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) :
    @IsProbabilityMeasure (V → Ω) ⊤ (jointMeasure p) := by
  let _ : MeasurableSpace (V → Ω) := ⊤; refine ⟨?_⟩; rw [jointMeasure_apply_set]
  simp only [Set.mem_univ, ↓reduceIte, ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hp_nn x, hp_sum,
    ENNReal.ofReal_one]

private lemma jointMeasure_map_real_singleton {Y : Type*} [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [DecidableEq Y] {p : (V → Ω) → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (f : (V → Ω) → Y) (y : Y) :
    let _ : MeasurableSpace (V → Ω) := ⊤
    ((jointMeasure p).map f).real {y} = ∑ x : V → Ω, if f x = y then p x else 0 := by
  classical
  let _ : MeasurableSpace (V → Ω) := ⊤; have _ := discrete_top (V → Ω)
  change (((jointMeasure p).map f) {y}).toReal = _
  rw [Measure.map_apply (measurable_top f) (measurableSet_singleton y), jointMeasure_apply_set]
  have ht (x : V → Ω) : (if x ∈ f ⁻¹' {y} then ENNReal.ofReal (p x) else 0) =
      ENNReal.ofReal (if f x = y then p x else 0) := by by_cases hx : f x = y <;> simp [hx]
  simp_rw [ht]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ by split_ifs <;> [exact hp_nn x; rfl]]
  exact ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact hp_nn x; rfl])

/-- Subset marginal probability `P(X_C = y)`. -/
def margProb [DecidableEq Ω] (p : (V → Ω) → ℝ) (C : Finset V) (y : C → Ω) : ℝ :=
  ∑ x : V → Ω, if proj C x = y then p x else 0

/-- Single-site marginal probability `P(X_a = u)`. -/
def singleMarg [DecidableEq Ω] (p : (V → Ω) → ℝ) (a : V) (u : Ω) : ℝ :=
  ∑ x : V → Ω, if x a = u then p x else 0

/-- Two-site marginal probability `P(X_a = u, X_b = v)`. -/
def pairMarg [DecidableEq Ω] (p : (V → Ω) → ℝ) (a b : V) (uv : Ω × Ω) : ℝ :=
  ∑ x : V → Ω, if x a = uv.1 ∧ x b = uv.2 then p x else 0

/-- Conditional distribution `p_y` of `p` given `X_C = y` (zero when `margProb p C y = 0`). -/
def condProb [DecidableEq Ω] (p : (V → Ω) → ℝ) (C : Finset V) (y : C → Ω) (x : V → Ω) : ℝ :=
  if proj C x = y then p x / margProb p C y else 0

/-- Evaluation of `margProb`. -/
theorem margProb_apply [DecidableEq Ω] (p : (V → Ω) → ℝ) (C : Finset V) (y : C → Ω) :
    margProb p C y = ∑ x : V → Ω, if proj C x = y then p x else 0 := rfl

/-- Evaluation of `singleMarg`. -/
theorem singleMarg_apply [DecidableEq Ω] (p : (V → Ω) → ℝ) (a : V) (u : Ω) :
    singleMarg p a u = ∑ x : V → Ω, if x a = u then p x else 0 := rfl

/-- Evaluation of `pairMarg`. -/
theorem pairMarg_apply [DecidableEq Ω] (p : (V → Ω) → ℝ) (a b : V) (uv : Ω × Ω) :
    pairMarg p a b uv = ∑ x : V → Ω, if x a = uv.1 ∧ x b = uv.2 then p x else 0 := rfl

/-- Evaluation of `condProb`. -/
theorem condProb_apply [DecidableEq Ω] (p : (V → Ω) → ℝ) (C : Finset V) (y : C → Ω) (x : V → Ω) :
    condProb p C y x = if proj C x = y then p x / margProb p C y else 0 := rfl

/-- Shannon entropy `H(X_A)` of subset `A` under `jointMeasure p`. -/
def subsetEntropy (p : (V → Ω) → ℝ) (A : Finset V) : ℝ :=
  let _ : MeasurableSpace (V → Ω) := ⊤; let _ : MeasurableSpace (A → Ω) := ⊤
  InformationTheory.shannonEntropyRVReal (proj A) (jointMeasure p)

/-- Mutual information `I(X_A : X_B)_p = H(X_A) + H(X_B) - H(X_{A ∪ B})`. -/
def subsetMutualInfo (p : (V → Ω) → ℝ) (A B : Finset V) : ℝ :=
  subsetEntropy p A + subsetEntropy p B - subsetEntropy p (A ∪ B)

/-- Pairwise mutual information `I(X_a : X_b)_p = subsetMutualInfo p {a} {b}`. -/
def pairwiseMutualInfo (p : (V → Ω) → ℝ) (a b : V) : ℝ := subsetMutualInfo p {a} {b}

/-- Conditional mutual information `I(X_a : X_b | X_C)_p` via `condMutualInfoRVReal`. -/
def condSubsetMutualInfo (p : (V → Ω) → ℝ) (a b : V) (C : Finset V) : ℝ :=
  let _ : MeasurableSpace (V → Ω) := ⊤; let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace (C → Ω) := ⊤
  InformationTheory.condMutualInfoRVReal
    (fun x : V → Ω ↦ x a) (fun x : V → Ω ↦ x b) (proj C) (jointMeasure p)

/-- Definitional expansion of `subsetMutualInfo`. -/
theorem subsetMutualInfo_def (p : (V → Ω) → ℝ) (A B : Finset V) :
    subsetMutualInfo p A B = subsetEntropy p A + subsetEntropy p B - subsetEntropy p (A ∪ B) := rfl

/-- Definitional expansion of `pairwiseMutualInfo`. -/
theorem pairwiseMutualInfo_def (p : (V → Ω) → ℝ) (a b : V) :
    pairwiseMutualInfo p a b = subsetMutualInfo p {a} {b} := rfl

end BasicDefs

private lemma shannonEntropyRVReal_comp_injective {α X Y : Type*} [MeasurableSpace α]
    [Fintype X] [MeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure α) {U : α → X} (hU : Measurable U) {f : X → Y}
    (hf : Function.Injective f) (hfm : Measurable f) :
    InformationTheory.shannonEntropyRVReal (f ∘ U) P =
      InformationTheory.shannonEntropyRVReal U P := by
  classical
  rw [InformationTheory.shannonEntropyRVReal_def, InformationTheory.shannonEntropyRVReal_def,
    ← Measure.map_map hfm hU, InformationTheory.shannonEntropyReal_def,
    InformationTheory.shannonEntropyReal_def,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image fun _ _ _ _ h ↦ hf h]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hpre : f ⁻¹' {f x} = {x} := Set.ext fun _ ↦ by simp [hf.eq_iff]
    change Real.negMulLog ((((P.map U).map f) {f x}).toReal) = _
    rw [Measure.map_apply hfm (measurableSet_singleton _), hpre]; rfl
  · intro y _ hy
    have hpre : f ⁻¹' {y} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      hy (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
    change Real.negMulLog ((((P.map U).map f) {y}).toReal) = 0
    rw [Measure.map_apply hfm (measurableSet_singleton _), hpre, measure_empty,
      ENNReal.toReal_zero, Real.negMulLog_zero]

private def singletonEquiv {V Ω : Type*} (a : V) :
    let _ : MeasurableSpace (↥({a} : Finset V) → Ω) := ⊤; let _ : MeasurableSpace Ω := ⊤
    (↥({a} : Finset V) → Ω) ≃ᵐ Ω :=
  let _ : MeasurableSpace (↥({a} : Finset V) → Ω) := ⊤; let _ : MeasurableSpace Ω := ⊤
  { toFun := fun g ↦ g ⟨a, Finset.mem_singleton_self a⟩, invFun := fun u _ ↦ u
    left_inv := fun _ ↦ funext fun ⟨_, hv⟩ ↦ by obtain rfl := Finset.mem_singleton.mp hv; rfl
    right_inv := fun _ ↦ rfl, measurable_toFun := measurable_top _,
    measurable_invFun := measurable_top _ }

section SubsetProps
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]

private lemma subsetEntropy_union_eq_prod (p : (V → Ω) → ℝ) (A B : Finset V) :
    let _ : MeasurableSpace (V → Ω) := ⊤; let _ : MeasurableSpace (A → Ω) := ⊤
    let _ : MeasurableSpace (B → Ω) := ⊤
    subsetEntropy p (A ∪ B) =
      InformationTheory.shannonEntropyRVReal (fun x ↦ (proj A x, proj B x)) (jointMeasure p) := by
  let _ : MeasurableSpace (V → Ω) := ⊤; let _ : MeasurableSpace (A → Ω) := ⊤
  let _ : MeasurableSpace (B → Ω) := ⊤; let _ : MeasurableSpace (↥(A ∪ B) → Ω) := ⊤
  have _ := discrete_top (V → Ω); have _ := discrete_top (A → Ω)
  have _ := discrete_top (B → Ω); have _ := discrete_top (↥(A ∪ B) → Ω)
  let f : (↥(A ∪ B) → Ω) → (A → Ω) × (B → Ω) := fun g ↦
    (fun i ↦ g ⟨i.1, Finset.mem_union_left B i.2⟩, fun j ↦ g ⟨j.1, Finset.mem_union_right A j.2⟩)
  have hf : Function.Injective f := fun _ _ h ↦ funext fun ⟨v, hv⟩ ↦ by
    rcases Finset.mem_union.mp hv with hvA | hvB
    · exact congrFun (congrArg Prod.fst h) ⟨v, hvA⟩
    · exact congrFun (congrArg Prod.snd h) ⟨v, hvB⟩
  exact (shannonEntropyRVReal_comp_injective (jointMeasure p) (U := proj (A ∪ B))
    (measurable_top _) hf (measurable_top f)).symm

private lemma subsetEntropy_singleton_eq_eval (p : (V → Ω) → ℝ) (a : V) :
    let _ : MeasurableSpace (V → Ω) := ⊤; let _ : MeasurableSpace Ω := ⊤
    subsetEntropy p {a} =
      InformationTheory.shannonEntropyRVReal (fun x : V → Ω ↦ x a) (jointMeasure p) := by
  let _ : MeasurableSpace (V → Ω) := ⊤; let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace (↥({a} : Finset V) → Ω) := ⊤
  have _ := discrete_top (V → Ω); have _ := discrete_top Ω
  have _ := discrete_top (↥({a} : Finset V) → Ω)
  exact (InformationTheory.shannonEntropyRVReal_comp_equiv (singletonEquiv a)
    (U := proj {a}) (P := jointMeasure p) (measurable_top _).aemeasurable).symm

private lemma subsetMutualInfo_eq_toReal_mutualInfoRV {p : (V → Ω) → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) (A B : Finset V) :
    let _ : MeasurableSpace (V → Ω) := ⊤; let _ : MeasurableSpace (A → Ω) := ⊤
    let _ : MeasurableSpace (B → Ω) := ⊤
    subsetMutualInfo p A B =
      (InformationTheory.mutualInfoRV (proj A) (proj B) (jointMeasure p)).toReal := by
  let _ : MeasurableSpace (V → Ω) := ⊤; let _ : MeasurableSpace (A → Ω) := ⊤
  let _ : MeasurableSpace (B → Ω) := ⊤; have _ := discrete_top (V → Ω)
  have _ := discrete_top (A → Ω); have _ := discrete_top (B → Ω)
  have _ := isProbabilityMeasure_jointMeasure hp_nn hp_sum
  change subsetMutualInfo p A B = _
  rw [InformationTheory.toReal_mutualInfoRV_eq_add_sub_joint (measurable_top _).aemeasurable
    (measurable_top _).aemeasurable, ← subsetEntropy_union_eq_prod]; rfl

/-- Mutual information between subsets is nonnegative. -/
theorem subsetMutualInfo_nonneg {p : (V → Ω) → ℝ} (hp_nn : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1)
    (A B : Finset V) : 0 ≤ subsetMutualInfo p A B := by
  rw [subsetMutualInfo_eq_toReal_mutualInfoRV hp_nn hp_sum]; exact ENNReal.toReal_nonneg

/-- Conditional mutual information between sites given a subset is nonnegative. -/
theorem condSubsetMutualInfo_nonneg {p : (V → Ω) → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp_sum : ∑ x, p x = 1) (a b : V) (C : Finset V) : 0 ≤ condSubsetMutualInfo p a b C := by
  let _ : MeasurableSpace (V → Ω) := ⊤; let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace (C → Ω) := ⊤; have _ := discrete_top (V → Ω)
  have _ := discrete_top Ω; have _ := discrete_top (C → Ω)
  have _ := isProbabilityMeasure_jointMeasure hp_nn hp_sum
  exact InformationTheory.condMutualInfoRVReal_nonneg
    (measurable_top _).aemeasurable (measurable_top _).aemeasurable (measurable_top _).aemeasurable

/-- Mutual information is bounded above by the entropy of its left argument. -/
theorem subsetMutualInfo_le_entropy_left {p : (V → Ω) → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp_sum : ∑ x, p x = 1) (A B : Finset V) : subsetMutualInfo p A B ≤ subsetEntropy p A := by
  let _ : MeasurableSpace (V → Ω) := ⊤; let _ : MeasurableSpace (A → Ω) := ⊤
  let _ : MeasurableSpace (B → Ω) := ⊤; have _ := discrete_top (V → Ω)
  have _ := discrete_top (A → Ω); have _ := discrete_top (B → Ω)
  have _ := isProbabilityMeasure_jointMeasure hp_nn hp_sum
  rw [subsetMutualInfo_eq_toReal_mutualInfoRV hp_nn hp_sum,
    InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      (measurable_top _).aemeasurable (measurable_top _).aemeasurable]
  change _ - _ ≤ InformationTheory.shannonEntropyRVReal (proj A) (jointMeasure p)
  linarith [InformationTheory.condEntropyRVReal_nonneg (proj A) (proj B) (jointMeasure p)]

/-- Single-site mutual information is bounded above by `Real.log (Fintype.card Ω)`. -/
theorem subsetMutualInfo_le_log_card {p : (V → Ω) → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp_sum : ∑ x, p x = 1) (i : V) (B : Finset V) :
    subsetMutualInfo p {i} B ≤ Real.log (Fintype.card Ω) := by
  let _ : MeasurableSpace (V → Ω) := ⊤; let _ : MeasurableSpace Ω := ⊤
  have _ := discrete_top (V → Ω); have _ := discrete_top Ω
  have _ := isProbabilityMeasure_jointMeasure hp_nn hp_sum
  have _ : IsProbabilityMeasure ((jointMeasure p).map (fun x : V → Ω ↦ x i)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_top _).aemeasurable).mpr inferInstance
  refine (subsetMutualInfo_le_entropy_left hp_nn hp_sum {i} B).trans ?_
  rw [subsetEntropy_singleton_eq_eval, InformationTheory.shannonEntropyRVReal_def]
  exact InformationTheory.shannonEntropyReal_le_log_card _

/-- Monotonicity (data processing) of subset mutual information in its right argument. -/
theorem subsetMutualInfo_mono_right {p : (V → Ω) → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp_sum : ∑ x, p x = 1) {A B₁ B₂ : Finset V} (hsub : B₁ ⊆ B₂) :
    subsetMutualInfo p A B₁ ≤ subsetMutualInfo p A B₂ := by
  let _ : MeasurableSpace (V → Ω) := ⊤; let _ : MeasurableSpace (A → Ω) := ⊤
  let _ : MeasurableSpace (B₁ → Ω) := ⊤; let _ : MeasurableSpace (B₂ → Ω) := ⊤
  have _ := discrete_top (V → Ω); have _ := discrete_top (A → Ω)
  have _ := discrete_top (B₁ → Ω); have _ := discrete_top (B₂ → Ω)
  have _ := isProbabilityMeasure_jointMeasure hp_nn hp_sum
  rw [subsetMutualInfo_eq_toReal_mutualInfoRV hp_nn hp_sum A B₁,
    subsetMutualInfo_eq_toReal_mutualInfoRV hp_nn hp_sum A B₂,
    InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      (measurable_top _).aemeasurable (measurable_top _).aemeasurable,
    InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      (measurable_top _).aemeasurable (measurable_top _).aemeasurable]
  let res : (B₂ → Ω) → (B₁ → Ω) := fun g i ↦ g ⟨i.1, hsub i.2⟩
  have hle := InformationTheory.condEntropyRVReal_le_comp_right (P := jointMeasure p)
    (U := proj A) (V := proj B₂) (measurable_top _).aemeasurable (measurable_top _).aemeasurable
    (h := res) (measurable_top res)
  change _ - InformationTheory.condEntropyRVReal (proj A) (res ∘ proj B₂) (jointMeasure p) ≤ _
  linarith

/-- Conditional mutual information `I(X_a : X_b | X_C)` vanishes whenever `a ∈ C`. -/
theorem condSubsetMutualInfo_eq_zero_of_mem_left {p : (V → Ω) → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp_sum : ∑ x, p x = 1) {a b : V} {C : Finset V} (ha : a ∈ C) :
    condSubsetMutualInfo p a b C = 0 := by
  let _ : MeasurableSpace (V → Ω) := ⊤; let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace (C → Ω) := ⊤; have _ := discrete_top (V → Ω)
  have _ := discrete_top Ω; have _ := discrete_top (C → Ω)
  have _ := isProbabilityMeasure_jointMeasure hp_nn hp_sum
  rw [condSubsetMutualInfo, InformationTheory.condMutualInfoRVReal_eq_cond_sub
    (measurable_top _).aemeasurable (measurable_top _).aemeasurable (measurable_top _).aemeasurable]
  have h0 : InformationTheory.condEntropyRVReal (fun x : V → Ω ↦ x a) (proj C)
      (jointMeasure p) = 0 := by
    change InformationTheory.condEntropyRVReal ((fun y : C → Ω ↦ y ⟨a, ha⟩) ∘ proj C) (proj C)
      (jointMeasure p) = 0
    exact InformationTheory.condEntropyRVReal_comp_self (g := fun y : C → Ω ↦ y ⟨a, ha⟩)
      (measurable_top _) (measurable_top _).aemeasurable
  have hle := InformationTheory.condEntropyRVReal_prod_right_le (P := jointMeasure p)
    (U := fun x : V → Ω ↦ x a) (V := fun x : V → Ω ↦ x b) (W := proj C)
    (measurable_top _).aemeasurable (measurable_top _).aemeasurable (measurable_top _).aemeasurable
  have hnn := InformationTheory.condEntropyRVReal_nonneg (fun x : V → Ω ↦ x a)
    (fun x : V → Ω ↦ (x b, proj C x)) (jointMeasure p)
  linarith

/-- Conditional mutual information `I(X_a : X_b | X_C)` vanishes whenever `b ∈ C`. -/
theorem condSubsetMutualInfo_eq_zero_of_mem_right {p : (V → Ω) → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp_sum : ∑ x, p x = 1) {a b : V} {C : Finset V} (hb : b ∈ C) :
    condSubsetMutualInfo p a b C = 0 := by
  let _ : MeasurableSpace (V → Ω) := ⊤; let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace (C → Ω) := ⊤; have _ := discrete_top (V → Ω)
  have _ := discrete_top Ω; have _ := discrete_top (C → Ω)
  rw [condSubsetMutualInfo, InformationTheory.condMutualInfoRVReal_comm
    (measurable_top _).aemeasurable (measurable_top _).aemeasurable (measurable_top _).aemeasurable]
  exact condSubsetMutualInfo_eq_zero_of_mem_left hp_nn hp_sum hb

/-- Chain rule for subset mutual information:
`I(X_a : X_{insert b C}) = I(X_a : X_C) + I(X_a : X_b | X_C)`. -/
theorem subsetMutualInfo_insert_right {p : (V → Ω) → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp_sum : ∑ x, p x = 1) (a b : V) (C : Finset V) :
    subsetMutualInfo p {a} (insert b C) =
      subsetMutualInfo p {a} C + condSubsetMutualInfo p a b C := by
  let _ : MeasurableSpace (V → Ω) := ⊤; let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace (C → Ω) := ⊤; let _ : MeasurableSpace (↥(insert b C) → Ω) := ⊤
  let _ : MeasurableSpace (↥({a} : Finset V) → Ω) := ⊤; have _ := discrete_top (V → Ω)
  have _ := discrete_top Ω; have _ := discrete_top (C → Ω)
  have _ := discrete_top (↥(insert b C) → Ω); have _ := discrete_top (↥({a} : Finset V) → Ω)
  have _ := isProbabilityMeasure_jointMeasure hp_nn hp_sum
  have hsub (B : Finset V) :
      let _ : MeasurableSpace (B → Ω) := ⊤
      subsetMutualInfo p {a} B =
        InformationTheory.shannonEntropyRVReal (fun x : V → Ω ↦ x a) (jointMeasure p) -
          InformationTheory.condEntropyRVReal (fun x : V → Ω ↦ x a) (proj B) (jointMeasure p) := by
    let _ : MeasurableSpace (B → Ω) := ⊤; have _ := discrete_top (B → Ω)
    change subsetMutualInfo p {a} B = _
    rw [subsetMutualInfo_eq_toReal_mutualInfoRV hp_nn hp_sum,
      InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal
        (measurable_top _).aemeasurable (measurable_top _).aemeasurable]
    have hL := InformationTheory.shannonEntropyRVReal_comp_equiv (singletonEquiv a)
      (U := proj {a}) (P := jointMeasure p) (measurable_top _).aemeasurable
    have hR := InformationTheory.condEntropyRVReal_comp_equiv_left (singletonEquiv a)
      (U := proj {a}) (V := proj B) (P := jointMeasure p)
      (measurable_top _).aemeasurable (measurable_top _).aemeasurable
    change InformationTheory.shannonEntropyRVReal (proj {a}) (jointMeasure p) -
      InformationTheory.condEntropyRVReal (proj {a}) (proj B) (jointMeasure p) = _
    rw [← hL, ← hR]; rfl
  let f : (↥(insert b C) → Ω) → Ω × (C → Ω) := fun g ↦
    (g ⟨b, Finset.mem_insert_self b C⟩, fun i ↦ g ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
  have hf : Function.Injective f := fun _ _ h ↦ funext fun ⟨v, hv⟩ ↦ by
    rcases Finset.mem_insert.mp hv with rfl | hvC
    · exact congrArg Prod.fst h
    · exact congrFun (congrArg Prod.snd h) ⟨v, hvC⟩
  have h1 := InformationTheory.shannonEntropyRVReal_prod_eq_right
    (U := fun x : V → Ω ↦ x a) (V := proj (insert b C)) (P := jointMeasure p)
    (measurable_top _).aemeasurable (measurable_top _).aemeasurable
  have h2 := InformationTheory.shannonEntropyRVReal_prod_eq_right
    (U := fun x : V → Ω ↦ x a) (V := fun x ↦ (x b, proj C x)) (P := jointMeasure p)
    (measurable_top _).aemeasurable (measurable_top _).aemeasurable
  have h3' :
      InformationTheory.shannonEntropyRVReal (fun x : V → Ω ↦ (x a, (x b, proj C x)))
        (jointMeasure p) =
      InformationTheory.shannonEntropyRVReal (fun x : V → Ω ↦ (x a, proj (insert b C) x))
        (jointMeasure p) :=
    shannonEntropyRVReal_comp_injective (jointMeasure p)
      (U := fun x : V → Ω ↦ (x a, proj (insert b C) x)) (measurable_top _)
      (Function.injective_id.prodMap hf) (measurable_id.prodMap (measurable_top f))
  have h4' :
      InformationTheory.shannonEntropyRVReal (fun x : V → Ω ↦ (x b, proj C x)) (jointMeasure p) =
      InformationTheory.shannonEntropyRVReal (proj (insert b C)) (jointMeasure p) :=
    shannonEntropyRVReal_comp_injective (jointMeasure p)
      (U := proj (insert b C)) (measurable_top _) hf (measurable_top f)
  have h5 : InformationTheory.condEntropyRVReal (fun x : V → Ω ↦ x a) (proj (insert b C))
        (jointMeasure p) =
      InformationTheory.condEntropyRVReal (fun x : V → Ω ↦ x a) (fun x ↦ (x b, proj C x))
        (jointMeasure p) := by
    linarith
  rw [hsub (insert b C), hsub C, h5, condSubsetMutualInfo,
    InformationTheory.condMutualInfoRVReal_eq_cond_sub (measurable_top _).aemeasurable
      (measurable_top _).aemeasurable (measurable_top _).aemeasurable]
  ring

private lemma condEntropyRVReal_proj_eq_sum {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [DecidableEq Ω] {p : (V → Ω) → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (U : (V → Ω) → X) (C : Finset V) :
    let _ : MeasurableSpace (V → Ω) := ⊤; let _ : MeasurableSpace (C → Ω) := ⊤
    InformationTheory.condEntropyRVReal U (proj C) (jointMeasure p) =
      ∑ y : C → Ω, margProb p C y *
        InformationTheory.shannonEntropyRVReal U (jointMeasure (condProb p C y)) := by
  classical
  let _ : MeasurableSpace (V → Ω) := ⊤; let _ : MeasurableSpace (C → Ω) := ⊤
  have _ := discrete_top (V → Ω); have _ := discrete_top (C → Ω)
  change InformationTheory.condEntropyRVReal U (proj C) (jointMeasure p) = _
  rw [InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyReal_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hmarg : ((jointMeasure p).map (fun x ↦ (U x, proj C x))).snd.real {y} =
      margProb p C y := by
    rw [Measure.snd, Measure.map_map measurable_snd (measurable_top _)]
    exact jointMeasure_map_real_singleton hp_nn (proj C) y
  have hjoint (u : X) : ((jointMeasure p).map (fun x ↦ (U x, proj C x))).real {(u, y)} =
      ∑ x : V → Ω, if U x = u ∧ proj C x = y then p x else 0 := by
    simpa only [Prod.mk.injEq] using
      jointMeasure_map_real_singleton hp_nn (fun x ↦ (U x, proj C x)) (u, y)
  have hcond_nn (x : V → Ω) : 0 ≤ condProb p C y x := by
    rw [condProb_apply]; split_ifs
    · exact div_nonneg (hp_nn x) (Finset.sum_nonneg fun z _ ↦ by split_ifs <;> [exact hp_nn z; rfl])
    · exact le_rfl
  rw [InformationTheory.shannonEntropyRVReal_def, InformationTheory.shannonEntropyReal_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [hmarg, hjoint u, jointMeasure_map_real_singleton hcond_nn U u]
  have hnum : (∑ x : V → Ω, if U x = u then condProb p C y x else 0) =
      (∑ x : V → Ω, if U x = u ∧ proj C x = y then p x else 0) / margProb p C y := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [condProb_apply]; by_cases h1 : U x = u <;> by_cases h2 : proj C x = y <;> simp [h1, h2]
  rw [hnum, Real.negMulLog]
  set q := ∑ x : V → Ω, if U x = u ∧ proj C x = y then p x else 0; set m := margProb p C y
  by_cases hm : m = 0
  · have hq : q = 0 := le_antisymm
      (le_trans (Finset.sum_le_sum fun x _ ↦ by
        by_cases h1 : U x = u <;> by_cases h2 : proj C x = y <;> simp [h1, h2, hp_nn x]) hm.le)
      (Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact hp_nn x; rfl])
    simp [hm, hq]
  · by_cases hq : q = 0
    · simp [hq]
    · rw [Real.log_div hm hq, Real.log_div hq hm]; field_simp [hm]; ring

/-- Expansion of conditional mutual information as expectation of pairwise mutual information
conditioned on `X_C = y`. -/
theorem condSubsetMutualInfo_eq_sum_conditional [DecidableEq Ω] {p : (V → Ω) → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (a b : V) (C : Finset V) :
    condSubsetMutualInfo p a b C =
      ∑ y : C → Ω, margProb p C y * pairwiseMutualInfo (condProb p C y) a b := by
  let _ : MeasurableSpace (V → Ω) := ⊤; let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace (C → Ω) := ⊤; let _ : MeasurableSpace (↥({a} : Finset V) → Ω) := ⊤
  let _ : MeasurableSpace (↥({b} : Finset V) → Ω) := ⊤; have _ := discrete_top (V → Ω)
  have _ := discrete_top Ω; have _ := discrete_top (C → Ω)
  have _ := discrete_top (↥({a} : Finset V) → Ω); have _ := discrete_top (↥({b} : Finset V) → Ω)
  rw [condSubsetMutualInfo, InformationTheory.condMutualInfoRVReal_def,
    condEntropyRVReal_proj_eq_sum hp_nn (fun x ↦ x a) C,
    condEntropyRVReal_proj_eq_sum hp_nn (fun x ↦ x b) C,
    condEntropyRVReal_proj_eq_sum hp_nn (fun x ↦ (x a, x b)) C,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [pairwiseMutualInfo_def, subsetMutualInfo_def, subsetEntropy_singleton_eq_eval,
    subsetEntropy_singleton_eq_eval, subsetEntropy_union_eq_prod]
  have hpair : InformationTheory.shannonEntropyRVReal (fun x : V → Ω ↦ (x a, x b))
        (jointMeasure (condProb p C y)) =
      InformationTheory.shannonEntropyRVReal (fun x : V → Ω ↦ (proj {a} x, proj {b} x))
        (jointMeasure (condProb p C y)) :=
    shannonEntropyRVReal_comp_injective (jointMeasure (condProb p C y))
      (U := fun x ↦ (proj {a} x, proj {b} x)) (measurable_top _)
      ((singletonEquiv a).injective.prodMap (singletonEquiv b).injective)
      ((singletonEquiv a).measurable.prodMap (singletonEquiv b).measurable)
  change margProb p C y * _ + margProb p C y * _ - margProb p C y * _ = _
  rw [hpair]; ring

/-- Discrete `ℓ¹` Pinsker inequality for pairwise mutual information:
`∑ u, ∑ v, |pairMarg q a b (u, v) - singleMarg q a u * singleMarg q b v| ≤ √(2 * I(X_a : X_b)_q)`.
-/
theorem l1_dist_pair_sub_prod_le_sqrt_two_mul_mutualInfo [DecidableEq Ω] {q : (V → Ω) → ℝ}
    (hq_nn : ∀ x, 0 ≤ q x) (hq_sum : ∑ x, q x = 1) (a b : V) :
    ∑ u : Ω, ∑ v : Ω, |pairMarg q a b (u, v) - singleMarg q a u * singleMarg q b v| ≤
      Real.sqrt (2 * pairwiseMutualInfo q a b) := by
  let _ : MeasurableSpace (V → Ω) := ⊤; let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace (↥({a} : Finset V) → Ω) := ⊤
  let _ : MeasurableSpace (↥({b} : Finset V) → Ω) := ⊤; have _ := discrete_top (V → Ω)
  have _ := discrete_top Ω; have _ := discrete_top (↥({a} : Finset V) → Ω)
  have _ := discrete_top (↥({b} : Finset V) → Ω)
  have _ := isProbabilityMeasure_jointMeasure hq_nn hq_sum
  let ρ : Measure (Ω × Ω) := (jointMeasure q).map (fun x : V → Ω ↦ (x a, x b))
  have _ : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_top _).aemeasurable).mpr inferInstance
  have hρ_pt (p : Ω × Ω) : ρ.real {p} = pairMarg q a b p := by
    rw [jointMeasure_map_real_singleton hq_nn, pairMarg_apply]; simp only [Prod.ext_iff]
  have hprod_pt (p : Ω × Ω) :
      (ρ.fst.prod ρ.snd).real {p} = singleMarg q a p.1 * singleMarg q b p.2 := by
    change ((ρ.fst.prod ρ.snd) {p}).toReal = _
    rw [show ({p} : Set (Ω × Ω)) = {p.1} ×ˢ {p.2} by ext ⟨_, _⟩; simp,
      Measure.prod_prod, ENNReal.toReal_mul]
    have h1 : ρ.fst.real {p.1} = singleMarg q a p.1 := by
      rw [Measure.fst, Measure.map_map measurable_fst (measurable_top _)]
      exact jointMeasure_map_real_singleton hq_nn (fun x : V → Ω ↦ x a) p.1
    have h2 : ρ.snd.real {p.2} = singleMarg q b p.2 := by
      rw [Measure.snd, Measure.map_map measurable_snd (measurable_top _)]
      exact jointMeasure_map_real_singleton hq_nn (fun x : V → Ω ↦ x b) p.2
    exact congrArg₂ (· * ·) h1 h2
  let s : Set (Ω × Ω) := {p | singleMarg q a p.1 * singleMarg q b p.2 ≤ pairMarg q a b p}
  have hreal_set (μ : Measure (Ω × Ω)) [IsFiniteMeasure μ] (t : Set (Ω × Ω))
      [DecidablePred (· ∈ t)] : μ.real t = ∑ p : Ω × Ω, if p ∈ t then μ.real {p} else 0 := by
    rw [← Finset.sum_filter]; change (μ t).toReal = _
    conv_lhs =>
      rw [show t = ⋃ p ∈ Finset.univ.filter (fun p : Ω × Ω ↦ p ∈ t), {p} by ext; simp]
    rw [measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
      (fun _ _ ↦ measurableSet_singleton _), ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
  have hl1 : (∑ u : Ω, ∑ v : Ω, |pairMarg q a b (u, v) - singleMarg q a u * singleMarg q b v|) =
      2 * (ρ.real s - (ρ.fst.prod ρ.snd).real s) := by
    rw [← Fintype.sum_prod_type', hreal_set ρ s, hreal_set (ρ.fst.prod ρ.snd) s,
      ← Finset.sum_sub_distrib]
    have hsum1 (μ : Measure (Ω × Ω)) [IsProbabilityMeasure μ] : ∑ p : Ω × Ω, μ.real {p} = 1 := by
      have h := hreal_set μ Set.univ; simpa [Measure.real] using h.symm
    have hzero :
        ∑ p : Ω × Ω, (pairMarg q a b p - singleMarg q a p.1 * singleMarg q b p.2) = 0 := by
      rw [Finset.sum_sub_distrib]; simp_rw [← hρ_pt, ← hprod_pt, hsum1, sub_self]
    have hcomb : ∑ p : Ω × Ω, (|pairMarg q a b p - singleMarg q a p.1 * singleMarg q b p.2| +
        (pairMarg q a b p - singleMarg q a p.1 * singleMarg q b p.2)) =
        2 * ∑ p : Ω × Ω, if p ∈ s then ρ.real {p} - (ρ.fst.prod ρ.snd).real {p} else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hρ_pt, hprod_pt]; by_cases hp : p ∈ s
      · have hp' : singleMarg q a p.1 * singleMarg q b p.2 ≤ pairMarg q a b p := hp
        simp only [hp, ↓reduceIte, abs_of_nonneg (sub_nonneg.mpr hp')]; ring
      · have hp' : pairMarg q a b p < singleMarg q a p.1 * singleMarg q b p.2 := lt_of_not_ge hp
        simp only [hp, ↓reduceIte, abs_of_neg (sub_neg.mpr hp')]; ring
    rw [Finset.sum_add_distrib, hzero, add_zero] at hcomb
    rw [hcomb]; congr 1
    exact Finset.sum_congr rfl fun p _ ↦ by by_cases hp : p ∈ s <;> simp [hp]
  have hpinsker := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := ρ) (ν := ρ.fst.prod ρ.snd)
    s.toFinite.measurableSet
  rw [← InformationTheory.mutualInfo_def] at hpinsker
  have htoReal : 2 * (ρ.real s - (ρ.fst.prod ρ.snd).real s) ^ 2 ≤
      (InformationTheory.mutualInfo ρ).toReal := by
    have := ENNReal.toReal_mono (InformationTheory.mutualInfo_ne_top_of_fintype ρ) hpinsker
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hMI : (InformationTheory.mutualInfo ρ).toReal = pairwiseMutualInfo q a b := by
    rw [InformationTheory.toReal_mutualInfo_eq, pairwiseMutualInfo_def, subsetMutualInfo_def,
      subsetEntropy_singleton_eq_eval, subsetEntropy_singleton_eq_eval, subsetEntropy_union_eq_prod]
    have hf1 : InformationTheory.shannonEntropyReal ρ.fst =
        InformationTheory.shannonEntropyRVReal (fun x : V → Ω ↦ x a) (jointMeasure q) := by
      rw [InformationTheory.shannonEntropyRVReal_def, Measure.fst,
        Measure.map_map measurable_fst (measurable_top _)]; rfl
    have hf2 : InformationTheory.shannonEntropyReal ρ.snd =
        InformationTheory.shannonEntropyRVReal (fun x : V → Ω ↦ x b) (jointMeasure q) := by
      rw [InformationTheory.shannonEntropyRVReal_def, Measure.snd,
        Measure.map_map measurable_snd (measurable_top _)]; rfl
    have hf3 := shannonEntropyRVReal_comp_injective (jointMeasure q)
      (U := fun x ↦ (proj {a} x, proj {b} x)) (measurable_top _)
      ((singletonEquiv a).injective.prodMap (singletonEquiv b).injective)
      ((singletonEquiv a).measurable.prodMap (singletonEquiv b).measurable)
    rw [hf1, hf2, ← hf3]; rfl
  rw [hMI] at htoReal; refine Real.le_sqrt_of_sq_le ?_; rw [hl1]; nlinarith

end SubsetProps
end DiscreteInfo

/-! ### 2. Local-POVM Joint Distribution and Holevo Mutual-Information Bound -/

section LocalPOVM

/-- Classical outcome distribution obtained by measuring every site of a multipartite state `ρ`
on `V → S` with a local POVM `E : Ω → Matrix S S ℂ`. -/
def povmJointProb {V S Ω : Type*} [Fintype V] [DecidableEq V] [Fintype S]
    (E : Ω → Matrix S S ℂ) (ρ : Matrix (V → S) (V → S) ℂ) (x : V → Ω) : ℝ :=
  Complex.re (Matrix.piKronecker (fun i ↦ E (x i)) * ρ).trace

/-- Evaluation of `povmJointProb`. -/
theorem povmJointProb_apply {V S Ω : Type*} [Fintype V] [DecidableEq V] [Fintype S]
    (E : Ω → Matrix S S ℂ) (ρ : Matrix (V → S) (V → S) ℂ) (x : V → Ω) :
    povmJointProb E ρ x = Complex.re (Matrix.piKronecker (fun i ↦ E (x i)) * ρ).trace := rfl

/-- `povmJointProb E ρ` is nonnegative for any POVM `E` and positive semidefinite `ρ`. -/
theorem povmJointProb_nonneg {V S Ω : Type*} [Fintype V] [DecidableEq V] [Fintype S]
    [DecidableEq S] [Fintype Ω] {E : Ω → Matrix S S ℂ} (hE : Matrix.IsPOVM E)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.PosSemidef) (x : V → Ω) :
    0 ≤ povmJointProb E ρ x :=
  re_trace_mul_nonneg_of_posSemidef (Matrix.PosSemidef.piKronecker fun i ↦ hE.1 (x i)) hρ

private lemma sum_piKronecker_povm {V S Ω : Type*} [Fintype V] [DecidableEq V] [DecidableEq S]
    [Fintype Ω] {E : Ω → Matrix S S ℂ} (hE : ∑ ω, E ω = 1) :
    ∑ x : V → Ω, Matrix.piKronecker (fun i ↦ E (x i)) = 1 := by
  ext σ τ; rw [Matrix.sum_apply]; simp_rw [Matrix.piKronecker_apply]
  rw [← Fintype.prod_sum (fun i ω ↦ E ω (σ i) (τ i))]
  have h1 (i : V) : ∑ ω : Ω, E ω (σ i) (τ i) = (1 : Matrix S S ℂ) (σ i) (τ i) := by
    rw [← Matrix.sum_apply, hE]
  simp_rw [h1, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right_iff.mpr fun hh ↦ absurd hh h,
      Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun hh ↦ absurd hh hi)]

/-- `povmJointProb E ρ` sums to `1` for any POVM `E` and density matrix `ρ`. -/
theorem sum_povmJointProb_eq_one {V S Ω : Type*} [Fintype V] [DecidableEq V] [Fintype S]
    [DecidableEq S] [Fintype Ω] {E : Ω → Matrix S S ℂ} (hE : Matrix.IsPOVM E)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) :
    ∑ x : V → Ω, povmJointProb E ρ x = 1 := by
  simp only [povmJointProb_apply, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
    sum_piKronecker_povm hE.2, Matrix.one_mul, hρ.trace, Complex.one_re]

/-- **Local-POVM Holevo mutual-information bound**: for any multipartite density matrix `ρ` on
`V → S`, any local POVM `E : Ω → Matrix S S ℂ`, and any site `i : V`,
`I(X_i : X_{-i}) ≤ Real.log (Fintype.card S)` (independent of `Fintype.card Ω`). -/
theorem productPOVM_mutualInfo_le_log_card {V S Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Fintype Ω]
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix)
    {E : Ω → Matrix S S ℂ} (hE : Matrix.IsPOVM E) (i : V) :
    subsetMutualInfo (povmJointProb E ρ) {i} (Finset.univ.erase i) ≤
      Real.log (Fintype.card S) := by
  classical
  let p := povmJointProb E ρ; have hp_nn : ∀ x, 0 ≤ p x := povmJointProb_nonneg hE hρ.posSemidef
  let ι := ↥(Finset.univ.erase i) → Ω; let ρs := Matrix.sitePerm i ρ
  have hρs_pd : ρs.PosSemidef := (Matrix.posSemidef_sitePerm_iff i ρ).mpr hρ.posSemidef
  have hρs_tr : ρs.trace = 1 := by
    simpa [ρs] using (Matrix.trace_sitePerm (α := fun _ : V ↦ S) i ρ).trans hρ.trace
  let F : ι → Matrix ({v : V // v ≠ i} → S) ({v : V // v ≠ i} → S) ℂ := fun y ↦
    Matrix.piKronecker fun v ↦ E (y ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩⟩)
  have hF_ps (y : ι) : (F y).PosSemidef := Matrix.PosSemidef.piKronecker fun _ ↦ hE.1 _
  have hF_sum : ∑ y : ι, F y = 1 := by
    let eι : ι ≃ ({v : V // v ≠ i} → Ω) :=
      Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ ↦ by simp) (Equiv.refl Ω)
    rw [Fintype.sum_equiv eι F (fun y ↦ Matrix.piKronecker fun v ↦ E (y v)) fun _ ↦ rfl]
    exact sum_piKronecker_povm hE.2
  let σu : ι → Matrix S S ℂ := fun y ↦
    ((CFC.sqrt (F y) ⊗ₖ (1 : Matrix S S ℂ)) * ρs *
      (CFC.sqrt (F y) ⊗ₖ (1 : Matrix S S ℂ))ᴴ).partialTraceLeft
  have hσu_ps (y : ι) : (σu y).PosSemidef := (hρs_pd.mul_mul_conjTranspose_same _).partialTraceLeft
  let w : ι → ℝ := fun y ↦ Complex.re (σu y).trace
  have hw_nn (y : ι) : 0 ≤ w y := by
    have h := hσu_ps y; dsimp only [w]; rw [h.isHermitian.trace_eq_sum_eigenvalues]
    simpa using Finset.sum_nonneg fun s _ ↦ h.eigenvalues_nonneg s
  have hσu_tr (y : ι) : (σu y).trace = ((F y ⊗ₖ (1 : Matrix S S ℂ)) * ρs).trace := by
    have hS : (CFC.sqrt (F y)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    rw [Matrix.trace_partialTraceLeft, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hS.isHermitian.eq,
      ← Matrix.mul_kronecker_mul, CFC.sqrt_mul_sqrt_self (F y) (hF_ps y).nonneg, Matrix.mul_one]
  have hw_sum : ∑ y : ι, w y = 1 := by
    have hkron_sum : ∑ y : ι, F y ⊗ₖ (1 : Matrix S S ℂ) = 1 := by
      rw [← Matrix.one_kronecker_one, ← hF_sum]
      ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.sum_apply, Finset.sum_mul]
    simp only [w, hσu_tr, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hkron_sum,
      Matrix.one_mul, hρs_tr, Complex.one_re]
  have : Nonempty S := ⟨hρ.nonempty.some i⟩
  let ρy : ι → Matrix S S ℂ := fun y ↦
    if w y = 0 then (Fintype.card S : ℝ)⁻¹ • (1 : Matrix S S ℂ) else (w y)⁻¹ • σu y
  have hρy_dm (y : ι) : (ρy y).IsDensityMatrix := by
    dsimp only [ρy]; split_ifs with hw0
    · exact Matrix.isDensityMatrix_inv_card_smul_one
    · refine Matrix.isDensityMatrix_iff.mpr ⟨(hσu_ps y).smul (inv_nonneg.mpr (hw_nn y)), ?_⟩
      have him : (σu y).trace.im = 0 := by
        have := congrArg (fun M : Matrix S S ℂ ↦ M.trace.im) (hσu_ps y).isHermitian.eq
        simp only [Matrix.trace_conjTranspose, RCLike.star_def, Complex.conj_im] at this; linarith
      rw [Matrix.trace_smul, Complex.real_smul,
        show (σu y).trace = (w y : ℂ) from Complex.ext rfl (by simp [him])]
      exact_mod_cast inv_mul_cancel₀ hw0
  let combine : Ω × ι ≃ (V → Ω) :=
    { toFun := fun q v ↦ if hv : v = i then q.1 else
        q.2 ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩⟩
      invFun := fun x ↦ (x i, proj (Finset.univ.erase i) x)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp)
        (funext fun ⟨_, hv⟩ ↦ by simp [(Finset.mem_erase.mp hv).1])
      right_inv := fun _ ↦ funext fun v ↦ by by_cases hv : v = i <;> simp [hv] }
  have hjoint_eq (u : Ω) (y : ι) : w y * Complex.re (E u * ρy y).trace = p (combine (u, y)) := by
    have haux : w y * Complex.re (E u * ρy y).trace = Complex.re (E u * σu y).trace := by
      dsimp only [ρy]; split_ifs with hw0
      · simp [hw0, (hσu_ps y).re_trace_eq_zero_iff.mp hw0]
      · rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
          ← mul_assoc, mul_inv_cancel₀ hw0, one_mul]
    rw [haux]; change Complex.re (E u * σu y).trace = _; congr 1
    have hS : (CFC.sqrt (F y)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have hperm_eq : F y ⊗ₖ E u =
        Matrix.sitePerm i (Matrix.piKronecker fun v ↦ E (combine (u, y) v)) := by
      rw [Matrix.sitePerm_piKronecker]; congr 1
      · exact congrArg Matrix.piKronecker (funext fun v ↦ by simp [combine, v.2])
      · simp [combine]
    have h1 : (CFC.sqrt (F y) ⊗ₖ (1 : Matrix S S ℂ))ᴴ *
        ((1 : Matrix ({v : V // v ≠ i} → S) ({v : V // v ≠ i} → S) ℂ) ⊗ₖ E u) *
        (CFC.sqrt (F y) ⊗ₖ (1 : Matrix S S ℂ)) = F y ⊗ₖ E u := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hS.isHermitian.eq,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
        CFC.sqrt_mul_sqrt_self (F y) (hF_ps y).nonneg, Matrix.mul_one]
    calc (E u * σu y).trace
        = ((((1 : Matrix ({v : V // v ≠ i} → S) ({v : V // v ≠ i} → S) ℂ) ⊗ₖ E u) *
            ((CFC.sqrt (F y) ⊗ₖ 1) * ρs * (CFC.sqrt (F y) ⊗ₖ 1)ᴴ)).partialTraceLeft).trace := by
            rw [Matrix.partialTraceLeft_one_kronecker_mul]
      _ = ((F y ⊗ₖ E u) * ρs).trace := by
            rw [Matrix.trace_partialTraceLeft, Matrix.trace_mul_comm, Matrix.mul_assoc,
              Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc ((CFC.sqrt (F y) ⊗ₖ 1)ᴴ), h1, Matrix.trace_mul_comm]
      _ = (Matrix.sitePerm i
            ((Matrix.piKronecker fun v ↦ E (combine (u, y) v)) * ρ)).trace := by
            rw [hperm_eq, Matrix.sitePerm_mul]
      _ = _ := Matrix.trace_sitePerm (α := fun _ : V ↦ S) i _
  let _ : MeasurableSpace (V → Ω) := ⊤; let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace ι := ⊤; let _ : MeasurableSpace (↥({i} : Finset V) → Ω) := ⊤
  have _ := discrete_top (V → Ω); have _ := discrete_top Ω
  have _ := discrete_top ι; have _ := discrete_top (↥({i} : Finset V) → Ω)
  have hMI_eq : subsetMutualInfo p {i} (Finset.univ.erase i) =
      (∑ x : Ω, Real.negMulLog (Complex.re (E x * ∑ y, w y • ρy y).trace)) +
        (∑ y : ι, Real.negMulLog (w y)) -
        (∑ x : Ω, ∑ y : ι, Real.negMulLog (w y * Complex.re (E x * ρy y).trace)) := by
    rw [subsetMutualInfo_def, subsetEntropy_singleton_eq_eval, subsetEntropy_union_eq_prod]
    have hH1 : InformationTheory.shannonEntropyRVReal (fun x : V → Ω ↦ x i) (jointMeasure p) =
        ∑ u : Ω, Real.negMulLog (Complex.re (E u * ∑ y, w y • ρy y).trace) := by
      rw [InformationTheory.shannonEntropyRVReal_def, InformationTheory.shannonEntropyReal_def]
      refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [jointMeasure_map_real_singleton hp_nn]; congr 1
      calc ∑ x : V → Ω, (if x i = u then p x else 0)
          = ∑ q : Ω × ι, if q.1 = u then p (combine q) else 0 :=
              (Fintype.sum_equiv combine _ _ fun q ↦ by simp [combine]).symm
        _ = ∑ y : ι, w y * Complex.re (E u * ρy y).trace := by
              rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
              · exact Finset.sum_congr rfl fun y _ ↦ by simp [hjoint_eq u y]
              · intro _ _ h'; simp [h']
              · intro h; exact (h (Finset.mem_univ _)).elim
        _ = Complex.re (E u * ∑ y, w y • ρy y).trace := by
              simp only [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
              exact Finset.sum_congr rfl fun y _ ↦ by
                rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
    have hH2 : subsetEntropy p (Finset.univ.erase i) = ∑ y : ι, Real.negMulLog (w y) := by
      rw [subsetEntropy, InformationTheory.shannonEntropyRVReal_def,
        InformationTheory.shannonEntropyReal_def]
      refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [jointMeasure_map_real_singleton hp_nn]; congr 1
      calc ∑ x : V → Ω, (if proj (Finset.univ.erase i) x = y then p x else 0)
          = ∑ q : Ω × ι, if q.2 = y then p (combine q) else 0 :=
              (Fintype.sum_equiv combine _ _ fun q ↦ by
                rw [show proj (Finset.univ.erase i) (combine q) = q.2 from
                  funext fun ⟨_, hv⟩ ↦ by simp [combine, (Finset.mem_erase.mp hv).1]]).symm
        _ = ∑ u : Ω, w y * Complex.re (E u * ρy y).trace := by
              rw [Fintype.sum_prod_type_right, Finset.sum_eq_single y]
              · exact Finset.sum_congr rfl fun u _ ↦ by simp [hjoint_eq u y]
              · intro _ _ h'; simp [h']
              · intro h; exact (h (Finset.mem_univ _)).elim
        _ = w y := by
              rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hE.2,
                Matrix.one_mul, (hρy_dm y).trace, Complex.one_re, mul_one]
    have hH3 : InformationTheory.shannonEntropyRVReal
          (fun x : V → Ω ↦ (proj {i} x, proj (Finset.univ.erase i) x)) (jointMeasure p) =
        ∑ u : Ω, ∑ y : ι, Real.negMulLog (w y * Complex.re (E u * ρy y).trace) := by
      have hcomp := shannonEntropyRVReal_comp_injective (jointMeasure p)
        (U := fun x : V → Ω ↦ (proj {i} x, proj (Finset.univ.erase i) x)) (measurable_top _)
        ((singletonEquiv i).injective.prodMap Function.injective_id)
        ((singletonEquiv i).measurable.prodMap measurable_id)
      rw [← hcomp]; change InformationTheory.shannonEntropyRVReal combine.symm (jointMeasure p) = _
      rw [InformationTheory.shannonEntropyRVReal_def, InformationTheory.shannonEntropyReal_def,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [jointMeasure_map_real_singleton hp_nn combine.symm (u, y),
        Finset.sum_eq_single (combine (u, y))]
      · simp [hjoint_eq u y, combine.symm_apply_apply]
      · intro x _ hx; simp [show combine.symm x ≠ (u, y) from fun h ↦
          hx (combine.symm_apply_eq.mp h)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hH1, hH2, hH3]
  rw [hMI_eq]
  exact (holevo_bound_ensemble hw_nn hw_sum hρy_dm hE).trans
    (holevo_quantity_le_log_card hw_nn hw_sum hρy_dm)

end LocalPOVM

/-! ### 3. Decoupling Lemma (`lm:decoupling_star`) and Formalization Note 1 Counterexample -/

section DecouplingLemma

private def snocEquiv' {V : Type*} (k : ℕ) : (Fin k → V) × V ≃ (Fin (k + 1) → V) where
  toFun p := Fin.snoc p.1 p.2
  invFun t := (Fin.init t, t (Fin.last k))
  left_inv _ := Prod.ext (funext fun _ ↦ by simp [Fin.init_snoc]) (by simp [Fin.snoc_last])
  right_inv t := Fin.snoc_init_self t

private lemma subsetEntropy_empty {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    {p : (V → Ω) → ℝ} (hp_nn : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) :
    subsetEntropy p ∅ = 0 := by
  let _ : MeasurableSpace (V → Ω) := ⊤; let _ : MeasurableSpace (↥(∅ : Finset V) → Ω) := ⊤
  have _ := discrete_top (V → Ω); have _ := discrete_top (↥(∅ : Finset V) → Ω)
  have _ := isProbabilityMeasure_jointMeasure hp_nn hp_sum
  have _ : IsProbabilityMeasure ((jointMeasure p).map (proj (∅ : Finset V))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_top _).aemeasurable).mpr inferInstance
  rw [subsetEntropy, InformationTheory.shannonEntropyRVReal_def]
  have h1 := InformationTheory.shannonEntropyReal_nonneg
    ((jointMeasure p).map (proj (∅ : Finset V)))
  have h2 := InformationTheory.shannonEntropyReal_le_log_card
    ((jointMeasure p).map (proj (∅ : Finset V)))
  rw [Fintype.card_unique, Nat.cast_one, Real.log_one] at h2; linarith

/-- **Repaired expectation form of the decoupling lemma** (`lm:decoupling_star`, with `a ≠ b`):
averaging `I(X_a : X_b | X_{t(0)} ... X_{t(k'-1)})` over `0 ≤ k' < k`, `t ~ sworProb μ k'`, and
distinct sites `a ≠ b` weighted by `π a * μ b` is bounded by
`(1 / k) * ∑ i, π i * I(X_i : X_{-i})`. -/
theorem decoupling_lemma_expectation {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    {k : ℕ} (_hk : 1 ≤ k) {π μ : V → ℝ}
    (hπ_nn : ∀ i, 0 ≤ π i) (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1)
    (hk_supp : k < suppCard μ)
    {p : (V → Ω) → ℝ} (hp_nn : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) :
    (1 / (k : ℝ)) * ∑ k' ∈ Finset.range k, ∑ t : Fin k' → V, sworProb μ k' t *
        ∑ a : V, ∑ b ∈ Finset.univ.erase a,
          π a * μ b * condSubsetMutualInfo p a b (Finset.univ.image t) ≤
      (1 / (k : ℝ)) * ∑ i : V, π i * subsetMutualInfo p {i} (Finset.univ.erase i) := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let pref : (Fin k → V) → ℕ → Finset V := fun j r ↦
    (Finset.univ.filter fun l : Fin k ↦ l.val < r).image j
  have hper_i (i : V) :
      ∑ k' ∈ Finset.range k, ∑ t : Fin k' → V, sworProb μ k' t *
          ∑ b ∈ Finset.univ.erase i, μ b * condSubsetMutualInfo p i b (Finset.univ.image t) ≤
        subsetMutualInfo p {i} (Finset.univ.erase i) := by
    let S : (Fin k → V) → ℕ → Finset V := fun j r ↦ (pref j r).erase i
    have hpt (j : Fin k → V) :
        (∑ k' ∈ Finset.range k, if h : k' < k then (if j ⟨k', h⟩ = i then 0 else
            condSubsetMutualInfo p i (j ⟨k', h⟩) (pref j k')) else 0) ≤
          subsetMutualInfo p {i} (Finset.univ.erase i) := by
      have hmono :
          subsetMutualInfo p {i} (S j k) ≤ subsetMutualInfo p {i} (Finset.univ.erase i) :=
        subsetMutualInfo_mono_right hp_nn hp_sum fun v hv ↦
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1, Finset.mem_univ v⟩
      have htel : subsetMutualInfo p {i} (S j k) =
          ∑ k' ∈ Finset.range k, (subsetMutualInfo p {i} (S j (k' + 1)) -
            subsetMutualInfo p {i} (S j k')) := by
        rw [Finset.sum_range_sub (fun r ↦ subsetMutualInfo p {i} (S j r)) k,
          show S j 0 = ∅ by ext; simp [S, pref],
          show subsetMutualInfo p {i} ∅ = 0 by
            rw [subsetMutualInfo_def, Finset.union_empty, subsetEntropy_empty hp_nn hp_sum]; ring,
          sub_zero]
      refine le_trans (Finset.sum_le_sum fun k' hk' ↦ ?_) (htel.symm.le.trans hmono)
      have hlt : k' < k := Finset.mem_range.mp hk'; simp only [hlt, ↓reduceDIte]
      have hS_succ : S j (k' + 1) =
          if j ⟨k', hlt⟩ = i then S j k' else insert (j ⟨k', hlt⟩) (S j k') := by
        have hfilt : (Finset.univ.filter fun l : Fin k ↦ l.val < k' + 1) =
            insert ⟨k', hlt⟩ (Finset.univ.filter fun l : Fin k ↦ l.val < k') := by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        dsimp only [S, pref]; rw [hfilt, Finset.image_insert]
        by_cases hji : j ⟨k', hlt⟩ = i
        · simp [hji, Finset.erase_insert_eq_erase]
        · simp [hji, Finset.erase_insert_of_ne hji]
      by_cases hji : j ⟨k', hlt⟩ = i
      · simp [hji, hS_succ]
      · simp only [hji, ↓reduceIte, hS_succ, subsetMutualInfo_insert_right hp_nn hp_sum,
          add_sub_cancel_left]
        by_cases hiC : i ∈ pref j k'
        · rw [condSubsetMutualInfo_eq_zero_of_mem_left hp_nn hp_sum hiC]
          exact condSubsetMutualInfo_nonneg hp_nn hp_sum _ _ _
        · rw [show S j k' = pref j k' from Finset.erase_eq_of_notMem hiC]
    have havg :
        ∑ k' ∈ Finset.range k, ∑ j : Fin k → V, sworProb μ k j *
          (if h : k' < k then (if j ⟨k', h⟩ = i then 0 else
            condSubsetMutualInfo p i (j ⟨k', h⟩) (pref j k')) else 0) ≤
          subsetMutualInfo p {i} (Finset.univ.erase i) := by
      rw [Finset.sum_comm]
      calc _ = ∑ j : Fin k → V, sworProb μ k j * ∑ k' ∈ Finset.range k, _ :=
                Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ j : Fin k → V, sworProb μ k j * subsetMutualInfo p {i} (Finset.univ.erase i) :=
              Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_left (hpt j) (sworProb_nonneg hμ_nn hμ_sum k j)
        _ = _ := by
              rw [← Finset.sum_mul, sum_sworProb_eq_one hμ_nn hμ_sum (Nat.le_of_lt hk_supp),
                one_mul]
    refine le_trans (Finset.sum_le_sum fun k' hk' ↦ ?_) havg
    have hlt : k' < k := Finset.mem_range.mp hk'
    let g : (Fin (k' + 1) → V) → ℝ := fun s ↦ if s (Fin.last k') = i then 0 else
      condSubsetMutualInfo p i (s (Fin.last k')) (Finset.univ.image (Fin.init s))
    have hmarg : (∑ j : Fin k → V, sworProb μ k j * (if h : k' < k then
        (if j ⟨k', h⟩ = i then 0 else condSubsetMutualInfo p i (j ⟨k', h⟩) (pref j k')) else 0)) =
        ∑ s : Fin (k' + 1) → V, sworProb μ (k' + 1) s * g s := by
      rw [← sum_sworProb_comp_castLE hμ_nn hμ_sum (Nat.succ_le_of_lt hlt)
        (Nat.le_of_lt hk_supp) g]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [hlt, ↓reduceDIte]; congr 1
      have himg : Finset.univ.image (Fin.init fun r : Fin (k' + 1) ↦
          j (Fin.castLE (Nat.succ_le_of_lt hlt) r)) = pref j k' := by
        ext v; simp only [pref, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨r, hr⟩ ↦ ⟨⟨r.val, lt_trans r.isLt hlt⟩, r.isLt, hr⟩,
          fun ⟨l, hl, hlv⟩ ↦ ⟨⟨l.val, hl⟩, hlv⟩⟩
      simp only [g, himg]; rfl
    rw [hmarg, show ∑ s : Fin (k' + 1) → V, sworProb μ (k' + 1) s * g s =
        ∑ t : Fin k' → V, ∑ b : V, sworProb μ (k' + 1) (Fin.snoc t b) *
          (if b = i then 0 else condSubsetMutualInfo p i b (Finset.univ.image t)) by
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (snocEquiv' k') _ _ fun ⟨t, b⟩ ↦ by
        simp [snocEquiv', g, Fin.init_snoc, Fin.snoc_last]).symm]
    refine Finset.sum_le_sum fun t _ ↦ ?_; rw [Finset.mul_sum]
    rw [show (∑ b : V, sworProb μ (k' + 1) (Fin.snoc t b) *
        (if b = i then 0 else condSubsetMutualInfo p i b (Finset.univ.image t))) =
        ∑ b ∈ Finset.univ.erase i, sworProb μ (k' + 1) (Fin.snoc t b) *
          condSubsetMutualInfo p i b (Finset.univ.image t) by
      rw [show Finset.univ.erase i = Finset.univ.filter (fun b : V ↦ b ≠ i) by ext; simp,
        Finset.sum_filter]
      exact Finset.sum_congr rfl fun b _ ↦ by by_cases h : b = i <;> simp [h]]
    refine Finset.sum_le_sum fun b _ ↦ ?_; rw [← mul_assoc]
    by_cases hb : b ∈ Set.range t
    · rw [condSubsetMutualInfo_eq_zero_of_mem_right hp_nn hp_sum
        (by simpa [Set.mem_range] using hb), mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right
        (sworProb_snoc_ge_mul hμ_nn hμ_sum (lt_trans hlt hk_supp) hb)
        (condSubsetMutualInfo_nonneg hp_nn hp_sum _ _ _)
  calc _ = ∑ i : V, π i * ∑ k' ∈ Finset.range k, ∑ t : Fin k' → V, sworProb μ k' t *
            ∑ b ∈ Finset.univ.erase i, μ b * condSubsetMutualInfo p i b (Finset.univ.image t) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hper_i i) (hπ_nn i)

private lemma decoupling_lemma_exists_of_bound {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    {k : ℕ} (hk : 1 ≤ k) {π μ : V → ℝ}
    (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i, π i = 1)
    (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1) (hk_supp : k < suppCard μ)
    {p : (V → Ω) → ℝ} (hp_nn : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) {B : ℝ}
    (hB : ∀ i, subsetMutualInfo p {i} (Finset.univ.erase i) ≤ B) :
    ∃ k' < k, ∃ t : Fin k' → V, Function.Injective t ∧ (∀ r, μ (t r) ≠ 0) ∧
      ∑ a : V, ∑ b ∈ Finset.univ.erase a,
        π a * μ b * condSubsetMutualInfo p a b (Finset.univ.image t) ≤ B / (k : ℝ) := by
  let F : ∀ k' : ℕ, (Fin k' → V) → ℝ := fun k' t ↦
    ∑ a : V, ∑ b ∈ Finset.univ.erase a,
      π a * μ b * condSubsetMutualInfo p a b (Finset.univ.image t)
  have hbound : (1 / (k : ℝ)) * ∑ k' ∈ Finset.range k, ∑ t : Fin k' → V,
      sworProb μ k' t * F k' t ≤ B / (k : ℝ) :=
    (decoupling_lemma_expectation hk hπ_nn hμ_nn hμ_sum hk_supp hp_nn hp_sum).trans <|
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hB i) (hπ_nn i)) (by positivity)).trans_eq <| by
          rw [← Finset.sum_mul, hπ_sum, one_mul, one_div, div_eq_inv_mul]
  by_contra hcontra; push Not at hcontra
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hsum_w : ∑ k' ∈ Finset.range k, ∑ t : Fin k' → V, sworProb μ k' t = (k : ℝ) := by
    have h1 : ∀ k' ∈ Finset.range k, ∑ t : Fin k' → V, sworProb μ k' t = 1 := fun k' hk' ↦
      sum_sworProb_eq_one hμ_nn hμ_sum (le_of_lt (lt_trans (Finset.mem_range.mp hk') hk_supp))
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hterm_ge (k' : ℕ) (hk' : k' ∈ Finset.range k) (t : Fin k' → V) :
      sworProb μ k' t * (B / (k : ℝ)) ≤ sworProb μ k' t * F k' t := by
    by_cases hw : sworProb μ k' t = 0
    · rw [hw, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (le_of_lt (hcontra k' (Finset.mem_range.mp hk') t
        (by by_contra hni; exact hw (sworProb_of_not_injective hni))
        fun r hr ↦ hw (sworProb_eq_zero_of_apply_eq_zero hr)))
        (sworProb_nonneg hμ_nn hμ_sum k' t)
  have hex : ∃ k' ∈ Finset.range k, ∃ t : Fin k' → V, 0 < sworProb μ k' t := by
    by_contra hnone; push Not at hnone
    have h0 : ∑ k' ∈ Finset.range k, ∑ t : Fin k' → V, sworProb μ k' t = 0 :=
      Finset.sum_eq_zero fun k' hk' ↦ Finset.sum_eq_zero fun t _ ↦
        le_antisymm (hnone k' hk' t) (sworProb_nonneg hμ_nn hμ_sum k' t)
    linarith
  obtain ⟨k₀, hk₀, t₀, ht₀⟩ := hex
  have hstrict : ∑ k' ∈ Finset.range k, ∑ t : Fin k' → V, sworProb μ k' t * (B / (k : ℝ)) <
      ∑ k' ∈ Finset.range k, ∑ t : Fin k' → V, sworProb μ k' t * F k' t :=
    Finset.sum_lt_sum (fun k' hk' ↦ Finset.sum_le_sum fun t _ ↦ hterm_ge k' hk' t)
      ⟨k₀, hk₀, Finset.sum_lt_sum (fun t _ ↦ hterm_ge k₀ hk₀ t) ⟨t₀, Finset.mem_univ _,
        mul_lt_mul_of_pos_left (hcontra k₀ (Finset.mem_range.mp hk₀) t₀
          (by by_contra hni; exact ne_of_gt ht₀ (sworProb_of_not_injective hni))
          fun r hr ↦ ne_of_gt ht₀ (sworProb_eq_zero_of_apply_eq_zero hr)) ht₀⟩⟩
  have hL : ∑ k' ∈ Finset.range k, ∑ t : Fin k' → V, sworProb μ k' t * (B / (k : ℝ)) = B := by
    simp_rw [← Finset.sum_mul, hsum_w, mul_div_cancel₀ _ (ne_of_gt hk_pos)]
  rw [hL] at hstrict
  have : B / (k : ℝ) < (1 / (k : ℝ)) * ∑ k' ∈ Finset.range k, ∑ t : Fin k' → V,
      sworProb μ k' t * F k' t := by
    rw [one_div, ← div_eq_inv_mul]; exact div_lt_div_of_pos_right hstrict hk_pos
  linarith

/-- **Classical existence form of the decoupling lemma** (`lm:decoupling_star`): there exists an
injective tuple `t : Fin k' → V` (`k' < k`, supported on `supp μ`) with
`∑_{a ≠ b} π a * μ b * I(X_a : X_b | X_t) ≤ Real.log (Fintype.card Ω) / k`. -/
theorem decoupling_lemma_exists {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    {k : ℕ} (hk : 1 ≤ k) {π μ : V → ℝ}
    (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i, π i = 1)
    (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1) (hk_supp : k < suppCard μ)
    {p : (V → Ω) → ℝ} (hp_nn : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) :
    ∃ k' < k, ∃ t : Fin k' → V, Function.Injective t ∧ (∀ r, μ (t r) ≠ 0) ∧
      ∑ a : V, ∑ b ∈ Finset.univ.erase a,
        π a * μ b * condSubsetMutualInfo p a b (Finset.univ.image t) ≤
        Real.log (Fintype.card Ω) / (k : ℝ) :=
  decoupling_lemma_exists_of_bound hk hπ_nn hπ_sum hμ_nn hμ_sum hk_supp hp_nn hp_sum
    fun i ↦ subsetMutualInfo_le_log_card hp_nn hp_sum i _

/-- **Quantum local-POVM existence form of the decoupling lemma**: for outcomes `povmJointProb E ρ`
of a local POVM `E` on a state `ρ : Matrix (V → S) (V → S) ℂ`, Holevo's bound replaces
`Real.log (Fintype.card Ω)` with the Hilbert-space dimension bound `Real.log (Fintype.card S)`. -/
theorem decoupling_lemma_exists_povm {V S Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Fintype Ω]
    {k : ℕ} (hk : 1 ≤ k) {π μ : V → ℝ}
    (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i, π i = 1)
    (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1) (hk_supp : k < suppCard μ)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix)
    {E : Ω → Matrix S S ℂ} (hE : Matrix.IsPOVM E) :
    ∃ k' < k, ∃ t : Fin k' → V, Function.Injective t ∧ (∀ r, μ (t r) ≠ 0) ∧
      ∑ a : V, ∑ b ∈ Finset.univ.erase a,
        π a * μ b * condSubsetMutualInfo (povmJointProb E ρ) a b (Finset.univ.image t) ≤
        Real.log (Fintype.card S) / (k : ℝ) :=
  decoupling_lemma_exists_of_bound hk hπ_nn hπ_sum hμ_nn hμ_sum hk_supp
    (povmJointProb_nonneg hE hρ.posSemidef) (sum_povmJointProb_eq_one hE hρ)
    fun i ↦ productPOVM_mutualInfo_le_log_card hρ hE i

/-- **Formalization Note 1 counterexample**: on `V = Fin 3`, `k = 2`, `Ω = Bool`, uniform
`π = μ = 1/3`, and independent uniform bits `p = 1/8`, all hypotheses of Lemma `lm:decoupling_star`
hold, the RHS equals `0`, while the literal LHS including `a = b` equals
`(5 / 18) * Real.log 2 > 0`. -/
theorem decoupling_lemma_literal_counterexample :
    let π : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let μ : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let p : (Fin 3 → Bool) → ℝ := fun _ ↦ 1 / 8
    (∀ i, 0 ≤ π i) ∧ (∑ i, π i = 1) ∧ (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i = 1) ∧
      1 ≤ 2 ∧ 2 < suppCard μ ∧ (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
      ((1 / (2 : ℝ)) * ∑ k' ∈ Finset.range 2, ∑ t : Fin k' → Fin 3, sworProb μ k' t *
        ∑ a : Fin 3, ∑ b : Fin 3,
          π a * μ b * condSubsetMutualInfo p a b (Finset.univ.image t)) =
        (5 / 18 : ℝ) * Real.log 2 ∧
      ((1 / (2 : ℝ)) * ∑ i : Fin 3, π i * subsetMutualInfo p {i} (Finset.univ.erase i)) = 0 ∧
      ((1 / (2 : ℝ)) * ∑ i : Fin 3, π i * subsetMutualInfo p {i} (Finset.univ.erase i)) <
        ((1 / (2 : ℝ)) * ∑ k' ∈ Finset.range 2, ∑ t : Fin k' → Fin 3, sworProb μ k' t *
          ∑ a : Fin 3, ∑ b : Fin 3,
            π a * μ b * condSubsetMutualInfo p a b (Finset.univ.image t)) := by
  intro π μ p
  have hp_nn : ∀ x, 0 ≤ p x := fun _ ↦ by positivity
  have hp_sum : ∑ x : Fin 3 → Bool, p x = 1 := by simp [p, Finset.sum_const]
  have hsupp : 2 < suppCard μ := by
    have hall : Finset.univ.filter (fun i : Fin 3 ↦ μ i ≠ 0) = Finset.univ := by ext; simp [μ]
    rw [suppCard_eq_card_filter, hall]; decide
  have hH (A : Finset (Fin 3)) : subsetEntropy p A = (A.card : ℝ) * Real.log 2 := by
    let _ : MeasurableSpace (Fin 3 → Bool) := ⊤; let _ : MeasurableSpace (A → Bool) := ⊤
    have _ := discrete_top (Fin 3 → Bool); have _ := discrete_top (A → Bool)
    rw [subsetEntropy, InformationTheory.shannonEntropyRVReal_def,
      InformationTheory.shannonEntropyReal_def]
    have hfib (y : A → Bool) :
        ((jointMeasure p).map (proj A)).real {y} = ((2 : ℝ) ^ A.card)⁻¹ := by
      rw [jointMeasure_map_real_singleton hp_nn]
      let e : ({x : Fin 3 → Bool // proj A x = y}) ≃ ({v : Fin 3 // v ∉ A} → Bool) :=
        ⟨fun x v ↦ x.1 v.1, fun z ↦ ⟨fun v ↦ if hv : v ∈ A then y ⟨v, hv⟩ else z ⟨v, hv⟩,
          funext fun ⟨_, hv⟩ ↦ by simp [proj, hv]⟩,
         fun ⟨_, hx⟩ ↦ Subtype.ext (funext fun v ↦ by
           by_cases hv : v ∈ A
           · simp only [hv, ↓reduceDIte]; exact (congrFun hx ⟨v, hv⟩).symm
           · simp [hv]),
         fun _ ↦ funext fun ⟨_, hv⟩ ↦ by simp [hv]⟩
      have hcard : (Finset.univ.filter (fun x : Fin 3 → Bool ↦ proj A x = y)).card =
          2 ^ (3 - A.card) := by
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
      rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
      have hpow : (2 : ℝ) ^ (3 - A.card) * (2 : ℝ) ^ A.card = 8 := by
        rw [← pow_add, Nat.sub_add_cancel (by simpa using Finset.card_le_univ A)]; norm_num
      have h2 : (2 : ℝ) ^ A.card ≠ 0 := by positivity
      push_cast; field_simp [h2]; linarith
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe, nsmul_eq_mul, Real.negMulLog, Real.log_inv, Real.log_pow]
    have h2 : (2 : ℝ) ^ A.card ≠ 0 := by positivity
    push_cast; field_simp [h2]
  have hRHS : (1 / (2 : ℝ)) * ∑ i : Fin 3, π i *
      subsetMutualInfo p {i} (Finset.univ.erase i) = 0 := by
    have hI (i : Fin 3) : subsetMutualInfo p {i} (Finset.univ.erase i) = 0 := by
      rw [subsetMutualInfo_def, Finset.singleton_union, Finset.insert_erase (Finset.mem_univ i),
        hH, hH, hH, Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]; norm_num; ring
    simp [hI]
  have hcmi (a b : Fin 3) (C : Finset (Fin 3)) :
      condSubsetMutualInfo p a b C = if a = b ∧ a ∉ C then Real.log 2 else 0 := by
    have hchain := subsetMutualInfo_insert_right hp_nn hp_sum a b C
    have h1 : subsetMutualInfo p {a} (insert b C) =
        if a = b ∨ a ∈ C then Real.log 2 else 0 := by
      rw [subsetMutualInfo_def, hH, hH, hH, Finset.card_singleton, Finset.singleton_union]
      by_cases h : a ∈ insert b C
      · rw [Finset.insert_eq_of_mem h,
          ite_eq_left_iff.mpr fun nh ↦ absurd (Finset.mem_insert.mp h) nh]
        ring
      · rw [Finset.card_insert_of_notMem h,
          ite_eq_right_iff.mpr fun hh ↦ absurd (Finset.mem_insert.mpr hh) h]; push_cast; ring
    have h2 : subsetMutualInfo p {a} C = if a ∈ C then Real.log 2 else 0 := by
      rw [subsetMutualInfo_def, hH, hH, hH, Finset.card_singleton, Finset.singleton_union]
      by_cases h : a ∈ C
      · rw [Finset.insert_eq_of_mem h, ite_eq_left_iff.mpr fun nh ↦ absurd h nh]; ring
      · rw [Finset.card_insert_of_notMem h, ite_eq_right_iff.mpr fun hh ↦ absurd hh h]
        push_cast; ring
    rw [h1, h2] at hchain
    by_cases hab : a = b
    · subst hab; by_cases haC : a ∈ C <;> simp [haC] at hchain ⊢ <;> linarith
    · by_cases haC : a ∈ C <;> simp [hab, haC] at hchain ⊢ <;> linarith
  have hLHS : (1 / (2 : ℝ)) * ∑ k' ∈ Finset.range 2, ∑ t : Fin k' → Fin 3, sworProb μ k' t *
      ∑ a : Fin 3, ∑ b : Fin 3,
        π a * μ b * condSubsetMutualInfo p a b (Finset.univ.image t) =
      (5 / 18 : ℝ) * Real.log 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : ∑ t : Fin 0 → Fin 3, sworProb μ 0 t * ∑ a : Fin 3, ∑ b : Fin 3,
        π a * μ b * condSubsetMutualInfo p a b (Finset.univ.image t) =
        (1 / 3 : ℝ) * Real.log 2 := by
      rw [Fintype.sum_unique]; simp_rw [sworProb_zero, one_mul, hcmi]
      simp [π, μ]; ring
    have h1 : ∑ t : Fin 1 → Fin 3, sworProb μ 1 t * ∑ a : Fin 3, ∑ b : Fin 3,
        π a * μ b * condSubsetMutualInfo p a b (Finset.univ.image t) =
        (2 / 9 : ℝ) * Real.log 2 := by
      rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _
        (fun c : Fin 3 ↦ μ c * ∑ a : Fin 3, ∑ b : Fin 3,
          π a * μ b * if a = b ∧ a ≠ c then Real.log 2 else 0) fun t ↦ by
          rw [sworProb_one]; congr 1
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hcmi]; congr 1; simp]
      simp [Fin.sum_univ_three, π, μ]; ring
    rw [h0, h1]; ring
  refine ⟨fun _ ↦ by positivity, by simp [π], fun _ ↦ by positivity, by simp [μ],
    by omega, hsupp, hp_nn, hp_sum, hLHS, hRHS, ?_⟩
  rw [hLHS, hRHS]; positivity

end DecouplingLemma

end Papers.arxiv_2410_08322
