module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Hoeksma, Gavin Speek, Marc Uetz,
   "Stochastic Minimum Spanning Trees with a Single Sample", arXiv:2409.16119,
   https://arxiv.org/abs/2409.16119. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2409_16119.MatroidCombinatorics

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Exponential Single-Sample Model and Contraction Recursion

This module formalizes the single-sample stochastic optimization model (Section 4, `sec:model`,
`main.tex:358-387`) and the matroid versions of the contraction identities (Section 5.1,
`lemma_conditional_sam` and `lemma_contract_opt`, `main.tex:430-470`, extended to matroids in
Section 6, `main.tex:565-572`) of *Stochastic Minimum Spanning Trees with a Single Sample*
(Hoeksma, Speek, and Uetz, `arXiv:2409.16119`).

## Main definitions

* `Papers.arxiv_2409_16119.extendWeight`: zero-extension of a sample vector `w : E → ℝ` to `α`.
* `Papers.arxiv_2409_16119.expWeightMeasure`: product probability measure of independent
  exponential distributions `exp(λ_e)` on `E → ℝ`.
* `Papers.arxiv_2409_16119.firstChosenEvent`: event `Ch(M, e, 1)` that `e` has strictly
  smallest sampled weight among all elements of `E`.
* `Papers.arxiv_2409_16119.samBase`: Edmonds' greedy minimum-weight basis (`SAM`) implemented via
  `Cslib.Algorithms.Lean.Matroid.greedyMinBasis`.
* `Papers.arxiv_2409_16119.samExpectedCost`: double expectation `𝔼_{w̃} 𝔼_w [w(T^SAM(w̃))]`.
* `Papers.arxiv_2409_16119.optExpectedCost`: non-adaptive optimum `min_B 𝔼_w [w(B)]`.
* `Papers.arxiv_2409_16119.samRatio`: relative performance `α(M, λ) = 𝔼[SAM] / 𝔼[OPT]`.

## Main results

* `Papers.arxiv_2409_16119.integral_setWeight_expWeightMeasure`: linearity of expectation
  `𝔼_w [w(B)] = ∑_{e ∈ B} 1 / λ_e`.
* `Papers.arxiv_2409_16119.integral_firstChosenEvent_shift`,
  `Papers.arxiv_2409_16119.measureReal_firstChosenEvent`, and
  `Papers.arxiv_2409_16119.cond_firstChosenEvent_map_shift`: competing-exponentials winning
  probabilities `λ_e / ∑_f λ_f` and memorylessness of the excess weights `(w_f - w_e)_{f ≠ e}`.
* `Papers.arxiv_2409_16119.matroid_conditional_sam_sub_inv_eq`: matroid version of Lemma 5
  (`lemma_conditional_sam`, `main.tex:432-438`).
* `Papers.arxiv_2409_16119.matroid_contract_opt_sub_inv_eq`: matroid version of Lemma 6
  (`lemma_contract_opt`, `main.tex:445-451`).
-/

public section

open Set MeasureTheory ProbabilityTheory Matroid
open scoped ENNReal Matroid ProbabilityTheory

namespace Papers.arxiv_2409_16119

section ExponentialProductMeasure

variable {α : Type*}

/-- Zero-extension of a weight vector `w : E → ℝ` on a subset `E : Set α` to all of `α`. -/
noncomputable def extendWeight {E : Set α} (w : E → ℝ) (e : α) : ℝ := by
  classical
  exact if h : e ∈ E then w ⟨e, h⟩ else 0

/-- Evaluating `extendWeight w` at a ground element `e ∈ E` recovers `w ⟨e, he⟩`. -/
@[simp]
theorem extendWeight_of_mem {E : Set α} (w : E → ℝ) {e : α} (he : e ∈ E) :
    extendWeight w e = w ⟨e, he⟩ := by
  classical
  simp [extendWeight, he]

/-- Evaluating `extendWeight w` outside `E` yields `0`. -/
@[simp]
theorem extendWeight_of_notMem {E : Set α} (w : E → ℝ) {e : α} (he : e ∉ E) :
    extendWeight w e = 0 := by
  classical
  simp [extendWeight, he]

/-- Injectivity of `w : E → ℝ` is equivalent to `Set.InjOn (extendWeight w) E`. -/
theorem injOn_extendWeight_iff {E : Set α} {w : E → ℝ} :
    Set.InjOn (extendWeight w) E ↔ Function.Injective w := by
  constructor
  · intro hinj a b hab
    exact Subtype.ext (hinj a.2 b.2 (by simpa using hab))
  · intro hinj a ha b hb hab
    rw [extendWeight_of_mem w ha, extendWeight_of_mem w hb] at hab
    exact congrArg Subtype.val (hinj hab)

/-- The product measure on `E → ℝ` of independent exponential distributions with rates `lam e`. -/
noncomputable def expWeightMeasure (E : Set α) (hE : E.Finite) (lam : α → ℝ) : Measure (E → ℝ) :=
  let _ : Fintype E := hE.fintype
  Measure.pi fun e : E ↦ ProbabilityTheory.expMeasure (lam e.1)

/-- For any `Fintype E` instance, `expWeightMeasure E hE lam` coincides with `Measure.pi`. -/
theorem expWeightMeasure_eq_pi (E : Set α) (hE : E.Finite) [inst : Fintype E] (lam : α → ℝ) :
    expWeightMeasure E hE lam = Measure.pi fun e : E ↦ ProbabilityTheory.expMeasure (lam e.1) := by
  unfold expWeightMeasure
  have hsub : hE.fintype = inst := Subsingleton.elim _ _
  cases hsub
  rfl

/-- When every rate `lam e` (`e ∈ E`) is strictly positive, `expWeightMeasure E hE lam` is a
probability measure. -/
theorem isProbabilityMeasure_expWeightMeasure (E : Set α) (hE : E.Finite) {lam : α → ℝ}
    (hlam : ∀ e ∈ E, 0 < lam e) : IsProbabilityMeasure (expWeightMeasure E hE lam) := by
  let _ : Fintype E := hE.fintype
  rw [expWeightMeasure_eq_pi]
  have _ : ∀ e : E, IsProbabilityMeasure (ProbabilityTheory.expMeasure (lam e.1)) :=
    fun e ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure (hlam e.1 e.2)
  infer_instance

/-- Congruence of `expWeightMeasure` when two rate functions agree on `E`. -/
theorem expWeightMeasure_congr (E : Set α) (hE : E.Finite) {lam₁ lam₂ : α → ℝ}
    (h : ∀ e ∈ E, lam₁ e = lam₂ e) :
    expWeightMeasure E hE lam₁ = expWeightMeasure E hE lam₂ := by
  let _ : Fintype E := hE.fintype
  rw [expWeightMeasure_eq_pi, expWeightMeasure_eq_pi]
  congr 1
  ext e
  rw [h e.1 e.2]

/-- The coordinate marginal of `expWeightMeasure E hE lam` at `e : E` is `expMeasure (lam e.1)`. -/
theorem expWeightMeasure_map_eval (E : Set α) (hE : E.Finite) {lam : α → ℝ}
    (hlam : ∀ f ∈ E, 0 < lam f) (e : E) :
    (expWeightMeasure E hE lam).map (Function.eval e) = ProbabilityTheory.expMeasure (lam e.1) := by
  let _ : Fintype E := hE.fintype
  have _ : ∀ f : E, IsProbabilityMeasure (ProbabilityTheory.expMeasure (lam f.1)) :=
    fun f ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure (hlam f.1 f.2)
  rw [expWeightMeasure_eq_pi]
  exact (MeasureTheory.measurePreserving_eval
    (μ := fun f : E ↦ ProbabilityTheory.expMeasure (lam f.1)) e).map_eq

/-- Each coordinate evaluation `w ↦ w e` is integrable under `expWeightMeasure E hE lam`. -/
theorem integrable_eval_expWeightMeasure (E : Set α) (hE : E.Finite) {lam : α → ℝ}
    (hlam : ∀ f ∈ E, 0 < lam f) (e : E) :
    Integrable (fun w : E → ℝ ↦ w e) (expWeightMeasure E hE lam) := by
  have hint_id : Integrable (fun x : ℝ ↦ x) (ProbabilityTheory.expMeasure (lam e.1)) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure (hlam e.1 e.2) 1
  have hmap : (expWeightMeasure E hE lam).map (Function.eval e) =
      ProbabilityTheory.expMeasure (lam e.1) := expWeightMeasure_map_eval E hE hlam e
  rw [← hmap] at hint_id
  exact hint_id.comp_aemeasurable (measurable_pi_apply e).aemeasurable

/-- The expected value of coordinate `e` under `expWeightMeasure E hE lam` is `(lam e.1)⁻¹`. -/
theorem integral_eval_expWeightMeasure (E : Set α) (hE : E.Finite) {lam : α → ℝ}
    (hlam : ∀ f ∈ E, 0 < lam f) (e : E) :
    ∫ w, w e ∂(expWeightMeasure E hE lam) = (lam e.1)⁻¹ := by
  have hmap := expWeightMeasure_map_eval E hE hlam e
  have h1 : ∫ x : ℝ, x ∂((expWeightMeasure E hE lam).map (Function.eval e)) =
      ∫ w, w e ∂(expWeightMeasure E hE lam) :=
    integral_map (measurable_pi_apply e).aemeasurable aestronglyMeasurable_id
  rw [← h1, hmap]
  exact TauCeti.Probability.integral_id_expMeasure (hlam e.1 e.2)

/-- **Linearity of expectation (`main.tex:380-381`).** For any subset `B ⊆ E`, the expected weight
of `B` under `expWeightMeasure E hE lam` equals `∑_{e ∈ B} (lam e)⁻¹`. -/
theorem integral_setWeight_expWeightMeasure (E : Set α) (hE : E.Finite) {lam : α → ℝ}
    (hlam : ∀ f ∈ E, 0 < lam f) {B : Set α} (hBE : B ⊆ E) :
    ∫ w, setWeight (extendWeight w) B ∂(expWeightMeasure E hE lam) =
      setWeight (fun e ↦ (lam e)⁻¹) B := by
  have hBfin : B.Finite := hE.subset hBE
  have heq : (fun w : E → ℝ ↦ setWeight (extendWeight w) B) =
      fun w ↦ ∑ e ∈ hBfin.toFinset.attach, w ⟨e.1, hBE (hBfin.mem_toFinset.mp e.2)⟩ := by
    ext w
    rw [setWeight_eq_sum _ hBfin, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    exact extendWeight_of_mem w (hBE (hBfin.mem_toFinset.mp e.2))
  have hsum := MeasureTheory.integral_finsetSum hBfin.toFinset.attach
    (f := fun e (w : E → ℝ) ↦ w ⟨e.1, hBE (hBfin.mem_toFinset.mp e.2)⟩) fun e _ ↦
    integrable_eval_expWeightMeasure E hE hlam ⟨e.1, hBE (hBfin.mem_toFinset.mp e.2)⟩
  rw [heq, hsum]
  rw [setWeight_eq_sum _ hBfin, ← Finset.sum_attach hBfin.toFinset (fun e ↦ (lam e)⁻¹)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  exact integral_eval_expWeightMeasure E hE hlam ⟨e.1, hBE (hBfin.mem_toFinset.mp e.2)⟩

/-- Coordinate restriction from `T → ℝ` to `S → ℝ` for `S ⊆ T`. -/
def restrictWeight {S T : Set α} (hST : S ⊆ T) (w : T → ℝ) : S → ℝ :=
  fun e ↦ w ⟨e.1, hST e.2⟩

/-- Pointwise evaluation of coordinate restriction `restrictWeight`. -/
theorem restrictWeight_apply {S T : Set α} (hST : S ⊆ T) (w : T → ℝ) (e : S) :
    restrictWeight hST w e = w ⟨e.1, hST e.2⟩ := by
  rfl

/-- Coordinate restriction `restrictWeight hST` is measurable. -/
@[fun_prop]
theorem measurable_restrictWeight {S T : Set α} (hST : S ⊆ T) :
    Measurable (restrictWeight hST) :=
  Measurable.of_eval fun e : S ↦ measurable_pi_apply (⟨e.1, hST e.2⟩ : T)

/-- Restricting coordinates pushes `expWeightMeasure T hT lam` forward to
`expWeightMeasure S hS lam`. -/
theorem expWeightMeasure_map_restrict {S T : Set α} (hS : S.Finite) (hT : T.Finite)
    (hST : S ⊆ T) {lam : α → ℝ} (hlam : ∀ e ∈ T, 0 < lam e) :
    (expWeightMeasure T hT lam).map (restrictWeight hST) = expWeightMeasure S hS lam := by
  classical
  let _ : Fintype S := hS.fintype
  let _ : Fintype T := hT.fintype
  have _ : ∀ e : T, IsProbabilityMeasure (ProbabilityTheory.expMeasure (lam e.1)) :=
    fun e ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure (hlam e.1 e.2)
  have _ : ∀ e : S, IsProbabilityMeasure (ProbabilityTheory.expMeasure (lam e.1)) :=
    fun e ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure (hlam e.1 (hST e.2))
  rw [expWeightMeasure_eq_pi, expWeightMeasure_eq_pi]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_restrictWeight hST) (MeasurableSet.univ_pi hs)]
  have hpre : restrictWeight hST ⁻¹' Set.univ.pi s =
      Set.univ.pi fun e : T ↦ if h : e.1 ∈ S then s ⟨e.1, h⟩ else Set.univ := by
    ext w
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, restrictWeight]
    constructor
    · intro hw e
      split_ifs with h
      · exact hw ⟨e.1, h⟩
      · trivial
    · intro hw e
      have h := hw ⟨e.1, hST e.2⟩
      simpa [e.2] using h
  rw [hpre, Measure.pi_pi]
  let incl : S ↪ T :=
    ⟨fun e ↦ ⟨e.1, hST e.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : T → α) h)⟩
  have hprod : ∏ e : T,
        (ProbabilityTheory.expMeasure (lam e.1)) (if h : e.1 ∈ S then s ⟨e.1, h⟩ else Set.univ) =
      ∏ e ∈ Finset.univ.map incl,
        (ProbabilityTheory.expMeasure (lam e.1))
          (if h : e.1 ∈ S then s ⟨e.1, h⟩ else Set.univ) := by
    refine (Finset.prod_subset (Finset.subset_univ _) fun e _ he ↦ ?_).symm
    have hnot : e.1 ∉ S := fun hS' ↦ he (Finset.mem_map.mpr ⟨⟨e.1, hS'⟩, Finset.mem_univ _, rfl⟩)
    simp [hnot]
  rw [hprod, Finset.prod_map]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  change (ProbabilityTheory.expMeasure (lam e.1))
    (if h : e.1 ∈ S then s ⟨e.1, h⟩ else Set.univ) = _
  rw [dite_eq_left e.2]

/-- Measurable equivalence splitting out a single coordinate `e : E` from `E → ℝ`. -/
noncomputable def splitCoordEquiv (E : Set α) (e : E) :
    ((↑(E \ {e.1}) → ℝ) × ℝ) ≃ᵐ (E → ℝ) := by
  classical
  let eOpt : Option ↑(E \ {e.1}) ≃ E :=
    { toFun := fun o ↦ match o with
        | none => e
        | some f => ⟨f.1, f.2.1⟩
      invFun := fun f ↦ if h : f = e then none else some ⟨f.1, f.2, fun heq ↦ h (Subtype.ext heq)⟩
      left_inv := fun o ↦ by
        cases o with
        | none => simp
        | some f =>
          have hne : (⟨f.1, f.2.1⟩ : E) ≠ e := fun h ↦ f.2.2 (congrArg Subtype.val h)
          simp [hne]
      right_inv := fun f ↦ by
        by_cases h : f = e
        · simp [h]
        · simp [h] }
  exact (MeasurableEquiv.piOptionEquivProd (fun _ : Option ↑(E \ {e.1}) ↦ ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : E ↦ ℝ) eOpt)

/-- Explicit formula for `(splitCoordEquiv E e).symm w`. -/
theorem splitCoordEquiv_symm_apply (E : Set α) (e : E) (w : E → ℝ) :
    (splitCoordEquiv E e).symm w = (fun f : ↑(E \ {e.1}) ↦ w ⟨f.1, f.2.1⟩, w e) := by
  ext f <;> rfl

/-- Explicit formula for `splitCoordEquiv E e (y, t) e`. -/
@[simp]
theorem splitCoordEquiv_apply_self (E : Set α) (e : E) (y : ↑(E \ {e.1}) → ℝ) (t : ℝ) :
    splitCoordEquiv E e (y, t) e = t := by
  have h := congrArg Prod.snd ((splitCoordEquiv E e).symm_apply_apply (y, t))
  rw [splitCoordEquiv_symm_apply] at h
  exact h

/-- Explicit formula for `splitCoordEquiv E e (y, t)` at a coordinate `f ≠ e`. -/
@[simp]
theorem splitCoordEquiv_apply_ne (E : Set α) (e : E) (y : ↑(E \ {e.1}) → ℝ) (t : ℝ)
    (f : ↑(E \ {e.1})) :
    splitCoordEquiv E e (y, t) ⟨f.1, f.2.1⟩ = y f := by
  have h := congrArg (fun p ↦ p.1 f) ((splitCoordEquiv E e).symm_apply_apply (y, t))
  rw [splitCoordEquiv_symm_apply] at h
  exact h

/-- `expWeightMeasure E hE lam` is the pushforward under `splitCoordEquiv E e` of
`(expWeightMeasure (E \ {e.1}) hE.sdiff lam).prod (expMeasure (lam e.1))`. -/
theorem expWeightMeasure_eq_map_splitCoord (E : Set α) (hE : E.Finite) {lam : α → ℝ}
    (hlam : ∀ f ∈ E, 0 < lam f) (e : E) :
    ((expWeightMeasure (E \ {e.1}) hE.sdiff lam).prod
        (ProbabilityTheory.expMeasure (lam e.1))).map
      (splitCoordEquiv E e) = expWeightMeasure E hE lam := by
  classical
  let _ : Fintype E := hE.fintype
  let _ : Fintype ↑(E \ {e.1}) := hE.sdiff.fintype
  have _ : ∀ f : E, IsProbabilityMeasure (ProbabilityTheory.expMeasure (lam f.1)) :=
    fun f ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure (hlam f.1 f.2)
  have _ : ∀ f : ↑(E \ {e.1}), IsProbabilityMeasure (ProbabilityTheory.expMeasure (lam f.1)) :=
    fun f ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure (hlam f.1 f.2.1)
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure (lam e.1)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (hlam e.1 e.2)
  rw [expWeightMeasure_eq_pi, expWeightMeasure_eq_pi]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (splitCoordEquiv E e).measurable (MeasurableSet.univ_pi hs)]
  have hpre : splitCoordEquiv E e ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun f : ↑(E \ {e.1}) ↦ s ⟨f.1, f.2.1⟩) ×ˢ s e := by
    ext ⟨y, t⟩
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, mem_prod]
    constructor
    · intro h
      refine ⟨fun f ↦ ?_, ?_⟩
      · simpa only [splitCoordEquiv_apply_ne] using h ⟨f.1, f.2.1⟩
      · simpa only [splitCoordEquiv_apply_self] using h e
    · rintro ⟨hy, ht⟩ f
      by_cases hf : f = e
      · subst hf
        simpa only [splitCoordEquiv_apply_self] using ht
      · have hne : f.1 ≠ e.1 := fun heq ↦ hf (Subtype.ext heq)
        have hfeq : f = ⟨f.1, f.2⟩ := rfl
        have h := hy ⟨f.1, f.2, hne⟩
        have hval := splitCoordEquiv_apply_ne E e y t ⟨f.1, f.2, hne⟩
        rwa [← hval] at h
  rw [hpre, Measure.prod_prod, Measure.pi_pi, mul_comm]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
  congr 1
  refine Finset.prod_bij (fun f _ ↦ (⟨f.1, f.2.1⟩ : E))
    (fun f _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ f.2.2 (congrArg Subtype.val h), Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : E → α) h))
    (fun f hf ↦ by
      have hne : f ≠ e := (Finset.mem_erase.mp hf).1
      exact ⟨⟨f.1, f.2, fun h ↦ hne (Subtype.ext h)⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- For distinct elements `e₁ ≠ e₂` of `E`, the tie event `{w | w e₁ = w e₂}` has measure zero
under `expWeightMeasure E hE lam`. -/
theorem measure_eq_zero_of_ne (E : Set α) (hE : E.Finite) {lam : α → ℝ}
    (hlam : ∀ f ∈ E, 0 < lam f) {e₁ e₂ : E} (hne : e₁ ≠ e₂) :
    expWeightMeasure E hE lam {w : E → ℝ | w e₁ = w e₂} = 0 := by
  have _ : IsProbabilityMeasure (expWeightMeasure (E \ {e₁.1}) hE.sdiff lam) :=
    isProbabilityMeasure_expWeightMeasure _ hE.sdiff fun f hf ↦ hlam f hf.1
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure (lam e₁.1)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (hlam e₁.1 e₁.2)
  have _ : NullSingletonClass (ProbabilityTheory.expMeasure (lam e₁.1)) :=
    TauCeti.Probability.nullSingletonClass_expMeasure (lam e₁.1)
  have hmeas : MeasurableSet {w : E → ℝ | w e₁ = w e₂} :=
    measurableSet_eq_fun (measurable_pi_apply e₁) (measurable_pi_apply e₂)
  rw [← expWeightMeasure_eq_map_splitCoord E hE hlam e₁,
    Measure.map_apply (splitCoordEquiv E e₁).measurable hmeas]
  let f₂ : ↑(E \ {e₁.1}) := ⟨e₂.1, e₂.2, fun h ↦ hne (Subtype.ext h.symm)⟩
  have hpre : splitCoordEquiv E e₁ ⁻¹' {w : E → ℝ | w e₁ = w e₂} =
      {p : (↑(E \ {e₁.1}) → ℝ) × ℝ | p.2 = p.1 f₂} := by
    ext ⟨y, t⟩
    simp only [mem_preimage, Set.mem_ofPred_eq]
    have h1 : splitCoordEquiv E e₁ (y, t) e₁ = t := splitCoordEquiv_apply_self E e₁ y t
    have h2 : splitCoordEquiv E e₁ (y, t) e₂ = y f₂ := splitCoordEquiv_apply_ne E e₁ y t f₂
    rw [h1, h2]
  have hmeas' : MeasurableSet {p : (↑(E \ {e₁.1}) → ℝ) × ℝ | p.2 = p.1 f₂} :=
    measurableSet_eq_fun measurable_snd ((measurable_pi_apply f₂).comp measurable_fst)
  rw [hpre, Measure.prod_apply hmeas']
  have hzero : ∀ y : ↑(E \ {e₁.1}) → ℝ,
      ProbabilityTheory.expMeasure (lam e₁.1)
        (Prod.mk y ⁻¹' {p : (↑(E \ {e₁.1}) → ℝ) × ℝ | p.2 = p.1 f₂}) = 0 := by
    intro y
    have hslice : Prod.mk y ⁻¹' {p : (↑(E \ {e₁.1}) → ℝ) × ℝ | p.2 = p.1 f₂} = {y f₂} := by
      ext t; simp
    rw [hslice, measure_singleton]
  simp_rw [hzero]
  simp

/-- Almost surely under `expWeightMeasure E hE lam`, the sampled weight vector `w : E → ℝ` is
injective (no ties between distinct elements). -/
theorem ae_injective_expWeightMeasure (E : Set α) (hE : E.Finite) {lam : α → ℝ}
    (hlam : ∀ f ∈ E, 0 < lam f) :
    ∀ᵐ w ∂(expWeightMeasure E hE lam), Function.Injective w := by
  let _ : Fintype E := hE.fintype
  have hne : ∀ e₁ e₂ : E, ∀ᵐ w ∂(expWeightMeasure E hE lam), e₁ ≠ e₂ → w e₁ ≠ w e₂ := by
    intro e₁ e₂
    by_cases h : e₁ = e₂
    · exact Filter.Eventually.of_forall fun _ hne ↦ absurd h hne
    · have h0 : expWeightMeasure E hE lam {w : E → ℝ | w e₁ = w e₂} = 0 :=
        measure_eq_zero_of_ne E hE hlam h
      have hae : ∀ᵐ w ∂(expWeightMeasure E hE lam), w e₁ ≠ w e₂ := by
        rw [ae_iff]
        simpa [not_not] using h0
      exact hae.mono fun _ hw _ ↦ hw
  have hall : ∀ᵐ w ∂(expWeightMeasure E hE lam), ∀ e₁ e₂ : E, e₁ ≠ e₂ → w e₁ ≠ w e₂ :=
    ae_all_iff.mpr fun e₁ ↦ ae_all_iff.mpr fun e₂ ↦ hne e₁ e₂
  exact hall.mono fun w hw e₁ e₂ heq ↦ by_contra fun hne' ↦ hw e₁ e₂ hne' heq

/-- Almost surely under `expWeightMeasure E hE lam`, every sampled weight is strictly positive. -/
theorem ae_pos_expWeightMeasure (E : Set α) (hE : E.Finite) {lam : α → ℝ}
    (hlam : ∀ f ∈ E, 0 < lam f) :
    ∀ᵐ w ∂(expWeightMeasure E hE lam), ∀ e : E, 0 < w e := by
  let _ : Fintype E := hE.fintype
  rw [ae_all_iff]
  intro e
  have hmap := expWeightMeasure_map_eval E hE hlam e
  have hpos : ∀ᵐ x : ℝ ∂((expWeightMeasure E hE lam).map (Function.eval e)), 0 < x := by
    rw [hmap]
    exact TauCeti.Probability.ae_pos_expMeasure (lam e.1)
  exact ae_of_ae_map (measurable_pi_apply e).aemeasurable hpos

end ExponentialProductMeasure

section CompetingExponentials

variable {α : Type*}

/-- The event `Ch(E, e, 1)` that element `e : E` has strictly smallest sampled weight among all
elements of `E`. -/
def firstChosenEvent (E : Set α) (e : E) : Set (E → ℝ) :=
  {w : E → ℝ | ∀ f : E, f ≠ e → w e < w f}

/-- Membership characterization for `firstChosenEvent E e`. -/
theorem mem_firstChosenEvent_iff (E : Set α) (e : E) (w : E → ℝ) :
    w ∈ firstChosenEvent E e ↔ ∀ f : E, f ≠ e → w e < w f := by
  rfl

/-- `firstChosenEvent E e` is measurable when `E` is finite. -/
@[measurability]
theorem measurableSet_firstChosenEvent (E : Set α) (hE : E.Finite) (e : E) :
    MeasurableSet (firstChosenEvent E e) := by
  let _ : Fintype E := hE.fintype
  have heq : firstChosenEvent E e =
      ⋂ f : E, ⋂ (_ : f ≠ e), {w : E → ℝ | w e < w f} := by
    ext w
    simp [firstChosenEvent]
  rw [heq]
  exact MeasurableSet.iInter fun f ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (measurable_pi_apply e) (measurable_pi_apply f)

/-- The events `firstChosenEvent E e` (`e : E`) are pairwise disjoint. -/
theorem pairwise_disjoint_firstChosenEvent (E : Set α) :
    Pairwise fun e₁ e₂ : E ↦ Disjoint (firstChosenEvent E e₁) (firstChosenEvent E e₂) := by
  intro e₁ e₂ hne
  rw [Set.disjoint_left]
  intro w h₁ h₂
  have hlt1 : w e₁ < w e₂ := h₁ e₂ hne.symm
  have hlt2 : w e₂ < w e₁ := h₂ e₁ hne
  linarith

/-- On a nonempty finite ground set `E`, almost surely some element achieves the strict minimum
weight (i.e., `⋃ e : E, firstChosenEvent E e` has full measure). -/
theorem ae_mem_iUnion_firstChosenEvent (E : Set α) (hE : E.Finite) (hEne : E.Nonempty)
    {lam : α → ℝ} (hlam : ∀ f ∈ E, 0 < lam f) :
    ∀ᵐ w ∂(expWeightMeasure E hE lam), w ∈ ⋃ e : E, firstChosenEvent E e := by
  let _ : Fintype E := hE.fintype
  have hne : (Finset.univ : Finset E).Nonempty := by
    obtain ⟨e₀, he₀⟩ := hEne
    exact ⟨⟨e₀, he₀⟩, Finset.mem_univ _⟩
  filter_upwards [ae_injective_expWeightMeasure E hE hlam] with w hinj
  obtain ⟨e, _, hemin⟩ := Finset.univ.exists_min_image w hne
  refine mem_iUnion.mpr ⟨e, fun f hf ↦ ?_⟩
  exact lt_of_le_of_ne (hemin f (Finset.mem_univ f)) fun heq ↦ hf (hinj heq).symm

/-- Scaling each factor of a finite `Measure.pi` pulls the product of scalars outside. -/
private theorem measure_pi_smul {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (c : ι → ℝ≥0∞) (ν : (i : ι) → Measure (X i))
    [∀ i, SigmaFinite (ν i)] [∀ i, SigmaFinite (c i • ν i)] :
    Measure.pi (fun i ↦ c i • ν i) = (∏ i, c i) • Measure.pi ν := by
  refine (Measure.pi_eq (μ := fun i ↦ c i • ν i) fun s _ ↦ ?_).symm.symm
  rw [smul_apply, smul_eq_mul, Measure.pi_pi (μ := ν), ← Finset.prod_mul_distrib]
  rfl

/-- **Competing exponentials and memorylessness.** Conditioning `expWeightMeasure E hE lam` on
`firstChosenEvent E e` gives winning probability `λ_e / ∑_{f ∈ E} λ_f` and leaves the excess
weights `(w_f - w_e)_{f ∈ E \ {e}}` independently distributed as
`expWeightMeasure (E \ {e}) hE.sdiff lam`. -/
theorem integral_firstChosenEvent_shift (E : Set α) (hE : E.Finite) {lam : α → ℝ}
    (hlam : ∀ f ∈ E, 0 < lam f) (e : E) (g : (↑(E \ {e.1}) → ℝ) → ℝ)
    (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ z, ‖g z‖ ≤ C) :
    ∫ w in firstChosenEvent E e,
        g (fun f : ↑(E \ {e.1}) ↦ w ⟨f.1, f.2.1⟩ - w e) ∂(expWeightMeasure E hE lam) =
      (lam e.1 / setWeight lam E) * ∫ z, g z ∂(expWeightMeasure (E \ {e.1}) hE.sdiff lam) := by
  classical
  let _ : Fintype E := hE.fintype
  let _ : Fintype ↑(E \ {e.1}) := hE.sdiff.fintype
  have _ : IsProbabilityMeasure (expWeightMeasure E hE lam) :=
    isProbabilityMeasure_expWeightMeasure E hE hlam
  have _ : IsProbabilityMeasure (expWeightMeasure (E \ {e.1}) hE.sdiff lam) :=
    isProbabilityMeasure_expWeightMeasure (E \ {e.1}) hE.sdiff fun f hf ↦ hlam f hf.1
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure (lam e.1)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (hlam e.1 e.2)
  have _ : ∀ f : ↑(E \ {e.1}), IsProbabilityMeasure (ProbabilityTheory.expMeasure (lam f.1)) :=
    fun f ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure (hlam f.1 f.2.1)
  let μ' := expWeightMeasure (E \ {e.1}) hE.sdiff lam
  let ν := ProbabilityTheory.expMeasure (lam e.1)
  have hAmeas : MeasurableSet (firstChosenEvent E e) := measurableSet_firstChosenEvent E hE e
  let F : (E → ℝ) → ℝ := (firstChosenEvent E e).indicator
    fun w ↦ g (fun f : ↑(E \ {e.1}) ↦ w ⟨f.1, f.2.1⟩ - w e)
  have hFmeas : Measurable F := by
    refine Measurable.indicator ?_ hAmeas
    exact hg_meas.comp (Measurable.of_eval fun f : ↑(E \ {e.1}) ↦
      (measurable_pi_apply (⟨f.1, f.2.1⟩ : E)).sub (measurable_pi_apply e))
  have hStep1 : ∫ w in firstChosenEvent E e,
        g (fun f : ↑(E \ {e.1}) ↦ w ⟨f.1, f.2.1⟩ - w e) ∂(expWeightMeasure E hE lam) =
      ∫ p : (↑(E \ {e.1}) → ℝ) × ℝ,
        F (splitCoordEquiv E e p) ∂(μ'.prod ν) := by
    rw [← integral_indicator hAmeas]
    change ∫ w, F w ∂(expWeightMeasure E hE lam) = _
    rw [← expWeightMeasure_eq_map_splitCoord E hE hlam e,
      integral_map (splitCoordEquiv E e).measurable.aemeasurable hFmeas.aestronglyMeasurable]
  rw [hStep1]
  obtain ⟨C, hC⟩ := hg_bdd
  have hFint : Integrable (fun p : (↑(E \ {e.1}) → ℝ) × ℝ ↦ F (splitCoordEquiv E e p))
      (μ'.prod ν) := by
    refine Integrable.of_bound
      (hFmeas.comp (splitCoordEquiv E e).measurable).aestronglyMeasurable (max C 0)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [F]
    by_cases hp : splitCoordEquiv E e p ∈ firstChosenEvent E e
    · rw [Set.indicator_of_mem hp]
      exact (hC _).trans (le_max_left C 0)
    · rw [Set.indicator_of_notMem hp, norm_zero]
      exact le_max_right C 0
  rw [integral_prod_symm _ hFint]
  let S_rest : ℝ := ∑ f : ↑(E \ {e.1}), lam f.1
  have hinner : ∀ t : ℝ, 0 ≤ t →
      ∫ y : ↑(E \ {e.1}) → ℝ, F (splitCoordEquiv E e (y, t)) ∂μ' =
        Real.exp (-(S_rest * t)) * ∫ z, g z ∂μ' := by
    intro t ht
    have hmem : ∀ y : ↑(E \ {e.1}) → ℝ,
        splitCoordEquiv E e (y, t) ∈ firstChosenEvent E e ↔
          y ∈ Set.univ.pi (fun _ : ↑(E \ {e.1}) ↦ Set.Ioi t) := by
      intro y
      simp only [firstChosenEvent, Set.mem_ofPred_eq, Set.mem_pi, mem_univ, forall_true_left,
        Set.mem_Ioi, splitCoordEquiv_apply_self]
      constructor
      · intro h f
        have hne : (⟨f.1, f.2.1⟩ : E) ≠ e := fun heq ↦ f.2.2 (congrArg Subtype.val heq)
        simpa only [splitCoordEquiv_apply_ne] using h ⟨f.1, f.2.1⟩ hne
      · intro h f hne
        have hne' : f.1 ≠ e.1 := fun heq ↦ hne (Subtype.ext heq)
        have hlt := h ⟨f.1, f.2, hne'⟩
        have hval := splitCoordEquiv_apply_ne E e y t ⟨f.1, f.2, hne'⟩
        rwa [← hval] at hlt
    have hfun : (fun y : ↑(E \ {e.1}) → ℝ ↦ F (splitCoordEquiv E e (y, t))) =
        (Set.univ.pi (fun _ : ↑(E \ {e.1}) ↦ Set.Ioi t)).indicator
          (fun y ↦ g (fun f ↦ y f - t)) := by
      ext y
      dsimp only [F]
      by_cases hy : y ∈ Set.univ.pi (fun _ : ↑(E \ {e.1}) ↦ Set.Ioi t)
      · rw [Set.indicator_of_mem ((hmem y).mpr hy), Set.indicator_of_mem hy]
        congr 1; ext f
        rw [splitCoordEquiv_apply_ne, splitCoordEquiv_apply_self]
      · rw [Set.indicator_of_notMem (mt (hmem y).mp hy), Set.indicator_of_notMem hy]
    rw [hfun, integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)]
    let shift : (↑(E \ {e.1}) → ℝ) → (↑(E \ {e.1}) → ℝ) := fun y f ↦ y f - t
    have hshift_meas : Measurable shift :=
      Measurable.of_eval fun f ↦ (measurable_pi_apply f).sub measurable_const
    have hmap_shift : (μ'.restrict (Set.univ.pi fun _ : ↑(E \ {e.1}) ↦ Set.Ioi t)).map shift =
        ENNReal.ofReal (Real.exp (-(S_rest * t))) • μ' := by
      have hcoord : ∀ f : ↑(E \ {e.1}),
          ((ProbabilityTheory.expMeasure (lam f.1)).restrict (Set.Ioi t)).map (fun x ↦ x - t) =
            ENNReal.ofReal (Real.exp (-(lam f.1 * t))) •
              ProbabilityTheory.expMeasure (lam f.1) := by
        intro f
        have hlf : 0 < lam f.1 := hlam f.1 f.2.1
        have hmc := TauCeti.Probability.map_sub_cond_expMeasure hlf ht
        have htail : ProbabilityTheory.expMeasure (lam f.1) (Set.Ioi t) =
            ENNReal.ofReal (Real.exp (-(lam f.1 * t))) := by
          rw [TauCeti.Probability.measure_Ioi_expMeasure hlf t, ite_eq_left ht]
        have htail_ne : ProbabilityTheory.expMeasure (lam f.1) (Set.Ioi t) ≠ 0 := by
          rw [htail]
          exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
        have htail_top : ProbabilityTheory.expMeasure (lam f.1) (Set.Ioi t) ≠ ⊤ :=
          measure_ne_top _ _
        have hcond : (ProbabilityTheory.expMeasure (lam f.1)).restrict (Set.Ioi t) =
            (ProbabilityTheory.expMeasure (lam f.1) (Set.Ioi t)) •
              ProbabilityTheory.cond (ProbabilityTheory.expMeasure (lam f.1)) (Set.Ioi t) := by
          rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel htail_ne htail_top,
            one_smul]
        rw [hcond, Measure.map_smul, hmc, htail]
        exact (measurable_id.sub measurable_const).aemeasurable
      have hfin_smul : ∀ f : ↑(E \ {e.1}),
          IsFiniteMeasure (ENNReal.ofReal (Real.exp (-(lam f.1 * t))) •
            ProbabilityTheory.expMeasure (lam f.1)) := fun f ↦ by
        refine ⟨?_⟩
        simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
        exact ENNReal.ofReal_lt_top
      have hsf_smul : ∀ f : ↑(E \ {e.1}),
          SigmaFinite (ENNReal.ofReal (Real.exp (-(lam f.1 * t))) •
            ProbabilityTheory.expMeasure (lam f.1)) := fun f ↦
        (hfin_smul f).toSigmaFinite
      have hsf_map : ∀ f : ↑(E \ {e.1}),
          SigmaFinite (((ProbabilityTheory.expMeasure (lam f.1)).restrict (Set.Ioi t)).map
            (fun x ↦ x - t)) := fun f ↦ by
        rw [hcoord f]
        exact hsf_smul f
      dsimp only [μ']
      rw [expWeightMeasure_eq_pi, Measure.restrict_pi_pi]
      have hpi_map := Measure.pi_map_pi
        (μ := fun f : ↑(E \ {e.1}) ↦ (ProbabilityTheory.expMeasure (lam f.1)).restrict (Set.Ioi t))
        (f := fun _ x ↦ x - t) (fun _ ↦ (measurable_id.sub measurable_const).aemeasurable)
      change (Measure.pi fun f : ↑(E \ {e.1}) ↦
        (ProbabilityTheory.expMeasure (lam f.1)).restrict (Set.Ioi t)).map shift = _
      rw [hpi_map]
      simp_rw [hcoord]
      rw [measure_pi_smul]
      congr 1
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le),
        ← Real.exp_sum]
      congr 2
      simp only [S_rest, Finset.sum_neg_distrib, Finset.sum_mul]
    have hmap_int : ∫ y, g (shift y) ∂(μ'.restrict (Set.univ.pi fun _ : ↑(E \ {e.1}) ↦ Set.Ioi t)) =
        ∫ z, g z ∂((μ'.restrict (Set.univ.pi fun _ : ↑(E \ {e.1}) ↦ Set.Ioi t)).map shift) :=
      (integral_map hshift_meas.aemeasurable hg_meas.aestronglyMeasurable).symm
    change ∫ y, g (shift y) ∂(μ'.restrict (Set.univ.pi fun _ : ↑(E \ {e.1}) ↦ Set.Ioi t)) = _
    rw [hmap_int, hmap_shift, integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      smul_eq_mul]
  have hae_eq : (fun t ↦ ∫ y : ↑(E \ {e.1}) → ℝ, F (splitCoordEquiv E e (y, t)) ∂μ') =ᵐ[ν]
      fun t ↦ Real.exp (-(S_rest * t)) * ∫ z, g z ∂μ' := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (lam e.1)] with t ht
    exact hinner t ht.le
  rw [integral_congr_ae hae_eq, integral_mul_const]
  congr 1
  have hS_nonneg : 0 ≤ S_rest :=
    Finset.sum_nonneg fun f _ ↦ (hlam f.1 f.2.1).le
  have hneg_lt : -S_rest < lam e.1 := by linarith [hlam e.1 e.2]
  have hmgf := TauCeti.Probability.mgf_id_expMeasure (hlam e.1 e.2) hneg_lt
  rw [ProbabilityTheory.mgf] at hmgf
  have hexp_eq : (fun t : ℝ ↦ Real.exp (-(S_rest * t))) = fun t ↦ Real.exp (-S_rest * id t) := by
    ext t; simp [neg_mul]
  rw [hexp_eq, hmgf]
  have hsum_eq : setWeight lam E = lam e.1 + S_rest := by
    rw [setWeight_eq_sum lam hE]
    have h1 : ∑ x ∈ hE.toFinset, lam x = ∑ f : E, lam f.1 := by
      refine Finset.sum_bij (fun x hx ↦ ⟨x, hE.mem_toFinset.mp hx⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun f _ ↦ ⟨f.1, hE.mem_toFinset.mpr f.2, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [h1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e)]
    congr 1
    refine Finset.sum_bij
      (fun f hf ↦ ⟨f.1, f.2, fun h ↦ (Finset.mem_erase.mp hf).1 (Subtype.ext h)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↑(E \ {e.1}) → α) h))
      (fun f _ ↦ ⟨⟨f.1, f.2.1⟩, Finset.mem_erase.mpr
        ⟨fun h ↦ f.2.2 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_eq, sub_neg_eq_add]

/-- The probability that element `e` has the smallest exponential sample is
`λ_e / ∑_{f ∈ E} λ_f` (`main.tex:595`). -/
theorem measureReal_firstChosenEvent (E : Set α) (hE : E.Finite) {lam : α → ℝ}
    (hlam : ∀ f ∈ E, 0 < lam f) (e : E) :
    (expWeightMeasure E hE lam).real (firstChosenEvent E e) = lam e.1 / setWeight lam E := by
  have _ : IsProbabilityMeasure (expWeightMeasure (E \ {e.1}) hE.sdiff lam) :=
    isProbabilityMeasure_expWeightMeasure _ hE.sdiff fun f hf ↦ hlam f hf.1
  have h := integral_firstChosenEvent_shift E hE hlam e (fun _ ↦ (1 : ℝ)) measurable_const
    ⟨1, fun _ ↦ by simp⟩
  simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at h
  simpa [Measure.real] using h

/-- `firstChosenEvent E e` has strictly positive probability under `expWeightMeasure E hE lam`. -/
theorem measure_firstChosenEvent_pos (E : Set α) (hE : E.Finite) {lam : α → ℝ}
    (hlam : ∀ f ∈ E, 0 < lam f) (e : E) :
    0 < expWeightMeasure E hE lam (firstChosenEvent E e) := by
  have hSpos : 0 < setWeight lam E := setWeight_pos hE ⟨e.1, e.2⟩ hlam
  have hreal : 0 < (expWeightMeasure E hE lam).real (firstChosenEvent E e) := by
    rw [measureReal_firstChosenEvent E hE hlam e]
    exact div_pos (hlam e.1 e.2) hSpos
  have _ : IsProbabilityMeasure (expWeightMeasure E hE lam) :=
    isProbabilityMeasure_expWeightMeasure E hE hlam
  exact (ENNReal.toReal_pos_iff.mp hreal).1

/-- Conditional on `firstChosenEvent E e`, the excess weights `(w_f - w_e)_{f ∈ E \ {e}}` have law
`expWeightMeasure (E \ {e}) hE.sdiff lam`. -/
theorem cond_firstChosenEvent_map_shift (E : Set α) (hE : E.Finite) {lam : α → ℝ}
    (hlam : ∀ f ∈ E, 0 < lam f) (e : E) :
    ((expWeightMeasure E hE lam)[|firstChosenEvent E e]).map
        (fun w (f : ↑(E \ {e.1})) ↦ w ⟨f.1, f.2.1⟩ - w e) =
      expWeightMeasure (E \ {e.1}) hE.sdiff lam := by
  have _ : IsProbabilityMeasure (expWeightMeasure E hE lam) :=
    isProbabilityMeasure_expWeightMeasure E hE hlam
  have _ : IsProbabilityMeasure (expWeightMeasure (E \ {e.1}) hE.sdiff lam) :=
    isProbabilityMeasure_expWeightMeasure _ hE.sdiff fun f hf ↦ hlam f hf.1
  have hpos : expWeightMeasure E hE lam (firstChosenEvent E e) ≠ 0 :=
    (measure_firstChosenEvent_pos E hE hlam e).ne'
  have hne_top : expWeightMeasure E hE lam (firstChosenEvent E e) ≠ ⊤ := measure_ne_top _ _
  have _ : IsProbabilityMeasure ((expWeightMeasure E hE lam)[|firstChosenEvent E e]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hpos
  let shift : (E → ℝ) → (↑(E \ {e.1}) → ℝ) := fun w f ↦ w ⟨f.1, f.2.1⟩ - w e
  have hshift_meas : Measurable shift :=
    Measurable.of_eval fun f : ↑(E \ {e.1}) ↦
      (measurable_pi_apply (⟨f.1, f.2.1⟩ : E)).sub (measurable_pi_apply e)
  refine Measure.ext fun s hs ↦ ?_
  have h_ind := integral_firstChosenEvent_shift E hE hlam e (s.indicator fun _ ↦ (1 : ℝ))
    (measurable_const.indicator hs) ⟨1, fun z ↦ by
      by_cases hz : z ∈ s <;> simp [hz]⟩
  have h1 : ∫ w in firstChosenEvent E e, s.indicator (fun _ ↦ (1 : ℝ)) (shift w)
        ∂(expWeightMeasure E hE lam) =
      ((expWeightMeasure E hE lam).restrict (firstChosenEvent E e)).real (shift ⁻¹' s) := by
    have hcomp : (fun w ↦ s.indicator (fun _ ↦ (1 : ℝ)) (shift w)) =
        (shift ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) := by
      ext w; by_cases hw : shift w ∈ s <;> simp [hw]
    rw [hcomp, integral_indicator_const _ (hshift_meas hs), smul_eq_mul, mul_one]
  have h2 : ∫ z, s.indicator (fun _ ↦ (1 : ℝ)) z ∂(expWeightMeasure (E \ {e.1}) hE.sdiff lam) =
      (expWeightMeasure (E \ {e.1}) hE.sdiff lam).real s := by
    rw [integral_indicator_const _ hs, smul_eq_mul, mul_one]
  rw [h1, h2, ← measureReal_firstChosenEvent E hE hlam e] at h_ind
  have hreal_eq :
      (((expWeightMeasure E hE lam)[|firstChosenEvent E e]).map shift).real s =
        (expWeightMeasure (E \ {e.1}) hE.sdiff lam).real s := by
    rw [map_measureReal_apply hshift_meas hs, ProbabilityTheory.cond, Measure.real_def,
      smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_iff_eq_mul₀]
    · exact h_ind
    · exact (ENNReal.toReal_pos hpos hne_top).ne'
  have hlt1 : (((expWeightMeasure E hE lam)[|firstChosenEvent E e]).map shift) s ≠ ⊤ :=
    measure_ne_top _ _
  have hlt2 : expWeightMeasure (E \ {e.1}) hE.sdiff lam s ≠ ⊤ := measure_ne_top _ _
  exact (ENNReal.toReal_eq_toReal_iff' hlt1 hlt2).mp hreal_eq

end CompetingExponentials

section SamAndOpt

variable {α : Type*}

/-- Canonical single-sample greedy algorithm `SAM` (`main.tex:368-370, 566`), implemented via
`Cslib.Algorithms.Lean.Matroid.greedyMinBasis` (Edmonds' greedy algorithm / Kruskal's algorithm
for graphic matroids). -/
noncomputable def samBase (M : Matroid α) [M.Finite] (w : M.E → ℝ) : Set α := by
  classical
  let indep : Finset α → Bool := fun S ↦ decide (M.Indep (S : Set α))
  exact ((Cslib.Algorithms.Lean.Matroid.greedyMinBasis indep (extendWeight w)
    M.ground_finite.toFinset.toList : Finset α) : Set α)

/-- For every weight sample `w`, `samBase M w` is a minimum-weight base of `M` under
`extendWeight w`. -/
theorem samBase_isMinWeightBase (M : Matroid α) [M.Finite] (w : M.E → ℝ) :
    IsMinWeightBase M (extendWeight w) (samBase M w) := by
  classical
  unfold samBase
  refine greedyMinBasis_isMinWeightBase (fun S ↦ by simp) (extendWeight w)
    M.ground_finite.toFinset.toList ?_
  ext x
  simp only [Set.mem_ofPred_eq, Finset.mem_toList, Set.Finite.mem_toFinset]

/-- Any algorithm `alg : (M.E → ℝ) → Set α` returning a minimum-weight base for `extendWeight w`
agrees with `samBase M w` whenever `w` is injective. -/
theorem samBase_eq_of_injective (M : Matroid α) [M.Finite] {w : M.E → ℝ}
    (hinj : Function.Injective w) {B : Set α} (hB : IsMinWeightBase M (extendWeight w) B) :
    B = samBase M w :=
  hB.eq_of_injOn (injOn_extendWeight_iff.mpr hinj) (samBase_isMinWeightBase M w)

/-- Measurable bounded approximation to `w ↦ setWeight c (alg w)` agreeing almost surely under
`expWeightMeasure M.E M.ground_finite lam` for any minimum-weight-basis algorithm `alg`. -/
theorem exists_measurable_bounded_ae_eq_setWeight_of_isMinWeightBase (M : Matroid α) [M.Finite]
    {lam : α → ℝ} (hlam : ∀ e ∈ M.E, 0 < lam e) (c : α → ℝ) {alg : (M.E → ℝ) → Set α}
    (halg : ∀ w : M.E → ℝ, IsMinWeightBase M (extendWeight w) (alg w)) :
    ∃ g : (M.E → ℝ) → ℝ, Measurable g ∧ (∃ C : ℝ, ∀ w, ‖g w‖ ≤ C) ∧
      (fun w ↦ setWeight c (alg w)) =ᵐ[expWeightMeasure M.E M.ground_finite lam] g := by
  classical
  let Efin : Finset α := M.ground_finite.toFinset
  let bases : Finset (Finset α) := Efin.powerset.filter fun F ↦ M.IsBase (F : Set α)
  let _ : Fintype M.E := M.ground_finite.fintype
  let injSet : Set (M.E → ℝ) := {w | Function.Injective w}
  have hinj_meas : MeasurableSet injSet := by
    have heq : injSet =
        ⋂ e₁ : M.E, ⋂ e₂ : M.E, ⋂ (_ : e₁ ≠ e₂), {w : M.E → ℝ | w e₁ ≠ w e₂} := by
      ext w
      simp only [injSet, Set.mem_ofPred_eq, mem_iInter]
      exact ⟨fun h e₁ e₂ hne heq ↦ hne (h heq),
        fun h e₁ e₂ heq ↦ by_contra fun hne ↦ h e₁ e₂ hne heq⟩
    rw [heq]
    exact MeasurableSet.iInter fun e₁ ↦ MeasurableSet.iInter fun e₂ ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_eq_fun (measurable_pi_apply e₁) (measurable_pi_apply e₂)).compl
  let region (F : Finset α) : Set (M.E → ℝ) :=
    injSet ∩ ⋂ G ∈ bases, {w : M.E → ℝ |
      setWeight (extendWeight w) (F : Set α) ≤ setWeight (extendWeight w) (G : Set α)}
  have hsw_meas : ∀ F : Finset α, (F : Set α) ⊆ M.E →
      Measurable (fun w : M.E → ℝ ↦ setWeight (extendWeight w) (F : Set α)) := by
    intro F hFE
    have heq : (fun w : M.E → ℝ ↦ setWeight (extendWeight w) (F : Set α)) =
        fun w ↦ ∑ e ∈ F.attach, w ⟨e.1, hFE e.2⟩ := by
      ext w
      rw [setWeight_coe_finset, ← Finset.sum_attach]
      refine Finset.sum_congr rfl fun e _ ↦ extendWeight_of_mem w (hFE e.2)
    rw [heq]
    exact Finset.measurable_sum _ fun e _ ↦ measurable_pi_apply (⟨e.1, hFE e.2⟩ : M.E)
  have hreg_meas : ∀ F ∈ bases, MeasurableSet (region F) := by
    intro F hF
    have hFE : (F : Set α) ⊆ M.E := by
      intro x hx
      exact M.ground_finite.mem_toFinset.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1 hx)
    refine hinj_meas.inter (MeasurableSet.biInter bases.countable_toSet fun G hG ↦ ?_)
    have hGE : (G : Set α) ⊆ M.E := by
      intro x hx
      exact M.ground_finite.mem_toFinset.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hG).1 hx)
    exact measurableSet_le (hsw_meas F hFE) (hsw_meas G hGE)
  let g : (M.E → ℝ) → ℝ :=
    fun w ↦ ∑ F ∈ bases, (region F).indicator (fun _ ↦ setWeight c (F : Set α)) w
  refine ⟨g, Finset.measurable_sum bases fun F hF ↦
    measurable_const.indicator (hreg_meas F hF), ?_, ?_⟩
  · refine ⟨∑ F ∈ bases, ‖setWeight c (F : Set α)‖, fun w ↦ ?_⟩
    calc
      ‖g w‖ ≤ ∑ F ∈ bases, ‖(region F).indicator (fun _ ↦ setWeight c (F : Set α)) w‖ :=
        norm_sum_le _ _
      _ ≤ ∑ F ∈ bases, ‖setWeight c (F : Set α)‖ := by
        refine Finset.sum_le_sum fun F _ ↦ ?_
        by_cases hw : w ∈ region F <;> simp [hw]
  · filter_upwards [ae_injective_expWeightMeasure M.E M.ground_finite hlam] with w hinj
    have hB : IsMinWeightBase M (extendWeight w) (alg w) := halg w
    have hBfin := M.set_finite (alg w) hB.isBase.subset_ground
    let F₀ : Finset α := hBfin.toFinset
    have hF₀mem : F₀ ∈ bases := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · intro x hx
        exact M.ground_finite.mem_toFinset.mpr
          (hB.isBase.subset_ground (hBfin.mem_toFinset.mp hx))
      · simpa [F₀] using hB.isBase
    have hF₀coe : (F₀ : Set α) = alg w := Set.Finite.coe_toFinset hBfin
    have hmem_iff : ∀ F ∈ bases, w ∈ region F ↔ F = F₀ := by
      intro F hF
      constructor
      · intro hw
        have hFbase : M.IsBase (F : Set α) := (Finset.mem_filter.mp hF).2
        have hFmin : IsMinWeightBase M (extendWeight w) (F : Set α) := by
          rw [isMinWeightBase_iff]
          refine ⟨hFbase, fun B' hB' ↦ ?_⟩
          have hB'fin := M.set_finite B' hB'.subset_ground
          have hB'mem : hB'fin.toFinset ∈ bases := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
            · intro x hx
              exact M.ground_finite.mem_toFinset.mpr
                (hB'.subset_ground (hB'fin.mem_toFinset.mp hx))
            · simpa using hB'
          have hle := mem_iInter₂.mp hw.2 hB'fin.toFinset hB'mem
          simpa [Set.Finite.coe_toFinset hB'fin] using hle
        have heq_set : (F : Set α) = (F₀ : Set α) := by
          rw [hF₀coe]
          exact hFmin.eq_of_injOn (injOn_extendWeight_iff.mpr hinj) hB
        exact Finset.coe_injective heq_set
      · rintro rfl
        refine ⟨hinj, mem_iInter₂.mpr fun G hG ↦ ?_⟩
        rw [hF₀coe]
        exact hB.le_of_isBase (Finset.mem_filter.mp hG).2
    dsimp only [g]
    rw [Finset.sum_eq_single F₀]
    · rw [Set.indicator_of_mem ((hmem_iff F₀ hF₀mem).mpr rfl), hF₀coe]
    · intro F hF hne
      rw [Set.indicator_of_notMem (mt (hmem_iff F hF).mp hne)]
    · intro hnot
      exact absurd hF₀mem hnot

/-- Any minimum-weight-basis algorithm yields an `AEStronglyMeasurable` expected-weight map under
`expWeightMeasure M.E M.ground_finite lam`. -/
theorem aestronglyMeasurable_setWeight_of_isMinWeightBase (M : Matroid α) [M.Finite]
    {lam : α → ℝ} (hlam : ∀ e ∈ M.E, 0 < lam e) (c : α → ℝ) {alg : (M.E → ℝ) → Set α}
    (halg : ∀ w : M.E → ℝ, IsMinWeightBase M (extendWeight w) (alg w)) :
    AEStronglyMeasurable (fun w ↦ setWeight c (alg w))
      (expWeightMeasure M.E M.ground_finite lam) := by
  obtain ⟨g, hg_meas, _, hg_ae⟩ :=
    exists_measurable_bounded_ae_eq_setWeight_of_isMinWeightBase M hlam c halg
  exact hg_meas.aestronglyMeasurable.congr hg_ae.symm

/-- The double expectation `𝔼_{w̃ ~ W} 𝔼_{w ~ W} [w(T^SAM(w̃))]` of the single-sample greedy
algorithm `SAM` on a finite matroid `M` with exponential rates `lam` (`main.tex:385, 418`). -/
noncomputable def samExpectedCost (M : Matroid α) [M.Finite] (lam : α → ℝ) : ℝ :=
  ∫ wSample,
    (∫ wReal, setWeight (extendWeight wReal) (samBase M wSample)
      ∂(expWeightMeasure M.E M.ground_finite lam))
  ∂(expWeightMeasure M.E M.ground_finite lam)

/-- Expressing `samExpectedCost M lam` as the single expectation of the expected basis weight
`∑_{e ∈ samBase M w̃} 1 / λ_e`. -/
theorem samExpectedCost_eq_integral_inv (M : Matroid α) [M.Finite] {lam : α → ℝ}
    (hlam : ∀ e ∈ M.E, 0 < lam e) :
    samExpectedCost M lam =
      ∫ wSample, setWeight (fun e ↦ (lam e)⁻¹) (samBase M wSample)
        ∂(expWeightMeasure M.E M.ground_finite lam) := by
  unfold samExpectedCost
  congr 1
  ext wSample
  exact integral_setWeight_expWeightMeasure M.E M.ground_finite hlam
    (samBase_isMinWeightBase M wSample).isBase.subset_ground

/-- Any algorithm `alg : (M.E → ℝ) → Set α` returning a minimum-weight base for every weight
sample `w̃` achieves the exact same expected cost as `samExpectedCost M lam`. -/
theorem samExpectedCost_eq_of_isMinWeightBase (M : Matroid α) [M.Finite] {lam : α → ℝ}
    (hlam : ∀ e ∈ M.E, 0 < lam e) {alg : (M.E → ℝ) → Set α}
    (halg : ∀ w : M.E → ℝ, IsMinWeightBase M (extendWeight w) (alg w)) :
    ∫ wSample,
        (∫ wReal, setWeight (extendWeight wReal) (alg wSample)
          ∂(expWeightMeasure M.E M.ground_finite lam))
      ∂(expWeightMeasure M.E M.ground_finite lam) = samExpectedCost M lam := by
  rw [samExpectedCost_eq_integral_inv M hlam]
  have hinner : (fun wSample ↦ ∫ wReal, setWeight (extendWeight wReal) (alg wSample)
        ∂(expWeightMeasure M.E M.ground_finite lam)) =
      fun wSample ↦ setWeight (fun e ↦ (lam e)⁻¹) (alg wSample) := by
    ext wSample
    exact integral_setWeight_expWeightMeasure M.E M.ground_finite hlam
      (halg wSample).isBase.subset_ground
  rw [hinner]
  refine integral_congr_ae ?_
  filter_upwards [ae_injective_expWeightMeasure M.E M.ground_finite hlam] with wSample hinj
  rw [samBase_eq_of_injective M hinj (halg wSample)]

/-- `samExpectedCost M lam` is nonnegative for positive rates `lam`. -/
theorem samExpectedCost_nonneg (M : Matroid α) [M.Finite] {lam : α → ℝ}
    (hlam : ∀ e ∈ M.E, 0 < lam e) : 0 ≤ samExpectedCost M lam := by
  rw [samExpectedCost_eq_integral_inv M hlam]
  refine integral_nonneg fun wSample ↦ ?_
  have hB := (samBase_isMinWeightBase M wSample).isBase
  exact setWeight_nonneg (M.set_finite _ hB.subset_ground) fun e he ↦
    inv_nonneg.mpr (hlam e (hB.subset_ground he)).le

/-- `samExpectedCost M lam` depends only on the values of `lam` on `M.E`. -/
theorem samExpectedCost_congr (M : Matroid α) [M.Finite] {lam₁ lam₂ : α → ℝ}
    (hlam₁ : ∀ e ∈ M.E, 0 < lam₁ e) (h : ∀ e ∈ M.E, lam₁ e = lam₂ e) :
    samExpectedCost M lam₁ = samExpectedCost M lam₂ := by
  have hlam₂ : ∀ e ∈ M.E, 0 < lam₂ e := fun e he ↦ h e he ▸ hlam₁ e he
  rw [samExpectedCost_eq_integral_inv M hlam₁, samExpectedCost_eq_integral_inv M hlam₂,
    expWeightMeasure_congr M.E M.ground_finite h]
  congr 1
  ext wSample
  exact setWeight_congr fun e he ↦ by
    rw [h e ((samBase_isMinWeightBase M wSample).isBase.subset_ground he)]

/-- If `M.E = ∅`, then `samExpectedCost M lam = 0`. -/
theorem samExpectedCost_of_ground_empty (M : Matroid α) [M.Finite] (lam : α → ℝ)
    (hE : M.E = ∅) : samExpectedCost M lam = 0 := by
  have hsub : ∀ wSample, samBase M wSample = ∅ := fun wSample ↦
    Set.subset_empty_iff.mp (hE ▸ (samBase_isMinWeightBase M wSample).isBase.subset_ground)
  unfold samExpectedCost
  simp [hsub]

/-- Transport of `samExpectedCost` along an equality of finite matroids. -/
theorem samExpectedCost_eq_of_matroid_eq {M₁ M₂ : Matroid α} [M₁.Finite] [M₂.Finite]
    (hM : M₁ = M₂) (lam : α → ℝ) : samExpectedCost M₁ lam = samExpectedCost M₂ lam := by
  subst hM
  rfl

/-- The non-adaptive optimum `OPT := min_{B base} 𝔼_{w ~ W}[w(B)]` (Eq. `(1)`, `main.tex:375-377`).
-/
noncomputable def optExpectedCost (M : Matroid α) [M.Finite] (lam : α → ℝ) : ℝ :=
  sInf {x : ℝ | ∃ B : Set α, M.IsBase B ∧
    (∫ wReal, setWeight (extendWeight wReal) B ∂(expWeightMeasure M.E M.ground_finite lam)) = x}

/-- Transport of `optExpectedCost` along an equality of finite matroids. -/
theorem optExpectedCost_eq_of_matroid_eq {M₁ M₂ : Matroid α} [M₁.Finite] [M₂.Finite]
    (hM : M₁ = M₂) (lam : α → ℝ) : optExpectedCost M₁ lam = optExpectedCost M₂ lam := by
  subst hM
  rfl

/-- By linearity of expectation (`main.tex:380-381`), `optExpectedCost M lam` equals the minimum
base weight under expected edge weights `e ↦ (lam e)⁻¹`. -/
theorem optExpectedCost_eq_optBaseWeight (M : Matroid α) [M.Finite] {lam : α → ℝ}
    (hlam : ∀ e ∈ M.E, 0 < lam e) :
    optExpectedCost M lam = optBaseWeight M (fun e ↦ (lam e)⁻¹) := by
  rw [optExpectedCost, optBaseWeight_eq_sInf]
  congr 1
  ext x
  constructor <;> rintro ⟨B, hB, rfl⟩
  · exact ⟨B, hB,
      (integral_setWeight_expWeightMeasure M.E M.ground_finite hlam hB.subset_ground).symm⟩
  · exact ⟨B, hB,
      integral_setWeight_expWeightMeasure M.E M.ground_finite hlam hB.subset_ground⟩

/-- `optExpectedCost M lam` is nonnegative for positive rates `lam`. -/
theorem optExpectedCost_nonneg (M : Matroid α) [M.Finite] {lam : α → ℝ}
    (hlam : ∀ e ∈ M.E, 0 < lam e) : 0 ≤ optExpectedCost M lam := by
  rw [optExpectedCost_eq_optBaseWeight M hlam]
  exact optBaseWeight_nonneg M fun e he ↦ inv_nonneg.mpr (hlam e he).le

/-- `optExpectedCost M lam` is strictly positive when `M` has positive rank and `lam > 0`. -/
theorem optExpectedCost_pos (M : Matroid α) [M.Finite] [M.RankPos] {lam : α → ℝ}
    (hlam : ∀ e ∈ M.E, 0 < lam e) : 0 < optExpectedCost M lam := by
  rw [optExpectedCost_eq_optBaseWeight M hlam]
  exact optBaseWeight_pos M fun e he ↦ inv_pos.mpr (hlam e he)

/-- `optExpectedCost M lam` depends only on the values of `lam` on `M.E`. -/
theorem optExpectedCost_congr (M : Matroid α) [M.Finite] {lam₁ lam₂ : α → ℝ}
    (hlam₁ : ∀ e ∈ M.E, 0 < lam₁ e) (h : ∀ e ∈ M.E, lam₁ e = lam₂ e) :
    optExpectedCost M lam₁ = optExpectedCost M lam₂ := by
  have hlam₂ : ∀ e ∈ M.E, 0 < lam₂ e := fun e he ↦ h e he ▸ hlam₁ e he
  rw [optExpectedCost_eq_optBaseWeight M hlam₁, optExpectedCost_eq_optBaseWeight M hlam₂]
  exact optBaseWeight_congr M fun e he ↦ by rw [h e he]

/-- Relative performance `α(M, λ) := 𝔼[SAM(M, λ)] / 𝔼[OPT(M, λ)]` (`main.tex:422`). -/
noncomputable def samRatio (M : Matroid α) [M.Finite] (lam : α → ℝ) : ℝ :=
  samExpectedCost M lam / optExpectedCost M lam

/-- Upper-bound characterization of `samRatio` when `optExpectedCost M lam > 0`. -/
theorem samRatio_le_iff (M : Matroid α) [M.Finite] {lam : α → ℝ} {c : ℝ}
    (hopt : 0 < optExpectedCost M lam) :
    samRatio M lam ≤ c ↔ samExpectedCost M lam ≤ c * optExpectedCost M lam := by
  unfold samRatio
  exact div_le_iff₀ hopt

/-- Lower-bound characterization of `samRatio` when `optExpectedCost M lam > 0`. -/
theorem le_samRatio_iff (M : Matroid α) [M.Finite] {lam : α → ℝ} {c : ℝ}
    (hopt : 0 < optExpectedCost M lam) :
    c ≤ samRatio M lam ↔ c * optExpectedCost M lam ≤ samExpectedCost M lam := by
  unfold samRatio
  exact le_div_iff₀ hopt

/-- On an empty-ground matroid, `samRatio M lam = 0`. -/
theorem samRatio_of_ground_empty (M : Matroid α) [M.Finite] (lam : α → ℝ) (hE : M.E = ∅) :
    samRatio M lam = 0 := by
  unfold samRatio
  rw [samExpectedCost_of_ground_empty M lam hE, zero_div]

/-- Core contraction-integral identity on the event `firstChosenEvent M.E e`. -/
private theorem setIntegral_firstChosenEvent_sam (M : Matroid α) [M.Finite] [M.Loopless]
    {lam : α → ℝ} (hlam : ∀ f ∈ M.E, 0 < lam f) (e : M.E) :
    ∫ wSample in firstChosenEvent M.E e,
        setWeight (fun f ↦ (lam f)⁻¹) (samBase M wSample)
        ∂(expWeightMeasure M.E M.ground_finite lam) =
      (lam e.1 / setWeight lam M.E) *
        (samExpectedCost (contractRemoveLoops M e.1) lam + (lam e.1)⁻¹) := by
  let M' := contractRemoveLoops M e.1
  have hsub' : M'.E ⊆ M.E \ {e.1} := contractRemoveLoops_ground_subset M e.1
  have hlam' : ∀ f ∈ M'.E, 0 < lam f := fun f hf ↦ hlam f (hsub' hf).1
  have hlam_sdiff : ∀ f ∈ M.E \ {e.1}, 0 < lam f := fun f hf ↦ hlam f hf.1
  have _ : IsProbabilityMeasure (expWeightMeasure M.E M.ground_finite lam) :=
    isProbabilityMeasure_expWeightMeasure M.E M.ground_finite hlam
  have _ : IsProbabilityMeasure (expWeightMeasure (M.E \ {e.1}) M.ground_finite.sdiff lam) :=
    isProbabilityMeasure_expWeightMeasure (M.E \ {e.1}) M.ground_finite.sdiff hlam_sdiff
  have _ : IsProbabilityMeasure (expWeightMeasure M'.E M'.ground_finite lam) :=
    isProbabilityMeasure_expWeightMeasure M'.E M'.ground_finite hlam'
  obtain ⟨g', hg'_meas, hg'_bdd, hg'_ae⟩ :=
    exists_measurable_bounded_ae_eq_setWeight_of_isMinWeightBase M' hlam'
      (fun f ↦ (lam f)⁻¹) (samBase_isMinWeightBase M')
  let g : (↑(M.E \ {e.1}) → ℝ) → ℝ := fun z ↦ g' (restrictWeight hsub' z) + (lam e.1)⁻¹
  have hg_meas : Measurable g :=
    (hg'_meas.comp (measurable_restrictWeight hsub')).add measurable_const
  obtain ⟨C, hC⟩ := hg'_bdd
  have hg_bdd : ∃ C' : ℝ, ∀ z, ‖g z‖ ≤ C' :=
    ⟨C + ‖(lam e.1)⁻¹‖, fun z ↦ (norm_add_le _ _).trans (by gcongr; exact hC _)⟩
  let shift : (M.E → ℝ) → (↑(M.E \ {e.1}) → ℝ) := fun w f ↦ w ⟨f.1, f.2.1⟩ - w e
  have hshift_meas : Measurable shift :=
    Measurable.of_eval fun f : ↑(M.E \ {e.1}) ↦
      (measurable_pi_apply (⟨f.1, f.2.1⟩ : M.E)).sub (measurable_pi_apply e)
  have hmap_law :
      ((expWeightMeasure M.E M.ground_finite lam)[|firstChosenEvent M.E e]).map
        (fun w ↦ restrictWeight hsub' (shift w)) = expWeightMeasure M'.E M'.ground_finite lam := by
    change ((expWeightMeasure M.E M.ground_finite lam)[|firstChosenEvent M.E e]).map
      (restrictWeight hsub' ∘ shift) = expWeightMeasure M'.E M'.ground_finite lam
    rw [← Measure.map_map (measurable_restrictWeight hsub') hshift_meas,
      cond_firstChosenEvent_map_shift M.E M.ground_finite hlam e,
      expWeightMeasure_map_restrict M'.ground_finite M.ground_finite.sdiff hsub' hlam_sdiff]
  have hae_g' : ∀ᵐ w ∂((expWeightMeasure M.E M.ground_finite lam)[|firstChosenEvent M.E e]),
      setWeight (fun f ↦ (lam f)⁻¹) (samBase M' (restrictWeight hsub' (shift w))) =
        g' (restrictWeight hsub' (shift w)) := by
    have hcomp_meas : Measurable (fun w ↦ restrictWeight hsub' (shift w)) :=
      (measurable_restrictWeight hsub').comp hshift_meas
    exact ae_of_ae_map hcomp_meas.aemeasurable (hmap_law.symm ▸ hg'_ae)
  have hpos : expWeightMeasure M.E M.ground_finite lam (firstChosenEvent M.E e) ≠ 0 :=
    (measure_firstChosenEvent_pos M.E M.ground_finite hlam e).ne'
  have hAmeas : MeasurableSet (firstChosenEvent M.E e) :=
    measurableSet_firstChosenEvent M.E M.ground_finite e
  have hae_restrict :
      ∀ᵐ w ∂((expWeightMeasure M.E M.ground_finite lam).restrict (firstChosenEvent M.E e)),
        setWeight (fun f ↦ (lam f)⁻¹) (samBase M w) = g (shift w) := by
    have hae_g'_r :
        ∀ᵐ w ∂((expWeightMeasure M.E M.ground_finite lam).restrict (firstChosenEvent M.E e)),
          setWeight (fun f ↦ (lam f)⁻¹) (samBase M' (restrictWeight hsub' (shift w))) =
            g' (restrictWeight hsub' (shift w)) := by
      have hcond : (expWeightMeasure M.E M.ground_finite lam).restrict (firstChosenEvent M.E e) =
          (expWeightMeasure M.E M.ground_finite lam (firstChosenEvent M.E e)) •
            ((expWeightMeasure M.E M.ground_finite lam)[|firstChosenEvent M.E e]) := by
        rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hpos (measure_ne_top _ _),
          one_smul]
      rw [hcond, ae_iff, smul_apply, smul_eq_mul, ae_iff.mp hae_g', mul_zero]
    have hae_inj_r :
        ∀ᵐ w ∂((expWeightMeasure M.E M.ground_finite lam).restrict (firstChosenEvent M.E e)),
          Function.Injective w :=
      ae_restrict_of_ae (ae_injective_expWeightMeasure M.E M.ground_finite hlam)
    have hae_mem :
        ∀ᵐ w ∂((expWeightMeasure M.E M.ground_finite lam).restrict (firstChosenEvent M.E e)),
          w ∈ firstChosenEvent M.E e := ae_restrict_mem hAmeas
    filter_upwards [hae_g'_r, hae_inj_r, hae_mem] with w hgw hinj hmem
    have hB : IsMinWeightBase M (extendWeight w) (samBase M w) := samBase_isMinWeightBase M w
    have he_mem : e.1 ∈ samBase M w := by
      refine hB.mem_of_strict_min e.2 fun f hf hne ↦ ?_
      rw [extendWeight_of_mem w e.2, extendWeight_of_mem w hf]
      exact hmem ⟨f, hf⟩ fun heq ↦ hne (congrArg Subtype.val heq)
    have hB_sdiff : IsMinWeightBase M' (extendWeight w) (samBase M w \ {e.1}) :=
      hB.sdiff_singleton_contractRemoveLoops (M.isNonloop_of_loopless e.2) he_mem
    have hB_shift : IsMinWeightBase M' (extendWeight (restrictWeight hsub' (shift w)))
        (samBase M w \ {e.1}) := by
      have h1 : IsMinWeightBase M' (fun x ↦ extendWeight w x + (-w e)) (samBase M w \ {e.1}) :=
        (isMinWeightBase_add_const_iff M' (extendWeight w) (-w e)).mpr hB_sdiff
      have hcongr : ∀ x ∈ M'.E, extendWeight (restrictWeight hsub' (shift w)) x =
          extendWeight w x + (-w e) := by
        intro x hx
        have hxE : x ∈ M.E := (hsub' hx).1
        rw [extendWeight_of_mem _ hx, extendWeight_of_mem w hxE]
        simp [restrictWeight, shift, sub_eq_add_neg]
      rw [isMinWeightBase_iff]
      refine ⟨h1.isBase, fun B₂ hB₂ ↦ ?_⟩
      rw [setWeight_congr fun x hx ↦ hcongr x (h1.isBase.subset_ground hx),
        setWeight_congr fun x hx ↦ hcongr x (hB₂.subset_ground hx)]
      exact h1.le_of_isBase hB₂
    have hinj_shift : Function.Injective (restrictWeight hsub' (shift w)) := by
      intro f₁ f₂ heq
      simp only [restrictWeight, shift, sub_left_inj] at heq
      exact Subtype.ext (congrArg (Subtype.val : M.E → α) (hinj heq))
    have hbase_eq : samBase M w \ {e.1} = samBase M' (restrictWeight hsub' (shift w)) :=
      samBase_eq_of_injective M' hinj_shift hB_shift
    have hBfin := M.set_finite (samBase M w) hB.isBase.subset_ground
    have hsdiff_w := setWeight_sdiff_singleton (fun f ↦ (lam f)⁻¹) hBfin he_mem
    dsimp only [g]
    rw [← hgw, ← hbase_eq, hsdiff_w]
    ring
  rw [integral_congr_ae hae_restrict,
    integral_firstChosenEvent_shift M.E M.ground_finite hlam e g hg_meas hg_bdd]
  congr 1
  dsimp only [g]
  have hint_g' : Integrable (fun z ↦ g' (restrictWeight hsub' z))
      (expWeightMeasure (M.E \ {e.1}) M.ground_finite.sdiff lam) := by
    refine Integrable.of_bound
      (hg'_meas.comp (measurable_restrictWeight hsub')).aestronglyMeasurable
      (max C 0) (Filter.Eventually.of_forall fun z ↦ (hC _).trans (le_max_left C 0))
  rw [integral_add hint_g' (integrable_const _), integral_const, probReal_univ, one_smul]
  congr 1
  rw [← integral_map (measurable_restrictWeight hsub').aemeasurable hg'_meas.aestronglyMeasurable,
    expWeightMeasure_map_restrict M'.ground_finite M.ground_finite.sdiff hsub' hlam_sdiff,
    ← integral_congr_ae hg'_ae, samExpectedCost_eq_integral_inv M' hlam']

/-- **Matroid version of Lemma 5 (`lemma_conditional_sam`, `main.tex:432-438, 566-572`).**
For any finite loopless matroid `M`, positive exponential rates `lam`, and ground element `e`,
`𝔼[SAM(M, λ) | Ch(M, e, 1)] - 1 / λ_e = 𝔼[SAM(M / e, λ_{M/e})]`. -/
theorem matroid_conditional_sam_sub_inv_eq (M : Matroid α) [M.Finite] [M.Loopless]
    {lam : α → ℝ} (hlam : ∀ f ∈ M.E, 0 < lam f) (e : M.E) :
    (∫ wSample,
        (∫ wReal, setWeight (extendWeight wReal) (samBase M wSample)
          ∂(expWeightMeasure M.E M.ground_finite lam))
      ∂((expWeightMeasure M.E M.ground_finite lam)[|firstChosenEvent M.E e])) - (lam e.1)⁻¹ =
      samExpectedCost (contractRemoveLoops M e.1) lam := by
  have _ : IsProbabilityMeasure (expWeightMeasure M.E M.ground_finite lam) :=
    isProbabilityMeasure_expWeightMeasure M.E M.ground_finite hlam
  have hinner : (fun wSample ↦ ∫ wReal, setWeight (extendWeight wReal) (samBase M wSample)
        ∂(expWeightMeasure M.E M.ground_finite lam)) =
      fun wSample ↦ setWeight (fun f ↦ (lam f)⁻¹) (samBase M wSample) := by
    ext wSample
    exact integral_setWeight_expWeightMeasure M.E M.ground_finite hlam
      (samBase_isMinWeightBase M wSample).isBase.subset_ground
  rw [hinner, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
    setIntegral_firstChosenEvent_sam M hlam e]
  have hpos : expWeightMeasure M.E M.ground_finite lam (firstChosenEvent M.E e) ≠ 0 :=
    (measure_firstChosenEvent_pos M.E M.ground_finite hlam e).ne'
  have hne_top : expWeightMeasure M.E M.ground_finite lam (firstChosenEvent M.E e) ≠ ⊤ :=
    measure_ne_top _ _
  have hreal_ne : (expWeightMeasure M.E M.ground_finite lam (firstChosenEvent M.E e)).toReal ≠ 0 :=
    (ENNReal.toReal_pos hpos hne_top).ne'
  rw [ENNReal.toReal_inv, ← measureReal_firstChosenEvent M.E M.ground_finite hlam e, Measure.real]
  rw [← mul_assoc, inv_mul_cancel₀ hreal_ne, one_mul, add_sub_cancel_right]

/-- Second-choice probability identity (`main.tex:440`): conditional on `e` being chosen first in
`M`, the probability that `f ∈ (M / e).E` is the smallest remaining nonloop equals the probability
that `f` is chosen first in `contractRemoveLoops M e`. -/
theorem cond_secondChosenEvent_eq_firstChosenEvent_contract (M : Matroid α) [M.Finite]
    {lam : α → ℝ} (hlam : ∀ x ∈ M.E, 0 < lam x) (e : M.E)
    (f : (contractRemoveLoops M e.1).E) :
    ((expWeightMeasure M.E M.ground_finite lam)[|firstChosenEvent M.E e])
        {w : M.E → ℝ | ∀ g : (contractRemoveLoops M e.1).E, g ≠ f →
          w ⟨f.1, (contractRemoveLoops_ground_subset M e.1 f.2).1⟩ <
            w ⟨g.1, (contractRemoveLoops_ground_subset M e.1 g.2).1⟩} =
      expWeightMeasure (contractRemoveLoops M e.1).E (contractRemoveLoops M e.1).ground_finite lam
        (firstChosenEvent (contractRemoveLoops M e.1).E f) := by
  let M' := contractRemoveLoops M e.1
  have hsub' : M'.E ⊆ M.E \ {e.1} := contractRemoveLoops_ground_subset M e.1
  have hlam_sdiff : ∀ x ∈ M.E \ {e.1}, 0 < lam x := fun x hx ↦ hlam x hx.1
  let shift : (M.E → ℝ) → (↑(M.E \ {e.1}) → ℝ) := fun w x ↦ w ⟨x.1, x.2.1⟩ - w e
  have hshift_meas : Measurable shift :=
    Measurable.of_eval fun x : ↑(M.E \ {e.1}) ↦
      (measurable_pi_apply (⟨x.1, x.2.1⟩ : M.E)).sub (measurable_pi_apply e)
  have hcomp_meas : Measurable (fun w ↦ restrictWeight hsub' (shift w)) :=
    (measurable_restrictWeight hsub').comp hshift_meas
  have hmap :
      ((expWeightMeasure M.E M.ground_finite lam)[|firstChosenEvent M.E e]).map
        (fun w ↦ restrictWeight hsub' (shift w)) = expWeightMeasure M'.E M'.ground_finite lam := by
    change ((expWeightMeasure M.E M.ground_finite lam)[|firstChosenEvent M.E e]).map
      (restrictWeight hsub' ∘ shift) = expWeightMeasure M'.E M'.ground_finite lam
    rw [← Measure.map_map (measurable_restrictWeight hsub') hshift_meas,
      cond_firstChosenEvent_map_shift M.E M.ground_finite hlam e,
      expWeightMeasure_map_restrict M'.ground_finite M.ground_finite.sdiff hsub' hlam_sdiff]
  rw [← hmap, Measure.map_apply hcomp_meas (measurableSet_firstChosenEvent M'.E M'.ground_finite f)]
  congr 1
  ext w
  simp only [mem_preimage, firstChosenEvent, Set.mem_ofPred_eq, restrictWeight, shift,
    sub_lt_sub_iff_right]
  rfl

/-- Law-of-total-expectation expansion of `samExpectedCost M lam` over the first chosen element
`e ∈ M.E` (`main.tex:490-492`). -/
theorem samExpectedCost_eq_sum_firstChosen (M : Matroid α) [M.Finite] [M.Loopless]
    (hE : M.E.Nonempty) {lam : α → ℝ} (hlam : ∀ f ∈ M.E, 0 < lam f) :
    samExpectedCost M lam =
      ∑ᶠ e ∈ M.E, (lam e / setWeight lam M.E) *
        (samExpectedCost (contractRemoveLoops M e) lam + (lam e)⁻¹) := by
  classical
  let _ : Fintype M.E := M.ground_finite.fintype
  have _ : IsProbabilityMeasure (expWeightMeasure M.E M.ground_finite lam) :=
    isProbabilityMeasure_expWeightMeasure M.E M.ground_finite hlam
  rw [samExpectedCost_eq_integral_inv M hlam]
  obtain ⟨g, hg_meas, ⟨C, hC⟩, hg_ae⟩ :=
    exists_measurable_bounded_ae_eq_setWeight_of_isMinWeightBase M hlam
      (fun f ↦ (lam f)⁻¹) (samBase_isMinWeightBase M)
  have hint : Integrable (fun wSample ↦ setWeight (fun f ↦ (lam f)⁻¹) (samBase M wSample))
      (expWeightMeasure M.E M.ground_finite lam) := by
    refine (Integrable.of_bound hg_meas.aestronglyMeasurable (max C 0)
      (Filter.Eventually.of_forall fun w ↦ (hC w).trans (le_max_left C 0))).congr hg_ae.symm
  have hunion : expWeightMeasure M.E M.ground_finite lam
      (⋃ e : M.E, firstChosenEvent M.E e)ᶜ = 0 :=
    ae_iff.mp (ae_mem_iUnion_firstChosenEvent M.E M.ground_finite hE hlam)
  have hsplit : ∫ wSample, setWeight (fun f ↦ (lam f)⁻¹) (samBase M wSample)
        ∂(expWeightMeasure M.E M.ground_finite lam) =
      ∫ wSample in ⋃ e : M.E, firstChosenEvent M.E e,
        setWeight (fun f ↦ (lam f)⁻¹) (samBase M wSample)
        ∂(expWeightMeasure M.E M.ground_finite lam) := by
    rw [← setIntegral_univ]
    refine (setIntegral_congr_set ?_).symm
    exact ae_eq_univ.mpr hunion
  rw [hsplit, integral_iUnion (fun e ↦ measurableSet_firstChosenEvent M.E M.ground_finite e)
    (pairwise_disjoint_firstChosenEvent M.E) hint.integrableOn, tsum_fintype]
  simp_rw [setIntegral_firstChosenEvent_sam M hlam]
  rw [finsum_mem_eq_finite_toFinset_sum _ M.ground_finite]
  refine Finset.sum_bij (fun e _ ↦ e.1)
    (fun e _ ↦ M.ground_finite.mem_toFinset.mpr e.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, M.ground_finite.mem_toFinset.mp hx⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Matroid version of Lemma 6 (`lemma_contract_opt`, `main.tex:445-470, 566-572`).**
For any finite loopless matroid `M`, positive exponential rates `lam`, any optimal base `B` for
expected weights `e ↦ (lam e)⁻¹`, any `e ∈ M.E`, and any exchange element `f` for `(B, e)`,
`𝔼[OPT(M, λ)] - 1 / λ_f = 𝔼[OPT(M / e, λ_{M/e})]`. -/
theorem matroid_contract_opt_sub_inv_eq (M : Matroid α) [M.Finite] [M.Loopless]
    {lam : α → ℝ} (hlam : ∀ x ∈ M.E, 0 < lam x) {B : Set α}
    (hB : IsMinWeightBase M (fun x ↦ (lam x)⁻¹) B) {e f : α} (heE : e ∈ M.E)
    (hf : IsExchangeElem M (fun x ↦ (lam x)⁻¹) B e f) :
    optExpectedCost M lam - (lam f)⁻¹ = optExpectedCost (contractRemoveLoops M e) lam := by
  have hlam' : ∀ x ∈ (contractRemoveLoops M e).E, 0 < lam x :=
    fun x hx ↦ hlam x (contractRemoveLoops_ground_subset M e hx).1
  rw [optExpectedCost_eq_optBaseWeight M hlam,
    optExpectedCost_eq_optBaseWeight (contractRemoveLoops M e) hlam']
  exact optBaseWeight_sub_eq_contractRemoveLoops M (fun x ↦ (lam x)⁻¹) hB
    (M.isNonloop_of_loopless heE) hf

end SamAndOpt

end Papers.arxiv_2409_16119
