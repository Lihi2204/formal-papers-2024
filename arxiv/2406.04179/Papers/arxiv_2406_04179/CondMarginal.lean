module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "On the zeros of
   partition functions with multi-spin interactions", arXiv:2406.04179,
   https://arxiv.org/abs/2406.04179, DOI: https://doi.org/10.4171/aihpd/228. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2406_04179.CoordLipschitz

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Coordinate Marginalization (`condExpFinset`) on Product Probability Spaces

Formalization of finite-subset coordinate marginalization `condExpFinset μ S f` ($\mathbf{E}_S f$)
on finite products of probability spaces, together with Fubini factorization, support reduction,
factor-out rules for disjoint supports, and preservation of measurability, integrability,
`IsHammingOneLipschitz`, and `IsOneLipschitzL1`.

## Main declarations

* `Papers.arxiv_2406_04179.condExpFinset`,
  `Papers.arxiv_2406_04179.condExpFinset_def`,
  `Papers.arxiv_2406_04179.condExpFinset_empty`,
  `Papers.arxiv_2406_04179.condExpFinset_univ`,
  `Papers.arxiv_2406_04179.condExpFinset_singleton`: definition and boundary cases.
* `Papers.arxiv_2406_04179.condExpFinset_union`,
  `Papers.arxiv_2406_04179.condExpFinset_union'`,
  `Papers.arxiv_2406_04179.condExpFinset_insert`,
  `Papers.arxiv_2406_04179.condExpFinset_insert'`,
  `Papers.arxiv_2406_04179.condExpFinset_erase`,
  `Papers.arxiv_2406_04179.condExpFinset_erase'`: Fubini factorization and peeling API.
* `Papers.arxiv_2406_04179.condExpFinset_isHammingOneLipschitz_of_integrable`,
  `Papers.arxiv_2406_04179.condExpFinset_isHammingOneLipschitz`,
  `Papers.arxiv_2406_04179.condExpFinset_isOneLipschitzL1`: Lipschitz preservation.

## Source correspondence

In `main.tex` (`arXiv:2406.04179`):
* Section (2.3) (lines 210–213, 220–248, 263–288): `condExpFinset` ($\mathbf{E}_S$),
  Fubini/factorization lemmas, support shrinkage `dependsOnCoords_condExpFinset`, and Lipschitz
  preservation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_04179

open MeasureTheory

section CondExpFinset

variable {ι E : Type*} {X : ι → Type*}
  [DecidableEq ι] [∀ j, MeasurableSpace (X j)]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Conditional expectation / marginalization of `f : (∀ j, X j) → E` over the coordinate subset
`S : Finset ι` with respect to the product measure of `μ`:
`(condExpFinset μ S f) x = ∫ y, f (Function.updateFinset x S y) ∂Measure.pi (μ ·)`. -/
noncomputable def condExpFinset (μ : ∀ j, Measure (X j)) (S : Finset ι)
    (f : (∀ j, X j) → E) (x : ∀ j, X j) : E :=
  ∫ y : ∀ j : S, X j, f (Function.updateFinset x S y) ∂Measure.pi (fun j : S ↦ μ j)

/-- Definitional equation for `condExpFinset`. -/
theorem condExpFinset_def (μ : ∀ j, Measure (X j)) (S : Finset ι)
    (f : (∀ j, X j) → E) (x : ∀ j, X j) :
    condExpFinset μ S f x =
      ∫ y : ∀ j : S, X j, f (Function.updateFinset x S y) ∂Measure.pi (fun j : S ↦ μ j) := by
  rfl

/-- Marginalizing over the empty coordinate subset returns `f x`. -/
@[simp]
theorem condExpFinset_empty [CompleteSpace E] (μ : ∀ j, Measure (X j))
    (f : (∀ j, X j) → E) (x : ∀ j, X j) :
    condExpFinset μ ∅ f x = f x := by
  rw [condExpFinset_def, Measure.pi_of_empty]
  simp

/-- Marginalizing over any `Finset` when the index type is empty returns `f x`. -/
theorem condExpFinset_of_isEmpty [IsEmpty ι] [CompleteSpace E] (μ : ∀ j, Measure (X j))
    (S : Finset ι) (f : (∀ j, X j) → E) (x : ∀ j, X j) :
    condExpFinset μ S f x = f x := by
  rw [Finset.eq_empty_of_isEmpty S, condExpFinset_empty]

/-- Marginalizing over `Finset.univ` evaluates to the full product integral. -/
theorem condExpFinset_univ [Fintype ι] (μ : ∀ j, Measure (X j)) [∀ j, SigmaFinite (μ j)]
    (f : (∀ j, X j) → E) (x : ∀ j, X j) :
    condExpFinset μ Finset.univ f x = ∫ y : ∀ j, X j, f y ∂Measure.pi μ := by
  let e : (Finset.univ : Finset ι) ≃ ι := Equiv.subtypeUnivEquiv Finset.mem_univ
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft X e)
      (Measure.pi (fun j : (Finset.univ : Finset ι) ↦ μ (e j))) (Measure.pi μ) :=
    measurePreserving_piCongrLeft μ e
  rw [condExpFinset_def, ← hmp.integral_comp' f]
  congr 1
  ext y
  refine congrArg f (funext fun j ↦ ?_)
  rw [Function.updateFinset_univ_apply]
  exact (MeasurableEquiv.piCongrLeft_apply_apply (β := X) e y ⟨j, Finset.mem_univ j⟩).symm

/-- Marginalizing over `Finset.univ` yields a globally constant function (`DependsOnCoords ∅`). -/
theorem dependsOnCoords_empty_condExpFinset_univ [Fintype ι] (μ : ∀ j, Measure (X j))
    (f : (∀ j, X j) → E) :
    DependsOnCoords ∅ (condExpFinset μ Finset.univ f) := by
  refine dependsOnCoords_empty_of_const fun x y ↦ ?_
  simp only [condExpFinset_def, Function.updateFinset_univ]

/-- Marginalizing over a singleton `{k}` is the 1-dimensional integral over coordinate `k`. -/
theorem condExpFinset_singleton (μ : ∀ j, Measure (X j)) (k : ι)
    (f : (∀ j, X j) → E) (x : ∀ j, X j) :
    condExpFinset μ {k} f x = ∫ v : X k, f (Function.update x k v) ∂μ k := by
  let e := (MeasurableEquiv.piUnique fun j : ({k} : Finset ι) ↦ X j).symm
  have hmp : MeasurePreserving e (μ k) (Measure.pi fun j : ({k} : Finset ι) ↦ μ j) :=
    (measurePreserving_piUnique fun j : ({k} : Finset ι) ↦ μ j).symm
  rw [condExpFinset_def, ← hmp.integral_comp']
  congr 1
  ext v
  rw [Function.updateFinset_singleton]
  have hv : e v ⟨k, Finset.mem_singleton_self k⟩ = v := by
    change (Equiv.piUnique (fun j : ({k} : Finset ι) ↦ X j)).symm v
      (default : ({k} : Finset ι)) = v
    simp
  rw [hv]

/-- Congruence of `condExpFinset μ S f` at points agreeing outside `S`. -/
theorem condExpFinset_congr (μ : ∀ j, Measure (X j)) {S : Finset ι}
    (f : (∀ j, X j) → E) {x y : ∀ j, X j} (h : ∀ j ∉ S, x j = y j) :
    condExpFinset μ S f x = condExpFinset μ S f y := by
  simp only [condExpFinset_def]
  congr 1; ext z; refine congrArg f (funext fun j ↦ ?_)
  by_cases hj : j ∈ S <;> simp [Function.updateFinset_def, hj, h j]

/-- `condExpFinset μ S f` depends only on the coordinates outside `S`. -/
theorem condExpFinset_congr_outside [Fintype ι] (μ : ∀ j, Measure (X j)) (S : Finset ι)
    (f : (∀ j, X j) → E) :
    DependsOnCoords (Finset.univ \ S) (condExpFinset μ S f) := by
  rw [dependsOnCoords_iff]
  exact fun _ _ h ↦
    condExpFinset_congr μ f fun j hj ↦ h j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)

/-- If `f` depends only on `J`, then `condExpFinset μ S f` depends only on `J \ S`. -/
theorem dependsOnCoords_condExpFinset {J : Finset ι}
    {f : (∀ j, X j) → E} (hf : DependsOnCoords J f)
    (μ : ∀ j, Measure (X j)) (S : Finset ι) :
    DependsOnCoords (J \ S) (condExpFinset μ S f) := by
  rw [dependsOnCoords_iff]
  intro _ _ hxy
  simp only [condExpFinset_def]
  congr 1; ext z; refine (dependsOnCoords_iff _ _).mp hf fun j hj ↦ ?_
  by_cases hjs : j ∈ S
  · simp [Function.updateFinset_def, hjs]
  · simp [Function.updateFinset_def, hjs, hxy j (Finset.mem_sdiff.mpr ⟨hj, hjs⟩)]

/-- Updating a coordinate `k ∈ S` in the input of `condExpFinset μ S f` has no effect. -/
theorem condExpFinset_update_of_mem (μ : ∀ j, Measure (X j)) {S : Finset ι} {k : ι}
    (hk : k ∈ S) (f : (∀ j, X j) → E) (x : ∀ j, X j) (v : X k) :
    condExpFinset μ S f (Function.update x k v) = condExpFinset μ S f x :=
  condExpFinset_congr μ f fun _ hj ↦ Function.update_of_ne (by rintro rfl; exact hj hk) v x

/-- Updating a subset `T ⊆ S` of coordinates in the input of `condExpFinset μ S f` has no
effect. -/
theorem condExpFinset_updateFinset_of_subset (μ : ∀ j, Measure (X j)) {S T : Finset ι}
    (hTS : T ⊆ S) (f : (∀ j, X j) → E) (x : ∀ j, X j) (y : ∀ j : T, X j) :
    condExpFinset μ S f (Function.updateFinset x T y) = condExpFinset μ S f x :=
  condExpFinset_congr μ f fun j hj ↦ by
    have hnot : j ∉ T := fun h ↦ hj (hTS h)
    simp [Function.updateFinset_def, hnot]

/-- Marginalizing a constant function under probability measures returns that constant. -/
theorem condExpFinset_const [CompleteSpace E] (μ : ∀ j, Measure (X j))
    [∀ j, IsProbabilityMeasure (μ j)] (S : Finset ι) (c : E) (x : ∀ j, X j) :
    condExpFinset μ S (fun _ ↦ c) x = c := by
  simp [condExpFinset_def]

/-- Additivity of `condExpFinset` under slice integrability at `x`. -/
theorem condExpFinset_add (μ : ∀ j, Measure (X j)) (S : Finset ι)
    {f g : (∀ j, X j) → E} {x : ∀ j, X j}
    (hf : Integrable (fun y : ∀ j : S, X j ↦ f (Function.updateFinset x S y))
      (Measure.pi fun j : S ↦ μ j))
    (hg : Integrable (fun y : ∀ j : S, X j ↦ g (Function.updateFinset x S y))
      (Measure.pi fun j : S ↦ μ j)) :
    condExpFinset μ S (fun y ↦ f y + g y) x =
      condExpFinset μ S f x + condExpFinset μ S g x := by
  simpa only [condExpFinset_def] using integral_add hf hg

/-- Subtraction linearity of `condExpFinset` under slice integrability at `x`. -/
theorem condExpFinset_sub (μ : ∀ j, Measure (X j)) (S : Finset ι)
    {f g : (∀ j, X j) → E} {x : ∀ j, X j}
    (hf : Integrable (fun y : ∀ j : S, X j ↦ f (Function.updateFinset x S y))
      (Measure.pi fun j : S ↦ μ j))
    (hg : Integrable (fun y : ∀ j : S, X j ↦ g (Function.updateFinset x S y))
      (Measure.pi fun j : S ↦ μ j)) :
    condExpFinset μ S (fun y ↦ f y - g y) x =
      condExpFinset μ S f x - condExpFinset μ S g x := by
  simpa only [condExpFinset_def] using integral_sub hf hg

/-- Negation commutes unconditionally with `condExpFinset`. -/
theorem condExpFinset_neg (μ : ∀ j, Measure (X j)) (S : Finset ι)
    (f : (∀ j, X j) → E) (x : ∀ j, X j) :
    condExpFinset μ S (fun y ↦ -f y) x = -condExpFinset μ S f x := by
  simpa only [condExpFinset_def] using integral_neg _

/-- Scalar multiplication commutes unconditionally with `condExpFinset`. -/
theorem condExpFinset_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (μ : ∀ j, Measure (X j)) (S : Finset ι) (c : 𝕜) (f : (∀ j, X j) → E) (x : ∀ j, X j) :
    condExpFinset μ S (fun y ↦ c • f y) x = c • condExpFinset μ S f x := by
  simpa only [condExpFinset_def] using integral_smul c _

/-- Finite sums commute with `condExpFinset` under slice integrability at `x`. -/
theorem condExpFinset_sum {κ : Type*} (μ : ∀ j, Measure (X j)) (S : Finset ι)
    (s : Finset κ) {f : κ → (∀ j, X j) → E} {x : ∀ j, X j}
    (hf : ∀ i ∈ s, Integrable (fun y : ∀ j : S, X j ↦ f i (Function.updateFinset x S y))
      (Measure.pi fun j : S ↦ μ j)) :
    condExpFinset μ S (fun y ↦ ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, condExpFinset μ S (f i) x := by
  simpa only [condExpFinset_def] using integral_finsetSum s hf

/-- Marginalizing `f` over `S` leaves `f x` unchanged when `f` depends only on `J` disjoint
from `S`. -/
theorem condExpFinset_of_dependsOnCoords_disjoint [CompleteSpace E]
    (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    {J S : Finset ι} {f : (∀ j, X j) → E} (hf : DependsOnCoords J f)
    (hJS : Disjoint J S) (x : ∀ j, X j) :
    condExpFinset μ S f x = f x := by
  rw [condExpFinset_def]
  simp_rw [hf.apply_updateFinset_of_disjoint hJS x]
  exact condExpFinset_const μ S (f x) x

/-- Factoring out a left scalar factor `g` depending on `J` disjoint from `S`. -/
theorem condExpFinset_mul_of_dependsOnCoords {𝕜 : Type*} [RCLike 𝕜]
    (μ : ∀ j, Measure (X j)) {J S : Finset ι} {g f : (∀ j, X j) → 𝕜}
    (hg : DependsOnCoords J g) (hJS : Disjoint J S) (x : ∀ j, X j) :
    condExpFinset μ S (fun y ↦ g y * f y) x = g x * condExpFinset μ S f x := by
  rw [condExpFinset_def]
  simp_rw [hg.apply_updateFinset_of_disjoint hJS x]
  rw [integral_const_mul, ← condExpFinset_def]

/-- Factoring out a right scalar factor `g` depending on `J` disjoint from `S`. -/
theorem condExpFinset_mul_of_dependsOnCoords_right {𝕜 : Type*} [RCLike 𝕜]
    (μ : ∀ j, Measure (X j)) {J S : Finset ι} {f g : (∀ j, X j) → 𝕜}
    (hg : DependsOnCoords J g) (hJS : Disjoint J S) (x : ∀ j, X j) :
    condExpFinset μ S (fun y ↦ f y * g y) x = condExpFinset μ S f x * g x := by
  rw [condExpFinset_def]
  simp_rw [hg.apply_updateFinset_of_disjoint hJS x]
  rw [integral_mul_const, ← condExpFinset_def]

/-- Factoring out a left module scalar `g` depending on `J` disjoint from `S`. -/
theorem condExpFinset_smul_of_dependsOnCoords {𝕜 : Type*}
    [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (μ : ∀ j, Measure (X j)) {J S : Finset ι}
    {g : (∀ j, X j) → 𝕜} {f : (∀ j, X j) → E}
    (hg : DependsOnCoords J g) (hJS : Disjoint J S) (x : ∀ j, X j) :
    condExpFinset μ S (fun y ↦ g y • f y) x = g x • condExpFinset μ S f x := by
  rw [condExpFinset_def]
  simp_rw [hg.apply_updateFinset_of_disjoint hJS x]
  rw [integral_smul, ← condExpFinset_def]

/-- Fubini factorization for `condExpFinset` over disjoint subsets `S, T`:
`condExpFinset μ (S ∪ T) f x = condExpFinset μ S (condExpFinset μ T f) x`. -/
theorem condExpFinset_union (μ : ∀ j, Measure (X j)) [∀ j, SigmaFinite (μ j)]
    {S T : Finset ι} (hST : Disjoint S T) {f : (∀ j, X j) → E} {x : ∀ j, X j}
    (hf : Integrable (fun w : ∀ j : ↥(S ∪ T), X j ↦ f (Function.updateFinset x (S ∪ T) w))
      (Measure.pi fun j : ↥(S ∪ T) ↦ μ j)) :
    condExpFinset μ (S ∪ T) f x = condExpFinset μ S (condExpFinset μ T f) x := by
  have hmp := measurePreserving_piFinsetUnion hST μ
  have hf_prod : Integrable (fun p : (∀ j : S, X j) × (∀ j : T, X j) ↦
      f (Function.updateFinset x (S ∪ T) (MeasurableEquiv.piFinsetUnion X hST p)))
      ((Measure.pi fun j : S ↦ μ j).prod (Measure.pi fun j : T ↦ μ j)) :=
    hmp.integrable_comp_of_integrable hf
  rw [condExpFinset_def, ← hmp.integral_comp', integral_prod _ hf_prod]
  simp only [condExpFinset_def]
  congr 1; ext y; congr 1; ext z
  change f (Function.updateFinset x (S ∪ T) (Equiv.piFinsetUnion X hST (y, z))) = _
  rw [← Function.updateFinset_updateFinset hST]

/-- Symmetric Fubini factorization for `condExpFinset` over disjoint subsets `S, T`:
`condExpFinset μ (S ∪ T) f x = condExpFinset μ T (condExpFinset μ S f) x`. -/
theorem condExpFinset_union' (μ : ∀ j, Measure (X j)) [∀ j, SigmaFinite (μ j)]
    {S T : Finset ι} (hST : Disjoint S T) {f : (∀ j, X j) → E} {x : ∀ j, X j}
    (hf : Integrable (fun w : ∀ j : ↥(S ∪ T), X j ↦ f (Function.updateFinset x (S ∪ T) w))
      (Measure.pi fun j : ↥(S ∪ T) ↦ μ j)) :
    condExpFinset μ (S ∪ T) f x = condExpFinset μ T (condExpFinset μ S f) x := by
  have hmp := measurePreserving_piFinsetUnion hST μ
  have hf_prod : Integrable (fun p : (∀ j : S, X j) × (∀ j : T, X j) ↦
      f (Function.updateFinset x (S ∪ T) (MeasurableEquiv.piFinsetUnion X hST p)))
      ((Measure.pi fun j : S ↦ μ j).prod (Measure.pi fun j : T ↦ μ j)) :=
    hmp.integrable_comp_of_integrable hf
  rw [condExpFinset_def, ← hmp.integral_comp', integral_prod_symm _ hf_prod]
  simp only [condExpFinset_def]
  congr 1; ext z; congr 1; ext y
  change f (Function.updateFinset x (S ∪ T) (Equiv.piFinsetUnion X hST (y, z))) = _
  rw [← Function.updateFinset_updateFinset hST]
  refine congrArg f (funext fun j ↦ ?_)
  by_cases hjs : j ∈ S <;> by_cases hjt : j ∈ T
  · exact (Finset.disjoint_left.mp hST hjs hjt).elim
  all_goals simp [Function.updateFinset_def, hjs, hjt]

private lemma condExpFinset_eq_of_eq (μ : ∀ j, Measure (X j)) {S T : Finset ι}
    (hST : S = T) (f : (∀ j, X j) → E) (x : ∀ j, X j)
    (hf : Integrable (fun w : ∀ j : ↥S, X j ↦ f (Function.updateFinset x S w))
      (Measure.pi fun j : ↥S ↦ μ j)) :
    condExpFinset μ S f x = condExpFinset μ T f x ∧
      Integrable (fun w : ∀ j : ↥T, X j ↦ f (Function.updateFinset x T w))
        (Measure.pi fun j : ↥T ↦ μ j) := by
  subst hST; exact ⟨rfl, hf⟩

/-- Peeling off a newly inserted coordinate `k ∉ S` on the outside of `condExpFinset μ S`. -/
theorem condExpFinset_insert (μ : ∀ j, Measure (X j)) [∀ j, SigmaFinite (μ j)]
    {S : Finset ι} {k : ι} (hk : k ∉ S) {f : (∀ j, X j) → E} {x : ∀ j, X j}
    (hf : Integrable (fun w : ∀ j : ↥(insert k S), X j ↦
      f (Function.updateFinset x (insert k S) w)) (Measure.pi fun j : ↥(insert k S) ↦ μ j)) :
    condExpFinset μ (insert k S) f x =
      ∫ v : X k, condExpFinset μ S f (Function.update x k v) ∂μ k := by
  obtain ⟨heq, hf'⟩ := condExpFinset_eq_of_eq μ (Finset.singleton_union k S).symm f x hf
  rw [heq, condExpFinset_union μ (Finset.disjoint_singleton_left.mpr hk) hf',
    condExpFinset_singleton]

/-- Peeling off a newly inserted coordinate `k ∉ S` on the inside of `condExpFinset μ S`. -/
theorem condExpFinset_insert' (μ : ∀ j, Measure (X j)) [∀ j, SigmaFinite (μ j)]
    {S : Finset ι} {k : ι} (hk : k ∉ S) {f : (∀ j, X j) → E} {x : ∀ j, X j}
    (hf : Integrable (fun w : ∀ j : ↥(insert k S), X j ↦
      f (Function.updateFinset x (insert k S) w)) (Measure.pi fun j : ↥(insert k S) ↦ μ j)) :
    condExpFinset μ (insert k S) f x =
      condExpFinset μ S (fun y ↦ ∫ v : X k, f (Function.update y k v) ∂μ k) x := by
  obtain ⟨heq, hf'⟩ := condExpFinset_eq_of_eq μ (Finset.singleton_union k S).symm f x hf
  rw [heq, condExpFinset_union' μ (Finset.disjoint_singleton_left.mpr hk) hf']
  congr 1; ext y; exact condExpFinset_singleton μ k f y

/-- Peeling off a coordinate `k ∈ S` on the outside via `S.erase k`. -/
theorem condExpFinset_erase (μ : ∀ j, Measure (X j)) [∀ j, SigmaFinite (μ j)]
    {S : Finset ι} {k : ι} (hk : k ∈ S) {f : (∀ j, X j) → E} {x : ∀ j, X j}
    (hf : Integrable (fun w : ∀ j : ↥S, X j ↦ f (Function.updateFinset x S w))
      (Measure.pi fun j : ↥S ↦ μ j)) :
    condExpFinset μ S f x =
      ∫ v : X k, condExpFinset μ (S.erase k) f (Function.update x k v) ∂μ k := by
  obtain ⟨heq, hf'⟩ := condExpFinset_eq_of_eq μ (Finset.insert_erase hk).symm f x hf
  rw [heq, condExpFinset_insert μ (Finset.notMem_erase k S) hf']

/-- Peeling off a coordinate `k ∈ S` on the inside via `S.erase k`. -/
theorem condExpFinset_erase' (μ : ∀ j, Measure (X j)) [∀ j, SigmaFinite (μ j)]
    {S : Finset ι} {k : ι} (hk : k ∈ S) {f : (∀ j, X j) → E} {x : ∀ j, X j}
    (hf : Integrable (fun w : ∀ j : ↥S, X j ↦ f (Function.updateFinset x S w))
      (Measure.pi fun j : ↥S ↦ μ j)) :
    condExpFinset μ S f x =
      condExpFinset μ (S.erase k) (fun y ↦ ∫ v : X k, f (Function.update y k v) ∂μ k) x := by
  obtain ⟨heq, hf'⟩ := condExpFinset_eq_of_eq μ (Finset.insert_erase hk).symm f x hf
  rw [heq, condExpFinset_insert' μ (Finset.notMem_erase k S) hf']

/-- Resampling the probability coordinates in `S` independently preserves `Measure.pi μ`. -/
theorem measurePreserving_updateFinset_prod_pi [Fintype ι]
    (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)] (S : Finset ι) :
    MeasurePreserving (fun p : (∀ j, X j) × (∀ j : S, X j) ↦ Function.updateFinset p.1 S p.2)
      ((Measure.pi μ).prod (Measure.pi fun j : S ↦ μ j)) (Measure.pi μ) := by
  refine ⟨measurable_updateFinset', (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply measurable_updateFinset' (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (∀ j, X j) × (∀ j : S, X j) ↦ Function.updateFinset p.1 S p.2) ⁻¹'
      Set.univ.pi s =
      (Set.univ.pi fun j ↦ if j ∈ S then Set.univ else s j) ×ˢ Set.univ.pi fun j : S ↦ s j := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · by_cases hj : j ∈ S
        · simp [hj]
        · simpa [Function.updateFinset_def, hj] using h j
      · simpa [Function.updateFinset_def, j.2] using h j.1
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j ∈ S
      · simpa [Function.updateFinset_def, hj] using h2 ⟨j, hj⟩
      · simpa [Function.updateFinset_def, hj] using h1 j
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  have hsplit : (∏ j : ι, μ j (if j ∈ S then Set.univ else s j)) =
      ∏ j ∈ Finset.univ \ S, μ j (s j) := by
    have hite : ∀ j : ι, μ j (if j ∈ S then Set.univ else s j) =
        if j ∈ S then 1 else μ j (s j) := fun j ↦ by
      by_cases hj : j ∈ S <;> simp [hj]
    simp_rw [hite]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
    have h1 : (∏ j ∈ Finset.univ.filter (· ∈ S), if j ∈ S then (1 : ENNReal) else μ j (s j)) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
    have h2 : Finset.univ.filter (· ∉ S) = Finset.univ \ S := by
      ext j; simp
    rw [h1, one_mul, h2]
    exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]
  have hS : (∏ j : S, μ j (s j)) = ∏ j ∈ S, μ j (s j) :=
    Finset.prod_coe_sort S fun j ↦ μ j (s j)
  rw [hsplit, hS, Finset.prod_sdiff (Finset.subset_univ S)]

omit [NormedSpace ℝ E] in
/-- For a `Measure.pi μ`-integrable function `f`, almost every slice `y ↦ updateFinset x S y`
is integrable. -/
theorem ae_integrable_updateFinset [Fintype ι]
    {μ : ∀ j, Measure (X j)} [∀ j, IsProbabilityMeasure (μ j)] (S : Finset ι)
    {f : (∀ j, X j) → E} (hf : Integrable f (Measure.pi μ)) :
    ∀ᵐ x ∂Measure.pi μ,
      Integrable (fun y : ∀ j : S, X j ↦ f (Function.updateFinset x S y))
        (Measure.pi fun j : S ↦ μ j) :=
  ((measurePreserving_updateFinset_prod_pi μ S).integrable_comp_of_integrable hf).prod_right_ae

/-- `condExpFinset μ S` preserves integrability under `Measure.pi μ`. -/
theorem integrable_condExpFinset [Fintype ι] {μ : ∀ j, Measure (X j)}
    [∀ j, IsProbabilityMeasure (μ j)] (S : Finset ι)
    {f : (∀ j, X j) → E} (hf : Integrable f (Measure.pi μ)) :
    Integrable (condExpFinset μ S f) (Measure.pi μ) := by
  exact
    ((measurePreserving_updateFinset_prod_pi μ S).integrable_comp_of_integrable
      hf).integral_prod_left

/-- Tower property: integrating `condExpFinset μ S f` over `Measure.pi μ` equals
`∫ f ∂Measure.pi μ`. -/
theorem integral_condExpFinset [Fintype ι] (μ : ∀ j, Measure (X j))
    [∀ j, IsProbabilityMeasure (μ j)] (S : Finset ι)
    {f : (∀ j, X j) → E} (hf : Integrable f (Measure.pi μ)) :
    ∫ x, condExpFinset μ S f x ∂Measure.pi μ = ∫ x, f x ∂Measure.pi μ := by
  have hmp := measurePreserving_updateFinset_prod_pi μ S
  have hint := hmp.integrable_comp_of_integrable hf
  have hf_map : AEStronglyMeasurable f
      (Measure.map (fun p : (∀ j, X j) × (∀ j : S, X j) ↦ Function.updateFinset p.1 S p.2)
        ((Measure.pi μ).prod (Measure.pi fun j : S ↦ μ j))) := by
    rw [hmp.map_eq]
    exact hf.aestronglyMeasurable
  have heq : ∫ x, f x ∂Measure.pi μ =
      ∫ p : (∀ j, X j) × (∀ j : S, X j), f (Function.updateFinset p.1 S p.2)
        ∂((Measure.pi μ).prod (Measure.pi fun j : S ↦ μ j)) := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable hf_map
  simp_rw [condExpFinset_def]
  exact (integral_prod _ hint).symm.trans heq.symm

/-- Almost-everywhere Fubini factorization for `condExpFinset` of a globally integrable function. -/
theorem condExpFinset_union_ae [Fintype ι] (μ : ∀ j, Measure (X j))
    [∀ j, IsProbabilityMeasure (μ j)] {S T : Finset ι} (hST : Disjoint S T)
    {f : (∀ j, X j) → E} (hf : Integrable f (Measure.pi μ)) :
    condExpFinset μ (S ∪ T) f =ᵐ[Measure.pi μ] condExpFinset μ S (condExpFinset μ T f) :=
  (ae_integrable_updateFinset (S ∪ T) hf).mono fun _ hx ↦ condExpFinset_union μ hST hx

/-- `condExpFinset μ S` preserves strong measurability for `σ`-finite coordinate measures. -/
theorem stronglyMeasurable_condExpFinset {μ : ∀ j, Measure (X j)} [∀ j, SigmaFinite (μ j)]
    (S : Finset ι) {f : (∀ j, X j) → E} (hf : StronglyMeasurable f) :
    StronglyMeasurable (condExpFinset μ S f) := by
  have hsm : StronglyMeasurable
      (Function.uncurry fun x (y : ∀ j : S, X j) ↦ f (Function.updateFinset x S y)) :=
    hf.comp_measurable measurable_updateFinset'
  exact hsm.integral_prod_right

/-- `condExpFinset μ S` preserves measurability for second-countable Borel normed spaces. -/
theorem measurable_condExpFinset [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : ∀ j, Measure (X j)} [∀ j, SigmaFinite (μ j)]
    (S : Finset ι) {f : (∀ j, X j) → E} (hf : Measurable f) :
    Measurable (condExpFinset μ S f) :=
  (stronglyMeasurable_condExpFinset S hf.stronglyMeasurable).measurable

/-- Triangle inequality for `condExpFinset`:
`‖condExpFinset μ S f x‖ ≤ condExpFinset μ S (fun y ↦ ‖f y‖) x`. -/
theorem norm_condExpFinset_le (μ : ∀ j, Measure (X j)) (S : Finset ι)
    (f : (∀ j, X j) → E) (x : ∀ j, X j) :
    ‖condExpFinset μ S f x‖ ≤ condExpFinset μ S (fun y ↦ ‖f y‖) x := by
  simpa only [condExpFinset_def] using norm_integral_le_integral_norm _

omit [NormedSpace ℝ E] in
/-- A bounded strongly measurable function is integrable on every `S`-slice of a product of
probability measures. -/
theorem integrable_updateFinset_of_norm_le
    {μ : ∀ j, Measure (X j)} [∀ j, IsProbabilityMeasure (μ j)] (S : Finset ι)
    {f : (∀ j, X j) → E} (hf : StronglyMeasurable f) {C : ℝ} (hb : ∀ y, ‖f y‖ ≤ C)
    (x : ∀ j, X j) :
    Integrable (fun y : ∀ j : S, X j ↦ f (Function.updateFinset x S y))
      (Measure.pi fun j : S ↦ μ j) := by
  refine Integrable.of_bound ?_ C (ae_of_all _ fun y ↦ hb _)
  exact (hf.comp_measurable measurable_updateFinset).aestronglyMeasurable

/-- `condExpFinset μ S` preserves `IsHammingOneLipschitz` under slice-integrability. -/
theorem condExpFinset_isHammingOneLipschitz_of_integrable (μ : ∀ j, Measure (X j))
    [∀ j, IsProbabilityMeasure (μ j)] (S : Finset ι) {φ : (∀ j, X j) → ℂ}
    (hφ : IsHammingOneLipschitz φ)
    (hint : ∀ x, Integrable (fun y : ∀ j : S, X j ↦ φ (Function.updateFinset x S y))
      (Measure.pi fun j : S ↦ μ j)) :
    IsHammingOneLipschitz (condExpFinset μ S φ) := by
  rw [isHammingOneLipschitz_iff]
  intro x y j₀ hxy
  by_cases hj₀ : j₀ ∈ S
  · have heq : condExpFinset μ S φ x = condExpFinset μ S φ y :=
      condExpFinset_congr μ φ fun _ hj ↦ hxy _ fun h ↦ hj (h ▸ hj₀)
    simp [heq]
  · let ν := Measure.pi (fun j : S ↦ μ j)
    have hdiff : ∀ z : ∀ j : S, X j,
        ‖φ (Function.updateFinset x S z) - φ (Function.updateFinset y S z)‖ ≤ 1 := by
      intro z
      refine (isHammingOneLipschitz_iff _).mp hφ (j₀ := j₀) fun j hj ↦ ?_
      simp only [Function.updateFinset_def]
      split_ifs
      · rfl
      · exact hxy j hj
    calc
      ‖condExpFinset μ S φ x - condExpFinset μ S φ y‖
          = ‖∫ z, (φ (Function.updateFinset x S z) - φ (Function.updateFinset y S z)) ∂ν‖ := by
            rw [condExpFinset_def, condExpFinset_def, integral_sub (hint x) (hint y)]
      _ ≤ ∫ z, ‖φ (Function.updateFinset x S z) - φ (Function.updateFinset y S z)‖ ∂ν :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ∀ j : S, X j, (1 : ℝ) ∂ν := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (integrable_const 1) (ae_of_all _ hdiff)
      _ = 1 := by simp [ν]

/-- `condExpFinset μ S` preserves `IsHammingOneLipschitz` for measurable functions under
probability product measures. -/
theorem condExpFinset_isHammingOneLipschitz (μ : ∀ j, Measure (X j))
    [∀ j, IsProbabilityMeasure (μ j)] (S : Finset ι) {φ : (∀ j, X j) → ℂ}
    (hφ : IsHammingOneLipschitz φ) (hm : Measurable φ) :
    IsHammingOneLipschitz (condExpFinset μ S φ) := by
  refine condExpFinset_isHammingOneLipschitz_of_integrable μ S hφ fun x ↦ ?_
  let ν := Measure.pi (fun j : S ↦ μ j)
  have hmeas : AEStronglyMeasurable (fun y : ∀ j : S, X j ↦ φ (Function.updateFinset x S y)) ν :=
    (hm.comp measurable_updateFinset).aestronglyMeasurable
  refine Integrable.of_bound hmeas (‖φ x‖ + (S.card : ℝ)) (ae_of_all _ fun y ↦ ?_)
  have hagree : ∀ j ∉ S, Function.updateFinset x S y j = x j := fun j hj ↦ by
    simp [Function.updateFinset_def, hj]
  have hosc : ‖φ (Function.updateFinset x S y) - φ x‖ ≤ (S.card : ℝ) :=
    hφ.norm_sub_le_card_of_agree_outside S (Function.updateFinset x S y) x hagree
  calc
    ‖φ (Function.updateFinset x S y)‖
        = ‖(φ (Function.updateFinset x S y) - φ x) + φ x‖ := by abel_nf
    _ ≤ ‖φ (Function.updateFinset x S y) - φ x‖ + ‖φ x‖ := norm_add_le _ _
    _ ≤ (S.card : ℝ) + ‖φ x‖ := add_le_add hosc le_rfl
    _ = ‖φ x‖ + (S.card : ℝ) := add_comm _ _

/-- `condExpFinset μ S` preserves `IsOneLipschitzL1` under probability product measures. -/
theorem condExpFinset_isOneLipschitzL1 [Fintype ι] (μ : ι → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] (S : Finset ι) {φ : (ι → ℝ) → ℂ}
    (hφ : IsOneLipschitzL1 φ) :
    IsOneLipschitzL1 (condExpFinset μ S φ) := by
  rw [isOneLipschitzL1_iff]
  intro x y
  let ν := Measure.pi (fun j : S ↦ μ j)
  let fx : (∀ j : S, ℝ) → ℂ := fun z ↦ φ (Function.updateFinset x S z)
  let fy : (∀ j : S, ℝ) → ℂ := fun z ↦ φ (Function.updateFinset y S z)
  have hdiff_le : ∀ z : ∀ j : S, ℝ, ‖fx z - fy z‖ ≤ ∑ j, |x j - y j| := by
    intro z
    refine ((isOneLipschitzL1_iff _).mp hφ _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    by_cases hj : j ∈ S
    · simp [Function.updateFinset_def, hj]
    · simp [Function.updateFinset_def, hj]
  have hcont_upd : ∀ x₀ : ι → ℝ,
      Continuous (fun z : ∀ j : S, ℝ ↦ Function.updateFinset x₀ S z) := by
    intro x₀
    refine continuous_pi_iff.mpr fun j ↦ ?_
    by_cases hj : j ∈ S
    · simpa [Function.updateFinset_def, hj] using continuous_apply (⟨j, hj⟩ : S)
    · simpa [Function.updateFinset_def, hj] using continuous_const
  have hsm_fx : StronglyMeasurable fx :=
    (hφ.continuous.comp (hcont_upd x)).stronglyMeasurable
  have hsm_fy : StronglyMeasurable fy :=
    (hφ.continuous.comp (hcont_upd y)).stronglyMeasurable
  have hdiff_int : Integrable (fun z ↦ fx z - fy z) ν :=
    Integrable.of_bound (hsm_fx.sub hsm_fy).aestronglyMeasurable _ (ae_of_all _ hdiff_le)
  by_cases hix : Integrable fx ν
  · have hiy : Integrable fy ν := by
      have hfy_eq : fy = fun z ↦ fx z - (fx z - fy z) := by ext z; ring
      rw [hfy_eq]
      exact hix.sub hdiff_int
    calc
      ‖condExpFinset μ S φ x - condExpFinset μ S φ y‖
          = ‖∫ z, (fx z - fy z) ∂ν‖ := by
            rw [condExpFinset_def, condExpFinset_def, integral_sub hix hiy]
      _ ≤ ∫ z, ‖fx z - fy z‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ∀ j : S, ℝ, ∑ j, |x j - y j| ∂ν := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (integrable_const _) (ae_of_all _ hdiff_le)
      _ = ∑ j, |x j - y j| := by simp [ν]
  · have hniy : ¬ Integrable fy ν := by
      intro hiy
      have hfx_eq : fx = fun z ↦ (fx z - fy z) + fy z := by ext z; ring
      exact hix (hfx_eq ▸ hdiff_int.add hiy)
    have h0x : condExpFinset μ S φ x = 0 := by
      rw [condExpFinset_def]; exact integral_undef hix
    have h0y : condExpFinset μ S φ y = 0 := by
      rw [condExpFinset_def]; exact integral_undef hniy
    rw [h0x, h0y, sub_self, norm_zero]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

end CondExpFinset

end Papers.arxiv_2406_04179
