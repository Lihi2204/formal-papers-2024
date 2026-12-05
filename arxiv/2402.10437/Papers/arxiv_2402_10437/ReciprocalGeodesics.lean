module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ara Basmajian, Robert Suzzi Valli,
   "Counting cusp excursions of reciprocal geodesics", arXiv:2402.10437,
   https://arxiv.org/abs/2402.10437v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10437.Compositions
public import Papers.arxiv_2402_10437.ExcursionAsymptotics
public import Papers.arxiv_2402_10437.HyperbolicReciprocal
public import Papers.arxiv_2402_10437.ReciprocalNormalForms
public import Mathlib.Data.Set.Card

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic

/-!
# Reciprocal Geodesics, Cusp Excursions, and Main Growth Rate Theorems

This module completes the formalization of Ara Basmajian and Robert Suzzi Valli, *Counting cusp
excursions of reciprocal geodesics* (`arXiv:2402.10437v1`), proved under standard Lean axioms.

It connects the geometric characterization of reciprocal elements in `PSL(2, ℤ)`
(`HyperbolicReciprocal`), their normal forms and exact 2-to-1 conjugacy fibers
(`ReciprocalNormalForms`), and the combinatorial and asymptotic counts of excursion compositions
(`Compositions`, `ExcursionAsymptotics`) to obtain the exact counting formulas and growth rates
for reciprocal geodesics on the modular surface `ℍ / PSL(2, ℤ)`.

## Main declarations

* `Papers.arxiv_2402_10437.IsReciprocalGeodesic`,
  `Papers.arxiv_2402_10437.isReciprocalGeodesic_iff_exists_normalForm`,
  `Papers.arxiv_2402_10437.exists_conjWordLength_eq_four_mul`.
* `Papers.arxiv_2402_10437.reciprocalExcursionCount`,
  `Papers.arxiv_2402_10437.even_reciprocalExcursionCount`,
  `Papers.arxiv_2402_10437.excursionClass`,
  `Papers.arxiv_2402_10437.excursionClass_odd_eq_empty`,
  `Papers.arxiv_2402_10437.pairwise_disjoint_excursionClass`,
  `Papers.arxiv_2402_10437.iUnion_excursionClass_eq`.
* `Papers.arxiv_2402_10437.normalFormSet`,
  `Papers.arxiv_2402_10437.reciprocalGeodesicsOfLength`,
  `Papers.arxiv_2402_10437.excursionClassOfLength`,
  `Papers.arxiv_2402_10437.excursionClassLeLength`,
  `Papers.arxiv_2402_10437.normalFormSetEquivSignedTuple`,
  `Papers.arxiv_2402_10437.ncard_normalFormSet_conj_fiber`,
  `Papers.arxiv_2402_10437.ncard_reciprocalGeodesicsOfLength_eq_pow`,
  `Papers.arxiv_2402_10437.ncard_excursionClassOfLength`.
* `Papers.arxiv_2402_10437.thm_2n_excursions` (Theorem 3.1),
  `Papers.arxiv_2402_10437.ncard_excursionClassOfLength_two_eq_sum` (Equation (3.2)),
  `Papers.arxiv_2402_10437.tendsto_excursionClassOfLength_two` (Theorem 3.3),
  `Papers.arxiv_2402_10437.main_theorem` (Theorem 1.1),
  `Papers.arxiv_2402_10437.tendsto_excursionClassLeLength_depth_one`,
  `Papers.arxiv_2402_10437.tendsto_excursionClassLeLength_two`.
-/

public section

namespace Papers.arxiv_2402_10437

open Filter Function
open scoped MatrixGroups Topology

/-! ### Section 1: Reciprocal Geodesics in `PSL(2, ℤ)` -/

/-- A conjugacy class `γ` in `PSL(2, ℤ)` represents a reciprocal geodesic on the modular surface
if it is the conjugacy class of a reciprocal hyperbolic element of `PSL(2, ℤ)` (i.e., a hyperbolic
element whose axis in `ℍ` passes through an order-two fixed point). -/
def IsReciprocalGeodesic (γ : ConjClasses PSL(2, ℤ)) : Prop :=
  ∃ g : PSL(2, ℤ), ConjClasses.mk g = γ ∧ IsReciprocalElement g

/-- Definitional unfolding of `IsReciprocalGeodesic`. -/
theorem isReciprocalGeodesic_def :
    IsReciprocalGeodesic =
      fun γ ↦ ∃ g : PSL(2, ℤ), ConjClasses.mk g = γ ∧ IsReciprocalElement g := by rfl

/-- A conjugacy class `ConjClasses.mk g` represents a reciprocal geodesic if and only if `g` is a
reciprocal element of `PSL(2, ℤ)`. -/
@[simp] theorem isReciprocalGeodesic_mk_iff (g : PSL(2, ℤ)) :
    IsReciprocalGeodesic (ConjClasses.mk g) ↔ IsReciprocalElement g := by
  constructor
  · rintro ⟨h, hmk, hh⟩
    exact (isReciprocalElement_of_isConj (ConjClasses.mk_eq_mk_iff_isConj.mp hmk)).mp hh
  · intro hg
    exact ⟨g, rfl, hg⟩

/-- A conjugacy class in `PSL(2, ℤ)` represents a reciprocal geodesic if and only if it is
represented by a reciprocal normal form `normalForm x` for some `1 ≤ t` and `x : SignedTuple t`. -/
theorem isReciprocalGeodesic_iff_exists_normalForm (γ : ConjClasses PSL(2, ℤ)) :
    IsReciprocalGeodesic γ ↔
      ∃ (t : ℕ) (_ : 1 ≤ t) (x : SignedTuple t), γ = ConjClasses.mk (normalForm x) := by
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective γ
  rw [isReciprocalGeodesic_mk_iff, isReciprocalElement_iff_conj_involution_prod,
    exists_conj_involution_prod_iff_exists_normalForm]
  constructor
  · rintro ⟨t, ht, x, hconj⟩
    exact ⟨t, ht, x, ConjClasses.mk_eq_mk_iff_isConj.mpr hconj⟩
  · rintro ⟨t, ht, x, hmk⟩
    exact ⟨t, ht, x, ConjClasses.mk_eq_mk_iff_isConj.mp hmk⟩

/-- For `1 ≤ t`, the conjugacy class of `normalForm x` is a reciprocal geodesic. -/
theorem isReciprocalGeodesic_mk_normalForm {t : ℕ} (ht : 1 ≤ t) (x : SignedTuple t) :
    IsReciprocalGeodesic (ConjClasses.mk (normalForm x)) :=
  (isReciprocalGeodesic_iff_exists_normalForm _).mpr ⟨t, ht, x, rfl⟩

/-- Every reciprocal geodesic has word length `4 * t` for some integer `t ≥ 1`. -/
theorem exists_conjWordLength_eq_four_mul {γ : ConjClasses PSL(2, ℤ)}
    (hγ : IsReciprocalGeodesic γ) :
    ∃ t : ℕ, 1 ≤ t ∧ conjWordLength γ = 4 * t := by
  obtain ⟨t, ht, x, rfl⟩ := (isReciprocalGeodesic_iff_exists_normalForm γ).mp hγ
  exact ⟨t, ht, conjWordLength_normalForm ht x⟩

/-- The word length of any reciprocal geodesic is divisible by `4`. -/
theorem four_dvd_conjWordLength_of_isReciprocalGeodesic {γ : ConjClasses PSL(2, ℤ)}
    (hγ : IsReciprocalGeodesic γ) : 4 ∣ conjWordLength γ := by
  obtain ⟨t, -, hlen⟩ := exists_conjWordLength_eq_four_mul hγ
  exact ⟨t, hlen⟩

/-- Every reciprocal geodesic has strictly positive word length. -/
theorem conjWordLength_pos_of_isReciprocalGeodesic {γ : ConjClasses PSL(2, ℤ)}
    (hγ : IsReciprocalGeodesic γ) : 0 < conjWordLength γ := by
  obtain ⟨t, ht, hlen⟩ := exists_conjWordLength_eq_four_mul hγ
  omega

/-! ### Section 2: Cusp Excursions and the Disjoint Partition `⋃ n, ℰ_{2n}^D` -/

private theorem cyclicExcursionCount_congr_isConj {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (D : ℕ) {x : SignedTuple t₁} {y : SignedTuple t₂}
    (h : IsConj (normalForm x) (normalForm y)) :
    cyclicExcursionCount D x = cyclicExcursionCount D y := by
  obtain rfl := eq_of_isConj_normalForm_lengths ht₁ ht₂ h
  exact cyclicExcursionCount_eq_of_isConj_normalForm ht₁ D h

/-- The number of cusp excursions of depth strictly greater than `D` along a reciprocal geodesic
`γ` (equal to the cyclic run-exceedance count of any representing reciprocal normal form, and `0`
on non-reciprocal conjugacy classes). -/
noncomputable def reciprocalExcursionCount (D : ℕ) (γ : ConjClasses PSL(2, ℤ)) : ℕ := by
  classical
  exact if h : IsReciprocalGeodesic γ then
    let ht := ((isReciprocalGeodesic_iff_exists_normalForm γ).mp h).choose_spec
    cyclicExcursionCount D ht.choose_spec.choose
  else 0

/-- On any reciprocal normal form `normalForm x` (`1 ≤ t`), `reciprocalExcursionCount` agrees
with `cyclicExcursionCount D x`. -/
@[simp] theorem reciprocalExcursionCount_mk_normalForm {t : ℕ} (ht : 1 ≤ t) (D : ℕ)
    (x : SignedTuple t) :
    reciprocalExcursionCount D (ConjClasses.mk (normalForm x)) = cyclicExcursionCount D x := by
  classical
  have hrec : IsReciprocalGeodesic (ConjClasses.mk (normalForm x)) :=
    isReciprocalGeodesic_mk_normalForm ht x
  unfold reciprocalExcursionCount
  rw [dite_eq_left hrec]
  set hex := (isReciprocalGeodesic_iff_exists_normalForm _).mp hrec
  have hmk : ConjClasses.mk (normalForm x) =
      ConjClasses.mk (normalForm hex.choose_spec.choose_spec.choose) :=
    hex.choose_spec.choose_spec.choose_spec
  exact (cyclicExcursionCount_congr_isConj ht hex.choose_spec.choose D
    (ConjClasses.mk_eq_mk_iff_isConj.mp hmk)).symm

/-- For `1 ≤ t`, `reciprocalExcursionCount D (ConjClasses.mk (normalForm x))` equals twice the
number of parts strictly greater than `D` in `runLengths x`. -/
theorem reciprocalExcursionCount_mk_normalForm_eq_two_mul {t : ℕ} (ht : 1 ≤ t) (D : ℕ)
    (x : SignedTuple t) :
    reciprocalExcursionCount D (ConjClasses.mk (normalForm x)) =
      2 * ((runLengths x).blocks.filter (fun r ↦ decide (D < r))).length := by
  rw [reciprocalExcursionCount_mk_normalForm ht D x, cyclicExcursionCount_eq_two_mul ht D x]

/-- Every reciprocal geodesic has an even number of cusp excursions of depth greater than `D`. -/
theorem even_reciprocalExcursionCount (D : ℕ) (γ : ConjClasses PSL(2, ℤ)) :
    Even (reciprocalExcursionCount D γ) := by
  by_cases hγ : IsReciprocalGeodesic γ
  · obtain ⟨t, ht, x, rfl⟩ := (isReciprocalGeodesic_iff_exists_normalForm γ).mp hγ
    rw [reciprocalExcursionCount_mk_normalForm_eq_two_mul ht D x]
    exact even_two_mul _
  · classical
    unfold reciprocalExcursionCount
    rw [dite_eq_right hγ]
    exact ⟨0, rfl⟩

/-- The set of reciprocal geodesics on the modular surface with exactly `k` cusp excursions of
depth greater than `D` (for `k = 2 * n`, this is the paper's `ℰ_{2n}^D`). -/
def excursionClass (D k : ℕ) : Set (ConjClasses PSL(2, ℤ)) :=
  {γ | IsReciprocalGeodesic γ ∧ reciprocalExcursionCount D γ = k}

/-- Definitional unfolding of `excursionClass`. -/
theorem excursionClass_def (D k : ℕ) :
    excursionClass D k = {γ | IsReciprocalGeodesic γ ∧ reciprocalExcursionCount D γ = k} := by rfl

/-- Membership characterization for `excursionClass`. -/
@[simp] theorem mem_excursionClass_iff (D k : ℕ) (γ : ConjClasses PSL(2, ℤ)) :
    γ ∈ excursionClass D k ↔ IsReciprocalGeodesic γ ∧ reciprocalExcursionCount D γ = k := Iff.rfl

/-- No reciprocal geodesic has an odd number of cusp excursions of depth greater than `D`. -/
theorem excursionClass_odd_eq_empty (D n : ℕ) :
    excursionClass D (2 * n + 1) = ∅ := by
  ext γ
  simp only [mem_excursionClass_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hcnt
  have hev := even_reciprocalExcursionCount D γ
  rw [hcnt] at hev
  exact Nat.not_even_iff_odd.mpr (odd_two_mul_add_one n) hev

/-- For `1 ≤ t`, a reciprocal normal form `normalForm x` lies in `ℰ_{2n}^D` if and only if
`runLengths x` has exactly `n` parts strictly greater than `D`. -/
theorem mem_excursionClass_mk_normalForm_iff {t : ℕ} (ht : 1 ≤ t) (n D : ℕ) (x : SignedTuple t) :
    ConjClasses.mk (normalForm x) ∈ excursionClass D (2 * n) ↔
      IsExcursionComposition n D (runLengths x) := by
  rw [mem_excursionClass_iff, isExcursionComposition_iff,
    reciprocalExcursionCount_mk_normalForm_eq_two_mul ht D x]
  refine ⟨fun h ↦ by omega, fun h ↦ ⟨isReciprocalGeodesic_mk_normalForm ht x, by omega⟩⟩

/-- The classes `ℰ_{2n}^D` (`n : ℕ`) are pairwise disjoint. -/
theorem pairwise_disjoint_excursionClass (D : ℕ) :
    Pairwise (Disjoint on fun n : ℕ ↦ excursionClass D (2 * n)) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  intro γ hm hn
  rw [mem_excursionClass_iff] at hm hn
  omega

/-- The reciprocal geodesics are partitioned into the union `⋃ n, ℰ_{2n}^D`. -/
theorem iUnion_excursionClass_eq (D : ℕ) :
    (⋃ n : ℕ, excursionClass D (2 * n)) = {γ | IsReciprocalGeodesic γ} := by
  ext γ
  simp only [Set.mem_iUnion, mem_excursionClass_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hrec, _⟩
    exact hrec
  · intro hrec
    obtain ⟨n, hn⟩ := even_reciprocalExcursionCount D γ
    exact ⟨n, hrec, by omega⟩

/-! ### Section 3: The Section 3 Correspondence Diagram and Exact Counts -/

/-- The set `𝒩_{4t}` of reciprocal normal forms of word length `4 * t` in `PSL(2, ℤ)`. -/
noncomputable def normalFormSet (t : ℕ) : Set PSL(2, ℤ) :=
  Set.range (normalForm (t := t))

/-- Definitional unfolding of `normalFormSet`. -/
theorem normalFormSet_def (t : ℕ) :
    normalFormSet t = Set.range (normalForm (t := t)) := by rfl

/-- The set `N_{4t}` of reciprocal geodesics of word length `4 * t`. -/
def reciprocalGeodesicsOfLength (t : ℕ) : Set (ConjClasses PSL(2, ℤ)) :=
  {γ | IsReciprocalGeodesic γ ∧ conjWordLength γ = 4 * t}

/-- Definitional unfolding of `reciprocalGeodesicsOfLength`. -/
theorem reciprocalGeodesicsOfLength_def (t : ℕ) :
    reciprocalGeodesicsOfLength t = {γ | IsReciprocalGeodesic γ ∧ conjWordLength γ = 4 * t} := by
  rfl

/-- Membership characterization for `reciprocalGeodesicsOfLength`. -/
@[simp] theorem mem_reciprocalGeodesicsOfLength_iff (t : ℕ) (γ : ConjClasses PSL(2, ℤ)) :
    γ ∈ reciprocalGeodesicsOfLength t ↔
      IsReciprocalGeodesic γ ∧ conjWordLength γ = 4 * t := Iff.rfl

/-- The set `{γ ∈ ℰ_k^D : |γ| = 4 * t}` of reciprocal geodesics of word length `4 * t` with
exactly `k` cusp excursions of depth greater than `D`. -/
def excursionClassOfLength (D k t : ℕ) : Set (ConjClasses PSL(2, ℤ)) :=
  {γ ∈ excursionClass D k | conjWordLength γ = 4 * t}

/-- Definitional unfolding of `excursionClassOfLength`. -/
theorem excursionClassOfLength_def (D k t : ℕ) :
    excursionClassOfLength D k t = {γ ∈ excursionClass D k | conjWordLength γ = 4 * t} := by rfl

/-- Membership characterization for `excursionClassOfLength`. -/
@[simp] theorem mem_excursionClassOfLength_iff (D k t : ℕ) (γ : ConjClasses PSL(2, ℤ)) :
    γ ∈ excursionClassOfLength D k t ↔
      γ ∈ excursionClass D k ∧ conjWordLength γ = 4 * t := Iff.rfl

/-- The set `{γ ∈ ℰ_k^D : |γ| ≤ 4 * t}` of reciprocal geodesics of word length at most `4 * t`
with exactly `k` cusp excursions of depth greater than `D`. -/
def excursionClassLeLength (D k t : ℕ) : Set (ConjClasses PSL(2, ℤ)) :=
  {γ ∈ excursionClass D k | conjWordLength γ ≤ 4 * t}

/-- Definitional unfolding of `excursionClassLeLength`. -/
theorem excursionClassLeLength_def (D k t : ℕ) :
    excursionClassLeLength D k t = {γ ∈ excursionClass D k | conjWordLength γ ≤ 4 * t} := by rfl

/-- Membership characterization for `excursionClassLeLength`. -/
@[simp] theorem mem_excursionClassLeLength_iff (D k t : ℕ) (γ : ConjClasses PSL(2, ℤ)) :
    γ ∈ excursionClassLeLength D k t ↔
      γ ∈ excursionClass D k ∧ conjWordLength γ ≤ 4 * t := Iff.rfl

/-- There are no reciprocal geodesics of word length `0`. -/
@[simp] theorem reciprocalGeodesicsOfLength_zero : reciprocalGeodesicsOfLength 0 = ∅ := by
  ext γ
  simp only [mem_reciprocalGeodesicsOfLength_iff, mul_zero, Set.mem_empty_iff_false, iff_false,
    not_and]
  intro hrec hlen
  have hpos := conjWordLength_pos_of_isReciprocalGeodesic hrec
  omega

/-- There are no reciprocal geodesics of word length `0` in `ℰ_k^D`. -/
@[simp] theorem excursionClassOfLength_zero (D k : ℕ) : excursionClassOfLength D k 0 = ∅ := by
  ext γ
  simp only [mem_excursionClassOfLength_iff, mem_excursionClass_iff, mul_zero,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro h hlen
  have hpos := conjWordLength_pos_of_isReciprocalGeodesic h.1
  omega

/-- The bijection `Φ : 𝒩_{4t} ≃ X_t` between reciprocal normal forms and binary `t`-tuples. -/
noncomputable def normalFormSetEquivSignedTuple (t : ℕ) : normalFormSet t ≃ SignedTuple t :=
  (Equiv.ofInjective (normalForm (t := t)) normalForm_injective).symm

/-- Applying `(normalFormSetEquivSignedTuple t).symm` evaluates `normalForm`. -/
@[simp] theorem normalFormSetEquivSignedTuple_symm_apply (t : ℕ) (x : SignedTuple t) :
    ((normalFormSetEquivSignedTuple t).symm x : PSL(2, ℤ)) = normalForm x := by
  unfold normalFormSetEquivSignedTuple
  rfl

/-- For `1 ≤ t`, `N_{4t}` is the range of `x ↦ ConjClasses.mk (normalForm x)` on `SignedTuple t`. -/
theorem reciprocalGeodesicsOfLength_eq_range {t : ℕ} (ht : 1 ≤ t) :
    reciprocalGeodesicsOfLength t =
      Set.range (fun x : SignedTuple t ↦ ConjClasses.mk (normalForm x)) := by
  ext γ
  simp only [mem_reciprocalGeodesicsOfLength_iff, Set.mem_range]
  constructor
  · rintro ⟨hrec, hlen⟩
    obtain ⟨t', ht', x, rfl⟩ := (isReciprocalGeodesic_iff_exists_normalForm γ).mp hrec
    rw [conjWordLength_normalForm ht' x] at hlen
    have hteq : t' = t := by omega
    subst hteq
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨isReciprocalGeodesic_mk_normalForm ht x, conjWordLength_normalForm ht x⟩

/-- For every `t`, the set `N_{4t}` of reciprocal geodesics of length `4 * t` is finite. -/
theorem finite_reciprocalGeodesicsOfLength (t : ℕ) : (reciprocalGeodesicsOfLength t).Finite := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [reciprocalGeodesicsOfLength_zero]; exact Set.finite_empty
  · rw [reciprocalGeodesicsOfLength_eq_range ht]; exact Set.finite_range _

/-- For all `D, k, t`, the set `{γ ∈ ℰ_k^D : |γ| = 4 * t}` is finite. -/
theorem finite_excursionClassOfLength (D k t : ℕ) : (excursionClassOfLength D k t).Finite :=
  (finite_reciprocalGeodesicsOfLength t).subset fun _ h ↦ ⟨h.1.1, h.2⟩

/-- For `1 ≤ t`, the map `ξ : 𝒩_{4t} → N_{4t}` sending a normal form to its conjugacy class has
fibers of exact cardinality `2`. -/
theorem ncard_normalFormSet_conj_fiber {t : ℕ} (ht : 1 ≤ t) (γ : ConjClasses PSL(2, ℤ))
    (hγ : γ ∈ reciprocalGeodesicsOfLength t) :
    ({w ∈ normalFormSet t | ConjClasses.mk w = γ}).ncard = 2 := by
  classical
  rw [reciprocalGeodesicsOfLength_eq_range ht] at hγ
  obtain ⟨x, rfl⟩ := hγ
  have hImg : {w ∈ normalFormSet t | ConjClasses.mk w = ConjClasses.mk (normalForm x)} =
      normalForm '' (Finset.univ.filter
        (fun y : SignedTuple t ↦ IsConj (normalForm y) (normalForm x)) : Set (SignedTuple t)) := by
    ext w
    simp only [Set.mem_ofPred_eq, normalFormSet_def, Set.mem_range, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨y, rfl⟩, hmk⟩
      exact ⟨y, ConjClasses.mk_eq_mk_iff_isConj.mp hmk, rfl⟩
    · rintro ⟨y, hconj, rfl⟩
      exact ⟨⟨y, rfl⟩, ConjClasses.mk_eq_mk_iff_isConj.mpr hconj⟩
  rw [hImg, Set.ncard_image_of_injective _ normalForm_injective, Set.ncard_coe_finset]
  exact card_normalForm_conj_fiber ht x

/-- Double-counting lemma: if a predicate `P` on `SignedTuple t` is invariant under conjugacy of
normal forms, then twice the number of conjugacy classes in its image equals the number of
satisfying tuples. -/
private theorem two_mul_ncard_image_normalForm {t : ℕ} (ht : 1 ≤ t) (P : SignedTuple t → Prop)
    [DecidablePred P]
    (hinv : ∀ x y : SignedTuple t, IsConj (normalForm x) (normalForm y) → (P x ↔ P y)) :
    2 * ((fun x : SignedTuple t ↦ ConjClasses.mk (normalForm x)) '' {x | P x}).ncard =
      (Finset.univ.filter P).card := by
  classical
  let f : SignedTuple t → ConjClasses PSL(2, ℤ) := fun x ↦ ConjClasses.mk (normalForm x)
  let S : Finset (SignedTuple t) := Finset.univ.filter P
  have hcard : S.card = ∑ γ ∈ S.image f, (S.filter (fun y ↦ f y = γ)).card :=
    Finset.card_eq_sum_card_image f S
  have hfib : ∀ γ ∈ S.image f, (S.filter (fun y ↦ f y = γ)).card = 2 := by
    intro γ hγ
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hγ
    have hxP : P x := (Finset.mem_filter.mp hxS).2
    have hfilt : S.filter (fun y ↦ f y = f x) =
        Finset.univ.filter (fun y : SignedTuple t ↦ IsConj (normalForm y) (normalForm x)) := by
      ext y
      simp only [S, f, Finset.mem_filter, Finset.mem_univ, true_and,
        ConjClasses.mk_eq_mk_iff_isConj]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hinv y x h).mpr hxP, h⟩⟩
    rw [hfilt]
    exact card_normalForm_conj_fiber ht x
  have hsum : ∑ γ ∈ S.image f, (S.filter (fun y ↦ f y = γ)).card = (S.image f).card * 2 := by
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have himg : f '' {x | P x} = (S.image f : Set (ConjClasses PSL(2, ℤ))) := by
    ext γ
    simp [S, f]
  rw [himg, Set.ncard_coe_finset]
  linarith

/-- For `1 ≤ t`, the number of reciprocal geodesics of length `4 * t` equals the number of
compositions of `t`: `|N_{4t}| = |C_t|`. -/
theorem ncard_reciprocalGeodesicsOfLength {t : ℕ} (ht : 1 ≤ t) :
    (reciprocalGeodesicsOfLength t).ncard = Fintype.card (Composition t) := by
  have h2 : 2 * (reciprocalGeodesicsOfLength t).ncard = 2 * Fintype.card (Composition t) := by
    have hset : reciprocalGeodesicsOfLength t =
        (fun x : SignedTuple t ↦ ConjClasses.mk (normalForm x)) '' {x : SignedTuple t | True} := by
      rw [reciprocalGeodesicsOfLength_eq_range ht, Set.ofPred_true, Set.image_univ]
    rw [hset, two_mul_ncard_image_normalForm ht (fun _ ↦ True) (fun _ _ _ ↦ Iff.rfl)]
    simp only [Finset.filter_true, Finset.card_univ]
    rw [card_signedTuple_eq_two_mul_proj ht, card_projSignedTuple]
  omega

/-- Table 1 (row 1) and Section 3: for `1 ≤ t`, `|N_{4t}| = 2 ^ (t - 1)`. -/
theorem ncard_reciprocalGeodesicsOfLength_eq_pow {t : ℕ} (ht : 1 ≤ t) :
    (reciprocalGeodesicsOfLength t).ncard = 2 ^ (t - 1) := by
  rw [ncard_reciprocalGeodesicsOfLength ht, card_composition_of_pos ht]

/-- Section 3: for `1 ≤ t`, `N_{4t}` is in bijection with the compositions `C_t`. -/
theorem nonempty_equiv_reciprocalGeodesicsOfLength_composition {t : ℕ} (ht : 1 ≤ t) :
    Nonempty (reciprocalGeodesicsOfLength t ≃ Composition t) := by
  have : Fintype (reciprocalGeodesicsOfLength t) :=
    (finite_reciprocalGeodesicsOfLength t).fintype
  refine Fintype.card_eq.mp ?_
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact ncard_reciprocalGeodesicsOfLength ht

/-- Section 3: for `1 ≤ t`, `|{γ ∈ ℰ_{2n}^D : |γ| = 4 * t}| = |C_t^{n, D}|`. -/
theorem ncard_excursionClassOfLength {t : ℕ} (ht : 1 ≤ t) (n D : ℕ) :
    (excursionClassOfLength D (2 * n) t).ncard = Fintype.card (ExcursionComposition t n D) := by
  classical
  have hset : excursionClassOfLength D (2 * n) t =
      (fun x : SignedTuple t ↦ ConjClasses.mk (normalForm x)) ''
        {x : SignedTuple t | IsExcursionComposition n D (runLengths x)} := by
    ext γ
    simp only [mem_excursionClassOfLength_iff, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hmem, hlen⟩
      have hrec : γ ∈ reciprocalGeodesicsOfLength t := ⟨hmem.1, hlen⟩
      rw [reciprocalGeodesicsOfLength_eq_range ht] at hrec
      obtain ⟨x, rfl⟩ := hrec
      exact ⟨x, (mem_excursionClass_mk_normalForm_iff ht n D x).mp hmem, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(mem_excursionClass_mk_normalForm_iff ht n D x).mpr hx, conjWordLength_normalForm ht x⟩
  let S := Finset.univ.filter (fun x : SignedTuple t ↦ IsExcursionComposition n D (runLengths x))
  have h2_lhs : 2 * (excursionClassOfLength D (2 * n) t).ncard = S.card := by
    rw [hset]
    exact two_mul_ncard_image_normalForm ht (fun x ↦ IsExcursionComposition n D (runLengths x))
      (fun _ _ h ↦ isExcursionComposition_runLengths_iff_of_isConj ht n D h)
  have h2_rhs : S.card = 2 * Fintype.card (ExcursionComposition t n D) := by
    have hsum : S.card = ∑ p ∈ S.image (projMap t), (S.filter (fun x ↦ projMap t x = p)).card :=
      Finset.card_eq_sum_card_image (projMap t) S
    have hfib : ∀ p ∈ S.image (projMap t), (S.filter (fun x ↦ projMap t x = p)).card = 2 := by
      intro p hp
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hp
      have hx : IsExcursionComposition n D (runLengths x) := (Finset.mem_filter.mp hxS).2
      have hfilt : S.filter (fun y ↦ projMap t y = projMap t x) =
          Finset.univ.filter (fun y : SignedTuple t ↦ projMap t y = projMap t x) := by
        ext y
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
        have hrun : runLengths y = runLengths x := by
          have := congrArg projRunLengths h
          simpa only [projRunLengths_projMap] using this
        rwa [hrun]
      rw [hfilt]
      exact card_projMap_fiber ht (projMap t x)
    have himg : (S.image (projMap t)).card = Fintype.card (ExcursionComposition t n D) := by
      rw [← Fintype.card_congr (projSignedTupleExcursionEquiv t n D), Fintype.card_subtype]
      congr 1
      ext p
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa only [projRunLengths_projMap] using hx
      · intro hp
        obtain ⟨x, rfl⟩ := Quotient.exists_rep p
        refine ⟨x, ?_, rfl⟩
        have hp' : IsExcursionComposition n D (projRunLengths (projMap t x)) := hp
        rwa [projRunLengths_projMap] at hp'
    rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, himg, mul_comm]
  omega

/-- Section 3: for `1 ≤ t`, `{γ ∈ ℰ_{2n}^D : |γ| = 4 * t}` is in bijection with `C_t^{n, D}`. -/
theorem nonempty_equiv_excursionClassOfLength_excursionComposition {t : ℕ} (ht : 1 ≤ t)
    (n D : ℕ) :
    Nonempty (excursionClassOfLength D (2 * n) t ≃ ExcursionComposition t n D) := by
  have : Fintype (excursionClassOfLength D (2 * n) t) :=
    (finite_excursionClassOfLength D (2 * n) t).fintype
  refine Fintype.card_eq.mp ?_
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact ncard_excursionClassOfLength ht n D

/-- Table 1 (row 2): for `1 ≤ t`, the number of `D`-low-lying reciprocal geodesics of length
`4 * t` equals `|C_{t, D}|`. -/
theorem ncard_excursionClassOfLength_zero {t : ℕ} (ht : 1 ≤ t) (D : ℕ) :
    (excursionClassOfLength D 0 t).ncard = Fintype.card (Combinatorics.BoundedComposition t D) := by
  simpa using (ncard_excursionClassOfLength ht 0 D).trans (card_excursionComposition_zero t D)

/-- Section 1 and Table 1 (row 2): for `2 ≤ D`, the `D`-low-lying reciprocal geodesics have
asymptotic growth `|{γ ∈ ℰ_0^D : |γ| = 4 * t}| / α_D ^ t → d_D` as `t → ∞`. -/
theorem tendsto_excursionClassOfLength_zero {D : ℕ} (hD : 2 ≤ D) :
    Tendsto (fun t : ℕ ↦ ((excursionClassOfLength D 0 t).ncard : ℝ) / (alphaD D) ^ t)
      atTop (nhds (coeffD D)) := by
  refine (tendsto_card_boundedComposition_div_pow hD).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [ncard_excursionClassOfLength_zero ht D]

/-! ### Section 4: Main Theorems (Theorems 1.1, 3.1, 3.3 and Cumulative Growth Rates) -/

/-- Theorem 3.1, exact formula: for `1 ≤ t` and any `n : ℕ`,
`|{γ ∈ ℰ_{2n}^1 : |γ| = 4 * t}| = Nat.choose t (2 * n)`. -/
theorem ncard_excursionClassOfLength_depth_one {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    (excursionClassOfLength 1 (2 * n) t).ncard = Nat.choose t (2 * n) := by
  rw [ncard_excursionClassOfLength ht n 1, card_excursionComposition_depth_one]

/-- Theorem 3.1, asymptotic limit, and Theorem 1.1 (first display):
for any `n : ℕ`, `|{γ ∈ ℰ_{2n}^1 : |γ| = 4 * t}| / t ^ (2 * n) → 1 / (2 * n)!` as `t → ∞`. -/
theorem tendsto_excursionClassOfLength_depth_one (n : ℕ) :
    Tendsto (fun t : ℕ ↦ ((excursionClassOfLength 1 (2 * n) t).ncard : ℝ) / (t : ℝ) ^ (2 * n))
      atTop (nhds (1 / ((2 * n).factorial : ℝ))) := by
  refine (tendsto_card_excursionComposition_depth_one n).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [ncard_excursionClassOfLength ht n 1]

/-- Theorem 3.1: exact binomial count and asymptotic growth rate
for reciprocal geodesics with `2 * n` cusp excursions of depth greater than `1`. -/
theorem thm_2n_excursions (n : ℕ) :
    (∀ t : ℕ, 1 ≤ t → (excursionClassOfLength 1 (2 * n) t).ncard = Nat.choose t (2 * n)) ∧
      Tendsto (fun t : ℕ ↦ ((excursionClassOfLength 1 (2 * n) t).ncard : ℝ) / (t : ℝ) ^ (2 * n))
        atTop (nhds (1 / ((2 * n).factorial : ℝ))) :=
  ⟨fun _ ht ↦ ncard_excursionClassOfLength_depth_one ht n,
    tendsto_excursionClassOfLength_depth_one n⟩

/-- Equation `(3.2)`: for `1 ≤ D` and every `t : ℕ`,
`|{γ ∈ ℰ_2^D : |γ| = 4 * t}| = ∑_{r=D+1}^t ∑_{k=1}^{t-r+1} |C_{k-1, D}| |C_{t+1-k-r, D}|`. -/
theorem ncard_excursionClassOfLength_two_eq_sum (t : ℕ) {D : ℕ} (hD : 1 ≤ D) :
    (excursionClassOfLength D 2 t).ncard =
      ∑ r ∈ Finset.Icc (D + 1) t, ∑ k ∈ Finset.Icc 1 (t - r + 1),
        Fintype.card (Combinatorics.BoundedComposition (k - 1) D) *
          Fintype.card (Combinatorics.BoundedComposition (t + 1 - k - r) D) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [excursionClassOfLength_zero, Set.ncard_empty, Finset.Icc_eq_empty_of_lt (by omega),
      Finset.sum_empty]
  · simpa using
      (ncard_excursionClassOfLength ht 1 D).trans (card_excursionComposition_one_eq_sum t D)

/-- Coarse closed-form lower bound (Equations (3.3) and (3.5)) on
`|{γ ∈ ℰ_2^D : |γ| = 4 * t}|` for `2 ≤ D`. -/
theorem excursionEstimate_neg_half_le_ncard_excursionClassOfLength_two {D : ℕ} (hD : 2 ≤ D)
    (t : ℕ) :
    excursionEstimate (-(1 / 2)) D t ≤ ((excursionClassOfLength D 2 t).ncard : ℝ) := by
  have h1 : 1 ≤ D := by omega
  rw [ncard_excursionClassOfLength_two_eq_sum t h1, ← card_excursionComposition_one_eq_sum]
  exact excursionEstimate_neg_half_le_card_excursionComposition_one hD t

/-- Coarse closed-form upper bound (Equations (3.4) and (3.5)) on
`|{γ ∈ ℰ_2^D : |γ| = 4 * t}|` for `2 ≤ D`. -/
theorem ncard_excursionClassOfLength_two_le_excursionEstimate_half {D : ℕ} (hD : 2 ≤ D)
    (t : ℕ) :
    ((excursionClassOfLength D 2 t).ncard : ℝ) ≤ excursionEstimate (1 / 2) D t := by
  have h1 : 1 ≤ D := by omega
  rw [ncard_excursionClassOfLength_two_eq_sum t h1, ← card_excursionComposition_one_eq_sum]
  exact card_excursionComposition_one_le_excursionEstimate_half hD t

/-- Theorem 3.3 and Theorem 1.1: for `2 ≤ D`,
`|{γ ∈ ℰ_2^D : |γ| = 4 * t}| / (t * α_D ^ t) → d_D ^ 2 / (α_D ^ D * (α_D - 1))` as `t → ∞`. -/
theorem tendsto_excursionClassOfLength_two {D : ℕ} (hD : 2 ≤ D) :
    Tendsto
      (fun t : ℕ ↦ ((excursionClassOfLength D 2 t).ncard : ℝ) / ((t : ℝ) * (alphaD D) ^ t))
      atTop (nhds ((coeffD D) ^ 2 / ((alphaD D) ^ D * (alphaD D - 1)))) := by
  rw [← excursionAsymptoticConst_def]
  refine (tendsto_card_excursionComposition_one hD).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  simpa using congrArg (fun m : ℕ ↦ (m : ℝ) / ((t : ℝ) * (alphaD D) ^ t))
    (ncard_excursionClassOfLength ht 1 D).symm

/-- Theorem 1.1: growth rates of reciprocal geodesics on the modular
surface with `2 * n` excursions of depth greater than `1`, and with `2` excursions of depth
greater than `D ≥ 2`. -/
theorem main_theorem :
    (∀ n : ℕ,
      Tendsto (fun t : ℕ ↦ ((excursionClassOfLength 1 (2 * n) t).ncard : ℝ) / (t : ℝ) ^ (2 * n))
        atTop (nhds (1 / ((2 * n).factorial : ℝ)))) ∧
    (∀ D : ℕ, 2 ≤ D →
      Tendsto
        (fun t : ℕ ↦ ((excursionClassOfLength D 2 t).ncard : ℝ) / ((t : ℝ) * (alphaD D) ^ t))
        atTop (nhds ((coeffD D) ^ 2 / ((alphaD D) ^ D * (alphaD D - 1))))) :=
  ⟨fun n ↦ tendsto_excursionClassOfLength_depth_one n,
    fun _ hD ↦ tendsto_excursionClassOfLength_two hD⟩

/-! ### Cumulative Growth Rates (`|γ| ≤ 4 * t`) -/

/-- Decomposition of `{γ ∈ ℰ_k^D : |γ| ≤ 4 * t}` into the finite disjoint union over
`j ∈ Finset.Icc 1 t` of `{γ ∈ ℰ_k^D : |γ| = 4 * j}`. -/
theorem excursionClassLeLength_eq_biUnion (D k t : ℕ) :
    excursionClassLeLength D k t =
      ⋃ j ∈ Finset.Icc 1 t, excursionClassOfLength D k j := by
  ext γ
  simp only [mem_excursionClassLeLength_iff, Set.mem_iUnion, Finset.mem_Icc,
    mem_excursionClassOfLength_iff]
  constructor
  · rintro ⟨hmem, hle⟩
    obtain ⟨j, hj, hlen⟩ := exists_conjWordLength_eq_four_mul hmem.1
    exact ⟨j, ⟨hj, by omega⟩, hmem, hlen⟩
  · rintro ⟨j, ⟨_, hjt⟩, hmem, hlen⟩
    exact ⟨hmem, by omega⟩

/-- For all `D, k, t`, the cumulative set `{γ ∈ ℰ_k^D : |γ| ≤ 4 * t}` is finite. -/
theorem finite_excursionClassLeLength (D k t : ℕ) :
    (excursionClassLeLength D k t).Finite := by
  rw [excursionClassLeLength_eq_biUnion]
  exact (Finset.finite_toSet _).biUnion fun j _ ↦ finite_excursionClassOfLength D k j

private theorem ncard_biUnion_finset_disjoint {α ι : Type*} (s : Finset ι)
    (f : ι → Set α) (hdisj : Set.PairwiseDisjoint (s : Set ι) f)
    (hfin : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    have hunion : (⋃ i ∈ insert a t, f i) = f a ∪ ⋃ i ∈ t, f i := by
      ext x; simp
    have hdisj_at : Disjoint (f a) (⋃ i ∈ t, f i) := by
      rw [Set.disjoint_iUnion_right]
      intro i
      rw [Set.disjoint_iUnion_right]
      intro hi
      exact hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi)
        (fun h ↦ hat (h ▸ hi))
    have hfa : (f a).Finite := hfin a (Finset.mem_insert_self a t)
    have hft : (⋃ i ∈ t, f i).Finite :=
      (Finset.finite_toSet t).biUnion fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    rw [hunion, Set.ncard_union_eq hdisj_at hfa hft]
    congr 1
    exact ih (hdisj.subset (by intro x hx; exact Finset.mem_insert_of_mem hx))
      (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))

/-- The cumulative count `|{γ ∈ ℰ_k^D : |γ| ≤ 4 * t}|` is the sum of exact-length counts over
`1 ≤ j ≤ t`. -/
theorem ncard_excursionClassLeLength_eq_sum (D k t : ℕ) :
    (excursionClassLeLength D k t).ncard =
      ∑ j ∈ Finset.Icc 1 t, (excursionClassOfLength D k j).ncard := by
  rw [excursionClassLeLength_eq_biUnion]
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 t : Set ℕ) (excursionClassOfLength D k) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro γ hi hj
    rw [mem_excursionClassOfLength_iff] at hi hj
    omega
  exact ncard_biUnion_finset_disjoint (Finset.Icc 1 t) (excursionClassOfLength D k) hdisj
    fun j _ ↦ finite_excursionClassOfLength D k j

/-- Introduction remark: cumulative growth rate for `|{γ ∈ ℰ_{2n}^1 : |γ| ≤ 4 * t}|`. -/
theorem tendsto_excursionClassLeLength_depth_one (n : ℕ) :
    Tendsto
      (fun t : ℕ ↦ ((excursionClassLeLength 1 (2 * n) t).ncard : ℝ) / (t : ℝ) ^ (2 * n + 1))
      atTop (nhds (1 / ((2 * n + 1).factorial : ℝ))) := by
  refine (tendsto_sum_card_excursionComposition_depth_one n).congr fun t ↦ ?_
  rw [ncard_excursionClassLeLength_eq_sum, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [ncard_excursionClassOfLength (Finset.mem_Icc.mp hj).1 n 1]

/-- Introduction remark: cumulative growth rate for `|{γ ∈ ℰ_2^D : |γ| ≤ 4 * t}|` (`2 ≤ D`). -/
theorem tendsto_excursionClassLeLength_two {D : ℕ} (hD : 2 ≤ D) :
    Tendsto
      (fun t : ℕ ↦ ((excursionClassLeLength D 2 t).ncard : ℝ) / ((t : ℝ) * (alphaD D) ^ t))
      atTop (nhds (((coeffD D) ^ 2 / ((alphaD D) ^ D * (alphaD D - 1))) *
        (alphaD D / (alphaD D - 1)))) := by
  rw [← excursionAsymptoticConst_def]
  refine (tendsto_sum_card_excursionComposition_one hD).congr fun t ↦ ?_
  rw [ncard_excursionClassLeLength_eq_sum, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simpa using congrArg (Nat.cast (R := ℝ))
    (ncard_excursionClassOfLength (Finset.mem_Icc.mp hj).1 1 D).symm

/-! ### Section 5: Intended-Domain Non-Vacuity Witnesses and Table 1 Check -/

/-- For every `1 ≤ D`, the constant all-`true` signed tuple of length `D + 1` yields a concrete
reciprocal geodesic in `ℰ_2^D` of word length `4 * (D + 1)`. -/
theorem nonempty_excursionClassOfLength_two {D : ℕ} (hD : 1 ≤ D) :
    (excursionClassOfLength D 2 (D + 1)).Nonempty := by
  have hcard : (excursionClassOfLength D 2 (D + 1)).ncard = 1 := by
    rw [ncard_excursionClassOfLength_two_eq_sum (D + 1) hD]
    simp [Combinatorics.card_boundedComposition]
  exact Set.nonempty_of_ncard_ne_zero (by omega)

/-- For every `n : ℕ`, there exists a concrete reciprocal geodesic in `ℰ_{2n}^1` of word length
`4 * (2 * n + 1)`. -/
theorem nonempty_excursionClassOfLength_depth_one (n : ℕ) :
    (excursionClassOfLength 1 (2 * n) (2 * n + 1)).Nonempty := by
  have hcard : (excursionClassOfLength 1 (2 * n) (2 * n + 1)).ncard = 2 * n + 1 := by
    rw [ncard_excursionClassOfLength_depth_one (by omega) n, Nat.choose_succ_self_right]
  exact Set.nonempty_of_ncard_ne_zero (by omega)

/-- Verification of the Table 1 superscript discrepancy: for `t = 2, n = 1, D = 1`, `C_2^{2, 1}`
is empty whereas `|{γ ∈ ℰ_2^1 : |γ| = 8}| = |C_2^{1, 1}| = 1`. -/
theorem table1_row3_counterexample :
    Fintype.card (ExcursionComposition 2 2 1) = 0 ∧
      (excursionClassOfLength 1 2 2).ncard = 1 := by
  refine ⟨?_, ?_⟩
  · rw [card_excursionComposition_depth_one]; decide
  · simpa using ncard_excursionClassOfLength_depth_one (t := 2) (by omega) 1

/-- Verification of the Table 1 superscript discrepancy: for `t = 3, D = 2`, `C_3^{2, 2}` is empty
whereas `|{γ ∈ ℰ_2^2 : |γ| = 12}| = |C_3^{1, 2}| = 1`. -/
theorem table1_row4_counterexample :
    Fintype.card (ExcursionComposition 3 2 2) = 0 ∧
      (excursionClassOfLength 2 2 3).ncard = 1 := by
  refine ⟨?_, ?_⟩
  · rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨c, hc⟩ ↦ ?_⟩
    rw [isExcursionComposition_iff] at hc
    have hsum_le : ((c.blocks.filter (fun r ↦ decide (2 < r))).sum) ≤ c.blocks.sum :=
      List.Sublist.sum_le_sum (List.filter_sublist) (fun _ _ ↦ Nat.zero_le _)
    have hsum_ge : 3 * (c.blocks.filter (fun r ↦ decide (2 < r))).length ≤
        (c.blocks.filter (fun r ↦ decide (2 < r))).sum := by
      have h : ∀ l : List ℕ, (∀ r ∈ l, 3 ≤ r) → 3 * l.length ≤ l.sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.length_cons, List.sum_cons]
          have ha := hl a List.mem_cons_self
          have htl := ih (fun r hr ↦ hl r (List.mem_cons_of_mem _ hr))
          omega
      exact h _ (fun r hr ↦ by
        have := (List.mem_filter.mp hr).2
        simp only [decide_eq_true_eq] at this
        omega)
    have hblocks_sum := c.blocks_sum
    omega
  · rw [ncard_excursionClassOfLength_two_eq_sum 3 (by omega)]
    simp [Combinatorics.card_boundedComposition]

end Papers.arxiv_2402_10437
