module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianhang Lu, "Note about network
   decomposition by maximum flow", arXiv:2410.15718, https://arxiv.org/abs/2410.15718. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15718.MinCutStructure
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Finset.Sort

/-!
# Potential Functions, Fractional Minimum Cuts, and Optimal Dual Solutions

This module formalizes Section 5 of Tianhang Lu, "Note about network decomposition by maximum
flow" (`arXiv:2410.15718v1`):

* **Potential functions (`IsPotentialFunction`, `potentialFunctions`)**: Vertex potentials
  `π : V → K` taking values in `[0, 1]` with `π s = 1`, `π t = 0`, `π u ≥ π v` on essential edges
  `A`, `π u = π v` on dummy I edges `C`, and `π u ≤ π v` on dummy II edges `R`. (As shown in
  `not_isMinStCut_of_weakPotential_witness`, requiring `π u = π v` on `C` rather than only
  `π u ≤ π v` on `E \ A` is essential for Lemma 5.2, Lemma 5.3, Corollary 5.5, and Lemma 5.6 to
  hold in full generality; see `README.md#formalization-notes`.)
* **Lemma 5.2**: A vertex set `S` is a minimum `s`–`t` cut side if and
  only if its indicator `setIndicator S` is a potential function
  (`isMinStCut_iff_isPotentialFunction_setIndicator`).
* **Lemma 5.3 (lines 503–505)**: The convex hull `convexHull K (minCutIndicatorVectors cap s t)`
  of indicator vectors of minimum `s`–`t` cuts equals the image `{essentialPotentialDiff π |
  π ∈ Π}` (`convexHull_minCutIndicatorVectors_eq_image`).
* **Lemma 5.4 (lines 544–552)**: Characterization of `A`, `C`, and `R` via potential differences:
  - `A = {e ∈ E | ∃ π ∈ Π, 0 < potentialDiff π e}` (`essentialEdges_eq_exists_potentialDiff_pos`)
  - `C = {e ∈ E | ∀ π ∈ Π, potentialDiff π e = 0}` (`dummyIEdges_eq_forall_potentialDiff_eq_zero`)
  - `R = {e ∈ E | ∃ π ∈ Π, potentialDiff π e < 0}` (`dummyIIEdges_eq_exists_potentialDiff_neg`)
* **Corollary 5.5 (lines 560–562)**: Every potential function `π ∈ Π` is constant on each
  component `B ∈ maxFlowSCCFamily` (`eq_on_mem_maxFlowSCCFamily_of_isPotentialFunction`).
* **Lemma 5.6 (lines 566–568)**: `(y, π)` is an optimal solution of the rewritten dual linear
  program `(LP:re-min-cut)` if and only if `π ∈ Π` and `y = essentialPotentialDiff π`
  (`isMinCutDualOptimal_iff_isPotentialFunction_and_eq`).

## Main declarations

* `Papers.arxiv_2410_15718.IsPotentialFunction`, `Papers.arxiv_2410_15718.potentialFunctions`
* `Papers.arxiv_2410_15718.setIndicator`, `Papers.arxiv_2410_15718.cutIndicatorVector`,
  `Papers.arxiv_2410_15718.minCutIndicatorVectors`
* `Papers.arxiv_2410_15718.potentialDiff`, `Papers.arxiv_2410_15718.essentialPotentialDiff`
* `Papers.arxiv_2410_15718.isMinStCut_iff_isPotentialFunction_setIndicator`
* `Papers.arxiv_2410_15718.convexHull_minCutIndicatorVectors_eq_image`
* `Papers.arxiv_2410_15718.essentialEdges_eq_exists_potentialDiff_pos`
* `Papers.arxiv_2410_15718.dummyIEdges_eq_forall_potentialDiff_eq_zero`
* `Papers.arxiv_2410_15718.dummyIIEdges_eq_exists_potentialDiff_neg`
* `Papers.arxiv_2410_15718.eq_on_mem_maxFlowSCCFamily_of_isPotentialFunction`
* `Papers.arxiv_2410_15718.isMinCutDualOptimal_iff_isPotentialFunction_and_eq`
* `Papers.arxiv_2410_15718.not_isMinStCut_of_weakPotential_witness`

## Source correspondence

Tianhang Lu, "Note about network decomposition by maximum flow", `arXiv:2410.15718v1`:
* Potential function definition (lines 446–457): `IsPotentialFunction`, `potentialFunctions`.
* Lemma `\ref{Lem:cut-pot}` (lines 461–464): `isMinStCut_iff_isPotentialFunction_setIndicator`.
* Lemma 5.3 (lines 503–505): `convexHull_minCutIndicatorVectors_eq_image`.
* Lemma 5.4 (lines 544–552): `essentialEdges_eq_exists_potentialDiff_pos`,
  `dummyIEdges_eq_forall_potentialDiff_eq_zero`, `dummyIIEdges_eq_exists_potentialDiff_neg`.
* Corollary 5.5 (lines 560–562): `eq_on_mem_maxFlowSCCFamily_of_isPotentialFunction`.
* Lemma 5.6 (lines 566–568): `isMinCutDualOptimal_iff_isPotentialFunction_and_eq`.

## Formalization Notes

* In Definition 5.1 (line 453), the source requires `π(u) ≤ π(v)` for `(u, v) ∈ E \ A = C ∪ R`
  rather than `π(u) = π(v)` for `(u, v) ∈ C` and `π(u) ≤ π(v)` for `(u, v) ∈ R` (which the
  source itself invokes in line 578 of Lemma 5.6). Without `π(u) = π(v)` on `C`, `χ({0, 2})` in
  the 5-vertex network of `not_isMinStCut_of_weakPotential_witness` satisfies `π(u) ≤ π(v)` on all
  of `E \ A` yet `{0, 2}` is not a minimum cut and `(diff*(χ({0, 2})), χ({0, 2}))` is not optimal
  for `(LP:re-min-cut)`.
-/

@[expose] public section

namespace Papers.arxiv_2410_15718

open Finset TauCeti

universe u v w

/-! ### Potential Functions and Lemma 5.2 -/

section PotentialDefs

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [Fintype V] [∀ u v, Fintype (Q u v)]

section Predicates

variable [AddCommGroup K] [One K] [LinearOrder K]

/-- A function `π : V → K` is a *potential function* on `(Q, cap, s, t)` if `0 ≤ π v ≤ 1` for
all `v`, `π s = 1`, `π t = 0`, `π v ≤ π u` on essential edges `A`, `π u = π v` on dummy I edges
`C`, and `π u ≤ π v` on dummy II edges `R`. -/
def IsPotentialFunction (cap : Assignment Q K) (s t : V) (π : V → K) : Prop :=
  (∀ v : V, 0 ≤ π v ∧ π v ≤ 1) ∧
  π s = 1 ∧
  π t = 0 ∧
  (∀ ⦃u v : V⦄ (e : Q u v), IsEssentialEdge cap s t e → π v ≤ π u) ∧
  (∀ ⦃u v : V⦄ (e : Q u v), IsDummyIEdge cap s t e → π u = π v) ∧
  (∀ ⦃u v : V⦄ (e : Q u v), IsDummyIIEdge cap s t e → π u ≤ π v)

/-- The set `Π` of all potential functions on `(Q, cap, s, t)`. -/
def potentialFunctions (cap : Assignment Q K) (s t : V) : Set (V → K) :=
  {π | IsPotentialFunction cap s t π}

theorem mem_potentialFunctions_iff {cap : Assignment Q K} {s t : V} {π : V → K} :
    π ∈ potentialFunctions cap s t ↔ IsPotentialFunction cap s t π := Iff.rfl

/-- Indicator function `χ(S) : V → K` of a finite vertex set `S`. -/
def setIndicator [DecidableEq V] (S : Finset V) : V → K :=
  fun v ↦ if v ∈ S then 1 else 0

/-- Indicator vector `χ(δ⁺(S)) : NetworkEdge Q → K` of the cut `δ⁺(S)`. -/
def cutIndicatorVector [DecidableEq V] (S : Finset V) : NetworkEdge Q → K :=
  fun e ↦ if e.1 ∈ S ∧ e.2.1 ∉ S then 1 else 0

/-- The set `{χ(δ⁺(S)) | δ⁺(S) ∈ 𝒞}` of indicator vectors of all minimum `s`–`t` cuts. -/
def minCutIndicatorVectors [DecidableEq V] (cap : Assignment Q K) (s t : V) :
    Set (NetworkEdge Q → K) :=
  cutIndicatorVector '' minStCutSides cap s t

/-- The potential difference `diff(π, e) = π(u) - π(v)` of an edge `e = (u, v)`. -/
def potentialDiff (π : V → K) (e : NetworkEdge Q) : K :=
  π e.1 - π e.2.1

/-- The restricted potential difference `diff*(π)` equal to `diff(π, e)` on `A` and `0` on
`E \ A`. -/
noncomputable def essentialPotentialDiff (cap : Assignment Q K) (s t : V) (π : V → K) :
    NetworkEdge Q → K := by
  classical
  exact fun e ↦ if IsEssentialEdge cap s t e.2.2 then potentialDiff π e else 0

omit [One K] in
theorem essentialPotentialDiff_apply_of_isEssentialEdge
    {cap : Assignment Q K} {s t : V} (π : V → K) {e : NetworkEdge Q}
    (hA : IsEssentialEdge cap s t e.2.2) :
    essentialPotentialDiff cap s t π e = potentialDiff π e := by
  dsimp [essentialPotentialDiff]
  split_ifs
  rfl

omit [One K] in
theorem essentialPotentialDiff_apply_of_not_isEssentialEdge
    {cap : Assignment Q K} {s t : V} (π : V → K) {e : NetworkEdge Q}
    (hnotA : ¬ IsEssentialEdge cap s t e.2.2) :
    essentialPotentialDiff cap s t π e = 0 := by
  dsimp [essentialPotentialDiff]
  split_ifs
  rfl

/-- The restricted potential difference `diff*(π)` viewed as an `Assignment Q K`. -/
noncomputable def essentialPotentialDiffAssignment (cap : Assignment Q K) (s t : V) (π : V → K) :
    Assignment Q K :=
  fun u v e ↦ essentialPotentialDiff cap s t π ⟨u, v, e⟩

omit [One K] in
@[simp]
theorem essentialPotentialDiffAssignment_apply
    {cap : Assignment Q K} {s t : V} (π : V → K) {u v : V} (e : Q u v) :
    essentialPotentialDiffAssignment cap s t π e = essentialPotentialDiff cap s t π ⟨u, v, e⟩ := rfl

end Predicates

section CutPot

variable [DecidableEq V] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Lemma 5.2.** Under positive capacities and `s ≠ t`, `S` is a minimum
`s`–`t` cut side if and only if its indicator `setIndicator S` is a potential function. -/
theorem isMinStCut_iff_isPotentialFunction_setIndicator
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) {s t : V} (hst : s ≠ t)
    (S : Finset V) :
    IsMinStCut cap s t S ↔ IsPotentialFunction cap s t (setIndicator S) := by
  have hcap0 : 0 ≤ cap := fun _ _ e' ↦ (hcap e').le
  rw [isMinStCut_iff_nonEssential_and_nonDummyII_closed hcap hst S]
  constructor
  · rintro ⟨hs, ht, hfwd, hbwd⟩
    refine ⟨fun v ↦ by dsimp [setIndicator]; split_ifs <;> norm_num,
      by rw [setIndicator, ite_eq_left hs],
      by rw [setIndicator, ite_eq_right ht],
      fun u v e hA ↦ ?_, fun u v e hC ↦ ?_, fun u v e hR ↦ ?_⟩
    · by_cases hv : v ∈ S
      · have hu : u ∈ S := hbwd e hv (IsEssentialEdge.not_isDummyIIEdge hcap0 (hcap e) hA)
        rw [setIndicator, setIndicator, ite_eq_left hv, ite_eq_left hu]
      · rw [setIndicator, setIndicator, ite_eq_right hv]
        split_ifs <;> norm_num
    · have h1 : u ∈ S → v ∈ S := fun hu ↦ hfwd e hu fun hA ↦ hA.not_isDummyIEdge hC
      have h2 : v ∈ S → u ∈ S := fun hv ↦ hbwd e hv (IsDummyIEdge.not_isDummyIIEdge hC)
      by_cases hu : u ∈ S
      · rw [setIndicator, setIndicator, ite_eq_left hu, ite_eq_left (h1 hu)]
      · rw [setIndicator, setIndicator, ite_eq_right hu, ite_eq_right fun hv ↦ hu (h2 hv)]
    · by_cases hu : u ∈ S
      · have hnotA : ¬ IsEssentialEdge cap s t e :=
          fun hA ↦ IsEssentialEdge.not_isDummyIIEdge hcap0 (hcap e) hA hR
        rw [setIndicator, setIndicator, ite_eq_left hu, ite_eq_left (hfwd e hu hnotA)]
      · rw [setIndicator, setIndicator, ite_eq_right hu]
        split_ifs <;> norm_num
  · rintro ⟨_, hs1, ht0, hA, hC, hR⟩
    have hs : s ∈ S := by
      by_contra hns
      rw [setIndicator, ite_eq_right hns] at hs1
      exact zero_ne_one hs1
    have ht : t ∉ S := by
      intro hts
      rw [setIndicator, ite_eq_left hts] at ht0
      exact one_ne_zero ht0
    refine ⟨hs, ht, fun u v e hu hnotA ↦ ?_, fun u v e hu hnotR ↦ ?_⟩
    · rcases (isDummyEdge_iff_isDummyIEdge_or_isDummyIIEdge hcap0 (hcap e)).1 hnotA with hC' | hR'
      · have heq := hC e hC'
        rw [setIndicator, setIndicator, ite_eq_left hu] at heq
        by_contra hnv
        rw [ite_eq_right hnv] at heq
        exact zero_ne_one heq.symm
      · have hle := hR e hR'
        rw [setIndicator, setIndicator, ite_eq_left hu] at hle
        by_contra hnv
        rw [ite_eq_right hnv] at hle
        exact not_le_of_gt zero_lt_one hle
    · rcases isEssentialEdge_or_isDummyIEdge_or_isDummyIIEdge hcap0 s t e with hA' | hC' | hR'
      · have hle := hA e hA'
        rw [setIndicator, setIndicator, ite_eq_left hu] at hle
        by_contra hnv
        rw [ite_eq_right hnv] at hle
        exact not_le_of_gt zero_lt_one hle
      · have heq := hC e hC'
        rw [setIndicator, setIndicator, ite_eq_left hu] at heq
        by_contra hnv
        rw [ite_eq_right hnv] at heq
        exact zero_ne_one heq
      · exact (hnotR hR').elim

/-- On a minimum `s`–`t` cut `S`, `essentialPotentialDiff (setIndicator S)` equals
`cutIndicatorVector S`. -/
theorem essentialPotentialDiff_setIndicator_eq_cutIndicatorVector
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) {s t : V} (hst : s ≠ t)
    {S : Finset V} (hS : IsMinStCut cap s t S) :
    essentialPotentialDiff cap s t (setIndicator S) = cutIndicatorVector S := by
  ext e
  by_cases hA : IsEssentialEdge cap s t e.2.2
  · rw [essentialPotentialDiff_apply_of_isEssentialEdge _ hA, potentialDiff, setIndicator,
      setIndicator, cutIndicatorVector]
    by_cases hu : e.1 ∈ S
    · by_cases hv : e.2.1 ∈ S
      · rw [ite_eq_left hu, ite_eq_left hv, ite_eq_right (fun h ↦ h.2 hv), sub_self]
      · rw [ite_eq_left hu, ite_eq_right hv, ite_eq_left ⟨hu, hv⟩, sub_zero]
    · by_cases hv : e.2.1 ∈ S
      · exact absurd ((isMinStCut_implies_essentialEdges_closed hcap hst hS).2.2.2 e.2.2 hv hA) hu
      · rw [ite_eq_right hu, ite_eq_right hv, ite_eq_right (fun h ↦ hu h.1), sub_self]
  · rw [essentialPotentialDiff_apply_of_not_isEssentialEdge _ hA, cutIndicatorVector]
    by_cases hu : e.1 ∈ S
    · by_cases hv : e.2.1 ∈ S
      · rw [ite_eq_right (fun h ↦ h.2 hv)]
      · exact absurd ((isMinStCut_implies_essentialEdges_closed hcap hst hS).2.2.1 e.2.2 hu hA) hv
    · rw [ite_eq_right (fun h ↦ hu h.1)]

end CutPot

end PotentialDefs

/-! ### Lemma 5.3: Convex Hull of Minimum Cuts and Potential Differences -/

section ConvexHullCorrespondence

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [Fintype V] [∀ u v, Fintype (Q u v)]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem isPotentialFunction_convex (cap : Assignment Q K) (s t : V) :
    Convex K (potentialFunctions cap s t) := by
  intro π₁ hπ₁ π₂ hπ₂ a b ha hb hab
  refine ⟨fun v ↦ ⟨add_nonneg (mul_nonneg ha (hπ₁.1 v).1) (mul_nonneg hb (hπ₂.1 v).1), ?_⟩,
    ?_, ?_, fun u v e hA ↦ ?_, fun u v e hC ↦ ?_, fun u v e hR ↦ ?_⟩
  · calc a * π₁ v + b * π₂ v ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hπ₁.1 v).2 ha)
            (mul_le_mul_of_nonneg_left (hπ₂.1 v).2 hb)
      _ = 1 := by linarith
  · simp [hπ₁.2.1, hπ₂.2.1, hab]
  · simp [hπ₁.2.2.1, hπ₂.2.2.1]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hπ₁.2.2.2.1 e hA) ha)
      (mul_le_mul_of_nonneg_left (hπ₂.2.2.2.1 e hA) hb)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hπ₁.2.2.2.2.1 e hC, hπ₂.2.2.2.2.1 e hC]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hπ₁.2.2.2.2.2 e hR) ha)
      (mul_le_mul_of_nonneg_left (hπ₂.2.2.2.2.2 e hR) hb)

private noncomputable def essentialPotentialDiffLinearMap (cap : Assignment Q K) (s t : V) :
    (V → K) →ₗ[K] (NetworkEdge Q → K) where
  toFun := essentialPotentialDiff cap s t
  map_add' π₁ π₂ := by
    ext e
    simp only [Pi.add_apply]
    by_cases hA : IsEssentialEdge cap s t e.2.2
    · rw [essentialPotentialDiff_apply_of_isEssentialEdge _ hA,
        essentialPotentialDiff_apply_of_isEssentialEdge _ hA,
        essentialPotentialDiff_apply_of_isEssentialEdge _ hA,
        potentialDiff, potentialDiff, potentialDiff]
      simp only [Pi.add_apply]
      ring
    · rw [essentialPotentialDiff_apply_of_not_isEssentialEdge _ hA,
        essentialPotentialDiff_apply_of_not_isEssentialEdge _ hA,
        essentialPotentialDiff_apply_of_not_isEssentialEdge _ hA, add_zero]
  map_smul' c π := by
    ext e
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    by_cases hA : IsEssentialEdge cap s t e.2.2
    · rw [essentialPotentialDiff_apply_of_isEssentialEdge _ hA,
        essentialPotentialDiff_apply_of_isEssentialEdge _ hA, potentialDiff, potentialDiff]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · rw [essentialPotentialDiff_apply_of_not_isEssentialEdge _ hA,
        essentialPotentialDiff_apply_of_not_isEssentialEdge _ hA, mul_zero]

private theorem isPotentialFunction_superlevel [DecidableEq V]
    {cap : Assignment Q K} {s t : V} {π : V → K} (hπ : IsPotentialFunction cap s t π)
    {θ : K} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    IsPotentialFunction cap s t (setIndicator (Finset.univ.filter fun v ↦ θ ≤ π v)) := by
  let S : Finset V := Finset.univ.filter fun v ↦ θ ≤ π v
  have hsS : s ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ s, hπ.2.1 ▸ hθ1⟩
  have htS : t ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hπ.2.2.1]
    exact not_le.2 hθ0
  refine ⟨fun v ↦ by dsimp [setIndicator]; split_ifs <;> norm_num,
    by rw [setIndicator, ite_eq_left hsS],
    by rw [setIndicator, ite_eq_right htS],
    fun u v e hA ↦ ?_, fun u v e hC ↦ ?_, fun u v e hR ↦ ?_⟩
  · by_cases hv : v ∈ S
    · have hu : u ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ u,
        ((Finset.mem_filter.1 hv).2).trans (hπ.2.2.2.1 e hA)⟩
      rw [setIndicator, setIndicator, ite_eq_left hv, ite_eq_left hu]
    · rw [setIndicator, setIndicator, ite_eq_right hv]
      split_ifs <;> norm_num
  · have hiff : u ∈ S ↔ v ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hπ.2.2.2.2.1 e hC]
    by_cases hu : u ∈ S
    · have hv : v ∈ S := hiff.1 hu
      rw [setIndicator, setIndicator, ite_eq_left hu, ite_eq_left hv]
    · have hv : v ∉ S := fun hv ↦ hu (hiff.2 hv)
      rw [setIndicator, setIndicator, ite_eq_right hu, ite_eq_right hv]
  · by_cases hu : u ∈ S
    · have hv : v ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ v,
        ((Finset.mem_filter.1 hu).2).trans (hπ.2.2.2.2.2 e hR)⟩
      rw [setIndicator, setIndicator, ite_eq_left hu, ite_eq_left hv]
    · rw [setIndicator, setIndicator, ite_eq_right hu]
      split_ifs <;> norm_num

/-- **Lemma 5.3 (lines 503–505).** Under positive capacities and `s ≠ t`, the convex hull of
the indicator vectors of all minimum `s`–`t` cuts equals the image of the potential function
polytope `Π` under `essentialPotentialDiff`. -/
theorem convexHull_minCutIndicatorVectors_eq_image [DecidableEq V]
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) {s t : V} (hst : s ≠ t) :
    convexHull K (minCutIndicatorVectors cap s t) =
      essentialPotentialDiff cap s t '' potentialFunctions cap s t := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ((isPotentialFunction_convex cap s t).linear_image
      (essentialPotentialDiffLinearMap cap s t))
    rintro _ ⟨S, hS, rfl⟩
    refine ⟨setIndicator S, (isMinStCut_iff_isPotentialFunction_setIndicator hcap hst S).1 hS, ?_⟩
    exact essentialPotentialDiff_setIndicator_eq_cutIndicatorVector hcap hst hS
  · rintro _ ⟨π, hπ, rfl⟩
    let vals : Finset K := Finset.univ.image π
    have hmem_vals : ∀ v : V, π v ∈ vals := fun v ↦
      Finset.mem_image_of_mem π (Finset.mem_univ v)
    have ht_mem : (0 : K) ∈ vals := hπ.2.2.1 ▸ hmem_vals t
    have hs_mem : (1 : K) ∈ vals := hπ.2.1 ▸ hmem_vals s
    have hcard_ge : 2 ≤ vals.card := by
      have hsub : ({0, 1} : Finset K) ⊆ vals := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx1
        · exact ht_mem
        · rw [Finset.mem_singleton.1 hx1]; exact hs_mem
      have h01 : ({0, 1} : Finset K).card = 2 := Finset.card_pair zero_ne_one
      exact h01 ▸ Finset.card_le_card hsub
    let e : Fin vals.card ≃o vals := vals.orderIsoOfFin rfl
    let m : ℕ := vals.card - 1
    have hm : m + 1 = vals.card := Nat.sub_add_cancel (by omega)
    let θ : Fin (m + 1) → K := fun i ↦ (e (i.cast hm)).1
    have hθ_strict : StrictMono θ := fun i j hij ↦
      e.strictMono (Fin.lt_def.2 hij)
    have h0_eq : θ 0 = 0 := by
      have hle0 : θ 0 ≤ 0 := by
        have h_idx : (0 : Fin (m + 1)).cast hm ≤ e.symm ⟨0, ht_mem⟩ :=
          Fin.le_def.2 (Nat.zero_le _)
        have h_val := e.monotone h_idx
        rw [e.apply_symm_apply] at h_val
        exact Subtype.coe_le_coe.2 h_val
      have hge0 : 0 ≤ θ 0 := by
        obtain ⟨v, _, hv⟩ := Finset.mem_image.1 (e ((0 : Fin (m + 1)).cast hm)).2
        change 0 ≤ (e ((0 : Fin (m + 1)).cast hm)).1
        rw [← hv]
        exact (hπ.1 v).1
      exact le_antisymm hle0 hge0
    have hlast_eq : θ (Fin.last m) = 1 := by
      have hge1 : 1 ≤ θ (Fin.last m) := by
        have h_idx : e.symm ⟨1, hs_mem⟩ ≤ (Fin.last m).cast hm :=
          Fin.le_def.2 (by dsimp; omega)
        have h_val := e.monotone h_idx
        rw [e.apply_symm_apply] at h_val
        exact Subtype.coe_le_coe.2 h_val
      have hle1 : θ (Fin.last m) ≤ 1 := by
        obtain ⟨v, _, hv⟩ := Finset.mem_image.1 (e ((Fin.last m).cast hm)).2
        change (e ((Fin.last m).cast hm)).1 ≤ 1
        rw [← hv]
        exact (hπ.1 v).2
      exact le_antisymm hle1 hge1
    let w : Fin m → K := fun k ↦ θ k.succ - θ k.castSucc
    let S : Fin m → Finset V := fun k ↦ Finset.univ.filter fun v ↦ θ k.succ ≤ π v
    have hw_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin m)), 0 ≤ w k := fun k _ ↦
      sub_nonneg.2 (hθ_strict k.castSucc_lt_succ).le
    have hsum_idx : ∀ idx (hidx : idx ≤ m),
        (∑ k : Fin m, if k.1 < idx then θ k.succ - θ k.castSucc else 0) =
          θ ⟨idx, Nat.lt_succ_of_le hidx⟩ - θ 0 := by
      intro idx
      induction idx with
      | zero =>
        intro _
        simp
      | succ r ih =>
        intro hr
        let k₀ : Fin m := ⟨r, by omega⟩
        have hpoint : ∀ k : Fin m,
            (if k.1 < r + 1 then θ k.succ - θ k.castSucc else 0) =
              (if k.1 < r then θ k.succ - θ k.castSucc else 0) +
              if k = k₀ then θ k.succ - θ k.castSucc else 0 := by
          intro k
          by_cases hkr : k.1 < r
          · have h1 : k.1 < r + 1 := by omega
            have hne : k ≠ k₀ := fun h ↦ by
              have := congrArg Fin.val h
              dsimp [k₀] at this
              omega
            simp [hkr, h1, hne]
          · by_cases heq : k = k₀
            · subst heq
              simp [k₀]
            · have hval : k.1 ≠ r := fun h ↦ heq (Fin.ext h)
              have hnot1 : ¬ k.1 < r + 1 := by omega
              simp [hkr, hnot1, heq]
        simp_rw [hpoint, Finset.sum_add_distrib, ih (by omega), Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        have hsucc : k₀.succ = ⟨r + 1, Nat.lt_succ_of_le hr⟩ := rfl
        have hcast : k₀.castSucc = ⟨r, Nat.lt_succ_of_le (by omega)⟩ := rfl
        rw [hsucc, hcast]
        ring
    have hw_sum : ∑ k : Fin m, w k = 1 := by
      have hall : ∀ k : Fin m,
          w k = if k.1 < m then θ k.succ - θ k.castSucc else 0 := fun k ↦ by
        simp [w, k.2]
      simp_rw [hall]
      rw [hsum_idx m le_rfl]
      change θ (Fin.last m) - θ 0 = 1
      rw [hlast_eq, h0_eq, sub_zero]
    have hS_min : ∀ k ∈ (Finset.univ : Finset (Fin m)),
        cutIndicatorVector (S k) ∈ minCutIndicatorVectors cap s t := by
      intro k _
      have hθk_pos : 0 < θ k.succ := h0_eq ▸ hθ_strict (Fin.succ_pos k)
      have hθk_le1 : θ k.succ ≤ 1 := hlast_eq ▸ hθ_strict.monotone (Fin.le_last _)
      have hSk_min : IsMinStCut cap s t (S k) :=
        (isMinStCut_iff_isPotentialFunction_setIndicator hcap hst (S k)).2
          (isPotentialFunction_superlevel hπ hθk_pos hθk_le1)
      exact ⟨S k, hSk_min, rfl⟩
    have hπ_eq : π = ∑ k : Fin m, w k • setIndicator (S k) := by
      ext v
      let idx_raw : Fin vals.card := e.symm ⟨π v, hmem_vals v⟩
      let j : Fin (m + 1) := idx_raw.cast hm.symm
      have hvj : π v = θ j := by
        have h_apply : e idx_raw = ⟨π v, hmem_vals v⟩ := e.apply_symm_apply _
        exact (congrArg Subtype.val h_apply).symm
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, setIndicator, S,
        Finset.mem_filter, Finset.mem_univ, true_and, hvj]
      have hsplit : ∀ k : Fin m,
          w k * (if θ k.succ ≤ θ j then (1 : K) else 0) =
            if k.1 < j.1 then θ k.succ - θ k.castSucc else 0 := by
        intro k
        by_cases hkj : k.1 < j.1
        · have hle : θ k.succ ≤ θ j := hθ_strict.monotone (Nat.succ_le_of_lt hkj)
          simp [w, hkj, hle]
        · have hgt : θ j < θ k.succ := hθ_strict (Nat.lt_succ_of_le (not_lt.1 hkj))
          simp [w, hkj, not_le.2 hgt]
      simp_rw [hsplit]
      rw [hsum_idx j.1 (Nat.le_of_lt_succ j.2), h0_eq, sub_zero]
    have hdiff_eq : essentialPotentialDiff cap s t π =
        ∑ k : Fin m, w k • cutIndicatorVector (S k) := by
      calc essentialPotentialDiff cap s t π
          = essentialPotentialDiffLinearMap cap s t (∑ k : Fin m, w k • setIndicator (S k)) :=
              congrArg (essentialPotentialDiffLinearMap cap s t) hπ_eq
        _ = ∑ k : Fin m, w k • essentialPotentialDiffLinearMap cap s t (setIndicator (S k)) := by
              rw [map_sum]
              simp_rw [map_smul]
        _ = ∑ k : Fin m, w k • cutIndicatorVector (S k) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hθk_pos : 0 < θ k.succ := h0_eq ▸ hθ_strict (Fin.succ_pos k)
              have hθk_le1 : θ k.succ ≤ 1 := hlast_eq ▸ hθ_strict.monotone (Fin.le_last _)
              have hSk_min : IsMinStCut cap s t (S k) :=
                (isMinStCut_iff_isPotentialFunction_setIndicator hcap hst (S k)).2
                  (isPotentialFunction_superlevel hπ hθk_pos hθk_le1)
              dsimp [essentialPotentialDiffLinearMap]
              rw [essentialPotentialDiff_setIndicator_eq_cutIndicatorVector hcap hst hSk_min]
    rw [hdiff_eq]
    exact (convex_convexHull K (minCutIndicatorVectors cap s t)).sum_mem hw_nonneg hw_sum
      fun k _ ↦ subset_convexHull K _ (hS_min k (Finset.mem_univ k))

end ConvexHullCorrespondence

/-! ### Lemma 5.4, Corollary 5.5, and Lemma 5.6 -/

section PotentialEdgeCharacterization

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [Fintype V] [∀ u v, Fintype (Q u v)]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Lemma 5.4(1) (line 548).** Under positive capacities and `s ≠ t`, an edge `e` is essential if
and only if `0 < potentialDiff π e` for some potential function `π ∈ Π`. -/
theorem essentialEdges_eq_exists_potentialDiff_pos
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) {s t : V} (hst : s ≠ t) :
    essentialEdges cap s t =
      {e : NetworkEdge Q | ∃ π ∈ potentialFunctions cap s t, 0 < potentialDiff π e} := by
  classical
  have hcap0 : 0 ≤ cap := fun _ _ e' ↦ (hcap e').le
  ext ⟨u, v, e⟩
  simp only [mem_essentialEdges_iff, Set.mem_ofPred_eq, mem_potentialFunctions_iff, potentialDiff]
  constructor
  · intro hA
    have he_mem : (⟨u, v, e⟩ : NetworkEdge Q) ∈ essentialEdges cap s t := hA
    rw [essentialEdges_eq_iUnion_outCutEdges hcap hst] at he_mem
    simp only [Set.mem_iUnion, mem_minStCutSides_iff, mem_outCutEdges_iff, exists_prop] at he_mem
    obtain ⟨S, hS, huS, hvS⟩ := he_mem
    refine ⟨setIndicator S,
      (isMinStCut_iff_isPotentialFunction_setIndicator hcap hst S).1 hS, ?_⟩
    simp [setIndicator, huS, hvS]
  · rintro ⟨π, hπ, hpos⟩
    rcases isEssentialEdge_or_isDummyIEdge_or_isDummyIIEdge hcap0 s t e with hA | hC | hR
    · exact hA
    · have := hπ.2.2.2.2.1 e hC
      linarith
    · have := hπ.2.2.2.2.2 e hR
      linarith

/-- **Lemma 5.4(3) (line 550).** Under positive capacities, `s ≠ t`, and the standing assumption
`DummyIILiesOnStPath`, an edge `e` is dummy II if and only if `potentialDiff π e < 0` for some
potential function `π ∈ Π`. -/
theorem dummyIIEdges_eq_exists_potentialDiff_neg
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) {s t : V} (hst : s ≠ t)
    (hpath : DummyIILiesOnStPath cap s t) :
    dummyIIEdges cap s t =
      {e : NetworkEdge Q | ∃ π ∈ potentialFunctions cap s t, potentialDiff π e < 0} := by
  classical
  have hcap0 : 0 ≤ cap := fun _ _ e' ↦ (hcap e').le
  ext ⟨u, v, e⟩
  simp only [mem_dummyIIEdges_iff, Set.mem_ofPred_eq, mem_potentialFunctions_iff, potentialDiff]
  constructor
  · intro hR
    have he_mem : (⟨u, v, e⟩ : NetworkEdge Q) ∈ dummyIIEdges cap s t := hR
    rw [dummyIIEdges_eq_iUnion_inCutEdges hcap hst hpath] at he_mem
    simp only [Set.mem_iUnion, mem_minStCutSides_iff, mem_inCutEdges_iff, exists_prop] at he_mem
    obtain ⟨S, hS, huS, hvS⟩ := he_mem
    refine ⟨setIndicator S,
      (isMinStCut_iff_isPotentialFunction_setIndicator hcap hst S).1 hS, ?_⟩
    simp [setIndicator, huS, hvS]
  · rintro ⟨π, hπ, hneg⟩
    rcases isEssentialEdge_or_isDummyIEdge_or_isDummyIIEdge hcap0 s t e with hA | hC | hR
    · have := hπ.2.2.2.1 e hA
      linarith
    · have := hπ.2.2.2.2.1 e hC
      linarith
    · exact hR

/-- **Lemma 5.4(2) (line 549).** Under positive capacities, `s ≠ t`, and the standing assumption
`DummyIILiesOnStPath`, an edge `e` is dummy I if and only if `potentialDiff π e = 0` for every
potential function `π ∈ Π`. -/
theorem dummyIEdges_eq_forall_potentialDiff_eq_zero
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) {s t : V} (hst : s ≠ t)
    (hpath : DummyIILiesOnStPath cap s t) :
    dummyIEdges cap s t =
      {e : NetworkEdge Q | ∀ π ∈ potentialFunctions cap s t, potentialDiff π e = 0} := by
  have hcap0 : 0 ≤ cap := fun _ _ e' ↦ (hcap e').le
  ext ⟨u, v, e⟩
  simp only [mem_dummyIEdges_iff, Set.mem_ofPred_eq, mem_potentialFunctions_iff, potentialDiff]
  constructor
  · intro hC π hπ
    exact sub_eq_zero.2 (hπ.2.2.2.2.1 e hC)
  · intro hall
    rcases isEssentialEdge_or_isDummyIEdge_or_isDummyIIEdge hcap0 s t e with hA | hC | hR
    · have he_mem : (⟨u, v, e⟩ : NetworkEdge Q) ∈ essentialEdges cap s t := hA
      rw [essentialEdges_eq_exists_potentialDiff_pos hcap hst] at he_mem
      obtain ⟨π, hπ, hpos⟩ := he_mem
      exact absurd (hall π hπ) (ne_of_gt hpos)
    · exact hC
    · have he_mem : (⟨u, v, e⟩ : NetworkEdge Q) ∈ dummyIIEdges cap s t := hR
      rw [dummyIIEdges_eq_exists_potentialDiff_neg hcap hst hpath] at he_mem
      obtain ⟨π, hπ, hneg⟩ := he_mem
      exact absurd (hall π hπ) (ne_of_lt hneg)

/-- **Corollary 5.5 (lines 560–562).** Under positive capacities, every potential function `π ∈ Π`
is constant on each strongly connected component `B ∈ maxFlowSCCFamily`. -/
theorem eq_on_mem_maxFlowSCCFamily_of_isPotentialFunction
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) {s t : V}
    {B : Set V} (hB : B ∈ maxFlowSCCFamily cap (fun _ _ e' ↦ (hcap e').le) s t)
    {π : V → K} (hπ : IsPotentialFunction cap s t π)
    {u v : V} (hu : u ∈ B) (hv : v ∈ B) :
    π u = π v := by
  have hcap0 : 0 ≤ cap := fun _ _ e' ↦ (hcap e').le
  obtain ⟨f, hf⟩ := Flow.exists_isMaximum (s := s) (t := t) hcap0
  have hBf : B ∈ residualSCCFamily f := (mem_maxFlowSCCFamily_iff hcap0 hf).1 hB
  obtain ⟨huv, hvu⟩ := (mem_and_mem_iff_of_mem_residualSCCFamily hBf hu).1 hv
  have hstep : ∀ ⦃x y : V⦄ (a : ResidualHom Q x y),
      0 < residualCapacity 0 cap f.toFun a → π x ≤ π y := by
    intro x y a ha
    cases a with
    | inl d =>
      simp only [residualCapacity_inl, sub_pos] at ha
      have hnotA : ¬ IsEssentialEdge cap s t d := fun hA ↦ ha.ne (hA f hf)
      rcases (isDummyEdge_iff_isDummyIEdge_or_isDummyIIEdge hcap0 (hcap d)).1 hnotA with hC | hR
      · exact (hπ.2.2.2.2.1 d hC).le
      · exact hπ.2.2.2.2.2 d hR
    | inr d =>
      simp only [residualCapacity_inr] at ha
      have hnotR : ¬ IsDummyIIEdge cap s t d := fun hR ↦ ha.ne' (by simpa using hR f hf)
      rcases isEssentialEdge_or_isDummyIEdge_or_isDummyIIEdge hcap0 s t d with hA | hC | hR
      · exact hπ.2.2.2.1 d hA
      · exact (hπ.2.2.2.2.1 d hC).symm.le
      · exact (hnotR hR).elim
  have hmono : ∀ {x y : V},
      PositiveReachable (residualCapacity 0 cap f.toFun) x y → π x ≤ π y := fun {x y} hr ↦
    hr.mem_of_mem (C := {w : V | π x ≤ π w}) le_rfl fun _ _ a hxu ha ↦ le_trans hxu (hstep a ha)
  exact le_antisymm (hmono huv) (hmono hvu)

/-- **Lemma 5.6 (lines 566–568), characterization without box bounds.** Under positive capacities
and `s ≠ t`, `(y, π)` is an optimal dual solution of `(LP:re-min-cut)` if and only if `π s = 1`,
`π t = 0`, `π` satisfies the edge monotonicity/equality conditions on `(A, C, R)`, and
`y = essentialPotentialDiffAssignment cap s t π`. -/
theorem isMinCutDualOptimal_iff_unboundedPotential_and_eq
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) {s t : V} (hst : s ≠ t)
    {y : Assignment Q K} {π : V → K} :
    IsMinCutDualOptimal cap s t y π ↔
      π s = 1 ∧ π t = 0 ∧
      (∀ ⦃u v : V⦄ (e : Q u v), IsEssentialEdge cap s t e → π v ≤ π u) ∧
      (∀ ⦃u v : V⦄ (e : Q u v), IsDummyIEdge cap s t e → π u = π v) ∧
      (∀ ⦃u v : V⦄ (e : Q u v), IsDummyIIEdge cap s t e → π u ≤ π v) ∧
      y = essentialPotentialDiffAssignment cap s t π := by
  have hcap0 : 0 ≤ cap := fun _ _ e' ↦ (hcap e').le
  obtain ⟨f, hf⟩ := Flow.exists_isMaximum (s := s) (t := t) hcap0
  rw [isMinCutDualOptimal_iff_minCutDualObj_eq_val hst hf]
  constructor
  · rintro ⟨hdual, hobj⟩
    obtain ⟨hcs1, hcs2⟩ := (minCutDualObj_eq_val_iff f hdual).1 hobj
    have hA : ∀ ⦃u v : V⦄ (e : Q u v), IsEssentialEdge cap s t e → π v ≤ π u := by
      intro u v e hA
      have hpos : 0 < f.toFun e := (hA f hf).symm ▸ hcap e
      have heq : π v - π u + y e = 0 := (mul_eq_zero.1 (hcs2 e)).resolve_left hpos.ne'
      have hy_eq : y e = π u - π v := by linarith
      have hy0 : 0 ≤ y e := hdual.2.2.2 e
      linarith
    have hC : ∀ ⦃u v : V⦄ (e : Q u v), IsDummyIEdge cap s t e → π u = π v ∧ y e = 0 := by
      rintro u v e ⟨f', hf', hpos', hlt'⟩
      have hobj' : minCutDualObj cap y = f'.val :=
        hobj.trans (isMaximum_flow_val_eq hf hf')
      obtain ⟨hcs1', hcs2'⟩ := (minCutDualObj_eq_val_iff f' hdual).1 hobj'
      have hy0 : y e = 0 :=
        (mul_eq_zero.1 (hcs1' e)).resolve_left (sub_pos.2 hlt').ne'
      have heq : π v - π u + y e = 0 :=
        (mul_eq_zero.1 (hcs2' e)).resolve_left hpos'.ne'
      exact ⟨by linarith, hy0⟩
    have hR : ∀ ⦃u v : V⦄ (e : Q u v), IsDummyIIEdge cap s t e → π u ≤ π v ∧ y e = 0 := by
      intro u v e hR
      have hzero : f.toFun e = 0 := hR f hf
      have hlt : f.toFun e < cap e := hzero.symm ▸ hcap e
      have hy0 : y e = 0 :=
        (mul_eq_zero.1 (hcs1 e)).resolve_left (sub_pos.2 hlt).ne'
      have hfeas := hdual.1 e
      exact ⟨by linarith, hy0⟩
    refine ⟨hdual.2.1, hdual.2.2.1, hA, fun u v e hC' ↦ (hC e hC').1,
      fun u v e hR' ↦ (hR e hR').1, ?_⟩
    funext u v e
    rcases isEssentialEdge_or_isDummyIEdge_or_isDummyIIEdge hcap0 s t e with hA' | hC' | hR'
    · have hpos : 0 < f.toFun e := (hA' f hf).symm ▸ hcap e
      have heq : π v - π u + y e = 0 := (mul_eq_zero.1 (hcs2 e)).resolve_left hpos.ne'
      rw [essentialPotentialDiffAssignment_apply,
        essentialPotentialDiff_apply_of_isEssentialEdge _ hA', potentialDiff]
      linarith
    · rw [(hC e hC').2, essentialPotentialDiffAssignment_apply,
        essentialPotentialDiff_apply_of_not_isEssentialEdge _
          (fun hA'' ↦ hA''.not_isDummyIEdge hC')]
    · rw [(hR e hR').2, essentialPotentialDiffAssignment_apply,
        essentialPotentialDiff_apply_of_not_isEssentialEdge _
          (fun hA'' ↦ IsEssentialEdge.not_isDummyIIEdge hcap0 (hcap e) hA'' hR')]
  · rintro ⟨hs, ht, hA, hC, hR, rfl⟩
    have hdual : IsMinCutDualFeasible s t (essentialPotentialDiffAssignment cap s t π) π := by
      refine ⟨fun u v e ↦ ?_, hs, ht, fun u v e ↦ ?_⟩
      · rcases isEssentialEdge_or_isDummyIEdge_or_isDummyIIEdge hcap0 s t e with hA' | hC' | hR'
        · rw [essentialPotentialDiffAssignment_apply,
            essentialPotentialDiff_apply_of_isEssentialEdge _ hA', potentialDiff]
          linarith
        · rw [essentialPotentialDiffAssignment_apply,
            essentialPotentialDiff_apply_of_not_isEssentialEdge _
              (fun hA'' ↦ hA''.not_isDummyIEdge hC'),
            hC e hC']
          simp
        · rw [essentialPotentialDiffAssignment_apply,
            essentialPotentialDiff_apply_of_not_isEssentialEdge _
              (fun hA'' ↦ IsEssentialEdge.not_isDummyIIEdge hcap0 (hcap e) hA'' hR')]
          have := hR e hR'
          linarith
      · by_cases hA' : IsEssentialEdge cap s t e
        · rw [essentialPotentialDiffAssignment_apply,
            essentialPotentialDiff_apply_of_isEssentialEdge _ hA', potentialDiff]
          exact sub_nonneg.2 (hA e hA')
        · rw [essentialPotentialDiffAssignment_apply,
            essentialPotentialDiff_apply_of_not_isEssentialEdge _ hA']
    refine ⟨hdual, (minCutDualObj_eq_val_iff f hdual).2 ⟨fun u v e ↦ ?_, fun u v e ↦ ?_⟩⟩
    · by_cases hA' : IsEssentialEdge cap s t e
      · rw [hA' f hf, sub_self, zero_mul]
      · rw [essentialPotentialDiffAssignment_apply,
          essentialPotentialDiff_apply_of_not_isEssentialEdge _ hA', mul_zero]
    · rcases isEssentialEdge_or_isDummyIEdge_or_isDummyIIEdge hcap0 s t e with hA' | hC' | hR'
      · rw [essentialPotentialDiffAssignment_apply,
          essentialPotentialDiff_apply_of_isEssentialEdge _ hA', potentialDiff]
        ring
      · rw [essentialPotentialDiffAssignment_apply,
          essentialPotentialDiff_apply_of_not_isEssentialEdge _
            (fun hA'' ↦ hA''.not_isDummyIEdge hC'),
          hC e hC']
        ring
      · rw [hR' f hf, zero_mul]

/-- **Lemma 5.6 (lines 566–568), bounded-potential form.** Under positive capacities and `s ≠ t`,
`(y, π)` is an optimal dual solution of `(LP:re-min-cut)` with `0 ≤ π v ≤ 1` for all `v` if and
only if `π ∈ Π` and `y = essentialPotentialDiffAssignment cap s t π`. -/
theorem isMinCutDualOptimal_iff_isPotentialFunction_and_eq
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) {s t : V} (hst : s ≠ t)
    {y : Assignment Q K} {π : V → K} :
    IsMinCutDualOptimal cap s t y π ∧ (∀ v : V, 0 ≤ π v ∧ π v ≤ 1) ↔
      IsPotentialFunction cap s t π ∧ y = essentialPotentialDiffAssignment cap s t π := by
  rw [isMinCutDualOptimal_iff_unboundedPotential_and_eq hcap hst]
  constructor
  · rintro ⟨⟨hs, ht, hA, hC, hR, hy⟩, hbox⟩
    exact ⟨⟨hbox, hs, ht, hA, hC, hR⟩, hy⟩
  · rintro ⟨⟨hbox, hs, ht, hA, hC, hR⟩, hy⟩
    exact ⟨⟨hs, ht, hA, hC, hR, hy⟩, hbox⟩

end PotentialEdgeCharacterization

/-! ### Counterexample to Weak Potential Functions (`π u ≤ π v` on `E \ A`) -/

section WeakPotentialCounterexample

/-- **Counterexample witness to Definition 5.1 without equality on dummy I edges.** On the 5-vertex
network of `not_isMinStCut_of_essentialEdges_closed_witness` (`V = Fin 5`, `s = 0`, `t = 4`), the
indicator `π = setIndicator {0, 2}` satisfies `0 ≤ π v ≤ 1`, `π 0 = 1`, `π 4 = 0`, `π v ≤ π u` on
`A`, and `π u ≤ π v` on all of `E \ A`, yet `π` is not a valid potential function (`{0, 2}` is
not a minimum cut, and `(essentialPotentialDiffAssignment cap 0 4 π, π)` is not dual optimal). -/
theorem not_isMinStCut_of_weakPotential_witness :
    ∃ (Q : Fin 5 → Fin 5 → Type) (_ : ∀ u v, Fintype (Q u v))
      (cap : Assignment Q ℝ) (_ : ∀ ⦃u v : Fin 5⦄ (e : Q u v), 0 < cap e),
      let S : Finset (Fin 5) := {0, 2}
      let π : Fin 5 → ℝ := setIndicator S
      (∀ v : Fin 5, 0 ≤ π v ∧ π v ≤ 1) ∧
      π 0 = 1 ∧ π 4 = 0 ∧
      (∀ ⦃u v : Fin 5⦄ (e : Q u v), IsEssentialEdge cap 0 4 e → π v ≤ π u) ∧
      (∀ ⦃u v : Fin 5⦄ (e : Q u v), ¬ IsEssentialEdge cap 0 4 e → π u ≤ π v) ∧
      ¬ IsMinStCut cap 0 4 S ∧
      ¬ IsMinCutDualOptimal cap 0 4 (essentialPotentialDiffAssignment cap 0 4 π) π := by
  obtain ⟨Q, hQ, cap, hcap, hs, ht, hfwd, hbwd, hnotmin⟩ :=
    not_isMinStCut_of_essentialEdges_closed_witness
  let S : Finset (Fin 5) := {0, 2}
  let π : Fin 5 → ℝ := setIndicator S
  refine ⟨Q, hQ, cap, hcap, ?_, ?_, ?_, ?_, ?_, hnotmin, ?_⟩
  · intro v
    dsimp [π, setIndicator]
    split_ifs <;> norm_num
  · change setIndicator S 0 = 1
    rw [setIndicator, ite_eq_left hs]
  · change setIndicator S 4 = 0
    rw [setIndicator, ite_eq_right ht]
  · intro u v e hA
    change setIndicator S v ≤ setIndicator S u
    by_cases hv : v ∈ S
    · have hu : u ∈ S := hbwd e hv hA
      rw [setIndicator, setIndicator, ite_eq_left hv, ite_eq_left hu]
    · rw [setIndicator, setIndicator, ite_eq_right hv]
      split_ifs <;> norm_num
  · intro u v e hnotA
    change setIndicator S u ≤ setIndicator S v
    by_cases hu : u ∈ S
    · have hv : v ∈ S := hfwd e hu hnotA
      rw [setIndicator, setIndicator, ite_eq_left hu, ite_eq_left hv]
    · rw [setIndicator, setIndicator, ite_eq_right hu]
      split_ifs <;> norm_num
  · intro hopt
    obtain ⟨hπ, _⟩ :=
      (isMinCutDualOptimal_iff_isPotentialFunction_and_eq hcap (by decide : (0 : Fin 5) ≠ 4)).1
        ⟨hopt, fun v ↦ by dsimp [π, setIndicator]; split_ifs <;> norm_num⟩
    exact hnotmin ((isMinStCut_iff_isPotentialFunction_setIndicator hcap (by decide) S).2 hπ)

end WeakPotentialCounterexample

end Papers.arxiv_2410_15718
