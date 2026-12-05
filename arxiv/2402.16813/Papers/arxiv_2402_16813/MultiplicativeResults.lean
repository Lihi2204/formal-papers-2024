module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Can Dalkiran and Murad Özkoç, "On
   e*-topological Rings", arXiv:2402.16813 (2024-02-26), https://arxiv.org/abs/2402.16813.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16813.Defs

/-!
# Unital and Multiplicative Results for e*-Topological Rings

This module formalizes the multiplicative and unital results from Section 4 of Can Dalkiran and
Murad Özkoç, *On $e^*$-topological Rings* (`arXiv:2402.16813`, 2024-02-26):

1. **$e^*$-openness of unit translates**: in an $e^*$-topological ring with unity, left and right
   multiplication by a unit maps open sets to $e^*$-open sets
   (`Papers.arxiv_2402_16813.IsEStarTopologicalRing.isEStarOpen_mul_singleton_of_isUnit`,
   `Papers.arxiv_2402_16813.IsEStarTopologicalRing.isEStarOpen_singleton_mul_of_isUnit`).
2. **$e^*$-closedness of unit translates**: in an $e^*$-topological ring with unity, left and right
   multiplication by a unit maps closed sets to $e^*$-closed sets
   (`Papers.arxiv_2402_16813.IsEStarTopologicalRing.isEStarClosed_mul_singleton_of_isUnit`,
   `Papers.arxiv_2402_16813.IsEStarTopologicalRing.isEStarClosed_singleton_mul_of_isUnit`).
3. **Closure and $e^*$-closure inclusions under multiplication**: in an arbitrary (not necessarily
   unital or associative) $e^*$-topological ring, $\{r\} \cdot e^*\text{-}\mathrm{cl}(A) \subseteq
   \overline{\{r\} \cdot A}$ for every $r \in R$
   (`IsEStarTopologicalRing.singleton_mul_eStarClosure_subset_closure`); in a
   unital $e^*$-topological ring, $e^*\text{-}\mathrm{cl}(\{r\} \cdot A) \subseteq
   \{r\} \cdot \overline{A}$ for every unit $r \in R$
   (`IsEStarTopologicalRing.eStarClosure_singleton_mul_subset_closure_of_isUnit`).
4. **$e^*$-continuity of unit multiplication maps**: left and right multiplication by a unit in a
   unital $e^*$-topological ring are $e^*$-continuous
   (`Papers.arxiv_2402_16813.IsEStarTopologicalRing.eStarContinuous_mul_left_of_isUnit`,
   `Papers.arxiv_2402_16813.IsEStarTopologicalRing.eStarContinuous_mul_right_of_isUnit`).

## Main declarations

- `Papers.arxiv_2402_16813.IsEStarTopologicalRing.isEStarOpen_mul_singleton_of_isUnit`: right
  multiplication by a unit maps open sets to $e^*$-open sets.
- `Papers.arxiv_2402_16813.IsEStarTopologicalRing.isEStarOpen_singleton_mul_of_isUnit`: left
  multiplication by a unit maps open sets to $e^*$-open sets.
- `Papers.arxiv_2402_16813.IsEStarTopologicalRing.isEStarClosed_mul_singleton_of_isUnit`: right
  multiplication by a unit maps closed sets to $e^*$-closed sets.
- `Papers.arxiv_2402_16813.IsEStarTopologicalRing.isEStarClosed_singleton_mul_of_isUnit`: left
  multiplication by a unit maps closed sets to $e^*$-closed sets.
- `Papers.arxiv_2402_16813.IsEStarTopologicalRing.singleton_mul_eStarClosure_subset_closure`:
  $\{r\} \cdot e^*\text{-}\mathrm{cl}(A) \subseteq \overline{\{r\} \cdot A}$ for arbitrary
  $r \in R$.
- `IsEStarTopologicalRing.eStarClosure_singleton_mul_subset_closure_of_isUnit`:
  $e^*\text{-}\mathrm{cl}(\{r\} \cdot A) \subseteq \{r\} \cdot \overline{A}$ for units $r$.
- `Papers.arxiv_2402_16813.IsEStarTopologicalRing.eStarContinuous_mul_left_of_isUnit`: left
  multiplication by a unit is $e^*$-continuous.
- `Papers.arxiv_2402_16813.IsEStarTopologicalRing.eStarContinuous_mul_right_of_isUnit`: right
  multiplication by a unit is $e^*$-continuous.

## Source correspondence

- Source file: `main.tex` (`arXiv:2402.16813`, 2024-02-26).
- Section 4 (Definition 4.2, L326–327): unital $e^*$-topological rings are modeled by
  `[TopologicalSpace R] [Ring R] [IsEStarTopologicalRing R]` with unit condition `IsUnit r`.
- Section 4 (Theorem 4.3, L329–362):
  `Papers.arxiv_2402_16813.IsEStarTopologicalRing.isEStarOpen_mul_singleton_of_isUnit` (part (a)),
  `Papers.arxiv_2402_16813.IsEStarTopologicalRing.isEStarOpen_singleton_mul_of_isUnit` (part (b)).
- Section 4 (Theorem 4.4, L365–402):
  `Papers.arxiv_2402_16813.IsEStarTopologicalRing.isEStarClosed_mul_singleton_of_isUnit` (part (a)),
  `Papers.arxiv_2402_16813.IsEStarTopologicalRing.isEStarClosed_singleton_mul_of_isUnit` (part (b)).
- Section 4 (Theorem 4.5, L404–460):
  `Papers.arxiv_2402_16813.IsEStarTopologicalRing.singleton_mul_eStarClosure_subset_closure`
  (part (a), valid in general non-unital non-associative $e^*$-topological rings) and
  `IsEStarTopologicalRing.eStarClosure_singleton_mul_subset_closure_of_isUnit`
  (part (d)).
- Section 4 (Theorem 4.6, L461–488):
  `Papers.arxiv_2402_16813.IsEStarTopologicalRing.eStarContinuous_mul_left_of_isUnit` (and the
  symmetric right-multiplication corollary
  `Papers.arxiv_2402_16813.IsEStarTopologicalRing.eStarContinuous_mul_right_of_isUnit`).
-/

@[expose] public section

namespace Papers.arxiv_2402_16813

open Set TopologicalSpace
open scoped Pointwise

namespace IsEStarTopologicalRing

section RingHelpers

variable {R : Type*} [Ring R]

private lemma compl_mul_singleton_unit (A : Set R) (u : Rˣ) :
    (A * {(u : R)})ᶜ = Aᶜ * {(u : R)} := by
  have hbij : Function.Bijective (· * (u : R)) :=
    ⟨fun a b h ↦ by
      simpa only [mul_assoc, Units.mul_inv, mul_one] using congrArg (· * (↑u⁻¹ : R)) h,
     fun b ↦ ⟨b * (↑u⁻¹ : R), by simp only [mul_assoc, Units.inv_mul, mul_one]⟩⟩
  rw [mul_singleton, mul_singleton, (Set.image_compl_eq hbij).symm]

private lemma compl_singleton_mul_unit (A : Set R) (u : Rˣ) :
    ({(u : R)} * A)ᶜ = {(u : R)} * Aᶜ := by
  have hbij : Function.Bijective ((u : R) * ·) :=
    ⟨fun a b h ↦ by
      simpa only [← mul_assoc, Units.inv_mul, one_mul] using congrArg ((↑u⁻¹ : R) * ·) h,
     fun b ↦ ⟨(↑u⁻¹ : R) * b, by simp only [← mul_assoc, Units.mul_inv, one_mul]⟩⟩
  rw [singleton_mul, singleton_mul, (Set.image_compl_eq hbij).symm]

private lemma preimage_mul_left_unit (U : Set R) (u : Rˣ) :
    (fun x : R ↦ (u : R) * x) ⁻¹' U = {(↑u⁻¹ : R)} * U := by
  ext x
  simp only [mem_preimage, singleton_mul, mem_image]
  refine ⟨fun hx ↦ ⟨(u : R) * x, hx, ?_⟩, ?_⟩
  · simp only [← mul_assoc, Units.inv_mul, one_mul]
  · rintro ⟨y, hyU, rfl⟩
    simpa only [← mul_assoc, Units.mul_inv, one_mul] using hyU

private lemma preimage_mul_right_unit (U : Set R) (u : Rˣ) :
    (fun x : R ↦ x * (u : R)) ⁻¹' U = U * {(↑u⁻¹ : R)} := by
  ext x
  simp only [mem_preimage, mul_singleton, mem_image]
  refine ⟨fun hx ↦ ⟨x * (u : R), hx, ?_⟩, ?_⟩
  · simp only [mul_assoc, Units.mul_inv, mul_one]
  · rintro ⟨y, hyU, rfl⟩
    simpa only [mul_assoc, Units.inv_mul, mul_one] using hyU

end RingHelpers

section UnitOpenAndClosed

variable {R : Type*} [TopologicalSpace R] [Ring R] [IsEStarTopologicalRing R]

/-- In a unital $e^*$-topological ring, if $A \subseteq R$ is open and $r \in R$ is a unit, then
$A \cdot \{r\}$ is $e^*$-open. -/
theorem isEStarOpen_mul_singleton_of_isUnit {A : Set R} {r : R} (hA : IsOpen A) (hr : IsUnit r) :
    IsEStarOpen (A * {r}) := by
  rcases hr with ⟨u, rfl⟩
  refine eStarInterior_eq_self_iff.mp (eStarInterior_subset.antisymm fun y hy ↦ ?_)
  rw [mem_eStarInterior_iff]
  rw [mul_singleton] at hy
  obtain ⟨k, hkA, rfl⟩ := hy
  have hprod : (k * (u : R)) * (↑u⁻¹ : R) ∈ A := by
    simpa only [mul_assoc, Units.mul_inv, mul_one] using hkA
  obtain ⟨U, V, hU, hyU, _, huV, hUV⟩ :=
    IsEStarTopologicalRing.exists_eStarOpen_mul (k * (u : R)) (↑u⁻¹ : R) A hA hprod
  refine ⟨U, hU, hyU, fun z hzU ↦ ?_⟩
  rw [mul_singleton]
  refine ⟨z * (↑u⁻¹ : R), hUV (mul_mem_mul hzU huV), ?_⟩
  simp only [mul_assoc, Units.inv_mul, mul_one]

/-- In a unital $e^*$-topological ring, if $A \subseteq R$ is open and $r \in R$ is a unit, then
$\{r\} \cdot A$ is $e^*$-open. -/
theorem isEStarOpen_singleton_mul_of_isUnit {A : Set R} {r : R} (hA : IsOpen A) (hr : IsUnit r) :
    IsEStarOpen ({r} * A) := by
  rcases hr with ⟨u, rfl⟩
  refine eStarInterior_eq_self_iff.mp (eStarInterior_subset.antisymm fun y hy ↦ ?_)
  rw [mem_eStarInterior_iff]
  rw [singleton_mul] at hy
  obtain ⟨k, hkA, rfl⟩ := hy
  have hprod : (↑u⁻¹ : R) * ((u : R) * k) ∈ A := by
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using hkA
  obtain ⟨U, V, _, huU, hV, hyV, hUV⟩ :=
    IsEStarTopologicalRing.exists_eStarOpen_mul (↑u⁻¹ : R) ((u : R) * k) A hA hprod
  refine ⟨V, hV, hyV, fun z hzV ↦ ?_⟩
  rw [singleton_mul]
  refine ⟨(↑u⁻¹ : R) * z, hUV (mul_mem_mul huU hzV), ?_⟩
  simp only [← mul_assoc, Units.mul_inv, one_mul]

/-- In a unital $e^*$-topological ring, if $A \subseteq R$ is closed and $r \in R$ is a unit, then
$A \cdot \{r\}$ is $e^*$-closed. -/
theorem isEStarClosed_mul_singleton_of_isUnit {A : Set R} {r : R} (hA : IsClosed A)
    (hr : IsUnit r) : IsEStarClosed (A * {r}) := by
  rcases hr with ⟨u, rfl⟩
  rw [isEStarClosed_iff, compl_mul_singleton_unit]
  exact isEStarOpen_mul_singleton_of_isUnit hA.isOpen_compl u.isUnit

/-- In a unital $e^*$-topological ring, if $A \subseteq R$ is closed and $r \in R$ is a unit, then
$\{r\} \cdot A$ is $e^*$-closed. -/
theorem isEStarClosed_singleton_mul_of_isUnit {A : Set R} {r : R} (hA : IsClosed A)
    (hr : IsUnit r) : IsEStarClosed ({r} * A) := by
  rcases hr with ⟨u, rfl⟩
  rw [isEStarClosed_iff, compl_singleton_mul_unit]
  exact isEStarOpen_singleton_mul_of_isUnit hA.isOpen_compl u.isUnit

end UnitOpenAndClosed

section NonUnitalClosure

variable {R : Type*} [TopologicalSpace R] [NonUnitalNonAssocRing R] [IsEStarTopologicalRing R]

/-- In an $e^*$-topological ring $(R, +, \cdot)$ (not necessarily unital or associative), left
multiplication by any $r \in R$ satisfies
$\{r\} \cdot e^*\text{-}\mathrm{cl}(A) \subseteq \overline{\{r\} \cdot A}$ for every
$A \subseteq R$. -/
theorem singleton_mul_eStarClosure_subset_closure {r : R} {A : Set R} :
    {r} * eStarClosure A ⊆ closure ({r} * A) := by
  rintro x hx
  rw [singleton_mul] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [mem_closure_iff]
  intro U hU hrU
  obtain ⟨K, L, _, hrK, hL, hyL, hKL⟩ :=
    IsEStarTopologicalRing.exists_eStarOpen_mul r y U hU hrU
  obtain ⟨a, haL, haA⟩ := mem_eStarClosure_iff.mp hy L hL hyL
  refine ⟨r * a, hKL (mul_mem_mul hrK haL), ?_⟩
  rw [singleton_mul]
  exact ⟨a, haA, rfl⟩

end NonUnitalClosure

section UnitalClosureAndContinuity

variable {R : Type*} [TopologicalSpace R] [Ring R] [IsEStarTopologicalRing R]

/-- In a unital $e^*$-topological ring, for any subset $A \subseteq R$ and any unit $r \in R$,
$e^*\text{-}\mathrm{cl}(\{r\} \cdot A) \subseteq \{r\} \cdot \overline{A}$. -/
theorem eStarClosure_singleton_mul_subset_closure_of_isUnit {A : Set R} {r : R}
    (hr : IsUnit r) : eStarClosure ({r} * A) ⊆ {r} * closure A := by
  rcases hr with ⟨u, rfl⟩
  intro x hx
  rw [singleton_mul]
  refine ⟨(↑u⁻¹ : R) * x, ?_, by simp only [← mul_assoc, Units.mul_inv, one_mul]⟩
  rw [mem_closure_iff]
  intro W hW huxW
  obtain ⟨U, V, _, huU, hV, hxV, hUV⟩ :=
    IsEStarTopologicalRing.exists_eStarOpen_mul (↑u⁻¹ : R) x W hW huxW
  obtain ⟨b, hbV, hb_mul⟩ := mem_eStarClosure_iff.mp hx V hV hxV
  rw [singleton_mul] at hb_mul
  obtain ⟨a, haA, rfl⟩ := hb_mul
  refine ⟨a, ?_, haA⟩
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using hUV (mul_mem_mul huU hbV)

/-- In a unital $e^*$-topological ring, left multiplication by any unit $r \in R$ is
$e^*$-continuous. -/
theorem eStarContinuous_mul_left_of_isUnit {r : R} (hr : IsUnit r) :
    EStarContinuous (fun x : R ↦ r * x) := by
  rcases hr with ⟨u, rfl⟩
  rw [eStarContinuous_iff]
  intro U hU
  rw [preimage_mul_left_unit]
  exact isEStarOpen_singleton_mul_of_isUnit hU u⁻¹.isUnit

/-- In a unital $e^*$-topological ring, right multiplication by any unit $r \in R$ is
$e^*$-continuous. -/
theorem eStarContinuous_mul_right_of_isUnit {r : R} (hr : IsUnit r) :
    EStarContinuous (fun x : R ↦ x * r) := by
  rcases hr with ⟨u, rfl⟩
  rw [eStarContinuous_iff]
  intro U hU
  rw [preimage_mul_right_unit]
  exact isEStarOpen_mul_singleton_of_isUnit hU u⁻¹.isUnit

end UnitalClosureAndContinuity

end IsEStarTopologicalRing

end Papers.arxiv_2402_16813
