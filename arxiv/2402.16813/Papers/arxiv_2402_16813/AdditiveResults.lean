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
# Additive and Homomorphism Results for e*-Topological Rings

This module formalizes the additive invariance, $e^*$-continuity, closure/interior interaction,
and homomorphism continuity results from Sections 3–4 of Can Dalkiran and Murad Özkoç,
*On $e^*$-topological Rings* (`arXiv:2402.16813`, 2024-02-26):

1. **Invariance of openness and closedness under negation and left translation**:
   in `Papers.arxiv_2402_16813.IsEStarTopologicalRing`, negating or translating an open subset of an
   $e^*$-topological ring yields an $e^*$-open subset (`IsEStarTopologicalRing.isEStarOpen_neg`,
   `IsEStarTopologicalRing.isEStarOpen_singleton_add`), with explicit
   $\mathrm{cl}(\mathrm{int}(\delta\text{-}\mathrm{cl}(\cdot)))$ inclusions
   (`IsEStarTopologicalRing.neg_subset_closure_interior_deltaClosure`,
   `IsEStarTopologicalRing.singleton_add_subset_closure_interior_deltaClosure`), and
   analogously closed subsets translate and negate to $e^*$-closed subsets
   (`IsEStarTopologicalRing.isEStarClosed_neg`,
   `IsEStarTopologicalRing.isEStarClosed_singleton_add`).
2. **$e^*$-continuity of additive operations**: left translation $y \mapsto x + y$ and negation
   $x \mapsto -x$ are $e^*$-continuous on any $e^*$-topological ring
   (`IsEStarTopologicalRing.eStarContinuous_add_left`,
   `IsEStarTopologicalRing.eStarContinuous_neg`).
3. **Closure and interior inclusions under translation and negation**: interaction of
   $e^*$-closure, $e^*$-interior, topological closure/interior, and
   $\mathrm{int}(\mathrm{cl}(\delta\text{-}\mathrm{int}(\cdot)))$ /
   $\mathrm{cl}(\mathrm{int}(\delta\text{-}\mathrm{cl}(\cdot)))$ under left translation and
   negation, together with $e^*\text{-}\mathrm{cl}(A) + e^*\text{-}\mathrm{cl}(B) \subseteq
   \mathrm{cl}(A + B)$
   (`IsEStarTopologicalRing.eStarClosure_add_eStarClosure_subset_closure_add`).
4. **Ring homomorphisms continuous at $0$**: any ring homomorphism from an $e^*$-topological ring
   into a topological ring that is continuous at $0$ is $e^*$-continuous
   (`IsEStarTopologicalRing.eStarContinuous_of_continuousAt_zero`,
   `IsEStarTopologicalRing.eStarContinuous_ringHom_of_continuousAt_zero`).

## Main declarations

All declarations reside in namespace `Papers.arxiv_2402_16813.IsEStarTopologicalRing`:

- `IsEStarTopologicalRing.isEStarOpen_neg`,
  `IsEStarTopologicalRing.isEStarOpen_singleton_add`:
  negation and left translation of open sets are $e^*$-open.
- `IsEStarTopologicalRing.neg_subset_closure_interior_deltaClosure`,
  `IsEStarTopologicalRing.singleton_add_subset_closure_interior_deltaClosure`:
  explicit $\mathrm{cl}(\mathrm{int}(\delta\text{-}\mathrm{cl}(\cdot)))$ inclusions for
  negated and left-translated open sets.
- `IsEStarTopologicalRing.isEStarClosed_neg`,
  `IsEStarTopologicalRing.isEStarClosed_singleton_add`:
  negation and left translation of closed sets are $e^*$-closed.
- `IsEStarTopologicalRing.eStarContinuous_add_left`,
  `IsEStarTopologicalRing.eStarContinuous_neg`:
  $e^*$-continuity of left translation and negation.
- `IsEStarTopologicalRing.singleton_add_eStarClosure_subset_closure`,
  `IsEStarTopologicalRing.eStarClosure_singleton_add_subset_closure`,
  `IsEStarTopologicalRing.singleton_add_interior_subset_eStarInterior`,
  `IsEStarTopologicalRing.interior_singleton_add_subset_eStarInterior`:
  left-translation inclusions for $e^*$-closure and $e^*$-interior.
- `IsEStarTopologicalRing.neg_eStarClosure_subset_closure`,
  `IsEStarTopologicalRing.eStarClosure_neg_subset_closure`,
  `IsEStarTopologicalRing.neg_interior_subset_eStarInterior`,
  `IsEStarTopologicalRing.interior_neg_subset_eStarInterior`:
  negation inclusions for $e^*$-closure and $e^*$-interior.
- `IsEStarTopologicalRing.singleton_add_interior_closure_deltaInterior_subset_closure`,
  `IsEStarTopologicalRing.interior_closure_deltaInterior_singleton_add_subset`,
  `IsEStarTopologicalRing.singleton_add_interior_subset_closure_interior_deltaClosure`,
  `IsEStarTopologicalRing.interior_singleton_add_subset_closure_interior_deltaClosure`,
  `IsEStarTopologicalRing.interior_singleton_add_subset_closure_deltaClosure`:
  left-translation $\delta$-operator inclusions.
- `IsEStarTopologicalRing.neg_interior_closure_deltaInterior_subset_closure`,
  `IsEStarTopologicalRing.interior_closure_deltaInterior_neg_subset_closure`,
  `IsEStarTopologicalRing.neg_interior_subset_closure_interior_deltaClosure`,
  `IsEStarTopologicalRing.interior_neg_subset_closure_interior_deltaClosure`:
  negation $\delta$-operator inclusions.
- `IsEStarTopologicalRing.eStarClosure_add_eStarClosure_subset_closure_add`:
  $e^*\text{-}\mathrm{cl}(A) + e^*\text{-}\mathrm{cl}(B) \subseteq \mathrm{cl}(A + B)$.
- `IsEStarTopologicalRing.eStarContinuous_of_continuousAt_zero`,
  `IsEStarTopologicalRing.eStarContinuous_ringHom_of_continuousAt_zero`:
  homomorphisms from an $e^*$-topological ring into a topological ring that are continuous at
  $0$ are $e^*$-continuous.

## Source correspondence

- Source file: `main.tex` (`arXiv:2402.16813`, 2024-02-26).
- Section 3 (Theorem 3.6, L188–232):
  `IsEStarTopologicalRing.isEStarOpen_neg`,
  `IsEStarTopologicalRing.isEStarOpen_singleton_add`.
- Section 3 (Corollary 3.7, L235–240):
  `IsEStarTopologicalRing.neg_subset_closure_interior_deltaClosure`,
  `IsEStarTopologicalRing.singleton_add_subset_closure_interior_deltaClosure`.
- Section 3 (Theorem 3.8, L242–291):
  `IsEStarTopologicalRing.isEStarClosed_neg`,
  `IsEStarTopologicalRing.isEStarClosed_singleton_add`.
- Section 4 (Theorem 4.1, L306–324):
  `IsEStarTopologicalRing.eStarContinuous_add_left`,
  `IsEStarTopologicalRing.eStarContinuous_neg`.
- Section 4 (Theorem 4.7, L490–540):
  `IsEStarTopologicalRing.singleton_add_eStarClosure_subset_closure`,
  `IsEStarTopologicalRing.eStarClosure_singleton_add_subset_closure`,
  `IsEStarTopologicalRing.singleton_add_interior_subset_eStarInterior`,
  `IsEStarTopologicalRing.interior_singleton_add_subset_eStarInterior`.
- Section 4 (Theorem 4.8, L542–565):
  `IsEStarTopologicalRing.neg_eStarClosure_subset_closure`,
  `IsEStarTopologicalRing.eStarClosure_neg_subset_closure`,
  `IsEStarTopologicalRing.neg_interior_subset_eStarInterior`,
  `IsEStarTopologicalRing.interior_neg_subset_eStarInterior`.
- Section 4 (Theorem 4.9, L567–621):
  `IsEStarTopologicalRing.singleton_add_interior_closure_deltaInterior_subset_closure`,
  `IsEStarTopologicalRing.interior_closure_deltaInterior_singleton_add_subset`,
  `IsEStarTopologicalRing.singleton_add_interior_subset_closure_interior_deltaClosure`,
  `IsEStarTopologicalRing.interior_singleton_add_subset_closure_interior_deltaClosure`,
  `IsEStarTopologicalRing.interior_singleton_add_subset_closure_deltaClosure` (formalizing both the
  statement at L577 and the stronger inclusion proved at L616–620).
- Section 4 (Theorem 4.10, L623–650):
  `IsEStarTopologicalRing.neg_interior_closure_deltaInterior_subset_closure`,
  `IsEStarTopologicalRing.interior_closure_deltaInterior_neg_subset_closure`,
  `IsEStarTopologicalRing.neg_interior_subset_closure_interior_deltaClosure`,
  `IsEStarTopologicalRing.interior_neg_subset_closure_interior_deltaClosure`.
- Section 4 (Theorem 4.11, L651–673):
  `IsEStarTopologicalRing.eStarClosure_add_eStarClosure_subset_closure_add`.
- Section 4 (Theorem 4.14, L711–727):
  `IsEStarTopologicalRing.eStarContinuous_of_continuousAt_zero`,
  `IsEStarTopologicalRing.eStarContinuous_ringHom_of_continuousAt_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2402_16813

open Set TopologicalSpace
open scoped Pointwise

namespace IsEStarTopologicalRing

section PointwiseHelpers

private lemma mem_singleton_add_iff {R : Type*} [AddGroup R] {x y : R} {A : Set R} :
    y ∈ ({x} : Set R) + A ↔ -x + y ∈ A := by
  rw [Set.singleton_add]
  exact ⟨fun ⟨a, ha, hay⟩ ↦ by simpa only [← hay, neg_add_cancel_left] using ha,
    fun hy ↦ ⟨-x + y, hy, add_neg_cancel_left x y⟩⟩

private lemma compl_singleton_add {R : Type*} [AddGroup R] (x : R) (A : Set R) :
    (({x} : Set R) + A)ᶜ = {x} + Aᶜ := by
  ext y
  simp only [Set.mem_compl_iff, mem_singleton_add_iff]

private lemma singleton_add_subset_iff {R : Type*} [AddGroup R] {x : R} {A B : Set R} :
    ({x} : Set R) + A ⊆ B ↔ A ⊆ ({-x} : Set R) + B := by
  constructor
  · intro h a ha
    rw [mem_singleton_add_iff, neg_neg]
    exact h (mem_singleton_add_iff.mpr (by rwa [neg_add_cancel_left]))
  · intro h y hy
    rw [mem_singleton_add_iff] at hy
    have hy' := h hy
    rw [mem_singleton_add_iff, neg_neg] at hy'
    rwa [add_neg_cancel_left] at hy'

private lemma subset_singleton_add_iff {R : Type*} [AddGroup R] {x : R} {A B : Set R} :
    A ⊆ ({x} : Set R) + B ↔ ({-x} : Set R) + A ⊆ B := by
  simpa only [neg_neg] using (singleton_add_subset_iff (x := -x) (A := A) (B := B)).symm

end PointwiseHelpers

section NonUnital

variable {R : Type*} [TopologicalSpace R] [NonUnitalNonAssocRing R] [IsEStarTopologicalRing R]

/-- The additive inverse `-A` of any open subset `A` of an $e^*$-topological ring is $e^*$-open. -/
theorem isEStarOpen_neg {A : Set R} (hA : IsOpen A) : IsEStarOpen (-A) := by
  refine eStarInterior_eq_self_iff.mp (Subset.antisymm eStarInterior_subset fun y hy ↦ ?_)
  obtain ⟨U, hU, hyU, hUA⟩ :=
    IsEStarTopologicalRing.exists_eStarOpen_neg y A hA (Set.mem_neg.mp hy)
  exact mem_eStarInterior_iff.mpr ⟨U, hU, hyU, Set.neg_subset.mp hUA⟩

/-- Every left translate `{x} + A` of an open subset `A` of an $e^*$-topological ring is
$e^*$-open. -/
theorem isEStarOpen_singleton_add (x : R) {A : Set R} (hA : IsOpen A) :
    IsEStarOpen ({x} + A) := by
  refine eStarInterior_eq_self_iff.mp (Subset.antisymm eStarInterior_subset fun y hy ↦ ?_)
  obtain ⟨U, V, _, hxU, hV, hyV, hUV⟩ :=
    IsEStarTopologicalRing.exists_eStarOpen_add (-x) y A hA (mem_singleton_add_iff.mp hy)
  refine mem_eStarInterior_iff.mpr ⟨V, hV, hyV, fun v hv ↦ ?_⟩
  exact mem_singleton_add_iff.mpr (hUV (Set.add_mem_add hxU hv))

/-- For any open subset `A` of an $e^*$-topological ring,
`-A ⊆ closure (interior (deltaClosure (-A)))`. -/
theorem neg_subset_closure_interior_deltaClosure {A : Set R} (hA : IsOpen A) :
    -A ⊆ closure (interior (deltaClosure (-A))) :=
  isEStarOpen_iff.mp (isEStarOpen_neg hA)

/-- For any element `x` and open subset `A` of an $e^*$-topological ring,
`{x} + A ⊆ closure (interior (deltaClosure ({x} + A)))`. -/
theorem singleton_add_subset_closure_interior_deltaClosure (x : R) {A : Set R} (hA : IsOpen A) :
    {x} + A ⊆ closure (interior (deltaClosure ({x} + A))) :=
  isEStarOpen_iff.mp (isEStarOpen_singleton_add x hA)

/-- The additive inverse `-A` of any closed subset `A` of an $e^*$-topological ring is
$e^*$-closed. -/
theorem isEStarClosed_neg {A : Set R} (hA : IsClosed A) : IsEStarClosed (-A) := by
  rw [isEStarClosed_iff, ← Set.compl_neg]
  exact isEStarOpen_neg hA.isOpen_compl

/-- Every left translate `{x} + A` of a closed subset `A` of an $e^*$-topological ring is
$e^*$-closed. -/
theorem isEStarClosed_singleton_add (x : R) {A : Set R} (hA : IsClosed A) :
    IsEStarClosed ({x} + A) := by
  rw [isEStarClosed_iff, compl_singleton_add]
  exact isEStarOpen_singleton_add x hA.isOpen_compl

/-- On an $e^*$-topological ring, left translation `fun y ↦ x + y` is $e^*$-continuous. -/
theorem eStarContinuous_add_left (x : R) : EStarContinuous (fun y : R ↦ x + y) := by
  rw [eStarContinuous_iff]
  intro V hV
  have hpre : (fun y : R ↦ x + y) ⁻¹' V = {-x} + V := by
    ext y
    simp only [Set.mem_preimage, mem_singleton_add_iff, neg_neg]
  rw [hpre]
  exact isEStarOpen_singleton_add (-x) hV

/-- On an $e^*$-topological ring, additive negation `fun x ↦ -x` is $e^*$-continuous. -/
theorem eStarContinuous_neg : EStarContinuous (fun x : R ↦ -x) := by
  rw [eStarContinuous_iff]
  intro V hV
  have hpre : (fun x : R ↦ -x) ⁻¹' V = -V := by
    ext y
    simp only [Set.mem_preimage, Set.mem_neg]
  rw [hpre]
  exact isEStarOpen_neg hV

/-- In an $e^*$-topological ring, `{x} + eStarClosure A ⊆ closure ({x} + A)`. -/
theorem singleton_add_eStarClosure_subset_closure {x : R} {A : Set R} :
    {x} + eStarClosure A ⊆ closure ({x} + A) := by
  simpa only [Set.singleton_add] using
    eStarContinuous_iff_eStarClosure_preimage.mp (eStarContinuous_add_left x) A

/-- In an $e^*$-topological ring, `eStarClosure ({x} + A) ⊆ {x} + closure A`. -/
theorem eStarClosure_singleton_add_subset_closure {x : R} {A : Set R} :
    eStarClosure ({x} + A) ⊆ {x} + closure A :=
  eStarClosure_minimal (Set.add_subset_add_left subset_closure)
    (isEStarClosed_singleton_add x isClosed_closure)

/-- In an $e^*$-topological ring, `{x} + interior A ⊆ eStarInterior ({x} + A)`. -/
theorem singleton_add_interior_subset_eStarInterior {x : R} {A : Set R} :
    {x} + interior A ⊆ eStarInterior ({x} + A) :=
  eStarInterior_maximal (Set.add_subset_add_left interior_subset)
    (isEStarOpen_singleton_add x isOpen_interior)

/-- In an $e^*$-topological ring, `interior ({x} + A) ⊆ {x} + eStarInterior A`. -/
theorem interior_singleton_add_subset_eStarInterior {x : R} {A : Set R} :
    interior ({x} + A) ⊆ {x} + eStarInterior A := by
  refine subset_singleton_add_iff.mpr ?_
  exact eStarInterior_maximal (subset_singleton_add_iff.mp interior_subset)
    (isEStarOpen_singleton_add (-x) isOpen_interior)

/-- In an $e^*$-topological ring, `-eStarClosure A ⊆ closure (-A)`. -/
theorem neg_eStarClosure_subset_closure {A : Set R} :
    -eStarClosure A ⊆ closure (-A) := by
  simpa only [Set.image_neg_eq_neg] using
    eStarContinuous_iff_eStarClosure_preimage.mp eStarContinuous_neg A

/-- In an $e^*$-topological ring, `eStarClosure (-A) ⊆ -closure A`. -/
theorem eStarClosure_neg_subset_closure {A : Set R} :
    eStarClosure (-A) ⊆ -closure A :=
  eStarClosure_minimal (Set.neg_subset_neg.mpr subset_closure)
    (isEStarClosed_neg isClosed_closure)

/-- In an $e^*$-topological ring, `-interior A ⊆ eStarInterior (-A)`. -/
theorem neg_interior_subset_eStarInterior {A : Set R} :
    -interior A ⊆ eStarInterior (-A) :=
  eStarInterior_maximal (Set.neg_subset_neg.mpr interior_subset)
    (isEStarOpen_neg isOpen_interior)

/-- In an $e^*$-topological ring, `interior (-A) ⊆ -eStarInterior A`. -/
theorem interior_neg_subset_eStarInterior {A : Set R} :
    interior (-A) ⊆ -eStarInterior A := by
  refine Set.neg_subset.mp ?_
  exact eStarInterior_maximal (Set.neg_subset.mpr interior_subset)
    (isEStarOpen_neg isOpen_interior)

/-- In an $e^*$-topological ring, `{x} + interior (closure (deltaInterior A)) ⊆ closure ({x} + A)`.
-/
theorem singleton_add_interior_closure_deltaInterior_subset_closure {x : R} {A : Set R} :
    {x} + interior (closure (deltaInterior A)) ⊆ closure ({x} + A) := by
  refine singleton_add_subset_iff.mpr ?_
  refine (interior_mono (closure_mono (deltaInterior_mono
    ((singleton_add_subset_iff (x := x)).mp subset_closure)))).trans ?_
  exact isEStarClosed_iff_interior_closure_deltaInterior_subset.mp
    (isEStarClosed_singleton_add (-x) isClosed_closure)

/-- In an $e^*$-topological ring, `interior (closure (deltaInterior ({x} + A))) ⊆ {x} + closure A`.
-/
theorem interior_closure_deltaInterior_singleton_add_subset {x : R} {A : Set R} :
    interior (closure (deltaInterior ({x} + A))) ⊆ {x} + closure A := by
  refine (interior_mono (closure_mono (deltaInterior_mono
    (Set.add_subset_add_left subset_closure)))).trans ?_
  exact isEStarClosed_iff_interior_closure_deltaInterior_subset.mp
    (isEStarClosed_singleton_add x isClosed_closure)

/-- In an $e^*$-topological ring,
`{x} + interior A ⊆ closure (interior (deltaClosure ({x} + A)))`. -/
theorem singleton_add_interior_subset_closure_interior_deltaClosure {x : R} {A : Set R} :
    {x} + interior A ⊆ closure (interior (deltaClosure ({x} + A))) := by
  refine (isEStarOpen_iff.mp (isEStarOpen_singleton_add x isOpen_interior)).trans ?_
  exact closure_mono (interior_mono (deltaClosure_mono (Set.add_subset_add_left interior_subset)))

/-- In an $e^*$-topological ring,
`interior ({x} + A) ⊆ {x} + closure (interior (deltaClosure A))`. -/
theorem interior_singleton_add_subset_closure_interior_deltaClosure {x : R} {A : Set R} :
    interior ({x} + A) ⊆ {x} + closure (interior (deltaClosure A)) := by
  refine subset_singleton_add_iff.mpr ?_
  refine (isEStarOpen_iff.mp (isEStarOpen_singleton_add (-x) isOpen_interior)).trans ?_
  exact closure_mono (interior_mono (deltaClosure_mono
    (subset_singleton_add_iff.mp interior_subset)))

/-- In an $e^*$-topological ring, `interior ({x} + A) ⊆ {x} + closure (deltaClosure A)`. -/
theorem interior_singleton_add_subset_closure_deltaClosure {x : R} {A : Set R} :
    interior ({x} + A) ⊆ {x} + closure (deltaClosure A) :=
  interior_singleton_add_subset_closure_interior_deltaClosure.trans
    (Set.add_subset_add_left (closure_mono interior_subset))

/-- In an $e^*$-topological ring, `-interior (closure (deltaInterior A)) ⊆ closure (-A)`. -/
theorem neg_interior_closure_deltaInterior_subset_closure {A : Set R} :
    -interior (closure (deltaInterior A)) ⊆ closure (-A) := by
  refine Set.neg_subset.mpr ?_
  refine (interior_mono (closure_mono (deltaInterior_mono
    (Set.neg_subset.mp subset_closure)))).trans ?_
  exact isEStarClosed_iff_interior_closure_deltaInterior_subset.mp
    (isEStarClosed_neg isClosed_closure)

/-- In an $e^*$-topological ring, `interior (closure (deltaInterior (-A))) ⊆ -closure A`. -/
theorem interior_closure_deltaInterior_neg_subset_closure {A : Set R} :
    interior (closure (deltaInterior (-A))) ⊆ -closure A := by
  refine (interior_mono (closure_mono (deltaInterior_mono
    (Set.neg_subset_neg.mpr subset_closure)))).trans ?_
  exact isEStarClosed_iff_interior_closure_deltaInterior_subset.mp
    (isEStarClosed_neg isClosed_closure)

/-- In an $e^*$-topological ring, `-interior A ⊆ closure (interior (deltaClosure (-A)))`. -/
theorem neg_interior_subset_closure_interior_deltaClosure {A : Set R} :
    -interior A ⊆ closure (interior (deltaClosure (-A))) := by
  refine (isEStarOpen_iff.mp (isEStarOpen_neg isOpen_interior)).trans ?_
  exact closure_mono (interior_mono (deltaClosure_mono (Set.neg_subset_neg.mpr interior_subset)))

/-- In an $e^*$-topological ring, `interior (-A) ⊆ -closure (interior (deltaClosure A))`. -/
theorem interior_neg_subset_closure_interior_deltaClosure {A : Set R} :
    interior (-A) ⊆ -closure (interior (deltaClosure A)) := by
  refine Set.neg_subset.mp ?_
  refine (isEStarOpen_iff.mp (isEStarOpen_neg isOpen_interior)).trans ?_
  exact closure_mono (interior_mono (deltaClosure_mono (Set.neg_subset.mpr interior_subset)))

/-- In an $e^*$-topological ring, `eStarClosure A + eStarClosure B ⊆ closure (A + B)`. -/
theorem eStarClosure_add_eStarClosure_subset_closure_add {A B : Set R} :
    eStarClosure A + eStarClosure B ⊆ closure (A + B) := by
  intro z hz
  rw [Set.mem_add] at hz
  rcases hz with ⟨x, hx, y, hy, rfl⟩
  refine mem_closure_iff.mpr fun W hW hxyW ↦ ?_
  obtain ⟨U, V, hU, hxU, hV, hyV, hUVW⟩ :=
    IsEStarTopologicalRing.exists_eStarOpen_add x y W hW hxyW
  obtain ⟨u, huU, huA⟩ := mem_eStarClosure_iff.mp hx U hU hxU
  obtain ⟨v, hvV, hvB⟩ := mem_eStarClosure_iff.mp hy V hV hyV
  exact ⟨u + v, hUVW (Set.add_mem_add huU hvV), Set.add_mem_add huA hvB⟩

/-- Any non-unital ring homomorphism from an $e^*$-topological ring into a topological ring that
is continuous at $0$ is $e^*$-continuous. -/
theorem eStarContinuous_of_continuousAt_zero {S : Type*} [TopologicalSpace S]
    [NonUnitalNonAssocRing S] [IsTopologicalRing S] (f : R →ₙ+* S) (hf : ContinuousAt f 0) :
    EStarContinuous f := by
  rw [eStarContinuous_iff_forall_exists]
  intro x V hV hfxV
  have hV' : IsOpen ((fun s : S ↦ f x + s) ⁻¹' V) :=
    hV.preimage (continuous_const.add continuous_id)
  have h0V' : f 0 ∈ (fun s : S ↦ f x + s) ⁻¹' V := by
    simpa only [Set.mem_preimage, map_zero, add_zero] using hfxV
  obtain ⟨W, hW_sub, hW_open, h0W⟩ := mem_nhds_iff.mp (hf.preimage_mem_nhds (hV'.mem_nhds h0V'))
  refine ⟨{x} + W, isEStarOpen_singleton_add x hW_open, ?_, ?_⟩
  · exact mem_singleton_add_iff.mpr (by simpa only [neg_add_cancel] using h0W)
  · rintro _ ⟨y, hy, rfl⟩
    rw [Set.singleton_add] at hy
    rcases hy with ⟨w, hwW, rfl⟩
    have hfw : f x + f w ∈ V := hW_sub hwW
    simpa only [map_add] using hfw

end NonUnital

section Unital

variable {R S : Type*} [TopologicalSpace R] [NonAssocRing R] [IsEStarTopologicalRing R]
  [TopologicalSpace S] [NonAssocRing S] [IsTopologicalRing S]

/-- Any unital ring homomorphism from an $e^*$-topological ring into a topological ring that is
continuous at $0$ is $e^*$-continuous. -/
theorem eStarContinuous_ringHom_of_continuousAt_zero (f : R →+* S) (hf : ContinuousAt f 0) :
    EStarContinuous f :=
  eStarContinuous_of_continuousAt_zero f.toNonUnitalRingHom hf

end Unital

end IsEStarTopologicalRing

end Papers.arxiv_2402_16813
