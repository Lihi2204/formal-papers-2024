module

/- Source paper attribution (adapted work):
   Adapted from: Andrew J. Young, "Directional descent", arXiv:2408.14308
   (2025-09-18 revision), https://arxiv.org/abs/2408.14308. Copyright (c) 2024-2025
   Andrew J. Young, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Lower Convex Envelopes, Points of Convexity, and Minimizer Preservation

This module develops the extended-real lower convex envelope `f̆`, the effective-domain
convex-combination set `C(x, f)`, the set `A_f` of points where `f` is convex, finite-dimensional
Carathéodory reduction, and preservation of unique global minimizers under lower semicontinuity
and bounded effective domain, together with explicit one-dimensional counterexamples witnessing the
necessity of both hypotheses.

## Main declarations

* `Papers.arxiv_2408_14308.IsProperEReal`, `Papers.arxiv_2408_14308.isProperEReal_def`,
  `Papers.arxiv_2408_14308.isProperEReal_iff`: properness for extended-real functions `X → EReal`
  (never `⊥` and finite at least once).
* `Papers.arxiv_2408_14308.IsUniqueGlobalMin`, `Papers.arxiv_2408_14308.isUniqueGlobalMin_def`,
  `Papers.arxiv_2408_14308.isUniqueGlobalMin_iff_forall_ne_lt`,
  `Papers.arxiv_2408_14308.existsUnique_isMinOn_univ_iff`: unique global minimizer predicate on
  `Set.univ` and strict-inequality characterization.
* `Papers.arxiv_2408_14308.erealLowerEnvelope`,
  `Papers.arxiv_2408_14308.convex_epigraph_erealLowerEnvelope`,
  `Papers.arxiv_2408_14308.erealLowerEnvelope_le_self`,
  `Papers.arxiv_2408_14308.erealLowerEnvelope_eq_self_of_convex_epigraph`,
  `Papers.arxiv_2408_14308.erealLowerEnvelope_idem`,
  `Papers.arxiv_2408_14308.erealLowerEnvelope_eq_sSup_ne_bot`,
  `Papers.arxiv_2408_14308.convex_epigraph_iff_convexOn_toReal`: lower convex envelope via convex
  real epigraphs and real-epigraph characterization for non-`⊥` functions.
* `Papers.arxiv_2408_14308.IsDomConvexComb`,
  `Papers.arxiv_2408_14308.erealLowerEnvelope_eq_sInf_domConvexComb`,
  `Papers.arxiv_2408_14308.setOf_erealLowerEnvelope_ne_top`: convex-combination representation over
  the effective domain `{x | f x ≠ ⊤}` and equality
  `{x | f̆ x ≠ ⊤} = convexHull ℝ {x | f x ≠ ⊤}`.
* `Papers.arxiv_2408_14308.IsConvexAtPoint`, `Papers.arxiv_2408_14308.convexityPoints`,
  `Papers.arxiv_2408_14308.mem_convexityPoints_of_notMem_convexHull`,
  `Papers.arxiv_2408_14308.eq_of_mem_extremePoints_convexHull_of_isDomConvexComb`,
  `Papers.arxiv_2408_14308.mem_convexityPoints_of_mem_extremePoints_convexHull`,
  `Papers.arxiv_2408_14308.convexityPoints_eq_setOf_eq_erealLowerEnvelope`: points of convexity
  `A_f`, extreme points of `convexHull ℝ {z | f z ≠ ⊤}`, and characterization `A_f = {x | f x =
  f̆ x}`.
* `Papers.arxiv_2408_14308.exists_fin_succ_convexComb_of_mem_convexHull_euclidean`,
  `Papers.arxiv_2408_14308.exists_finrank_succ_isDomConvexComb_le`: Carathéodory's theorem on `ℝⁿ`
  and `(finrank ℝ E + 1)`-term objective reduction for effective-domain convex combinations.
* `Papers.arxiv_2408_14308.erealLowerEnvelope_eq_of_isMinOn_univ`,
  `Papers.arxiv_2408_14308.isMinOn_univ_erealLowerEnvelope`,
  `Papers.arxiv_2408_14308.isProperEReal_erealLowerEnvelope_of_isMinOn_univ`,
  `Papers.arxiv_2408_14308.isUniqueGlobalMin_erealLowerEnvelope`,
  `Papers.arxiv_2408_14308.isUniqueGlobalMin_erealLowerEnvelope_euclidean`: minimizer preservation
  and sufficiency for unique-minimizer preservation on finite-dimensional normed spaces and `ℝⁿ`.
* `Papers.arxiv_2408_14308.nonLscEnvelopeWitness`,
  `Papers.arxiv_2408_14308.unboundedDomEnvelopeWitness`: explicit counterexamples on
  `EuclideanSpace ℝ (Fin 1)` proving the necessity of lower semicontinuity and bounded effective
  domain.

## Source correspondence

Adapted from Andrew J. Young, *Directional descent*, `arXiv:2408.14308` (`2025-09-18` revision):
* Section 2 (lines 50–56): `erealLowerEnvelope`, `convex_epigraph_erealLowerEnvelope`,
  `erealLowerEnvelope_le_self`, `erealLowerEnvelope_eq_sSup_ne_bot`,
  `convex_epigraph_iff_convexOn_toReal`.
* Section 2, Lemma 1 (`\label{lemma_lower_convex_envelope}`, lines 61–73) and Section 6.1
  (lines 414–440): `IsDomConvexComb`, `exists_isDomConvexComb_iff_mem_convexHull`,
  `erealLowerEnvelope_eq_sInf_domConvexComb`, `setOf_erealLowerEnvelope_ne_top`.
* Section 2 (lines 75–83) and Corollary 2 (`\label{corollary_lce_points}`, lines 84–90):
  `IsConvexAtPoint`, `convexityPoints`, `mem_convexityPoints_of_notMem_convexHull`,
  `eq_of_mem_extremePoints_convexHull_of_isDomConvexComb`,
  `mem_convexityPoints_of_mem_extremePoints_convexHull`,
  `convexityPoints_eq_setOf_eq_erealLowerEnvelope`, `mem_convexityPoints_iff_eq_erealLowerEnvelope`.
* Section 3.1 (line 100), Theorem 3 (lines 104–130):
  `erealLowerEnvelope_eq_of_isMinOn_univ`, `isMinOn_univ_erealLowerEnvelope`,
  `isProperEReal_erealLowerEnvelope_of_isMinOn_univ`,
  `isUniqueGlobalMin_erealLowerEnvelope`, `isUniqueGlobalMin_erealLowerEnvelope_euclidean`.
* Section 3.1, necessity of lower semicontinuity (lines 132–141):
  `nonLscEnvelopeWitness`, `isProperEReal_nonLscEnvelopeWitness`,
  `isBounded_dom_nonLscEnvelopeWitness`, `isUniqueGlobalMin_nonLscEnvelopeWitness`,
  `not_lowerSemicontinuous_nonLscEnvelopeWitness`,
  `erealLowerEnvelope_nonLscEnvelopeWitness_eq_zero`,
  `not_exists_isUniqueGlobalMin_erealLowerEnvelope_nonLscEnvelopeWitness`.
* Section 3.1, necessity of bounded effective domain (lines 143–151):
  `unboundedDomEnvelopeWitness`, `isProperEReal_unboundedDomEnvelopeWitness`,
  `lowerSemicontinuous_unboundedDomEnvelopeWitness`,
  `isUniqueGlobalMin_unboundedDomEnvelopeWitness`,
  `not_isBounded_dom_unboundedDomEnvelopeWitness`,
  `erealLowerEnvelope_unboundedDomEnvelopeWitness`,
  `not_exists_isUniqueGlobalMin_erealLowerEnvelope_unboundedDomEnvelopeWitness`.
* Section 5, Theorem 8 (`\label{theorem_caratheodory}`, lines 389–398):
  `exists_fin_succ_convexComb_of_mem_convexHull_euclidean`,
  `exists_finrank_succ_isDomConvexComb_le`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2408_14308

/-! ### Properness and Unique Global Minimizers -/

section ProperAndMin

/-- An extended-real function `f : X → EReal` is proper if it never takes the value `⊥` and is
strictly less than `⊤` at least at one point. -/
def IsProperEReal {X : Type*} (f : X → EReal) : Prop :=
  (∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤

theorem isProperEReal_def {X : Type*} (f : X → EReal) :
    IsProperEReal f ↔ (∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤ := Iff.rfl
@[simp, grind =]
theorem isProperEReal_iff {X : Type*} {f : X → EReal} :
    IsProperEReal f ↔ (∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤ := Iff.rfl
/-- Every value of a proper extended-real function is distinct from `⊥`. -/
theorem IsProperEReal.ne_bot {X : Type*} {f : X → EReal} (hf : IsProperEReal f) (x : X) :
    f x ≠ ⊥ := hf.1 x
/-- A proper extended-real function attains a value distinct from `⊤`. -/
theorem IsProperEReal.exists_ne_top {X : Type*} {f : X → EReal} (hf : IsProperEReal f) :
    ∃ x, f x ≠ ⊤ := hf.2

/-- A point `xStar : α` is the unique global minimizer of `f : α → β` if `xStar` minimizes `f` on
`Set.univ` and every global minimizer of `f` on `Set.univ` equals `xStar`. -/
def IsUniqueGlobalMin {α β : Type*} [Preorder β] (f : α → β) (xStar : α) : Prop :=
  IsMinOn f Set.univ xStar ∧ ∀ y, IsMinOn f Set.univ y → y = xStar

theorem isUniqueGlobalMin_def {α β : Type*} [Preorder β] (f : α → β) (xStar : α) :
    IsUniqueGlobalMin f xStar ↔
      IsMinOn f Set.univ xStar ∧ ∀ y, IsMinOn f Set.univ y → y = xStar := Iff.rfl
/-- The unique global minimizer minimizes `f` on `Set.univ`. -/
theorem IsUniqueGlobalMin.isMinOn {α β : Type*} [Preorder β] {f : α → β} {xStar : α}
    (h : IsUniqueGlobalMin f xStar) : IsMinOn f Set.univ xStar := h.1
/-- Any global minimizer of `f` on `Set.univ` coincides with the unique global minimizer. -/
theorem IsUniqueGlobalMin.eq_of_isMinOn {α β : Type*} [Preorder β] {f : α → β} {xStar y : α}
    (h : IsUniqueGlobalMin f xStar) (hy : IsMinOn f Set.univ y) : y = xStar := h.2 y hy
/-- At every point `x ≠ xStar`, `f xStar < f x` whenever `xStar` is the unique global minimizer. -/
theorem IsUniqueGlobalMin.lt_of_ne {α β : Type*} [Preorder β] {f : α → β} {xStar x : α}
    (h : IsUniqueGlobalMin f xStar) (hx : x ≠ xStar) : f xStar < f x :=
  lt_iff_le_not_ge.mpr ⟨h.1 (mem_univ x), fun hle ↦ hx (h.2 x fun _ hz ↦ hle.trans (h.1 hz))⟩

@[simp, grind =]
theorem isUniqueGlobalMin_iff_forall_ne_lt {α β : Type*} [LinearOrder β] {f : α → β}
    {xStar : α} : IsUniqueGlobalMin f xStar ↔ ∀ x ≠ xStar, f xStar < f x := by
  refine ⟨fun h x hx ↦ h.lt_of_ne hx, fun h ↦ ⟨fun x _ ↦ ?_, fun y hy ↦ ?_⟩⟩
  · rcases eq_or_ne x xStar with rfl | hx
    · exact le_rfl
    · exact (h x hx).le
  · by_contra hne; exact (h y hne).not_ge (hy (mem_univ xStar))

/-- Existence and uniqueness of a global minimizer on `Set.univ` is equivalent to the existence of
a point satisfying `IsUniqueGlobalMin`. -/
theorem existsUnique_isMinOn_univ_iff {α β : Type*} [Preorder β] {f : α → β} :
    (∃! xStar, IsMinOn f Set.univ xStar) ↔ ∃ xStar, IsUniqueGlobalMin f xStar := Iff.rfl

end ProperAndMin

/-! ### Lower Convex Envelope via Real Epigraphs -/

section EnvelopeBasic

variable {X : Type*} [AddCommMonoid X] [SMul ℝ X]

/-- The lower convex envelope `f̆` of an extended-real function `f : X → EReal`, defined pointwise
as the supremum of `h x` over all extended-real minorants `h ≤ f` whose real epigraph
`{p : X × ℝ | h p.1 ≤ p.2}` is convex. -/
noncomputable def erealLowerEnvelope (f : X → EReal) (x : X) : EReal :=
  sSup {y : EReal | ∃ h : X → EReal, Convex ℝ {p : X × ℝ | h p.1 ≤ p.2} ∧ h ≤ f ∧ h x = y}

theorem erealLowerEnvelope_def (f : X → EReal) (x : X) :
    erealLowerEnvelope f x =
      sSup {y : EReal | ∃ h : X → EReal,
        Convex ℝ {p : X × ℝ | h p.1 ≤ p.2} ∧ h ≤ f ∧ h x = y} := by rfl
/-- Every minorant `h ≤ f` with convex real epigraph is bounded above by `erealLowerEnvelope f`. -/
theorem le_erealLowerEnvelope_of_convex_epigraph {f h : X → EReal}
    (hconv : Convex ℝ {p : X × ℝ | h p.1 ≤ p.2}) (hle : h ≤ f) (x : X) :
    h x ≤ erealLowerEnvelope f x := le_sSup ⟨h, hconv, hle, rfl⟩
/-- The lower convex envelope of `f` is bounded above pointwise by `f`. -/
theorem erealLowerEnvelope_le_self (f : X → EReal) (x : X) :
    erealLowerEnvelope f x ≤ f x := sSup_le fun _ ⟨_, _, hle, heq⟩ ↦ heq ▸ hle x

/-- The lower convex envelope has a convex real epigraph, being the pointwise supremum of
functions with convex real epigraphs. -/
theorem convex_epigraph_erealLowerEnvelope (f : X → EReal) :
    Convex ℝ {p : X × ℝ | erealLowerEnvelope f p.1 ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [mem_ofPred_eq] at hp₁ hp₂ ⊢
  refine sSup_le fun _ ⟨h, hconv, hle, heq⟩ ↦ heq ▸ hconv
    ((le_erealLowerEnvelope_of_convex_epigraph hconv hle p₁.1).trans hp₁)
    ((le_erealLowerEnvelope_of_convex_epigraph hconv hle p₂.1).trans hp₂) ha hb hab

/-- A function with convex real epigraph equals its own lower convex envelope. -/
theorem erealLowerEnvelope_eq_self_of_convex_epigraph {f : X → EReal}
    (hconv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2}) : erealLowerEnvelope f = f :=
  funext fun x ↦ le_antisymm (erealLowerEnvelope_le_self f x)
    (le_erealLowerEnvelope_of_convex_epigraph hconv le_rfl x)
/-- Taking the lower convex envelope is monotone with respect to the pointwise order. -/
theorem erealLowerEnvelope_mono {f₁ f₂ : X → EReal} (hle : f₁ ≤ f₂) :
    erealLowerEnvelope f₁ ≤ erealLowerEnvelope f₂ :=
  fun _ ↦ sSup_le_sSup fun _ ⟨h, hconv, hf₁, hy⟩ ↦ ⟨h, hconv, hf₁.trans hle, hy⟩
/-- Taking the lower convex envelope is idempotent. -/
@[simp] theorem erealLowerEnvelope_idem (f : X → EReal) :
    erealLowerEnvelope (erealLowerEnvelope f) = erealLowerEnvelope f :=
  erealLowerEnvelope_eq_self_of_convex_epigraph (convex_epigraph_erealLowerEnvelope f)

/-- When `erealLowerEnvelope f` never takes the value `⊥`, restricting the supremum to minorants
that never take the value `⊥` leaves `erealLowerEnvelope f x` unchanged. -/
theorem erealLowerEnvelope_eq_sSup_ne_bot {f : X → EReal}
    (hbot : ∀ z, erealLowerEnvelope f z ≠ ⊥) (x : X) :
    erealLowerEnvelope f x = sSup {y : EReal | ∃ h : X → EReal,
      Convex ℝ {p : X × ℝ | h p.1 ≤ p.2} ∧ (∀ z, h z ≠ ⊥) ∧ h ≤ f ∧ h x = y} :=
  le_antisymm
    (le_sSup ⟨erealLowerEnvelope f, convex_epigraph_erealLowerEnvelope f, hbot,
      erealLowerEnvelope_le_self f, rfl⟩)
    (sSup_le_sSup fun _ ⟨h, hc, _, hle, hy⟩ ↦ ⟨h, hc, hle, hy⟩)

/-- For an extended-real function `h` that never takes the value `⊥`, convexity of the real
epigraph `{p : X × ℝ | h p.1 ≤ p.2}` is equivalent to convexity of `x ↦ (h x).toReal` on the
effective domain `{x | h x ≠ ⊤}`. -/
theorem convex_epigraph_iff_convexOn_toReal {h : X → EReal} (hbot : ∀ x, h x ≠ ⊥) :
    Convex ℝ {p : X × ℝ | h p.1 ≤ p.2} ↔ ConvexOn ℝ {x | h x ≠ ⊤} (fun x ↦ (h x).toReal) := by
  classical
  rw [TauCeti.convexOn_iff_convex_epigraph_ite]; congr! 3 with p
  by_cases hp : h p.1 = ⊤ <;> simp [hp, EReal.coe_toReal _ (hbot p.1)]

end EnvelopeBasic

/-! ### Effective-Domain Convex Combinations and Envelope Representation -/

section DomConvexComb

/-- A pair `(lam, pts)` of `m` real weights and `m` points in `X` belongs to the effective-domain
convex-combination set `C(x, f)` if all weights are nonnegative, sum to `1`, every point lies in
the effective domain `{z | f z ≠ ⊤}`, and `∑ k, lam k • pts k = x`. -/
def IsDomConvexComb {X : Type*} [AddCommMonoid X] [SMul ℝ X] (f : X → EReal) (x : X)
    (m : ℕ) (lam : Fin m → ℝ) (pts : Fin m → X) : Prop :=
  (∀ k, 0 ≤ lam k) ∧ (∑ k, lam k = 1) ∧ (∀ k, f (pts k) ≠ ⊤) ∧ ∑ k, lam k • pts k = x

theorem isDomConvexComb_def {X : Type*} [AddCommMonoid X] [SMul ℝ X] (f : X → EReal) (x : X)
    (m : ℕ) (lam : Fin m → ℝ) (pts : Fin m → X) :
    IsDomConvexComb f x m lam pts ↔
      (∀ k, 0 ≤ lam k) ∧ (∑ k, lam k = 1) ∧ (∀ k, f (pts k) ≠ ⊤) ∧ ∑ k, lam k • pts k = x :=
  Iff.rfl

@[simp, grind =]
theorem isDomConvexComb_iff {X : Type*} [AddCommMonoid X] [SMul ℝ X] {f : X → EReal} {x : X}
    {m : ℕ} {lam : Fin m → ℝ} {pts : Fin m → X} :
    IsDomConvexComb f x m lam pts ↔
      (∀ k, 0 ≤ lam k) ∧ (∑ k, lam k = 1) ∧ (∀ k, f (pts k) ≠ ⊤) ∧ ∑ k, lam k • pts k = x :=
  Iff.rfl

private lemma coe_sum_toReal_eq_sum_ereal {X : Type*} {f : X → EReal} (hbot : ∀ z, f z ≠ ⊥)
    {m : ℕ} (lam : Fin m → ℝ) {pts : Fin m → X} (htop : ∀ k, f (pts k) ≠ ⊤) :
    ((∑ k : Fin m, lam k * (f (pts k)).toReal : ℝ) : EReal) =
      ∑ k : Fin m, (lam k : EReal) * f (pts k) := by
  have hcoe : ∀ s : Finset (Fin m),
      ((∑ k ∈ s, lam k * (f (pts k)).toReal : ℝ) : EReal) =
        ∑ k ∈ s, (lam k : EReal) * f (pts k) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih, EReal.coe_mul,
        EReal.coe_toReal (htop a) (hbot (pts a))]
  exact hcoe Finset.univ

private lemma ereal_le_coe_of_forall_pos_add {u : EReal} {r : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → u ≤ ((r + ε : ℝ) : EReal)) : u ≤ (r : EReal) := by
  induction u with
  | bot => exact bot_le
  | top => exact (not_le_of_gt (EReal.coe_lt_top (r + 1)) (h 1 one_pos)).elim
  | coe s =>
    rw [EReal.coe_le_coe_iff]
    by_contra hlt
    push Not at hlt
    linarith [EReal.coe_le_coe_iff.mp (h ((s - r) / 2) (by linarith))]

/-- The set `C(x, f)` of effective-domain convex combinations representing `x` is nonempty if and
only if `x` belongs to the convex hull of the effective domain `{z | f z ≠ ⊤}`. -/
theorem exists_isDomConvexComb_iff_mem_convexHull {X : Type*} [AddCommGroup X] [Module ℝ X]
    {f : X → EReal} {x : X} :
    (∃ (m : ℕ) (lam : Fin m → ℝ) (pts : Fin m → X), IsDomConvexComb f x m lam pts) ↔
      x ∈ convexHull ℝ {z : X | f z ≠ ⊤} := by
  refine ⟨fun ⟨m, lam, pts, h0, h1, htop, hsum⟩ ↦ hsum ▸
    (convex_convexHull ℝ {z : X | f z ≠ ⊤}).sum_mem (fun k _ ↦ h0 k) h1
      fun k _ ↦ subset_convexHull ℝ {z : X | f z ≠ ⊤} (htop k), fun hx ↦ ?_⟩
  rw [mem_convexHull_iff_exists_fintype] at hx
  obtain ⟨ι, _, w, z, hw0, hw1, hzs, hsum⟩ := hx
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, w ∘ e.symm, z ∘ e.symm, fun k ↦ hw0 (e.symm k), ?_,
    fun k ↦ hzs (e.symm k), ?_⟩
  · simpa [Function.comp_def] using (Equiv.sum_comp e.symm w).trans hw1
  · simpa [Function.comp_def] using (Equiv.sum_comp e.symm fun i ↦ w i • z i).trans hsum

/-- Explicit convex-combination characterization of the lower convex envelope: for `f : X → EReal`
never taking the value `⊥`, `erealLowerEnvelope f x` is the infimum of `∑ k, lam k * f (pts k)`
over all effective-domain convex combinations `(lam, pts)` representing `x` (with the infimum of
the empty set equal to `⊤`). -/
theorem erealLowerEnvelope_eq_sInf_domConvexComb {X : Type*} [AddCommGroup X] [Module ℝ X]
    {f : X → EReal} (hbot : ∀ z, f z ≠ ⊥) (x : X) :
    erealLowerEnvelope f x =
      sInf {v : EReal | ∃ (m : ℕ) (lam : Fin m → ℝ) (pts : Fin m → X),
        IsDomConvexComb f x m lam pts ∧ (∑ k : Fin m, (lam k : EReal) * f (pts k)) = v} := by
  let g : X → EReal := fun z ↦
    sInf {v : EReal | ∃ (m : ℕ) (lam : Fin m → ℝ) (pts : Fin m → X),
      IsDomConvexComb f z m lam pts ∧ (∑ k : Fin m, (lam k : EReal) * f (pts k)) = v}
  change erealLowerEnvelope f x = g x
  refine le_antisymm ?_ ?_
  · refine le_sInf fun v ⟨m, lam, pts, ⟨h0, h1, htop, hsum⟩, hv⟩ ↦ ?_
    rw [← hv, ← coe_sum_toReal_eq_sum_ereal hbot lam htop]
    refine sSup_le fun _ ⟨h, hconv, hle, heq⟩ ↦ heq ▸ ?_
    have hcomb := hconv.sum_mem (fun k _ ↦ h0 k) h1 fun k (_ : k ∈ Finset.univ) ↦
      show (pts k, (f (pts k)).toReal) ∈ {p : X × ℝ | h p.1 ≤ p.2} by
        rw [mem_ofPred_eq, EReal.coe_toReal (htop k) (hbot (pts k))]; exact hle (pts k)
    rw [mem_ofPred_eq] at hcomb
    have hfst : (∑ k : Fin m, lam k • (pts k, (f (pts k)).toReal)).1 = x := by
      simpa [Prod.fst_sum] using hsum
    have hsnd : (∑ k : Fin m, lam k • (pts k, (f (pts k)).toReal)).2 =
        ∑ k : Fin m, lam k * (f (pts k)).toReal := by simp [Prod.snd_sum, smul_eq_mul]
    rwa [hfst, hsnd] at hcomb
  · have hg_le : g ≤ f := fun z ↦ by
      by_cases hfz : f z = ⊤
      · simp [hfz]
      · exact sInf_le ⟨1, fun _ ↦ 1, fun _ ↦ z,
          ⟨fun _ ↦ zero_le_one, by simp, fun _ ↦ hfz, by simp⟩, by simp⟩
    have hg_conv : Convex ℝ {p : X × ℝ | g p.1 ≤ p.2} := by
      intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      rw [mem_ofPred_eq] at hp₁ hp₂ ⊢
      rw [show ((a • p₁ + b • p₂).2 : EReal) = ((a * p₁.2 + b * p₂.2 : ℝ) : EReal) by
        simp [smul_eq_mul]]
      refine ereal_le_coe_of_forall_pos_add fun ε hε ↦ ?_
      obtain ⟨_, ⟨m₁, lam₁, pts₁, hc₁, rfl⟩, hv₁⟩ :=
        sInf_lt_iff.mp (hp₁.trans_lt (EReal.coe_lt_coe_iff.mpr (show p₁.2 < p₁.2 + ε by linarith)))
      obtain ⟨_, ⟨m₂, lam₂, pts₂, hc₂, rfl⟩, hv₂⟩ :=
        sInf_lt_iff.mp (hp₂.trans_lt (EReal.coe_lt_coe_iff.mpr (show p₂.2 < p₂.2 + ε by linarith)))
      rw [← coe_sum_toReal_eq_sum_ereal hbot lam₁ hc₁.2.2.1, EReal.coe_lt_coe_iff] at hv₁
      rw [← coe_sum_toReal_eq_sum_ereal hbot lam₂ hc₂.2.2.1, EReal.coe_lt_coe_iff] at hv₂
      let lam : Fin (m₁ + m₂) → ℝ := Fin.addCases (fun i ↦ a * lam₁ i) (fun j ↦ b * lam₂ j)
      let pts : Fin (m₁ + m₂) → X := Fin.addCases pts₁ pts₂
      have hc : IsDomConvexComb f (a • p₁.1 + b • p₂.1) (m₁ + m₂) lam pts := by
        refine ⟨fun k ↦ Fin.addCases (motive := fun k ↦ 0 ≤ lam k)
          (fun i ↦ by simp [lam, mul_nonneg ha (hc₁.1 i)])
          (fun j ↦ by simp [lam, mul_nonneg hb (hc₂.1 j)]) k, ?_,
          fun k ↦ Fin.addCases (motive := fun k ↦ f (pts k) ≠ ⊤)
            (fun i ↦ by simp [pts, hc₁.2.2.1 i])
            (fun j ↦ by simp [pts, hc₂.2.2.1 j]) k, ?_⟩
        · simp only [Fin.sum_univ_add, lam, Fin.addCases_left, Fin.addCases_right,
            ← Finset.mul_sum, hc₁.2.1, hc₂.2.1, mul_one, hab]
        · simp only [Fin.sum_univ_add, lam, pts, Fin.addCases_left, Fin.addCases_right,
            mul_smul, ← Finset.smul_sum, hc₁.2.2.2, hc₂.2.2.2]
      have hle_comb : g (a • p₁.1 + b • p₂.1) ≤ ∑ k : Fin (m₁ + m₂), (lam k : EReal) * f (pts k) :=
        sInf_le ⟨m₁ + m₂, lam, pts, hc, rfl⟩
      refine hle_comb.trans ?_
      rw [← coe_sum_toReal_eq_sum_ereal hbot lam hc.2.2.1, EReal.coe_le_coe_iff,
        Fin.sum_univ_add]
      simp only [lam, pts, Fin.addCases_left, Fin.addCases_right, mul_assoc, ← Finset.mul_sum]
      nlinarith
    exact le_erealLowerEnvelope_of_convex_epigraph hg_conv hg_le x

/-- When `f` never takes the value `⊥`, the effective domain `{x | erealLowerEnvelope f x ≠ ⊤}` of
the lower convex envelope is the convex hull of the effective domain `{x | f x ≠ ⊤}` of `f`. -/
theorem setOf_erealLowerEnvelope_ne_top {X : Type*} [AddCommGroup X] [Module ℝ X]
    {f : X → EReal} (hbot : ∀ z, f z ≠ ⊥) :
    {x : X | erealLowerEnvelope f x ≠ ⊤} = convexHull ℝ {x : X | f x ≠ ⊤} := by
  ext x
  rw [mem_ofPred_eq, ← exists_isDomConvexComb_iff_mem_convexHull,
    erealLowerEnvelope_eq_sInf_domConvexComb hbot x]
  refine ⟨fun hne ↦ ?_, fun ⟨m, lam, pts, hc⟩ ↦ ?_⟩
  · by_contra hno
    have hemp : {v : EReal | ∃ (m : ℕ) (lam : Fin m → ℝ) (pts : Fin m → X),
        IsDomConvexComb f x m lam pts ∧ (∑ k : Fin m, (lam k : EReal) * f (pts k)) = v} = ∅ :=
      eq_empty_of_forall_notMem fun _ ⟨m, lam, pts, hc, _⟩ ↦ hno ⟨m, lam, pts, hc⟩
    exact hne (by rw [hemp, sInf_empty])
  · refine ne_top_of_le_ne_top (EReal.coe_ne_top (∑ k, lam k * (f (pts k)).toReal)) ?_
    rw [coe_sum_toReal_eq_sum_ereal hbot lam hc.2.2.1]
    exact sInf_le ⟨m, lam, pts, hc, rfl⟩

end DomConvexComb

/-! ### Points of Convexity and Extreme Points -/

section ConvexityPoints

/-- An extended-real function `f : X → EReal` is convex at a point `x` if `f x` is bounded above by
`∑ k, lam k * f (pts k)` for every effective-domain convex combination `(lam, pts)` in `C(x, f)`. -/
def IsConvexAtPoint {X : Type*} [AddCommMonoid X] [SMul ℝ X] (f : X → EReal) (x : X) : Prop :=
  ∀ (m : ℕ) (lam : Fin m → ℝ) (pts : Fin m → X),
    IsDomConvexComb f x m lam pts → f x ≤ ∑ k : Fin m, (lam k : EReal) * f (pts k)

theorem isConvexAtPoint_def {X : Type*} [AddCommMonoid X] [SMul ℝ X] (f : X → EReal) (x : X) :
    IsConvexAtPoint f x ↔ ∀ (m : ℕ) (lam : Fin m → ℝ) (pts : Fin m → X),
      IsDomConvexComb f x m lam pts → f x ≤ ∑ k : Fin m, (lam k : EReal) * f (pts k) := Iff.rfl

/-- The set `A_f` of points where `f : X → EReal` is convex. -/
def convexityPoints {X : Type*} [AddCommMonoid X] [SMul ℝ X] (f : X → EReal) : Set X :=
  {x | IsConvexAtPoint f x}

theorem convexityPoints_def {X : Type*} [AddCommMonoid X] [SMul ℝ X] (f : X → EReal) :
    convexityPoints f = {x | IsConvexAtPoint f x} := by rfl
@[simp, grind =]
theorem mem_convexityPoints_iff {X : Type*} [AddCommMonoid X] [SMul ℝ X]
    {f : X → EReal} {x : X} : x ∈ convexityPoints f ↔ IsConvexAtPoint f x := Iff.rfl

/-- Every point outside `convexHull ℝ {z | f z ≠ ⊤}` has an empty effective-domain
convex-combination set `C(x, f)` and therefore belongs to `convexityPoints f`. -/
theorem mem_convexityPoints_of_notMem_convexHull {X : Type*} [AddCommGroup X] [Module ℝ X]
    {f : X → EReal} {x : X} (hx : x ∉ convexHull ℝ {z : X | f z ≠ ⊤}) : x ∈ convexityPoints f :=
  fun m lam pts hc ↦ (hx (exists_isDomConvexComb_iff_mem_convexHull.mp ⟨m, lam, pts, hc⟩)).elim

/-- If `x` is an extreme point of `convexHull ℝ {z | f z ≠ ⊤}`, then every effective-domain convex
combination representing `x` assigns `pts k = x` to every index `k` with `0 < lam k`. -/
theorem eq_of_mem_extremePoints_convexHull_of_isDomConvexComb {X : Type*}
    [AddCommGroup X] [Module ℝ X] {f : X → EReal} {x : X}
    (hx : x ∈ (convexHull ℝ {z : X | f z ≠ ⊤}).extremePoints ℝ) {m : ℕ}
    {lam : Fin m → ℝ} {pts : Fin m → X} (hc : IsDomConvexComb f x m lam pts)
    {k : Fin m} (hk : 0 < lam k) : pts k = x := by
  classical
  let C : Set X := convexHull ℝ {z : X | f z ≠ ⊤}
  have hptsC : ∀ i, pts i ∈ C := fun i ↦ subset_convexHull ℝ _ (hc.2.2.1 i)
  have hle1 : lam k ≤ 1 := hc.2.1 ▸ Finset.single_le_sum (fun i _ ↦ hc.1 i) (Finset.mem_univ k)
  rcases eq_or_lt_of_le hle1 with heq1 | hlt1
  · have hzero : ∀ i ∈ Finset.univ.erase k, lam i = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hc.1 i).mp ?_
      linarith [Finset.add_sum_erase Finset.univ lam (Finset.mem_univ k), hc.2.1]
    have hcomb := hc.2.2.2
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ lam i • pts i) (Finset.mem_univ k),
      Finset.sum_eq_zero fun i hi ↦ by simp [hzero i hi]] at hcomb
    simpa [heq1] using hcomb
  · let s : ℝ := 1 - lam k
    have hs : 0 < s := sub_pos.mpr hlt1
    have hsum_erase : ∑ i ∈ Finset.univ.erase k, lam i = s := by
      linarith [Finset.add_sum_erase Finset.univ lam (Finset.mem_univ k), hc.2.1]
    let y : X := ∑ i ∈ Finset.univ.erase k, (s⁻¹ * lam i) • pts i
    have hyC : y ∈ C := (convex_convexHull ℝ _).sum_mem
      (fun i _ ↦ mul_nonneg (inv_nonneg.mpr hs.le) (hc.1 i))
      (by rw [← Finset.mul_sum, hsum_erase, inv_mul_cancel₀ hs.ne']) fun i _ ↦ hptsC i
    refine (mem_extremePoints_iff_left.mp hx).2 (pts k) (hptsC k) y hyC ⟨lam k, s, hk, hs,
      by ring, ?_⟩
    dsimp only [y]
    rw [Finset.smul_sum, Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul],
      Finset.add_sum_erase Finset.univ (fun i ↦ lam i • pts i) (Finset.mem_univ k)]
    exact hc.2.2.2

/-- Every extreme point of `convexHull ℝ {z | f z ≠ ⊤}` lies in `{z | f z ≠ ⊤}` and is a point of
convexity of `f`. -/
theorem mem_convexityPoints_of_mem_extremePoints_convexHull {X : Type*}
    [AddCommGroup X] [Module ℝ X] {f : X → EReal} {x : X}
    (hx : x ∈ (convexHull ℝ {z : X | f z ≠ ⊤}).extremePoints ℝ) :
    f x ≠ ⊤ ∧ x ∈ convexityPoints f := by
  have hfx_top : f x ≠ ⊤ := extremePoints_convexHull_subset hx
  refine ⟨hfx_top, fun m lam pts hc ↦ ?_⟩
  by_cases hfx_bot : f x = ⊥
  · simp [hfx_bot]
  · have hsum : ∑ k : Fin m, (lam k : EReal) * f (pts k) =
        ∑ k : Fin m, (lam k : EReal) * (fun _ : X ↦ f x) (pts k) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rcases eq_or_lt_of_le (hc.1 k) with hk0 | hkpos
        · simp [← hk0]
        · rw [eq_of_mem_extremePoints_convexHull_of_isDomConvexComb hx hc hkpos]
    rw [hsum, ← coe_sum_toReal_eq_sum_ereal (f := fun _ : X ↦ f x) (pts := pts)
      (fun _ ↦ hfx_bot) lam (fun _ ↦ hfx_top), ← Finset.sum_mul, hc.2.1, one_mul,
      EReal.coe_toReal hfx_top hfx_bot]

/-- For `f : X → EReal` never taking the value `⊥`, a point `x` belongs to `convexityPoints f` if
and only if `f x = erealLowerEnvelope f x`. -/
theorem mem_convexityPoints_iff_eq_erealLowerEnvelope {X : Type*}
    [AddCommGroup X] [Module ℝ X] {f : X → EReal} (hbot : ∀ z, f z ≠ ⊥) {x : X} :
    x ∈ convexityPoints f ↔ f x = erealLowerEnvelope f x := by
  refine ⟨fun hx ↦ le_antisymm ?_ (erealLowerEnvelope_le_self f x), fun heq m lam pts hc ↦ ?_⟩
  · rw [erealLowerEnvelope_eq_sInf_domConvexComb hbot x]
    exact le_sInf fun _ ⟨m, lam, pts, hc, hv⟩ ↦ hv ▸ hx m lam pts hc
  · rw [heq, erealLowerEnvelope_eq_sInf_domConvexComb hbot x]
    exact sInf_le ⟨m, lam, pts, hc, rfl⟩

/-- For `f : X → EReal` never taking the value `⊥`, the set `convexityPoints f` of points where `f`
is convex equals `{x | f x = erealLowerEnvelope f x}`. -/
theorem convexityPoints_eq_setOf_eq_erealLowerEnvelope {X : Type*}
    [AddCommGroup X] [Module ℝ X] {f : X → EReal} (hbot : ∀ z, f z ≠ ⊥) :
    convexityPoints f = {x | f x = erealLowerEnvelope f x} := by
  ext x
  exact mem_convexityPoints_iff_eq_erealLowerEnvelope hbot

end ConvexityPoints

/-! ### Carathéodory's Theorem and Finite-Dimensional Objective Reduction -/

section Caratheodory

private lemma exists_pos_of_sum_zero {α : Type*} {t : Finset α} {g : α → ℝ}
    (hsum : ∑ e ∈ t, g e = 0) (hne : ∃ e ∈ t, g e ≠ 0) : ∃ e ∈ t, 0 < g e := by
  by_contra hall
  push Not at hall
  obtain ⟨e₁, he₁, hge₁⟩ := hne
  have hlt := Finset.sum_lt_sum (f := g) (g := fun _ ↦ (0 : ℝ)) hall
    ⟨e₁, he₁, lt_of_le_of_ne (hall e₁ he₁) hge₁⟩
  simp only [Finset.sum_const_zero] at hlt
  linarith

private lemma sum_extend_embedding {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (emb : α ↪ β) (u : α → M) (v : β → M)
    (h0 : ∀ i, i ∉ Set.range emb → v i = 0) (heq : ∀ a, v (emb a) = u a) :
    ∑ i, v i = ∑ a, u a :=
  (Fintype.sum_of_injective emb emb.injective u v h0 fun a ↦ (heq a).symm).symm

private lemma extend_convexComb_of_card_le {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    [Module ℝ E] {n : ℕ} (hcard : Fintype.card ι ≤ n) {S : Set E} {s₀ : E} (hs₀ : s₀ ∈ S)
    {w : ι → ℝ} {z : ι → E} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hz : ∀ i, z i ∈ S) :
    ∃ (lam : Fin n → ℝ) (pts : Fin n → E),
      (∀ k, 0 ≤ lam k) ∧ (∑ k, lam k = 1) ∧ (∀ k, pts k ∈ S) ∧
        (∑ k, lam k • pts k = ∑ i, w i • z i) ∧
        ∀ f : E → ℝ, ∑ k, lam k * f (pts k) = ∑ i, w i * f (z i) := by
  classical
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card (Fin n) by simpa using hcard)
  let lam : Fin n → ℝ := Function.extend emb w 0
  let pts : Fin n → E := Function.extend emb z (fun _ ↦ s₀)
  refine ⟨lam, pts, fun k ↦ ?_, ?_, fun k ↦ ?_, ?_, fun f ↦ ?_⟩
  · by_cases hk : ∃ i, emb i = k
    · obtain ⟨i, rfl⟩ := hk; simpa [lam, emb.injective.extend_apply] using hw0 i
    · simp [lam, Function.extend_apply' _ _ _ hk]
  · rw [← hw1]
    exact sum_extend_embedding emb w lam
      (fun k hk ↦ Function.extend_apply' _ _ _ hk) fun i ↦ emb.injective.extend_apply _ _ i
  · by_cases hk : ∃ i, emb i = k
    · obtain ⟨i, rfl⟩ := hk; simpa [pts, emb.injective.extend_apply] using hz i
    · simpa [pts, Function.extend_apply' _ _ _ hk] using hs₀
  · exact sum_extend_embedding emb (fun i ↦ w i • z i) (fun k ↦ lam k • pts k)
      (fun k hk ↦ by simp [lam, Function.extend_apply' _ _ _ hk])
      fun i ↦ by simp [lam, pts, emb.injective.extend_apply]
  · exact sum_extend_embedding emb (fun i ↦ w i * f (z i)) (fun k ↦ lam k * f (pts k))
      (fun k hk ↦ by simp [lam, Function.extend_apply' _ _ _ hk])
      fun i ↦ by simp [lam, pts, emb.injective.extend_apply]

private lemma reduce_real_convexComb_finrank_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (f : E → ℝ) {m : ℕ}
    {v : Fin m → ℝ} {q : Fin m → E} (hv0 : ∀ j, 0 ≤ v j) (hv1 : ∑ j, v j = 1)
    (hq : ∀ j, q j ∈ S) :
    ∃ (w : Fin (Module.finrank ℝ E + 1) → ℝ) (p : Fin (Module.finrank ℝ E + 1) → E),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, p i ∈ S) ∧
        (∑ i, w i • p i = ∑ j, v j • q j) ∧ (∑ i, w i * f (p i) ≤ ∑ j, v j * f (q j)) := by
  classical
  set x : E := ∑ j, v j • q j
  have hred : ∀ (t : Finset E), (↑t : Set E) ⊆ S → ∀ (a : E → ℝ),
      (∀ e ∈ t, 0 ≤ a e) → (∑ e ∈ t, a e = 1) → (∑ e ∈ t, a e • e = x) →
        ∃ (t' : Finset E) (b : E → ℝ), (↑t' : Set E) ⊆ S ∧ t'.card ≤ Module.finrank ℝ E + 1 ∧
          (∀ e ∈ t', 0 ≤ b e) ∧ (∑ e ∈ t', b e = 1) ∧ (∑ e ∈ t', b e • e = x) ∧
          (∑ e ∈ t', b e * f e ≤ ∑ e ∈ t, a e * f e) := by
    intro t
    induction t using Finset.strongInduction with | H t ih =>
    intro htS a ha0 ha1 hax
    by_cases hcard : t.card ≤ Module.finrank ℝ E + 1
    · exact ⟨t, a, htS, hcard, ha0, ha1, hax, le_rfl⟩
    · have hnot : ¬ AffineIndependent ℝ ((↑) : t → E) := fun hind ↦ hcard <| by
        simpa [Fintype.card_coe] using
          hind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      obtain ⟨g, hg_c, hg_s, e₁, he₁, hge₁⟩ :=
        exists_nontrivial_relation_sum_zero_of_not_affine_ind hnot
      have hex_g : ∃ g' : E → ℝ, (∑ e ∈ t, g' e • e = 0) ∧ (∑ e ∈ t, g' e = 0) ∧
          (0 ≤ ∑ e ∈ t, g' e * f e) ∧ ∃ e ∈ t, 0 < g' e := by
        by_cases hgf : 0 ≤ ∑ e ∈ t, g e * f e
        · exact ⟨g, hg_c, hg_s, hgf, exists_pos_of_sum_zero hg_s ⟨e₁, he₁, hge₁⟩⟩
        · have hng_s : ∑ e ∈ t, (-g e) = 0 := by simp [hg_s]
          exact ⟨fun e ↦ -g e, by simp [neg_smul, Finset.sum_neg_distrib, hg_c], hng_s,
            by simp only [neg_mul, Finset.sum_neg_distrib]; linarith,
            exists_pos_of_sum_zero (g := fun e ↦ -g e) hng_s ⟨e₁, he₁, neg_ne_zero.mpr hge₁⟩⟩
      obtain ⟨g', hg'_c, hg'_s, hg'f, e₀, he₀, hge₀⟩ := hex_g
      obtain ⟨i₀, hi₀_m, hi₀_min⟩ := (t.filter fun e ↦ 0 < g' e).exists_min_image
        (fun e ↦ a e / g' e) ⟨e₀, Finset.mem_filter.mpr ⟨he₀, hge₀⟩⟩
      obtain ⟨hi₀_t, hgi₀⟩ := Finset.mem_filter.mp hi₀_m
      let step : ℝ := a i₀ / g' i₀
      have hstep_nn : 0 ≤ step := div_nonneg (ha0 i₀ hi₀_t) hgi₀.le
      let k : E → ℝ := fun e ↦ a e - step * g' e
      have hk_i₀ : k i₀ = 0 := by simp [k, step, div_mul_cancel₀ _ hgi₀.ne']
      have hk0 : ∀ e ∈ t.erase i₀, 0 ≤ k e := fun e he ↦ by
        have het := Finset.mem_of_mem_erase he
        by_cases hge : 0 < g' e
        · linarith [(le_div_iff₀ hge).mp (hi₀_min e (Finset.mem_filter.mpr ⟨het, hge⟩))]
        · push Not at hge
          nlinarith [ha0 e het, mul_nonpos_of_nonneg_of_nonpos hstep_nn hge]
      have hk1 : ∑ e ∈ t.erase i₀, k e = 1 := by
        rw [← zero_add (∑ e ∈ t.erase i₀, k e), ← hk_i₀, Finset.add_sum_erase _ k hi₀_t]
        simp only [k, Finset.sum_sub_distrib, ha1, ← Finset.mul_sum, hg'_s, mul_zero, sub_zero]
      have hkx : ∑ e ∈ t.erase i₀, k e • e = x := by
        rw [← zero_add (∑ e ∈ t.erase i₀, k e • e), ← zero_smul ℝ i₀, ← hk_i₀,
          Finset.add_sum_erase t (fun e ↦ k e • e) hi₀_t]
        simp only [k, sub_smul, mul_smul, Finset.sum_sub_distrib, hax, ← Finset.smul_sum,
          hg'_c, smul_zero, sub_zero]
      have hkf : ∑ e ∈ t.erase i₀, k e * f e ≤ ∑ e ∈ t, a e * f e := by
        rw [← zero_add (∑ e ∈ t.erase i₀, k e * f e), ← zero_mul (f i₀), ← hk_i₀,
          Finset.add_sum_erase t (fun e ↦ k e * f e) hi₀_t]
        have hdiff : ∑ e ∈ t, k e * f e = ∑ e ∈ t, a e * f e - step * ∑ e ∈ t, g' e * f e := by
          simp only [k, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
        nlinarith [hdiff, mul_nonneg hstep_nn hg'f]
      obtain ⟨t', b, ht'S, ht'c, hb0, hb1, hbx, hbf⟩ :=
        ih (t.erase i₀) (Finset.erase_ssubset hi₀_t)
          ((Finset.coe_subset.mpr (Finset.erase_subset i₀ t)).trans htS) k hk0 hk1 hkx
      exact ⟨t', b, ht'S, ht'c, hb0, hb1, hbx, hbf.trans hkf⟩
  let t : Finset E := Finset.univ.image q
  let a : E → ℝ := fun e ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ q j = e), v j
  have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin m)), q j ∈ t :=
    fun j _ ↦ Finset.mem_image_of_mem q (Finset.mem_univ j)
  have htS : (↑t : Set E) ⊆ S := fun e he ↦ by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he); exact hq j
  have hax : ∑ e ∈ t, a e • e = x :=
    (Finset.sum_congr rfl fun e _ ↦ by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
    ).trans (Finset.sum_fiberwise_of_maps_to hmaps (fun j ↦ v j • q j))
  have haf : ∑ e ∈ t, a e * f e = ∑ j, v j * f (q j) :=
    (Finset.sum_congr rfl fun e _ ↦ by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
    ).trans (Finset.sum_fiberwise_of_maps_to hmaps (fun j ↦ v j * f (q j)))
  obtain ⟨t', b, ht'S, ht'c, hb0, hb1, hbx, hbf⟩ := hred t htS a
    (fun _ _ ↦ Finset.sum_nonneg fun j _ ↦ hv0 j)
    ((Finset.sum_fiberwise_of_maps_to hmaps v).trans hv1) hax
  obtain ⟨e₀, he₀⟩ : t'.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hb1
  obtain ⟨w, p, hw0, hw1, hpS, hwp, hwf⟩ := extend_convexComb_of_card_le
    (ι := t') (by simpa [Fintype.card_coe] using ht'c) (ht'S (Finset.mem_coe.mpr he₀))
    (fun e ↦ hb0 e.1 e.2) (by rwa [Finset.sum_coe_sort t' b])
    (fun e ↦ ht'S (Finset.mem_coe.mpr e.2))
  refine ⟨w, p, hw0, hw1, hpS, ?_, ?_⟩
  · rw [hwp, Finset.sum_coe_sort t' (fun e ↦ b e • e), hbx]
  · rw [hwf f, Finset.sum_coe_sort t' (fun e ↦ b e * f e)]
    exact hbf.trans_eq haf

/-- Carathéodory's theorem on `ℝⁿ`: every vector in `convexHull ℝ S` for a nonempty subset `S` of
`EuclideanSpace ℝ (Fin n)` is a convex combination of `n + 1` vectors from `S`. -/
theorem exists_fin_succ_convexComb_of_mem_convexHull_euclidean {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : S.Nonempty)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ convexHull ℝ S) :
    ∃ (lam : Fin (n + 1) → ℝ) (pts : Fin (n + 1) → EuclideanSpace ℝ (Fin n)),
      (∀ k, 0 ≤ lam k) ∧ (∑ k, lam k = 1) ∧ (∀ k, pts k ∈ S) ∧ ∑ k, lam k • pts k = x := by
  classical
  obtain ⟨s₀, hs₀⟩ := hS
  obtain ⟨ι, _, z, w, hzs, hz, hw₀, hw₁, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hcard : Fintype.card ι ≤ n + 1 := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    exact hz.card_le_finrank_succ.trans
      (Nat.add_le_add_right ((Submodule.finrank_le _).trans_eq hfin) 1)
  obtain ⟨lam, pts, h0, h1, hpS, hwp, -⟩ := extend_convexComb_of_card_le hcard hs₀
    (fun i ↦ (hw₀ i).le) hw₁ (fun i ↦ hzs (mem_range_self i))
  exact ⟨lam, pts, h0, h1, hpS, hwp⟩

/-- In a finite-dimensional real vector space `E`, every effective-domain convex combination in
`C(x, f)` (for `f` never taking `⊥`) can be reduced to `Module.finrank ℝ E + 1` terms without
increasing the weighted sum `∑ k, lam k * f (pts k)`. -/
theorem exists_finrank_succ_isDomConvexComb_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {f : E → EReal} (hbot : ∀ z, f z ≠ ⊥) {x : E} {m : ℕ}
    {lam : Fin m → ℝ} {pts : Fin m → E} (hc : IsDomConvexComb f x m lam pts) :
    ∃ (lam' : Fin (Module.finrank ℝ E + 1) → ℝ) (pts' : Fin (Module.finrank ℝ E + 1) → E),
      IsDomConvexComb f x (Module.finrank ℝ E + 1) lam' pts' ∧
        (∑ i : Fin (Module.finrank ℝ E + 1), (lam' i : EReal) * f (pts' i)) ≤
          ∑ k : Fin m, (lam k : EReal) * f (pts k) := by
  obtain ⟨lam', pts', hw0, hw1, hpS, hwp, hwf⟩ :=
    reduce_real_convexComb_finrank_succ (S := {z : E | f z ≠ ⊤}) (fun z ↦ (f z).toReal)
      hc.1 hc.2.1 hc.2.2.1
  refine ⟨lam', pts', ⟨hw0, hw1, hpS, hwp.trans hc.2.2.2⟩, ?_⟩
  rw [← coe_sum_toReal_eq_sum_ereal hbot lam' hpS,
    ← coe_sum_toReal_eq_sum_ereal hbot lam hc.2.2.1, EReal.coe_le_coe_iff]
  exact hwf

end Caratheodory

/-! ### Minimizer Preservation and Sufficiency for Unique Minimizers -/

section MinimizerPreservation

private lemma convex_epigraph_const {X : Type*} [AddCommMonoid X] [SMul ℝ X] (c : EReal) :
    Convex ℝ {p : X × ℝ | c ≤ p.2} := by
  induction c with
  | bot =>
    rw [show {p : X × ℝ | (⊥ : EReal) ≤ p.2} = Set.univ by ext; simp]
    exact convex_univ
  | top =>
    rw [show {p : X × ℝ | (⊤ : EReal) ≤ p.2} = ∅ by ext; simp]
    exact convex_empty
  | coe r =>
    rw [show {p : X × ℝ | (r : EReal) ≤ p.2} = Set.univ ×ˢ Set.Ici r by ext ⟨_, _⟩; simp]
    exact convex_univ.prod (convex_Ici r)

/-- Any global minimizer of `f` on `Set.univ` is a global minimizer of `erealLowerEnvelope f` on
`Set.univ`. -/
theorem isMinOn_univ_erealLowerEnvelope {X : Type*} [AddCommMonoid X] [SMul ℝ X]
    {f : X → EReal} {xStar : X} (hmin : IsMinOn f Set.univ xStar) :
    IsMinOn (erealLowerEnvelope f) Set.univ xStar :=
  fun x _ ↦ (erealLowerEnvelope_le_self f xStar).trans
    (le_erealLowerEnvelope_of_convex_epigraph (convex_epigraph_const (f xStar))
      (fun z ↦ hmin (mem_univ z)) x)

/-- At any global minimizer `xStar` of `f` on `Set.univ`, the lower convex envelope agrees with
`f`. -/
theorem erealLowerEnvelope_eq_of_isMinOn_univ {X : Type*} [AddCommMonoid X] [SMul ℝ X]
    {f : X → EReal} {xStar : X} (hmin : IsMinOn f Set.univ xStar) :
    erealLowerEnvelope f xStar = f xStar :=
  le_antisymm (erealLowerEnvelope_le_self f xStar)
    (le_erealLowerEnvelope_of_convex_epigraph (convex_epigraph_const (f xStar))
      (fun z ↦ hmin (mem_univ z)) xStar)

/-- If `xStar` is a global minimizer of `f` with `f xStar ≠ ⊥` and `f xStar ≠ ⊤`, then
`erealLowerEnvelope f` is proper. -/
theorem isProperEReal_erealLowerEnvelope_of_isMinOn_univ {X : Type*} [AddCommMonoid X]
    [SMul ℝ X] {f : X → EReal} {xStar : X} (hbot : f xStar ≠ ⊥) (htop : f xStar ≠ ⊤)
    (hmin : IsMinOn f Set.univ xStar) :
    IsProperEReal (erealLowerEnvelope f) := by
  have heq := erealLowerEnvelope_eq_of_isMinOn_univ hmin
  refine ⟨fun x hb ↦ hbot ?_, ⟨xStar, heq.symm ▸ htop⟩⟩
  have hle : erealLowerEnvelope f xStar ≤ erealLowerEnvelope f x :=
    isMinOn_univ_erealLowerEnvelope hmin (mem_univ x)
  rw [heq, hb] at hle
  exact le_bot_iff.mp hle

/-- On a finite-dimensional real normed space `E`, if `f : E → EReal` never takes `⊥`, is lower
semicontinuous, has a bounded effective domain `{x | f x ≠ ⊤}`, and has a unique global minimizer
`xStar`, then `erealLowerEnvelope f` has the same unique global minimizer `xStar`. -/
theorem isUniqueGlobalMin_erealLowerEnvelope {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal} {xStar : E}
    (hbot : ∀ x, f x ≠ ⊥) (hlsc : LowerSemicontinuous f)
    (hbdd : Bornology.IsBounded {x | f x ≠ ⊤}) (hmin : IsUniqueGlobalMin f xStar) :
    IsUniqueGlobalMin (erealLowerEnvelope f) xStar := by
  classical
  rw [isUniqueGlobalMin_iff_forall_ne_lt]
  intro x hx
  have hmin_env : erealLowerEnvelope f xStar ≤ erealLowerEnvelope f x :=
    isMinOn_univ_erealLowerEnvelope hmin.isMinOn (mem_univ x)
  rw [erealLowerEnvelope_eq_of_isMinOn_univ hmin.isMinOn] at hmin_env ⊢
  have hfStar_top : f xStar ≠ ⊤ := (hmin.lt_of_ne hx).ne_top
  set μ : ℝ := (f xStar).toReal
  have hfStar_eq : f xStar = (μ : EReal) := (EReal.coe_toReal hfStar_top (hbot xStar)).symm
  refine lt_of_le_of_ne hmin_env fun heq ↦ hx ?_
  let m : ℕ := Module.finrank ℝ E + 1
  have hex_seq : ∀ r : ℕ, ∃ (w : Fin m → ℝ) (p : Fin m → E),
      IsDomConvexComb f x m w p ∧
        ∑ i : Fin m, w i * (f (p i)).toReal < μ + 1 / ((r : ℝ) + 1) := fun r ↦ by
    have hlt : erealLowerEnvelope f x < ((μ + 1 / ((r : ℝ) + 1) : ℝ) : EReal) := by
      rw [← heq, hfStar_eq, EReal.coe_lt_coe_iff]
      exact lt_add_of_pos_right μ (by positivity)
    rw [erealLowerEnvelope_eq_sInf_domConvexComb hbot x] at hlt
    obtain ⟨_, ⟨m₀, lam₀, pts₀, hc₀, rfl⟩, hv⟩ := sInf_lt_iff.mp hlt
    obtain ⟨w, p, hc, hle⟩ := exists_finrank_succ_isDomConvexComb_le hbot hc₀
    exact ⟨w, p, hc, EReal.coe_lt_coe_iff.mp
      ((coe_sum_toReal_eq_sum_ereal hbot w hc.2.2.1).trans_lt (hle.trans_lt hv))⟩
  choose wSeq pSeq hw_comb hw_lt using hex_seq
  let K : Set ((Fin m → ℝ) × (Fin m → E)) :=
    (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ ↦ closure {z | f z ≠ ⊤})
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ hbdd.isCompact_closure)
  have hmemK : ∀ r : ℕ, (wSeq r, pSeq r) ∈ K := fun r ↦
    ⟨fun i _ ↦ ⟨(hw_comb r).1 i,
      (hw_comb r).2.1 ▸ Finset.single_le_sum (fun j _ ↦ (hw_comb r).1 j) (Finset.mem_univ i)⟩,
      fun i _ ↦ subset_closure ((hw_comb r).2.2.1 i)⟩
  obtain ⟨⟨wLim, pLim⟩, huK, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq hmemK
  have hwLim_nn : ∀ i, 0 ≤ wLim i := fun i ↦ (huK.1 i (mem_univ i)).1
  have hwLim_sum : ∑ i, wLim i = 1 := by
    have hcont : Continuous (fun u : (Fin m → ℝ) × (Fin m → E) ↦ ∑ i, u.1 i) := by fun_prop
    refine tendsto_nhds_unique ((hcont.continuousAt (x := (wLim, pLim))).tendsto.comp hφ_lim) ?_
    exact (tendsto_const_nhds (x := (1 : ℝ))).congr fun r ↦ ((hw_comb (φ r)).2.1).symm
  have hwLim_comb : ∑ i, wLim i • pLim i = x := by
    have hcont : Continuous (fun u : (Fin m → ℝ) × (Fin m → E) ↦ ∑ i, u.1 i • u.2 i) := by
      fun_prop
    refine tendsto_nhds_unique ((hcont.continuousAt (x := (wLim, pLim))).tendsto.comp hφ_lim) ?_
    exact (tendsto_const_nhds (x := x)).congr fun r ↦ ((hw_comb (φ r)).2.2.2).symm
  have hsingle_bound : ∀ (r : ℕ) (i : Fin m),
      wSeq r i * ((f (pSeq r i)).toReal - μ) < 1 / ((r : ℝ) + 1) := fun r i ↦ by
    have hterm_nn : ∀ j : Fin m, 0 ≤ wSeq r j * ((f (pSeq r j)).toReal - μ) := fun j ↦ by
      refine mul_nonneg ((hw_comb r).1 j) (sub_nonneg.mpr (EReal.coe_le_coe_iff.mp ?_))
      rw [← hfStar_eq, EReal.coe_toReal ((hw_comb r).2.2.1 j) (hbot (pSeq r j))]
      exact hmin.isMinOn (mem_univ (pSeq r j))
    have hle_sum := Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_univ i)
    have hsum_eq : ∑ j, wSeq r j * ((f (pSeq r j)).toReal - μ) =
        (∑ j, wSeq r j * (f (pSeq r j)).toReal) - μ := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hw_comb r).2.1, one_mul]
    linarith [hw_lt r]
  have hpLim_eq : ∀ i : Fin m, 0 < wLim i → pLim i = xStar := fun i hwi ↦ by
    by_contra hp_ne
    have hflt : (μ : EReal) < f (pLim i) := hfStar_eq ▸ hmin.lt_of_ne hp_ne
    have hex_t : ∃ t : ℝ, μ < t ∧ (t : EReal) < f (pLim i) := by
      by_cases htop_i : f (pLim i) = ⊤
      · exact ⟨μ + 1, by linarith, by rw [htop_i]; exact EReal.coe_lt_top (μ + 1)⟩
      · set ν : ℝ := (f (pLim i)).toReal
        have hcoe_i : f (pLim i) = (ν : EReal) := (EReal.coe_toReal htop_i (hbot (pLim i))).symm
        have hlt_real : μ < ν := by rwa [hcoe_i, EReal.coe_lt_coe_iff] at hflt
        exact ⟨(μ + ν) / 2, by linarith, by rw [hcoe_i, EReal.coe_lt_coe_iff]; linarith⟩
    obtain ⟨t, hμt, htf⟩ := hex_t
    have hw_tend : Tendsto (fun r ↦ wSeq (φ r) i) atTop (𝓝 (wLim i)) :=
      (((continuous_apply i).comp continuous_fst).continuousAt.tendsto).comp hφ_lim
    have hp_tend : Tendsto (fun r ↦ pSeq (φ r) i) atTop (𝓝 (pLim i)) :=
      (((continuous_apply i).comp continuous_snd).continuousAt.tendsto).comp hφ_lim
    have hev_w : ∀ᶠ r in atTop, wLim i / 2 < wSeq (φ r) i :=
      hw_tend.eventually (Ioi_mem_nhds (by linarith))
    have hev_f : ∀ᶠ r in atTop, (t : EReal) < f (pSeq (φ r) i) :=
      hp_tend.eventually (hlsc (pLim i) (t : EReal) htf)
    have hev_inv : ∀ᶠ r in atTop, 1 / ((φ r : ℝ) + 1) < (wLim i / 2) * (t - μ) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).eventually
        (Iio_mem_nhds (mul_pos (by linarith) (by linarith)))
    obtain ⟨r, ⟨hr_w, hr_f⟩, hr_inv⟩ := ((hev_w.and hev_f).and hev_inv).exists
    rw [← EReal.coe_toReal ((hw_comb (φ r)).2.2.1 i) (hbot (pSeq (φ r) i)),
      EReal.coe_lt_coe_iff] at hr_f
    have hprod_le : (wLim i / 2) * (t - μ) ≤ wSeq (φ r) i * ((f (pSeq (φ r) i)).toReal - μ) :=
      mul_le_mul hr_w.le (by linarith) (by linarith) (by linarith)
    linarith [hsingle_bound (φ r) i]
  have hsmul_eq : ∀ i : Fin m, wLim i • pLim i = wLim i • xStar := fun i ↦ by
    rcases eq_or_lt_of_le (hwLim_nn i) with hi0 | hipos
    · simp [← hi0]
    · rw [hpLim_eq i hipos]
  rw [← hwLim_comb, Finset.sum_congr rfl fun i _ ↦ hsmul_eq i, ← Finset.sum_smul,
    hwLim_sum, one_smul]

/-- Euclidean-space specialization: if `f : EuclideanSpace ℝ (Fin n) → EReal` never takes `⊥`, is
lower semicontinuous, has a bounded effective domain, and has a unique global minimizer `xStar`,
then `erealLowerEnvelope f` has the same unique global minimizer `xStar`. -/
theorem isUniqueGlobalMin_erealLowerEnvelope_euclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} {xStar : EuclideanSpace ℝ (Fin n)}
    (hbot : ∀ x, f x ≠ ⊥) (hlsc : LowerSemicontinuous f)
    (hbdd : Bornology.IsBounded {x | f x ≠ ⊤}) (hmin : IsUniqueGlobalMin f xStar) :
    IsUniqueGlobalMin (erealLowerEnvelope f) xStar :=
  isUniqueGlobalMin_erealLowerEnvelope hbot hlsc hbdd hmin

end MinimizerPreservation

/-! ### Necessity Counterexamples in Dimension One -/

section Counterexamples

private def vec1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ t

@[simp]
private lemma vec1_apply (t : ℝ) (i : Fin 1) : vec1 t i = t := rfl

private lemma euclidean_fin_one_ext {x y : EuclideanSpace ℝ (Fin 1)} (h : x 0 = y 0) : x = y := by
  ext i; fin_cases i; exact h

private lemma norm_euclidean_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma not_exists_isUniqueGlobalMin_of_two_isMinOn {α β : Type*} [Preorder β] {g : α → β}
    {p₀ p₁ : α} (hne : p₀ ≠ p₁) (h₀ : IsMinOn g Set.univ p₀) (h₁ : IsMinOn g Set.univ p₁) :
    ¬ ∃ xStar, IsUniqueGlobalMin g xStar :=
  fun ⟨_, hxStar⟩ ↦ hne ((hxStar.eq_of_isMinOn h₀).trans (hxStar.eq_of_isMinOn h₁).symm)

/-- One-dimensional counterexample witnessing the necessity of lower semicontinuity for unique
minimizer preservation: `0` at `0`, `x 0 - 1 / 2` on `(1 / 2, 1]`, and `⊤` elsewhere. -/
noncomputable def nonLscEnvelopeWitness (x : EuclideanSpace ℝ (Fin 1)) : EReal :=
  if x 0 = 0 then 0
  else if 1 / 2 < x 0 ∧ x 0 ≤ 1 then ((x 0 - 1 / 2 : ℝ) : EReal)
  else ⊤

theorem nonLscEnvelopeWitness_def (x : EuclideanSpace ℝ (Fin 1)) :
    nonLscEnvelopeWitness x =
      if x 0 = 0 then 0
      else if 1 / 2 < x 0 ∧ x 0 ≤ 1 then ((x 0 - 1 / 2 : ℝ) : EReal)
      else ⊤ := by rfl

@[simp]
theorem nonLscEnvelopeWitness_zero : nonLscEnvelopeWitness 0 = 0 := by
  simp [nonLscEnvelopeWitness]

private lemma erealLowerEnvelope_le_two_point {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → EReal} (hbot : ∀ z, f z ≠ ⊥) (hf0 : f 0 = 0) {x q : E} {r θ : ℝ}
    (hfq : f q = (r : EReal)) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hqx : θ • q = x) :
    erealLowerEnvelope f x ≤ ((θ * r : ℝ) : EReal) := by
  rw [erealLowerEnvelope_eq_sInf_domConvexComb hbot x]
  let lam : Fin 2 → ℝ := ![1 - θ, θ]
  let pts : Fin 2 → E := ![0, q]
  have hc : IsDomConvexComb f x 2 lam pts :=
    ⟨fun k ↦ by fin_cases k <;> simp [lam, hθ0, sub_nonneg.mpr hθ1],
      by simp [Fin.sum_univ_two, lam],
      fun k ↦ by fin_cases k <;> simp [pts, hf0, hfq],
      by simp [Fin.sum_univ_two, lam, pts, hqx]⟩
  have hle : sInf {v : EReal | ∃ (m : ℕ) (lam : Fin m → ℝ) (pts : Fin m → E),
      IsDomConvexComb f x m lam pts ∧ (∑ k : Fin m, (lam k : EReal) * f (pts k)) = v} ≤
      ∑ k : Fin 2, (lam k : EReal) * f (pts k) := sInf_le ⟨2, lam, pts, hc, rfl⟩
  refine hle.trans ?_
  simp [Fin.sum_univ_two, lam, pts, hf0, hfq, ← EReal.coe_mul]

private lemma nonLscEnvelopeWitness_half_add {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 2) :
    nonLscEnvelopeWitness (vec1 (1 / 2 + d)) = (d : EReal) := by
  rw [nonLscEnvelopeWitness_def]
  split_ifs with h0 hI
  · simp only [vec1_apply] at h0; linarith
  · congr 1; simp only [vec1_apply]; ring
  · exfalso; apply hI; simp only [vec1_apply]; exact ⟨by linarith, by linarith⟩

/-- `nonLscEnvelopeWitness` never takes the value `⊥`. -/
theorem nonLscEnvelopeWitness_ne_bot (x : EuclideanSpace ℝ (Fin 1)) :
    nonLscEnvelopeWitness x ≠ ⊥ := by
  rw [nonLscEnvelopeWitness_def]
  split_ifs
  · exact EReal.coe_ne_bot 0
  · exact EReal.coe_ne_bot _
  · exact top_ne_bot

/-- `nonLscEnvelopeWitness` is proper. -/
theorem isProperEReal_nonLscEnvelopeWitness : IsProperEReal nonLscEnvelopeWitness :=
  ⟨nonLscEnvelopeWitness_ne_bot, 0, by simp⟩

/-- The effective domain of `nonLscEnvelopeWitness` is bounded. -/
theorem isBounded_dom_nonLscEnvelopeWitness :
    Bornology.IsBounded {x : EuclideanSpace ℝ (Fin 1) | nonLscEnvelopeWitness x ≠ ⊤} := by
  refine Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 1) |>.subset
    fun x hx ↦ ?_
  rw [mem_ofPred_eq, nonLscEnvelopeWitness_def] at hx
  rw [Metric.mem_closedBall, dist_zero_right, norm_euclidean_fin_one]
  by_cases hx0 : x 0 = 0
  · simp [hx0]
  · rw [ite_eq_right hx0] at hx
    by_cases hI : 1 / 2 < x 0 ∧ x 0 ≤ 1
    · exact abs_le.mpr ⟨by linarith [hI.1], hI.2⟩
    · rw [ite_eq_right hI] at hx; exact (hx rfl).elim

/-- `0` is the unique global minimizer of `nonLscEnvelopeWitness`. -/
theorem isUniqueGlobalMin_nonLscEnvelopeWitness :
    IsUniqueGlobalMin nonLscEnvelopeWitness 0 := by
  rw [isUniqueGlobalMin_iff_forall_ne_lt, nonLscEnvelopeWitness_zero]
  intro x hx
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (euclidean_fin_one_ext (by simpa using h0))
  rw [nonLscEnvelopeWitness_def, ite_eq_right hx0]
  split_ifs with hI
  · exact EReal.coe_pos.mpr (by linarith [hI.1])
  · exact EReal.zero_lt_top

/-- `nonLscEnvelopeWitness` fails to be lower semicontinuous (at `1 / 2`). -/
theorem not_lowerSemicontinuous_nonLscEnvelopeWitness :
    ¬ LowerSemicontinuous nonLscEnvelopeWitness := by
  intro hlsc
  let z := vec1 (1 / 2)
  have hfz : nonLscEnvelopeWitness z = ⊤ := by rw [nonLscEnvelopeWitness_def]; norm_num [z]
  have hlt_z : (1 : EReal) < nonLscEnvelopeWitness z := by rw [hfz]; exact EReal.coe_lt_top 1
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hlsc z (1 : EReal) hlt_z)
  let δ' : ℝ := min (δ / 2) (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min (by linarith) (by norm_num)
  let y := vec1 (1 / 2 + δ')
  have hdist : dist y z < δ := by
    rw [dist_eq_norm, norm_euclidean_fin_one, show (y - z) 0 = δ' by simp [y, z],
      abs_of_pos hδ'_pos]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hgt : (1 : EReal) < nonLscEnvelopeWitness y := hball hdist
  rw [nonLscEnvelopeWitness_half_add hδ'_pos (min_le_right _ _), ← EReal.coe_one,
    EReal.coe_lt_coe_iff] at hgt
  linarith [min_le_right (δ / 2) (1 / 2 : ℝ)]

/-- On `[0, 1 / 2]`, the lower convex envelope of `nonLscEnvelopeWitness` vanishes identically. -/
theorem erealLowerEnvelope_nonLscEnvelopeWitness_eq_zero {x : EuclideanSpace ℝ (Fin 1)}
    (hx0 : 0 ≤ x 0) (hx1 : x 0 ≤ 1 / 2) :
    erealLowerEnvelope nonLscEnvelopeWitness x = 0 := by
  have hmin0 : 0 ≤ erealLowerEnvelope nonLscEnvelopeWitness x := by
    have h := isMinOn_univ_erealLowerEnvelope
      isUniqueGlobalMin_nonLscEnvelopeWitness.isMinOn (mem_univ x)
    rwa [erealLowerEnvelope_eq_of_isMinOn_univ
      isUniqueGlobalMin_nonLscEnvelopeWitness.isMinOn, nonLscEnvelopeWitness_zero] at h
  refine le_antisymm ?_ hmin0
  rw [← EReal.coe_zero]
  refine ereal_le_coe_of_forall_pos_add fun ε hε ↦ ?_
  rw [zero_add]
  let δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hden_pos : 0 < (1 / 2 : ℝ) + δ := by linarith
  let θ : ℝ := x 0 / (1 / 2 + δ)
  have hθ1 : θ ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  refine (erealLowerEnvelope_le_two_point nonLscEnvelopeWitness_ne_bot nonLscEnvelopeWitness_zero
    (nonLscEnvelopeWitness_half_add hδ_pos (min_le_right _ _)) (div_nonneg hx0 hden_pos.le) hθ1 ?_
    ).trans (EReal.coe_le_coe_iff.mpr ?_)
  · apply euclidean_fin_one_ext
    simp only [PiLp.smul_apply, smul_eq_mul, vec1_apply]
    exact div_mul_cancel₀ (x 0) hden_pos.ne'
  · exact (mul_le_of_le_one_left hδ_pos.le hθ1).trans (min_le_left ε (1 / 2))

/-- The lower convex envelope of `nonLscEnvelopeWitness` has no unique global minimizer. -/
theorem not_exists_isUniqueGlobalMin_erealLowerEnvelope_nonLscEnvelopeWitness :
    ¬ ∃ xStar, IsUniqueGlobalMin (erealLowerEnvelope nonLscEnvelopeWitness) xStar := by
  let p₀ : EuclideanSpace ℝ (Fin 1) := 0
  let p₁ := vec1 (1 / 2)
  have hne : p₀ ≠ p₁ := fun h ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    norm_num [p₀, p₁] at hc
  have hmin₀ : IsMinOn (erealLowerEnvelope nonLscEnvelopeWitness) Set.univ p₀ :=
    isMinOn_univ_erealLowerEnvelope isUniqueGlobalMin_nonLscEnvelopeWitness.isMinOn
  have hp₀ : erealLowerEnvelope nonLscEnvelopeWitness p₀ = 0 :=
    erealLowerEnvelope_nonLscEnvelopeWitness_eq_zero (by simp [p₀]) (by norm_num [p₀])
  have hp₁ : erealLowerEnvelope nonLscEnvelopeWitness p₁ = 0 :=
    erealLowerEnvelope_nonLscEnvelopeWitness_eq_zero (by norm_num [p₁]) (by norm_num [p₁])
  refine not_exists_isUniqueGlobalMin_of_two_isMinOn hne hmin₀ fun z hz ↦ ?_
  rw [hp₁, ← hp₀]; exact hmin₀ hz

/-- One-dimensional counterexample witnessing the necessity of a bounded effective domain for
unique minimizer preservation: `|x 0|` on `[-1, 1]` and `1` elsewhere. -/
noncomputable def unboundedDomEnvelopeWitness (x : EuclideanSpace ℝ (Fin 1)) : EReal :=
  if -1 ≤ x 0 ∧ x 0 ≤ 1 then ((|x 0| : ℝ) : EReal) else 1

theorem unboundedDomEnvelopeWitness_def (x : EuclideanSpace ℝ (Fin 1)) :
    unboundedDomEnvelopeWitness x =
      if -1 ≤ x 0 ∧ x 0 ≤ 1 then ((|x 0| : ℝ) : EReal) else 1 := by rfl

private lemma unboundedDomEnvelopeWitness_eq_min (x : EuclideanSpace ℝ (Fin 1)) :
    unboundedDomEnvelopeWitness x = ((min |x 0| 1 : ℝ) : EReal) := by
  rw [unboundedDomEnvelopeWitness_def]
  by_cases hI : -1 ≤ x 0 ∧ x 0 ≤ 1
  · rw [ite_eq_left hI, min_eq_left (abs_le.mpr hI)]
  · rw [ite_eq_right hI, min_eq_right (not_le.mp fun hle ↦ hI (abs_le.mp hle)).le, EReal.coe_one]

/-- `unboundedDomEnvelopeWitness` never takes the value `⊥`. -/
theorem unboundedDomEnvelopeWitness_ne_bot (x : EuclideanSpace ℝ (Fin 1)) :
    unboundedDomEnvelopeWitness x ≠ ⊥ := by
  rw [unboundedDomEnvelopeWitness_eq_min]; exact EReal.coe_ne_bot _

/-- `unboundedDomEnvelopeWitness` is proper. -/
theorem isProperEReal_unboundedDomEnvelopeWitness : IsProperEReal unboundedDomEnvelopeWitness :=
  ⟨unboundedDomEnvelopeWitness_ne_bot, 0, by simp [unboundedDomEnvelopeWitness_eq_min]⟩

/-- `unboundedDomEnvelopeWitness` is lower semicontinuous (in fact continuous). -/
theorem lowerSemicontinuous_unboundedDomEnvelopeWitness :
    LowerSemicontinuous unboundedDomEnvelopeWitness := by
  have hcont : Continuous unboundedDomEnvelopeWitness := by
    rw [funext unboundedDomEnvelopeWitness_eq_min, EReal.continuous_coe_iff]
    exact (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)).min continuous_const
  exact hcont.lowerSemicontinuous

/-- `0` is the unique global minimizer of `unboundedDomEnvelopeWitness`. -/
theorem isUniqueGlobalMin_unboundedDomEnvelopeWitness :
    IsUniqueGlobalMin unboundedDomEnvelopeWitness 0 := by
  rw [isUniqueGlobalMin_iff_forall_ne_lt]
  intro x hx
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (euclidean_fin_one_ext (by simpa using h0))
  rw [unboundedDomEnvelopeWitness_eq_min, unboundedDomEnvelopeWitness_eq_min,
    EReal.coe_lt_coe_iff]
  simpa using lt_min (abs_pos.mpr hx0) one_pos

/-- The effective domain of `unboundedDomEnvelopeWitness` equals `Set.univ` and is unbounded. -/
theorem not_isBounded_dom_unboundedDomEnvelopeWitness :
    ¬ Bornology.IsBounded {x : EuclideanSpace ℝ (Fin 1) | unboundedDomEnvelopeWitness x ≠ ⊤} := by
  intro hbdd
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd
  let y := vec1 (|R| + 1)
  have hy_ball := hR (show y ∈ _ by
    rw [mem_ofPred_eq, unboundedDomEnvelopeWitness_eq_min]; exact EReal.coe_ne_top _)
  rw [Metric.mem_closedBall, dist_zero_right, norm_euclidean_fin_one] at hy_ball
  simp only [y, vec1_apply, abs_of_pos (by positivity : 0 < |R| + 1)] at hy_ball
  linarith [le_abs_self R]

/-- The lower convex envelope of `unboundedDomEnvelopeWitness` vanishes identically on `ℝ¹`. -/
theorem erealLowerEnvelope_unboundedDomEnvelopeWitness (x : EuclideanSpace ℝ (Fin 1)) :
    erealLowerEnvelope unboundedDomEnvelopeWitness x = 0 := by
  have hf0 : unboundedDomEnvelopeWitness 0 = 0 := by simp [unboundedDomEnvelopeWitness_eq_min]
  have hmin0 : 0 ≤ erealLowerEnvelope unboundedDomEnvelopeWitness x := by
    have h := isMinOn_univ_erealLowerEnvelope
      isUniqueGlobalMin_unboundedDomEnvelopeWitness.isMinOn (mem_univ x)
    rwa [erealLowerEnvelope_eq_of_isMinOn_univ
      isUniqueGlobalMin_unboundedDomEnvelopeWitness.isMinOn, hf0] at h
  refine le_antisymm ?_ hmin0
  rw [← EReal.coe_zero]
  refine ereal_le_coe_of_forall_pos_add fun ε hε ↦ ?_
  rw [zero_add]
  let N : ℝ := max 2 (1 / ε)
  have hN_pos : 0 < N := lt_of_lt_of_le two_pos (le_max_left 2 (1 / ε))
  let θ : ℝ := 1 / N
  have hθ0 : 0 ≤ θ := by positivity
  refine (erealLowerEnvelope_le_two_point unboundedDomEnvelopeWitness_ne_bot hf0
    (unboundedDomEnvelopeWitness_eq_min (N • x)) hθ0
    (div_le_one_of_le₀ (by linarith [le_max_left 2 (1 / ε)]) hN_pos.le)
    (by rw [smul_smul, one_div_mul_cancel hN_pos.ne', one_smul])).trans
      (EReal.coe_le_coe_iff.mpr ?_)
  calc
    θ * min |(N • x) 0| 1 ≤ θ * 1 := mul_le_mul_of_nonneg_left (min_le_right _ _) hθ0
    _ = 1 / N := mul_one θ
    _ ≤ 1 / (1 / ε) := one_div_le_one_div_of_le (one_div_pos.mpr hε) (le_max_right 2 (1 / ε))
    _ = ε := one_div_one_div ε

/-- The lower convex envelope of `unboundedDomEnvelopeWitness` has no unique global minimizer. -/
theorem not_exists_isUniqueGlobalMin_erealLowerEnvelope_unboundedDomEnvelopeWitness :
    ¬ ∃ xStar, IsUniqueGlobalMin (erealLowerEnvelope unboundedDomEnvelopeWitness) xStar :=
  not_exists_isUniqueGlobalMin_of_two_isMinOn (p₀ := 0) (p₁ := vec1 1)
    (fun h ↦ by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
      norm_num [vec1] at hc)
    (fun _ _ ↦ by simp [erealLowerEnvelope_unboundedDomEnvelopeWitness])
    (fun _ _ ↦ by simp [erealLowerEnvelope_unboundedDomEnvelopeWitness])

end Counterexamples

end Papers.arxiv_2408_14308
