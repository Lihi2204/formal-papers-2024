module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun Agarwal, Sayan Bandyapadhyay,
   "Extraction Theorems With Small Extraction Numbers", arXiv:2411.18655,
   https://arxiv.org/abs/2411.18655. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Data.Finset.Basic
public import PaperLib.Combinatorics.Hypergraph.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Extraction Theorems and Geometric Hypergraph Coloring

This module formalizes the core definitions of geometric covering, extraction numbers, and
induced geometric hypergraphs from Sections 1–2 of Arjun Agarwal and Sayan Bandyapadhyay,
*Extraction Theorems With Small Extraction Numbers* (`arXiv:2411.18655`), together with
Proposition 1, which converts any proper `κ`-coloring of the
induced geometric hypergraph into an Extraction Theorem with extraction number `κ`.

## Main definitions

* `Papers.arxiv_2411_18655.weightSum`: sum of weights $W(S) = \sum_{o \in S} w(o)$.
* `Papers.arxiv_2411_18655.Covers`: covering of a point set $T$ by a finite family $S$.
* `Papers.arxiv_2411_18655.CoveredAtLeastTwice`: every point of $T$ lies in at least two objects.
* `Papers.arxiv_2411_18655.incidenceSet`: incidence set
  $o(p) = \{O \in \mathcal{O} \mid p \in O\}$.
* `Papers.arxiv_2411_18655.inducedHypergraph` and `fullInducedHypergraph`: the geometric
  hypergraph $H(\mathcal{O}) = (\mathcal{O}, \{o(p)\}_{p})$ (restricted to edges of size $\ge 2$,
  and full).
* `Papers.arxiv_2411_18655.HasExtractionNumberOn` and `HasExtractionNumber`: the Extraction
  Theorem property with extraction number $\alpha > 0$.

## Main results

* `Papers.arxiv_2411_18655.exists_extraction_of_proper_coloring`: per-instance extraction bound
  from a proper `κ`-coloring (for arbitrary weights and point sets).
* `Papers.arxiv_2411_18655.hasExtractionNumberOn_of_proper_coloring` and
  `hasExtractionNumber_of_proper_coloring`: Proposition 1.
* `Papers.arxiv_2411_18655.sInf_hasExtractionNumberOn_eq`: characterization of the minimum
  extraction number as an infimum.
-/

public section

namespace Papers.arxiv_2411_18655

open scoped BigOperators

section CoreDefs

variable {ι P : Type*}

/-- Total weight $W(S) = \sum_{o \in S} w(o)$ of a finite set of objects `S`. -/
def weightSum (w : ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ o ∈ S, w o

/-- `S` covers a set of points `T` if every point in `T` belongs to at least one object in `S`. -/
def Covers (S : Finset ι) (toSet : ι → Set P) (T : Set P) : Prop :=
  ∀ p ∈ T, ∃ o ∈ S, p ∈ toSet o

/-- Every point of `T` is contained in at least two distinct objects of `𝒪`. -/
def CoveredAtLeastTwice (𝒪 : Finset ι) (toSet : ι → Set P) (T : Set P) : Prop :=
  ∀ p ∈ T, ∃ o₁ ∈ 𝒪, ∃ o₂ ∈ 𝒪, o₁ ≠ o₂ ∧ p ∈ toSet o₁ ∧ p ∈ toSet o₂

/-- The incidence set $o(p) = \{O \in \mathcal{O} \mid p \in O\}$ of objects containing `p`. -/
def incidenceSet (𝒪 : Finset ι) (toSet : ι → Set P) (p : P) : Set ι :=
  { o | o ∈ 𝒪 ∧ p ∈ toSet o }

/-- The full geometric hypergraph $H(\mathcal{O}) = (\mathcal{O}, \{o(p)\}_{p \in P})$ induced by
`𝒪`. -/
def fullInducedHypergraph (𝒪 : Finset ι) (toSet : ι → Set P) : Hypergraph ι where
  vertexSet := (𝒪 : Set ι)
  edgeSet := { e | ∃ p : P, e = incidenceSet 𝒪 toSet p }
  subset_vertexSet_of_mem_edgeSet' := by
    rintro e ⟨p, rfl⟩ o ho
    exact ho.1

/-- Proper coloring in the sense of Section 2 (`main.tex:191`): every hyperedge of cardinality
at least `2` (equivalently, nontrivial) is non-monochromatic. -/
def IsProperColoringGeTwo {V C : Type*} (H : Hypergraph V) (c : V → C) : Prop :=
  ∀ e ∈ H.edgeSet, e.Nontrivial → ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v

/-- The geometric hypergraph induced by `𝒪` restricted to hyperedges of size at least `2`,
so that `Hypergraph.IsProperColoring` coincides with proper coloring of $H(\mathcal{O})$. -/
def inducedHypergraph (𝒪 : Finset ι) (toSet : ι → Set P) : Hypergraph ι where
  vertexSet := (𝒪 : Set ι)
  edgeSet := { e | ∃ p : P, e = incidenceSet 𝒪 toSet p ∧ e.Nontrivial }
  subset_vertexSet_of_mem_edgeSet' := by
    rintro e ⟨p, rfl, -⟩ o ho
    exact ho.1

/-- A restricted family predicate `P_fam` of objects admits an extraction number `α > 0` if for
every finite family `𝒪` satisfying `P_fam 𝒪`, every positive weight function `w : 𝒪 → ℝ⁺`, and
every finite point set `T` covered at least twice by `𝒪`, there is a cover `sol ⊆ 𝒪` of `T` whose
complement weight `W(𝒪) - W(sol) = W(𝒪 \ sol)` is at least `W(𝒪) / α`. -/
def HasExtractionNumberOn (P_fam : Finset ι → Prop) (toSet : ι → Set P) (α : ℝ) : Prop :=
  0 < α ∧ ∀ (𝒪 : Finset ι), P_fam 𝒪 → ∀ (w : ι → ℝ), (∀ o ∈ 𝒪, 0 < w o) →
    ∀ (T : Finset P), CoveredAtLeastTwice 𝒪 toSet (T : Set P) →
      ∃ sol ⊆ 𝒪, Covers sol toSet (T : Set P) ∧
        weightSum w 𝒪 / α ≤ weightSum w 𝒪 - weightSum w sol

/-- A class of geometric objects admits an extraction number `α > 0` (Section 1, `main.tex:150`). -/
def HasExtractionNumber (toSet : ι → Set P) (α : ℝ) : Prop :=
  HasExtractionNumberOn (fun _ ↦ True) toSet α

/-- Semantic characterization of `Covers`. -/
lemma covers_iff {S : Finset ι} {toSet : ι → Set P} {T : Set P} :
    Covers S toSet T ↔ ∀ p ∈ T, ∃ o ∈ S, p ∈ toSet o :=
  Iff.rfl

/-- Semantic characterization of `CoveredAtLeastTwice`. -/
lemma coveredAtLeastTwice_iff {𝒪 : Finset ι} {toSet : ι → Set P} {T : Set P} :
    CoveredAtLeastTwice 𝒪 toSet T ↔
      ∀ p ∈ T, ∃ o₁ ∈ 𝒪, ∃ o₂ ∈ 𝒪, o₁ ≠ o₂ ∧ p ∈ toSet o₁ ∧ p ∈ toSet o₂ :=
  Iff.rfl

/-- Semantic characterization of `HasExtractionNumberOn`. -/
lemma hasExtractionNumberOn_iff {P_fam : Finset ι → Prop} {toSet : ι → Set P} {α : ℝ} :
    HasExtractionNumberOn P_fam toSet α ↔
      0 < α ∧ ∀ (𝒪 : Finset ι), P_fam 𝒪 → ∀ (w : ι → ℝ), (∀ o ∈ 𝒪, 0 < w o) →
        ∀ (T : Finset P), CoveredAtLeastTwice 𝒪 toSet (T : Set P) →
          ∃ sol ⊆ 𝒪, Covers sol toSet (T : Set P) ∧
            weightSum w 𝒪 / α ≤ weightSum w 𝒪 - weightSum w sol :=
  Iff.rfl

/-- Semantic characterization of `HasExtractionNumber`. -/
lemma hasExtractionNumber_iff {toSet : ι → Set P} {α : ℝ} :
    HasExtractionNumber toSet α ↔
      0 < α ∧ ∀ (𝒪 : Finset ι) (w : ι → ℝ), (∀ o ∈ 𝒪, 0 < w o) →
        ∀ (T : Finset P), CoveredAtLeastTwice 𝒪 toSet (T : Set P) →
          ∃ sol ⊆ 𝒪, Covers sol toSet (T : Set P) ∧
            weightSum w 𝒪 / α ≤ weightSum w 𝒪 - weightSum w sol := by
  simp only [HasExtractionNumber, HasExtractionNumberOn, forall_true_left]

/-- Any valid extraction number for `P_fam` is strictly positive. -/
lemma HasExtractionNumberOn.pos {P_fam : Finset ι → Prop} {toSet : ι → Set P} {α : ℝ}
    (h : HasExtractionNumberOn P_fam toSet α) : 0 < α :=
  h.1

/-- Any valid extraction number is strictly positive. -/
lemma HasExtractionNumber.pos {toSet : ι → Set P} {α : ℝ}
    (h : HasExtractionNumber toSet α) : 0 < α :=
  h.1

/-- Extraction guarantee from `HasExtractionNumberOn`. -/
lemma HasExtractionNumberOn.extract {P_fam : Finset ι → Prop} {toSet : ι → Set P} {α : ℝ}
    (h : HasExtractionNumberOn P_fam toSet α) {𝒪 : Finset ι} (hP : P_fam 𝒪)
    {w : ι → ℝ} (hw : ∀ o ∈ 𝒪, 0 < w o) {T : Finset P}
    (hT : CoveredAtLeastTwice 𝒪 toSet (T : Set P)) :
    ∃ sol ⊆ 𝒪, Covers sol toSet (T : Set P) ∧
      weightSum w 𝒪 / α ≤ weightSum w 𝒪 - weightSum w sol :=
  h.2 𝒪 hP w hw T hT

/-- Extraction guarantee from `HasExtractionNumber`. -/
lemma HasExtractionNumber.extract {toSet : ι → Set P} {α : ℝ}
    (h : HasExtractionNumber toSet α) {𝒪 : Finset ι}
    {w : ι → ℝ} (hw : ∀ o ∈ 𝒪, 0 < w o) {T : Finset P}
    (hT : CoveredAtLeastTwice 𝒪 toSet (T : Set P)) :
    ∃ sol ⊆ 𝒪, Covers sol toSet (T : Set P) ∧
      weightSum w 𝒪 / α ≤ weightSum w 𝒪 - weightSum w sol :=
  h.2 𝒪 trivial w hw T hT

/-- The total weight of the empty family is `0`. -/
@[simp]
lemma weightSum_empty (w : ι → ℝ) : weightSum w ∅ = 0 :=
  Finset.sum_empty

/-- The total weight of a family with nonnegative weights is nonnegative. -/
lemma weightSum_nonneg {w : ι → ℝ} {S : Finset ι} (hw : ∀ o ∈ S, 0 ≤ w o) :
    0 ≤ weightSum w S :=
  Finset.sum_nonneg hw

/-- Under unit weights, the total weight equals the cardinality of the family. -/
lemma weightSum_ones (S : Finset ι) :
    weightSum (fun _ ↦ (1 : ℝ)) S = (S.card : ℝ) := by
  simp [weightSum]

/-- Complement weight identity `W(𝒪 \ sol) = W(𝒪) - W(sol)` for `sol ⊆ 𝒪`. -/
lemma weightSum_sdiff [DecidableEq ι] {w : ι → ℝ} {sol 𝒪 : Finset ι} (hsub : sol ⊆ 𝒪) :
    weightSum w (𝒪 \ sol) = weightSum w 𝒪 - weightSum w sol := by
  have h := Finset.sum_sdiff hsub (f := w)
  dsimp only [weightSum]
  linarith

/-- Membership characterization for `incidenceSet`. -/
lemma mem_incidenceSet_iff {𝒪 : Finset ι} {toSet : ι → Set P} {p : P} {o : ι} :
    o ∈ incidenceSet 𝒪 toSet p ↔ o ∈ 𝒪 ∧ p ∈ toSet o :=
  Iff.rfl

/-- Every incidence set of a finite family is finite. -/
lemma incidenceSet_finite (𝒪 : Finset ι) (toSet : ι → Set P) (p : P) :
    (incidenceSet 𝒪 toSet p).Finite :=
  𝒪.finite_toSet.subset (fun _ ho ↦ ho.1)

/-- An incidence set is nontrivial if and only if its cardinality is at least `2`. -/
lemma incidenceSet_nontrivial_iff_two_le_ncard (𝒪 : Finset ι) (toSet : ι → Set P) (p : P) :
    (incidenceSet 𝒪 toSet p).Nontrivial ↔ 2 ≤ (incidenceSet 𝒪 toSet p).ncard := by
  have : Finite (incidenceSet 𝒪 toSet p) := (incidenceSet_finite 𝒪 toSet p).to_subtype
  rw [← Set.one_lt_ncard_iff_nontrivial]
  omega

/-- A point set is covered at least twice if and only if every point's incidence set is
nontrivial. -/
lemma coveredAtLeastTwice_iff_incidenceSet_nontrivial (𝒪 : Finset ι) (toSet : ι → Set P)
    (T : Set P) :
    CoveredAtLeastTwice 𝒪 toSet T ↔ ∀ p ∈ T, (incidenceSet 𝒪 toSet p).Nontrivial := by
  constructor
  · intro h p hp
    rcases h p hp with ⟨o₁, ho₁, o₂, ho₂, hne, hp₁, hp₂⟩
    exact ⟨o₁, ⟨ho₁, hp₁⟩, o₂, ⟨ho₂, hp₂⟩, hne⟩
  · intro h p hp
    rcases h p hp with ⟨o₁, ⟨ho₁, hp₁⟩, o₂, ⟨ho₂, hp₂⟩, hne⟩
    exact ⟨o₁, ho₁, o₂, ho₂, hne, hp₁, hp₂⟩

/-- `Hypergraph.IsProperColoring` on `inducedHypergraph 𝒪 toSet` is equivalent to
`IsProperColoringGeTwo` on `fullInducedHypergraph 𝒪 toSet`. -/
theorem isProperColoring_inducedHypergraph_iff_full {C : Type*} (𝒪 : Finset ι)
    (toSet : ι → Set P) (c : ι → C) :
    (inducedHypergraph 𝒪 toSet).IsProperColoring c ↔
      IsProperColoringGeTwo (fullInducedHypergraph 𝒪 toSet) c := by
  constructor
  · intro hc e he hnt
    rcases he with ⟨p, rfl⟩
    exact hc (incidenceSet 𝒪 toSet p) ⟨p, rfl, hnt⟩
  · intro hc e he
    rcases he with ⟨p, rfl, hnt⟩
    exact hc (incidenceSet 𝒪 toSet p) ⟨p, rfl⟩ hnt

/-- Explicit characterization of a proper coloring of `inducedHypergraph 𝒪 toSet`. -/
theorem isProperColoring_inducedHypergraph_iff {C : Type*} (𝒪 : Finset ι)
    (toSet : ι → Set P) (c : ι → C) :
    (inducedHypergraph 𝒪 toSet).IsProperColoring c ↔
      ∀ (p : P), ∀ o₁ ∈ 𝒪, ∀ o₂ ∈ 𝒪, o₁ ≠ o₂ → p ∈ toSet o₁ → p ∈ toSet o₂ →
        ∃ u ∈ 𝒪, ∃ v ∈ 𝒪, p ∈ toSet u ∧ p ∈ toSet v ∧ c u ≠ c v := by
  constructor
  · intro hc p o₁ ho₁ o₂ ho₂ hne hp₁ hp₂
    have hnt : (incidenceSet 𝒪 toSet p).Nontrivial := ⟨o₁, ⟨ho₁, hp₁⟩, o₂, ⟨ho₂, hp₂⟩, hne⟩
    rcases hc (incidenceSet 𝒪 toSet p) ⟨p, rfl, hnt⟩ with ⟨u, hu, v, hv, hne_c⟩
    exact ⟨u, hu.1, v, hv.1, hu.2, hv.2, hne_c⟩
  · rintro hc e ⟨p, rfl, ⟨o₁, ⟨ho₁, hp₁⟩, o₂, ⟨ho₂, hp₂⟩, hne⟩⟩
    rcases hc p o₁ ho₁ o₂ ho₂ hne hp₁ hp₂ with ⟨u, hu, v, hv, hpu, hpv, hne_c⟩
    exact ⟨u, ⟨hu, hpu⟩, v, ⟨hv, hpv⟩, hne_c⟩

/-- Monotonicity of `HasExtractionNumberOn` in the extraction number `α`. -/
theorem HasExtractionNumberOn.mono {P_fam : Finset ι → Prop} {toSet : ι → Set P} {α β : ℝ}
    (hα : HasExtractionNumberOn P_fam toSet α) (hαβ : α ≤ β) :
    HasExtractionNumberOn P_fam toSet β := by
  refine ⟨lt_of_lt_of_le hα.1 hαβ, fun 𝒪 hP w hw T hT ↦ ?_⟩
  rcases hα.2 𝒪 hP w hw T hT with ⟨sol, hsub, hcov, hwt⟩
  refine ⟨sol, hsub, hcov, le_trans ?_ hwt⟩
  have hW : 0 ≤ weightSum w 𝒪 := weightSum_nonneg fun o ho ↦ le_of_lt (hw o ho)
  exact div_le_div_of_nonneg_left hW hα.1 hαβ

/-- Monotonicity of `HasExtractionNumber` in the extraction number `α`. -/
theorem HasExtractionNumber.mono {toSet : ι → Set P} {α β : ℝ}
    (hα : HasExtractionNumber toSet α) (hαβ : α ≤ β) :
    HasExtractionNumber toSet β :=
  HasExtractionNumberOn.mono hα hαβ

/-- If `k` is an extraction number for `P_fam` and no `α < k` is, then the infimum of all
valid extraction numbers equals `k`. -/
theorem sInf_hasExtractionNumberOn_eq {P_fam : Finset ι → Prop} {toSet : ι → Set P} {k : ℝ}
    (hupper : HasExtractionNumberOn P_fam toSet k)
    (hlower : ∀ α, α < k → ¬ HasExtractionNumberOn P_fam toSet α) :
    sInf { α : ℝ | HasExtractionNumberOn P_fam toSet α } = k := by
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, fun α hα ↦ le_of_lt hα.1⟩ hupper
  · refine le_csInf ⟨k, hupper⟩ fun α hα ↦ ?_
    by_contra hlt
    exact hlower α (lt_of_not_ge hlt) hα

/-- Specialization of `sInf_hasExtractionNumberOn_eq` to an unrestricted class of objects. -/
theorem sInf_hasExtractionNumber_eq {toSet : ι → Set P} {k : ℝ}
    (hupper : HasExtractionNumber toSet k)
    (hlower : ∀ α, α < k → ¬ HasExtractionNumber toSet α) :
    sInf { α : ℝ | HasExtractionNumber toSet α } = k :=
  sInf_hasExtractionNumberOn_eq hupper hlower

/-- **Per-instance extraction from a proper `κ`-coloring** (proof of Proposition 1,
`main.tex:199-201`): given a finite family `𝒪`, a proper `κ`-coloring `φ` (`0 < κ`) of
`inducedHypergraph 𝒪 toSet`, arbitrary weights `w`, and a point set `T` covered at least twice by
`𝒪`, removing the heaviest color class leaves a cover `sol ⊆ 𝒪` of `T` with
`W(𝒪) - W(sol) ≥ W(𝒪) / κ`. -/
theorem exists_extraction_of_proper_coloring {κ : ℕ} (hκ : 0 < κ)
    (𝒪 : Finset ι) (toSet : ι → Set P) (φ : ι → Fin κ)
    (hφ : (inducedHypergraph 𝒪 toSet).IsProperColoring φ)
    (w : ι → ℝ) (T : Set P) (hT : CoveredAtLeastTwice 𝒪 toSet T) :
    ∃ sol ⊆ 𝒪, Covers sol toSet T ∧
      weightSum w 𝒪 / (κ : ℝ) ≤ weightSum w 𝒪 - weightSum w sol := by
  classical
  have : Nonempty (Fin κ) := ⟨⟨0, hκ⟩⟩
  let classWeight : Fin κ → ℝ := fun i ↦ weightSum w (𝒪.filter (fun o ↦ φ o = i))
  have hsum : ∑ i : Fin κ, classWeight i = weightSum w 𝒪 := by
    simpa [classWeight, weightSum] using
      (Finset.sum_fiberwise_of_maps_to (s := 𝒪) (t := (Finset.univ : Finset (Fin κ)))
        (g := φ) (f := w) (fun _ _ ↦ Finset.mem_univ _))
  obtain ⟨i₀, -, hi₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin κ)) classWeight Finset.univ_nonempty
  have hle_sum : weightSum w 𝒪 ≤ (κ : ℝ) * classWeight i₀ := by
    calc
      weightSum w 𝒪 = ∑ i : Fin κ, classWeight i := hsum.symm
      _ ≤ ∑ _i : Fin κ, classWeight i₀ := Finset.sum_le_sum fun i _ ↦ hi₀_max i (Finset.mem_univ i)
      _ = (κ : ℝ) * classWeight i₀ := by simp
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ
  have hdiv : weightSum w 𝒪 / (κ : ℝ) ≤ classWeight i₀ :=
    (div_le_iff₀' hκ_pos).mpr hle_sum
  refine ⟨𝒪.filter (fun o ↦ φ o ≠ i₀), Finset.filter_subset _ 𝒪, ?_, ?_⟩
  · intro p hp
    rcases hT p hp with ⟨o₁, ho₁, o₂, ho₂, hne, hp₁, hp₂⟩
    have hproper := (isProperColoring_inducedHypergraph_iff 𝒪 toSet φ).mp hφ p
      o₁ ho₁ o₂ ho₂ hne hp₁ hp₂
    rcases hproper with ⟨u, hu, v, hv, hpu, hpv, hne_c⟩
    by_cases hu_eq : φ u = i₀
    · refine ⟨v, Finset.mem_filter.mpr ⟨hv, ?_⟩, hpv⟩
      intro hv_eq
      exact hne_c (hu_eq.trans hv_eq.symm)
    · exact ⟨u, Finset.mem_filter.mpr ⟨hu, hu_eq⟩, hpu⟩
  · have hsdiff : 𝒪 \ 𝒪.filter (fun o ↦ φ o ≠ i₀) = 𝒪.filter (fun o ↦ φ o = i₀) := by
      ext o
      simp only [Finset.mem_sdiff, Finset.mem_filter, not_and, not_not]
      constructor
      · rintro ⟨ho, h⟩
        exact ⟨ho, h ho⟩
      · rintro ⟨ho, heq⟩
        exact ⟨ho, fun _ ↦ heq⟩
    rw [← weightSum_sdiff (Finset.filter_subset _ 𝒪), hsdiff]
    exact hdiv

/-- **Proposition 1 (`\label{prop:coloring-to-extr-thm}`, `main.tex:195-197`)** for restricted
object families: if every family `𝒪` satisfying `P_fam 𝒪` admits a proper `κ`-coloring (`0 < κ`)
of its induced hypergraph $H(\mathcal{O})$, then the Extraction Theorem holds for `P_fam` with
extraction number `κ`. -/
theorem hasExtractionNumberOn_of_proper_coloring {P_fam : Finset ι → Prop} {toSet : ι → Set P}
    {κ : ℕ} (hκ : 0 < κ)
    (hcol : ∀ 𝒪 : Finset ι, P_fam 𝒪 →
      ∃ φ : ι → Fin κ, (inducedHypergraph 𝒪 toSet).IsProperColoring φ) :
    HasExtractionNumberOn P_fam toSet (κ : ℝ) := by
  refine ⟨by exact_mod_cast hκ, fun 𝒪 hP w _ T hT ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := hcol 𝒪 hP
  exact exists_extraction_of_proper_coloring hκ 𝒪 toSet φ hφ w (T : Set P) hT

/-- **Proposition 1 (`\label{prop:coloring-to-extr-thm}`, `main.tex:195-197`)**: if every finite
set `𝒪` of objects from a class admits a proper `κ`-coloring (`0 < κ`) of $H(\mathcal{O})$, then
the class admits an extraction number of `κ`. -/
theorem hasExtractionNumber_of_proper_coloring {toSet : ι → Set P} {κ : ℕ} (hκ : 0 < κ)
    (hcol : ∀ 𝒪 : Finset ι, ∃ φ : ι → Fin κ, (inducedHypergraph 𝒪 toSet).IsProperColoring φ) :
    HasExtractionNumber toSet (κ : ℝ) :=
  hasExtractionNumberOn_of_proper_coloring hκ (fun 𝒪 _ ↦ hcol 𝒪)

/-- Joint non-vacuity witness for Proposition 1 on a concrete nontrivial geometric hypergraph
(`Bool`-indexed overlapping sets in `ℕ`). -/
theorem exists_nontrivial_proper_coloring_witness :
    ∃ (𝒪 : Finset Bool) (toSet : Bool → Set ℕ) (T : Finset ℕ) (φ : Bool → Fin 2),
      𝒪.Nonempty ∧ T.Nonempty ∧ CoveredAtLeastTwice 𝒪 toSet (T : Set ℕ) ∧
        (inducedHypergraph 𝒪 toSet).IsProperColoring φ := by
  refine ⟨Finset.univ, fun _ ↦ ({0} : Set ℕ), {0}, fun b ↦ if b then 1 else 0,
    ⟨false, Finset.mem_univ _⟩, ⟨0, Finset.mem_singleton_self 0⟩, ?_, ?_⟩
  · intro p hp
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨false, Finset.mem_univ _, true, Finset.mem_univ _, Bool.false_ne_true, rfl, rfl⟩
  · rw [isProperColoring_inducedHypergraph_iff]
    intro p o₁ _ o₂ _ _ hp₁ _
    exact ⟨false, Finset.mem_univ _, true, Finset.mem_univ _, hp₁, hp₁, by decide⟩

end CoreDefs

end Papers.arxiv_2411_18655
