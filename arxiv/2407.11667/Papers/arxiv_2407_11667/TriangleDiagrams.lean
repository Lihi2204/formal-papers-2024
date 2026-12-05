module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Khorunzhiy, "Limit theorems for walks
   and triangles on Erdős-Rényi random graphs with large interaction radius", arXiv:2407.11667,
   https://arxiv.org/abs/2407.11667. Original paper copyright (c) 2026 O. Khorunzhiy, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2407_11667.Defs
public import Papers.arxiv_2407_11667.Regimes
public import Papers.arxiv_2407_11667.KernelFourier
public import Papers.arxiv_2407_11667.DiscreteKernels
public import Papers.arxiv_2407_11667.GraphRiemannSums
public import Papers.arxiv_2407_11667.MixedCumulants
public import Papers.arxiv_2407_11667.PruferEnumeration

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Triangle Diagrams, Partition Expansion, and Diagram Bounds

This module formalizes normalized triangle diagrams (`TriDiagram k`) for `X^{(α, 3)}_{N,c,R}`,
the bijection `properTrisEquiv` on proper triangle realizations, diagram and partition weights
(`triDiagramWeight`, `triPartWeight`), and the Section 3 / Section 5.1 diagram bounds (Lemmas
3.1–3.3) under standard Lean axioms (`arXiv:2407.11667`).

## Main declarations

- `Papers.«arxiv-2407.11667».TriRealization`, `Papers.«arxiv-2407.11667».IsProperTriTuple`,
  `Papers.«arxiv-2407.11667».triTerm`, `Papers.«arxiv-2407.11667».TriDiagram`,
  `Papers.«arxiv-2407.11667».properTrisEquiv`, `Papers.«arxiv-2407.11667».triDiagramWeight`,
  `Papers.«arxiv-2407.11667».triPartWeight`.
- `Papers.«arxiv-2407.11667».cumulant_closedWalkCount_three_eq_sum_diagrams`,
  `Papers.«arxiv-2407.11667».sum_triPartWeight_eq_zero_of_not_isEConnected`,
  `Papers.«arxiv-2407.11667».exists_triDiagramWeight_le`,
  `Papers.«arxiv-2407.11667».abs_triPartWeight_le`,
  `Papers.«arxiv-2407.11667».abs_cumulant_closedWalkCount_three_sub_sum_connected_le`.

## Source correspondence

`LTWT-06-26.tex`:
- Section 3.2–3.3 and Section 5.1, `(5.1)–(5.6)`: `TriDiagram`, `properTrisEquiv`,
  `cumulant_closedWalkCount_three_eq_sum_diagrams`, Lemmas 3.1–3.3.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_11667

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped BigOperators

/-! ### 1. Canonical Sequences, Normalized `TriDiagram`, and Cumulant Expansion -/

private def IsCanonicalSeqNat {m : ℕ} (f : Fin m → ℕ) : Prop :=
  ∀ (i : Fin m) (v : ℕ), v < f i → ∃ j : Fin m, j < i ∧ f j = v

private lemma canonicalDecompositionNat {m : ℕ} {α : Type*} (g : Fin m → α) :
    ∃ (V : ℕ) (f : Fin m → Fin V) (s : Fin V ↪ α),
      (∀ i, s (f i) = g i) ∧ (∀ v : Fin V, ∃ i, f i = v) ∧
        IsCanonicalSeqNat (fun i ↦ (f i).1) := by
  classical
  let rep : Fin m → Fin m := fun i ↦
    (Finset.univ.filter fun j ↦ g j = g i).min' ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hrep_mem : ∀ i, g (rep i) = g i := fun i ↦
    (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun j ↦ g j = g i)
      ⟨i, by simp⟩)).2
  have hrep_le : ∀ i, rep i ≤ i := fun i ↦ Finset.min'_le _ i (by simp)
  have hrep_min : ∀ i j, g j = g i → rep i ≤ j := fun i j hj ↦ Finset.min'_le _ j (by simp [hj])
  have hrep_eq : ∀ i j, g i = g j ↔ rep i = rep j := fun i j ↦
    ⟨fun h ↦ le_antisymm (hrep_min i (rep j) (by rw [hrep_mem, h]))
        (hrep_min j (rep i) (by rw [hrep_mem, h])),
      fun h ↦ by rw [← hrep_mem i, h, hrep_mem j]⟩
  let label : Fin m → ℕ := fun i ↦ ((Finset.univ.filter (· < rep i)).image g).card
  let V : ℕ := (Finset.univ.image g).card
  have hlt : ∀ i, label i < V := fun i ↦ by
    have hnot : g (rep i) ∉ (Finset.univ.filter (· < rep i)).image g := by
      rw [Finset.mem_image]; rintro ⟨j, hj, hgj⟩
      exact absurd (hrep_min i j (by rw [hgj, hrep_mem])) (not_le_of_gt (Finset.mem_filter.mp hj).2)
    have hsub : insert (g (rep i)) ((Finset.univ.filter (· < rep i)).image g) ⊆
        Finset.univ.image g := fun x hx ↦
      (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
        (Finset.image_subset_image (Finset.subset_univ _) ·)
    simpa [Finset.card_insert_of_notMem hnot] using Finset.card_le_card hsub
  have hmono : ∀ i j, rep i < rep j → label i < label j := fun i j hij ↦
    Finset.card_lt_card <| (Finset.ssubset_iff_of_subset
      (Finset.image_subset_image fun k hk ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans hij⟩)).mpr
      ⟨g (rep i), Finset.mem_image.mpr ⟨rep i, by simp [hij], rfl⟩, fun h ↦ by
        obtain ⟨k, hk, hgk⟩ := Finset.mem_image.mp h
        exact absurd (hrep_min i k (by rw [hgk, hrep_mem]))
          (not_le_of_gt (Finset.mem_filter.mp hk).2)⟩
  have hker_label : ∀ i j, label i = label j ↔ g i = g j := fun i j ↦
    ⟨fun h ↦ by
      rcases lt_trichotomy (rep i) (rep j) with hij | hij | hij
      · exact absurd h (hmono i j hij).ne
      · exact (hrep_eq i j).mpr hij
      · exact absurd h.symm (hmono j i hij).ne,
     fun h ↦ by simp [label, (hrep_eq i j).mp h]⟩
  let f : Fin m → Fin V := fun i ↦ ⟨label i, hlt i⟩
  have hker_f : ∀ i j, f i = f j ↔ g i = g j := fun i j ↦ by
    simpa [f, Fin.ext_iff] using hker_label i j
  have hsurj : ∀ v : Fin V, ∃ i, f i = v := by
    have himg : Finset.univ.image f = Finset.univ := by
      refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
      have hcard_eq : (Finset.univ.image f).card = (Finset.univ.image g).card :=
        Finset.card_bij (fun v hv ↦ g (Finset.mem_image.mp hv).choose)
          (fun _ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
          (fun v₁ hv₁ v₂ hv₂ h ↦ by
            rw [← (Finset.mem_image.mp hv₁).choose_spec.2,
              ← (Finset.mem_image.mp hv₂).choose_spec.2, hker_f]; exact h)
          (fun x hx ↦ by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
            have hfi : f i ∈ Finset.univ.image f := Finset.mem_image_of_mem _ (Finset.mem_univ _)
            exact ⟨f i, hfi, (hker_f _ _).mp (Finset.mem_image.mp hfi).choose_spec.2⟩)
      rw [hcard_eq, Finset.card_univ, Fintype.card_fin]
    intro v; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ v); exact ⟨i, hi⟩
  have hcan : IsCanonicalSeqNat (fun i ↦ (f i).1) := fun i v (hv : v < label i) ↦ by
    let r := rep i
    have hrepr : rep r = r := (hrep_eq r i).mp (hrep_mem i)
    rw [(hker_label i r).mpr (hrep_mem i).symm] at hv
    let S := Finset.univ.filter (· < r)
    have hsub : S.image label ⊆ Finset.range (label r) := fun w hw ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_range.mpr
        (hmono j r ((hrep_le j).trans_lt (hrepr.symm ▸ (Finset.mem_filter.mp hj).2)))
    have hcard : (S.image label).card = (Finset.range (label r)).card := by
      rw [Finset.card_range]; dsimp only [label]; rw [hrepr]
      exact Finset.card_bij (fun w hw ↦ g (Finset.mem_image.mp hw).choose)
        (fun w hw ↦ Finset.mem_image_of_mem _ (Finset.mem_image.mp hw).choose_spec.1)
        (fun w₁ hv₁ w₂ hv₂ h ↦ by
          rw [← (Finset.mem_image.mp hv₁).choose_spec.2,
            ← (Finset.mem_image.mp hv₂).choose_spec.2, hker_label]; exact h)
        (fun x hx ↦ by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
          have hlj : label j ∈ S.image label := Finset.mem_image_of_mem _ hj
          exact ⟨label j, hlj, (hker_label _ _).mp (Finset.mem_image.mp hlj).choose_spec.2⟩)
    have heq : S.image label = Finset.range (label r) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard])
    obtain ⟨j, hj, hjv⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_range.mpr hv)
    exact ⟨j, ((Finset.mem_filter.mp hj).2).trans_le (hrep_le i), hjv⟩
  refine ⟨V, f, ⟨fun v ↦ g (hsurj v).choose, fun v₁ v₂ h ↦ by
    rw [← (hsurj v₁).choose_spec, ← (hsurj v₂).choose_spec, hker_f]; exact h⟩,
    fun i ↦ (hker_f _ _).mp (hsurj (f i)).choose_spec, hsurj, hcan⟩

private lemma canonicalDecompositionNat_unique {m V₁ V₂ : ℕ}
    {f₁ : Fin m → Fin V₁} {f₂ : Fin m → Fin V₂}
    (hsurj₁ : ∀ v : Fin V₁, ∃ i, f₁ i = v) (hsurj₂ : ∀ v : Fin V₂, ∃ i, f₂ i = v)
    (hcan₁ : IsCanonicalSeqNat (fun i ↦ (f₁ i).1))
    (hcan₂ : IsCanonicalSeqNat (fun i ↦ (f₂ i).1))
    (hker : ∀ i j, f₁ i = f₁ j ↔ f₂ i = f₂ j) :
    V₁ = V₂ ∧ ∀ i, (f₁ i).1 = (f₂ i).1 := by
  have hval : ∀ (n : ℕ) (hn : n < m), (f₁ ⟨n, hn⟩).1 = (f₂ ⟨n, hn⟩).1 := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn; let i : Fin m := ⟨n, hn⟩
      by_cases hex : ∃ j : Fin m, j < i ∧ f₁ j = f₁ i
      · obtain ⟨j, hji, hfj⟩ := hex
        rw [show (f₁ i).1 = (f₁ j).1 from congrArg Fin.val hfj.symm,
          show (f₂ i).1 = (f₂ j).1 from congrArg Fin.val ((hker j i).mp hfj).symm]
        exact ih j.1 hji j.2
      · have hnot2 : ¬ ∃ j : Fin m, j < i ∧ f₂ j = f₂ i := fun ⟨j, hji, hfj⟩ ↦
          hex ⟨j, hji, (hker j i).mpr hfj⟩
        have hrange : ∀ {V : ℕ} (f : Fin m → Fin V), IsCanonicalSeqNat (fun x ↦ (f x).1) →
            (¬ ∃ j : Fin m, j < i ∧ f j = f i) →
            Finset.range (f i).1 = (Finset.univ.filter (· < i)).image (fun j ↦ (f j).1) :=
          fun f hcan hno ↦ Finset.ext fun w ↦ by
            simp only [Finset.mem_range, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and]
            refine ⟨hcan i w, ?_⟩; rintro ⟨j, hji, rfl⟩; by_contra hle
            rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
            · exact hno ⟨j, hji, Fin.ext heq.symm⟩
            · obtain ⟨j', hj'j, hj'eq⟩ := hcan j (f i).1 hgt
              exact hno ⟨j', hj'j.trans hji, Fin.ext hj'eq⟩
        have himg : (Finset.univ.filter (· < i)).image (fun j ↦ (f₁ j).1) =
            (Finset.univ.filter (· < i)).image (fun j ↦ (f₂ j).1) := by
          ext w; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨j, hji, h⟩ ↦ ⟨j, hji, (ih j.1 hji j.2).symm.trans h⟩,
            fun ⟨j, hji, h⟩ ↦ ⟨j, hji, (ih j.1 hji j.2).trans h⟩⟩
        have hr : Finset.range (f₁ i).1 = Finset.range (f₂ i).1 := by
          rw [hrange f₁ hcan₁ hex, himg, ← hrange f₂ hcan₂ hnot2]
        simpa using congrArg Finset.card hr
  have hf : ∀ i, (f₁ i).1 = (f₂ i).1 := fun i ↦ hval i.1 i.2
  have h1 : Finset.range V₁ = Finset.univ.image (fun i ↦ (f₁ i).1) := Finset.ext fun w ↦ by
    simp only [Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hw ↦ let ⟨i, hi⟩ := hsurj₁ ⟨w, hw⟩; ⟨i, congrArg Fin.val hi⟩,
      fun ⟨i, hi⟩ ↦ hi ▸ (f₁ i).2⟩
  have h2 : Finset.range V₂ = Finset.univ.image (fun i ↦ (f₂ i).1) := Finset.ext fun w ↦ by
    simp only [Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hw ↦ let ⟨i, hi⟩ := hsurj₂ ⟨w, hw⟩; ⟨i, congrArg Fin.val hi⟩,
      fun ⟨i, hi⟩ ↦ hi ▸ (f₂ i).2⟩
  have himg_eq : Finset.univ.image (fun i ↦ (f₁ i).1) = Finset.univ.image (fun i ↦ (f₂ i).1) := by
    congr 1; funext i; exact hf i
  exact ⟨by simpa using congrArg Finset.card (h1.trans (himg_eq.trans h2.symm)), hf⟩

/-- Realizations of `k` triangle vertex triples on `Vertex n`. -/
abbrev TriRealization (k n : ℕ) : Type := Fin k → Fin 3 → Vertex n

/-- A triangle realization `T` is proper if each triangle `T j` has 3 distinct vertices. -/
def IsProperTriTuple {k n : ℕ} (T : TriRealization k n) : Prop :=
  ∀ (j : Fin k) (a b : Fin 3), a ≠ b → T j a ≠ T j b

/-- Decidability of `IsProperTriTuple`. -/
instance instDecidablePredIsProperTriTuple (k n : ℕ) :
    DecidablePred (IsProperTriTuple (k := k) (n := n)) :=
  fun T ↦ inferInstanceAs (Decidable (∀ (j : Fin k) (a b : Fin 3), a ≠ b → T j a ≠ T j b))

/-- Definitional unfolding of `IsProperTriTuple`. -/
theorem isProperTriTuple_def {k n : ℕ} (T : TriRealization k n) :
    IsProperTriTuple T = ∀ (j : Fin k) (a b : Fin 3), a ≠ b → T j a ≠ T j b := by
  unfold IsProperTriTuple; rfl

/-- Characterization of `IsProperTriTuple`. -/
@[simp, grind =]
theorem isProperTriTuple_iff {k n : ℕ} {T : TriRealization k n} :
    IsProperTriTuple T ↔ ∀ (j : Fin k) (a b : Fin 3), a ≠ b → T j a ≠ T j b := by
  rw [isProperTriTuple_def]

/-- Weighted triangle product `A^{(α)}_{t_0 t_1} A^{(α)}_{t_1 t_2} A^{(α)}_{t_2 t_0}` (`(5.1)`).
-/
noncomputable def triTerm (n : ℕ) (α R : ℝ) (ψ : ℝ → ℝ) (G : SimpleGraph (Vertex n))
    (t : Fin 3 → Vertex n) : ℝ :=
  weightedAdjMatrix n α R ψ G (t 0) (t 1) *
    weightedAdjMatrix n α R ψ G (t 1) (t 2) *
    weightedAdjMatrix n α R ψ G (t 2) (t 0)

/-- Definitional unfolding of `triTerm`. -/
theorem triTerm_def (n : ℕ) (α R : ℝ) (ψ : ℝ → ℝ) (G : SimpleGraph (Vertex n))
    (t : Fin 3 → Vertex n) :
    triTerm n α R ψ G t =
      weightedAdjMatrix n α R ψ G (t 0) (t 1) *
        weightedAdjMatrix n α R ψ G (t 1) (t 2) *
        weightedAdjMatrix n α R ψ G (t 2) (t 0) := by
  unfold triTerm; rfl

private lemma triTerm_eq_zero_of_not_injective {n : ℕ} {α R : ℝ} {ψ : ℝ → ℝ}
    {G : SimpleGraph (Vertex n)} {t : Fin 3 → Vertex n}
    (ht : ¬ ∀ a b : Fin 3, a ≠ b → t a ≠ t b) :
    triTerm n α R ψ G t = 0 := by
  push Not at ht; obtain ⟨a, b, hab, htab⟩ := ht; rw [triTerm_def]
  fin_cases a <;> fin_cases b <;> dsimp at hab htab <;> first | exact absurd rfl hab | simp [htab]

/-- **Proper-triple cumulant expansion `(5.2)`**: the `k`-th cumulant of
`closedWalkCount n 3 α R ψ` equals the sum of mixed cumulants over proper triangle realizations. -/
theorem cumulant_closedWalkCount_three_eq_sum_proper (n k : ℕ) (c α R : ℝ) (ψ : ℝ → ℝ) :
    cumulant (closedWalkCount n 3 α R ψ) k (erdosRenyiRadiusMeasure n c R ψ) =
      ∑ T ∈ Finset.univ.filter (IsProperTriTuple (k := k) (n := n)),
        mixedCumulant (erdosRenyiRadiusMeasure n c R ψ)
          (fun j G ↦ triTerm n α R ψ G (T j)) := by
  classical
  have hwalk : ∀ G : SimpleGraph (Vertex n),
      closedWalkCount n 3 α R ψ G = ∑ t : Fin 3 → Vertex n, triTerm n α R ψ G t := fun G ↦ by
    rw [closedWalkCount_three_eq_sum_triples]
    let e : (Fin 3 → Vertex n) ≃ Vertex n × Vertex n × Vertex n :=
      { toFun := fun t ↦ (t 0, t 1, t 2)
        invFun := fun p a ↦ match a with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
        left_inv := fun t ↦ funext fun a ↦ by fin_cases a <;> rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [triTerm_def]; rfl
  simp_rw [funext hwalk]; rw [cumulant_fintype_sum_eq_sum_mixedCumulant_of_finite]
  change (∑ T : TriRealization k n, mixedCumulant (erdosRenyiRadiusMeasure n c R ψ)
      (fun j G ↦ triTerm n α R ψ G (T j))) = _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (IsProperTriTuple (k := k) (n := n))]
  have hzero : ∑ T ∈ Finset.univ.filter (fun T : TriRealization k n ↦ ¬ IsProperTriTuple T),
      mixedCumulant (erdosRenyiRadiusMeasure n c R ψ)
        (fun j G ↦ triTerm n α R ψ G (T j)) = 0 :=
    Finset.sum_eq_zero fun T hT ↦ by
      have hnot := (Finset.mem_filter.mp hT).2; rw [isProperTriTuple_iff] at hnot; push Not at hnot
      obtain ⟨j₀, a, b, hab, hTab⟩ := hnot
      exact mixedCumulant_eq_zero_of_coord_eq_zero _ _ j₀
        (funext fun _ ↦ triTerm_eq_zero_of_not_injective fun h ↦ h a b hab hTab)
  rw [hzero, add_zero]

/-- Normalized type-II triangle diagram constructed from `k` ordered proper triangles. -/
structure TriDiagram (k : ℕ) where
  /-- Number of distinct vertices in the normalized diagram. -/
  V : ℕ
  /-- Vertex assignment `(j, a) ↦ v` into `Fin V`. -/
  vmap : Fin k → Fin 3 → Fin V
  /-- Every vertex in `Fin V` is realized by at least one triangle corner. -/
  surj : ∀ v : Fin V, ∃ (j : Fin k) (a : Fin 3), vmap j a = v
  /-- First-appearance canonical ordering of `Fin V`. -/
  canonical : ∀ (j : Fin k) (a : Fin 3) (v : Fin V), v < vmap j a →
    ∃ (j' : Fin k) (a' : Fin 3), 3 * j'.1 + a'.1 < 3 * j.1 + a.1 ∧ vmap j' a' = v
  /-- Each triangle visits three pairwise distinct vertices. -/
  proper : ∀ (j : Fin k) (a b : Fin 3), a ≠ b → vmap j a ≠ vmap j b

/-- Extensionality for `TriDiagram k`: equality of vertex counts and raw vertex indices. -/
theorem TriDiagram.ext {k : ℕ} {D₁ D₂ : TriDiagram k} (hV : D₁.V = D₂.V)
    (hv : ∀ (j : Fin k) (a : Fin 3), (D₁.vmap j a).1 = (D₂.vmap j a).1) : D₁ = D₂ := by
  rcases D₁ with ⟨V₁, v₁, s₁, c₁, p₁⟩; rcases D₂ with ⟨V₂, v₂, s₂, c₂, p₂⟩
  dsimp only at hV hv; subst hV
  have hfun : v₁ = v₂ := funext fun j ↦ funext fun a ↦ Fin.ext (hv j a)
  subst hfun; rfl

instance instDecidableEqTriDiagram (k : ℕ) : DecidableEq (TriDiagram k) := fun D₁ D₂ ↦
  if hV : D₁.V = D₂.V then
    if hv : ∀ (j : Fin k) (a : Fin 3), (D₁.vmap j a).1 = (D₂.vmap j a).1 then
      isTrue (TriDiagram.ext hV hv)
    else isFalse fun h ↦ hv fun _ _ ↦ by subst h; rfl
  else isFalse fun h ↦ hV (congrArg TriDiagram.V h)

theorem TriDiagram.V_le {k : ℕ} (D : TriDiagram k) : D.V ≤ 3 * k := by
  classical
  let φ : Fin D.V → Fin k × Fin 3 := fun v ↦ ((D.surj v).choose, (D.surj v).choose_spec.choose)
  have hφ : Function.Injective φ := fun v₁ v₂ h ↦ by
    rw [← (D.surj v₁).choose_spec.choose_spec, ← (D.surj v₂).choose_spec.choose_spec]
    change D.vmap (φ v₁).1 (φ v₁).2 = D.vmap (φ v₂).1 (φ v₂).2
    rw [congrArg Prod.fst h, congrArg Prod.snd h]
  have hc := Fintype.card_le_of_injective φ hφ
  simp only [Fintype.card_fin, Fintype.card_prod] at hc; omega

noncomputable instance instFintypeTriDiagram (k : ℕ) : Fintype (TriDiagram k) := by
  let toCode (D : TriDiagram k) : Σ V : Fin (3 * k + 1), Fin k → Fin 3 → Fin V.1 :=
    ⟨⟨D.V, Nat.lt_succ_of_le D.V_le⟩, D.vmap⟩
  have hinj : Function.Injective toCode := fun D₁ D₂ h ↦ by
    have hV : D₁.V = D₂.V := congrArg (fun x ↦ x.1.1) h
    rcases D₁ with ⟨V₁, v₁, _, _, _⟩; rcases D₂ with ⟨V₂, v₂, _, _, _⟩
    dsimp only at hV; subst hV
    have hv : v₁ = v₂ := eq_of_heq (Sigma.ext_iff.mp h).2; subst hv; rfl
  let _ : Finite (TriDiagram k) := Finite.of_injective toCode hinj
  exact Fintype.ofFinite _

private def triFlatEquiv (k : ℕ) : Fin k × Fin 3 ≃ Fin (3 * k) where
  toFun p := ⟨3 * p.1.1 + p.2.1, by omega⟩
  invFun i := (⟨i.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨i.1 % 3, Nat.mod_lt _ (by decide)⟩)
  left_inv p := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv i := Fin.ext (by dsimp; omega)

private lemma triFlatEquiv_lt_iff {k : ℕ} (p₁ p₂ : Fin k × Fin 3) :
    triFlatEquiv k p₁ < triFlatEquiv k p₂ ↔ 3 * p₁.1.1 + p₁.2.1 < 3 * p₂.1.1 + p₂.2.1 := Iff.rfl

private lemma triDiagram_eq_of_vmap_ker {k : ℕ} {D₁ D₂ : TriDiagram k}
    (hker : ∀ j₁ a₁ j₂ a₂, D₁.vmap j₁ a₁ = D₁.vmap j₂ a₂ ↔ D₂.vmap j₁ a₁ = D₂.vmap j₂ a₂) :
    D₁ = D₂ := by
  let f₁ : Fin (3 * k) → Fin D₁.V := fun i ↦
    D₁.vmap ((triFlatEquiv k).symm i).1 ((triFlatEquiv k).symm i).2
  let f₂ : Fin (3 * k) → Fin D₂.V := fun i ↦
    D₂.vmap ((triFlatEquiv k).symm i).1 ((triFlatEquiv k).symm i).2
  have hcan₁ : IsCanonicalSeqNat (fun i ↦ (f₁ i).1) := fun i v hv ↦ by
    obtain ⟨j', a', hlt, heq⟩ := D₁.canonical _ _ ⟨v, hv.trans (f₁ i).2⟩ hv
    exact ⟨triFlatEquiv k (j', a'), by
      rwa [← (triFlatEquiv k).apply_symm_apply i, triFlatEquiv_lt_iff],
      by simpa [f₁] using congrArg Fin.val heq⟩
  have hcan₂ : IsCanonicalSeqNat (fun i ↦ (f₂ i).1) := fun i v hv ↦ by
    obtain ⟨j', a', hlt, heq⟩ := D₂.canonical _ _ ⟨v, hv.trans (f₂ i).2⟩ hv
    exact ⟨triFlatEquiv k (j', a'), by
      rwa [← (triFlatEquiv k).apply_symm_apply i, triFlatEquiv_lt_iff],
      by simpa [f₂] using congrArg Fin.val heq⟩
  obtain ⟨hV, hval⟩ := canonicalDecompositionNat_unique
    (fun v ↦ let ⟨j, a, h⟩ := D₁.surj v; ⟨triFlatEquiv k (j, a), by simpa [f₁] using h⟩)
    (fun v ↦ let ⟨j, a, h⟩ := D₂.surj v; ⟨triFlatEquiv k (j, a), by simpa [f₂] using h⟩)
    hcan₁ hcan₂ (fun _ _ ↦ hker _ _ _ _)
  exact TriDiagram.ext hV fun j a ↦ by simpa [f₁, f₂] using hval (triFlatEquiv k (j, a))

/-- The 3-element vertex set of triangle `j` in `D`. -/
def TriDiagram.triVerts {k : ℕ} (D : TriDiagram k) (j : Fin k) : Finset (Fin D.V) :=
  {D.vmap j 0, D.vmap j 1, D.vmap j 2}

theorem TriDiagram.triVerts_def {k : ℕ} (D : TriDiagram k) (j : Fin k) :
    D.triVerts j = {D.vmap j 0, D.vmap j 1, D.vmap j 2} := by unfold TriDiagram.triVerts; rfl

@[simp, grind =]
theorem TriDiagram.mem_triVerts {k : ℕ} (D : TriDiagram k) (j : Fin k) (v : Fin D.V) :
    v ∈ D.triVerts j ↔ ∃ a : Fin 3, D.vmap j a = v := by
  simp only [triVerts_def, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h ↦ h.elim (⟨0, ·.symm⟩) (·.elim (⟨1, ·.symm⟩) (⟨2, ·.symm⟩)),
    fun ⟨a, ha⟩ ↦ by subst ha; fin_cases a <;> simp⟩

theorem TriDiagram.card_triVerts {k : ℕ} (D : TriDiagram k) (j : Fin k) :
    (D.triVerts j).card = 3 := by
  rw [triVerts_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp [D.proper j 1 2 (by decide)]
  · simp [D.proper j 0 1 (by decide), D.proper j 0 2 (by decide)]

/-- The 3-element edge set of triangle `j` in `D`. -/
def TriDiagram.triEdges {k : ℕ} (D : TriDiagram k) (j : Fin k) : Finset (Sym2 (Fin D.V)) :=
  {s(D.vmap j 0, D.vmap j 1), s(D.vmap j 1, D.vmap j 2), s(D.vmap j 2, D.vmap j 0)}

theorem TriDiagram.triEdges_def {k : ℕ} (D : TriDiagram k) (j : Fin k) :
    D.triEdges j =
      {s(D.vmap j 0, D.vmap j 1), s(D.vmap j 1, D.vmap j 2), s(D.vmap j 2, D.vmap j 0)} := by
  unfold TriDiagram.triEdges; rfl

@[simp, grind =]
theorem TriDiagram.mem_triEdges {k : ℕ} (D : TriDiagram k) (j : Fin k) (e : Sym2 (Fin D.V)) :
    e ∈ D.triEdges j ↔ ∃ a : Fin 3, e = s(D.vmap j a, D.vmap j (a + 1)) := by
  rw [triEdges_def]; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h ↦ h.elim (⟨0, ·⟩) (·.elim (⟨1, ·⟩) (⟨2, ·⟩)),
    fun ⟨a, ha⟩ ↦ by subst ha; fin_cases a <;> simp⟩

theorem TriDiagram.mem_triEdges_iff_mem_triVerts {k : ℕ} (D : TriDiagram k) (j : Fin k)
    (e : Sym2 (Fin D.V)) :
    e ∈ D.triEdges j ↔ ∃ u ∈ D.triVerts j, ∃ v ∈ D.triVerts j, u ≠ v ∧ e = s(u, v) := by
  rw [mem_triEdges]; constructor
  · rintro ⟨a, rfl⟩
    exact ⟨D.vmap j a, (D.mem_triVerts j _).mpr ⟨a, rfl⟩,
      D.vmap j (a + 1), (D.mem_triVerts j _).mpr ⟨a + 1, rfl⟩,
      D.proper j a (a + 1) (by fin_cases a <;> decide), rfl⟩
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    obtain ⟨a, rfl⟩ := (D.mem_triVerts j u).mp hu
    obtain ⟨b, rfl⟩ := (D.mem_triVerts j v).mp hv
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl huv | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
            | exact ⟨0, Sym2.eq_swap⟩ | exact ⟨1, Sym2.eq_swap⟩ | exact ⟨2, Sym2.eq_swap⟩

theorem TriDiagram.card_triEdges {k : ℕ} (D : TriDiagram k) (j : Fin k) :
    (D.triEdges j).card = 3 := by
  have h01 : s(D.vmap j 0, D.vmap j 1) ≠ s(D.vmap j 1, D.vmap j 2) := fun h ↦
    (Sym2.eq_iff.mp h).elim (D.proper j 0 1 (by decide) ∘ And.left)
      (D.proper j 0 2 (by decide) ∘ And.left)
  have h02 : s(D.vmap j 0, D.vmap j 1) ≠ s(D.vmap j 2, D.vmap j 0) := fun h ↦
    (Sym2.eq_iff.mp h).elim (D.proper j 0 2 (by decide) ∘ And.left)
      (D.proper j 1 2 (by decide) ∘ And.right)
  have h12 : s(D.vmap j 1, D.vmap j 2) ≠ s(D.vmap j 2, D.vmap j 0) := fun h ↦
    (Sym2.eq_iff.mp h).elim (D.proper j 1 2 (by decide) ∘ And.left)
      (D.proper j 1 0 (by decide) ∘ And.left)
  rw [triEdges_def, Finset.card_insert_of_notMem (by simp [h01, h02]),
    Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]

theorem TriDiagram.not_isDiag_of_mem_triEdges {k : ℕ} (D : TriDiagram k) {j : Fin k}
    {e : Sym2 (Fin D.V)} (he : e ∈ D.triEdges j) : ¬ e.IsDiag := by
  obtain ⟨a, rfl⟩ := (D.mem_triEdges j e).mp he
  exact Sym2.mk_isDiag_iff.not.mpr (D.proper j a (a + 1) (by fin_cases a <;> decide))

/-- Underlying simple graph `G(D)` of a normalized triangle diagram `D`. -/
def TriDiagram.graph {k : ℕ} (D : TriDiagram k) : SimpleGraph (Fin D.V) where
  Adj u v := ∃ j : Fin k, s(u, v) ∈ D.triEdges j
  symm := ⟨fun _ _ ⟨j, hj⟩ ↦ ⟨j, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun u ⟨_, hj⟩ ↦ D.not_isDiag_of_mem_triEdges hj (Sym2.diag_isDiag u)⟩

/-- Decidability of adjacency in `D.graph`. -/
instance instDecidableRelTriDiagramGraphAdj {k : ℕ} (D : TriDiagram k) :
    DecidableRel D.graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (∃ j : Fin k, s(u, v) ∈ D.triEdges j))

@[simp]
theorem TriDiagram.graph_adj_iff {k : ℕ} (D : TriDiagram k) (u v : Fin D.V) :
    D.graph.Adj u v ↔ ∃ j : Fin k, s(u, v) ∈ D.triEdges j := by unfold TriDiagram.graph; rfl

theorem TriDiagram.mem_edgeFinset_iff {k : ℕ} (D : TriDiagram k) (e : Sym2 (Fin D.V)) :
    e ∈ D.graph.edgeFinset ↔ ∃ j : Fin k, e ∈ D.triEdges j := by
  rcases e with ⟨u, v⟩; rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, D.graph_adj_iff]

theorem TriDiagram.edgeFinset_eq_biUnion {k : ℕ} (D : TriDiagram k) :
    D.graph.edgeFinset = Finset.univ.biUnion D.triEdges := by
  ext e; rw [D.mem_edgeFinset_iff, Finset.mem_biUnion]; simp

theorem TriDiagram.triEdges_subset_edgeFinset {k : ℕ} (D : TriDiagram k) (j : Fin k) :
    D.triEdges j ⊆ D.graph.edgeFinset := fun e he ↦ (D.mem_edgeFinset_iff e).mpr ⟨j, he⟩

/-- Edge multiplicity `m(e)` in `D`: number of triangles containing `e`. -/
def TriDiagram.mult {k : ℕ} (D : TriDiagram k) (e : Sym2 (Fin D.V)) : ℕ :=
  (Finset.univ.filter fun j : Fin k ↦ e ∈ D.triEdges j).card

theorem TriDiagram.mult_def {k : ℕ} (D : TriDiagram k) (e : Sym2 (Fin D.V)) :
    D.mult e = (Finset.univ.filter fun j : Fin k ↦ e ∈ D.triEdges j).card := by
  unfold TriDiagram.mult; rfl

theorem TriDiagram.one_le_mult_iff {k : ℕ} (D : TriDiagram k) (e : Sym2 (Fin D.V)) :
    1 ≤ D.mult e ↔ e ∈ D.graph.edgeFinset := by
  rw [mult_def, Nat.succ_le_iff, Finset.card_pos, Finset.filter_nonempty_iff, mem_edgeFinset_iff]
  simp

theorem TriDiagram.sum_mult_eq {k : ℕ} (D : TriDiagram k) :
    ∑ e ∈ D.graph.edgeFinset, D.mult e = 3 * k := by
  have hrew : ∀ e, D.mult e = ∑ j : Fin k, if e ∈ D.triEdges j then 1 else 0 := fun e ↦ by
    rw [mult_def, Finset.card_filter]
  simp_rw [hrew]; rw [Finset.sum_comm]
  have h1 : ∀ j : Fin k,
      (∑ e ∈ D.graph.edgeFinset, if e ∈ D.triEdges j then 1 else 0) = 3 := fun j ↦ by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (D.triEdges_subset_edgeFinset j),
      Finset.sum_const, smul_eq_mul, mul_one, D.card_triEdges j]
  simp_rw [h1]; simp [mul_comm]

/-- Edge-sharing graph between the `k` triangles of `D`. -/
def TriDiagram.stepGraph {k : ℕ} (D : TriDiagram k) : SimpleGraph (Fin k) where
  Adj j₁ j₂ := j₁ ≠ j₂ ∧ ¬ Disjoint (D.triEdges j₁) (D.triEdges j₂)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hd ↦ h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `D.stepGraph`. -/
instance instDecidableRelTriDiagramStepGraphAdj {k : ℕ} (D : TriDiagram k) :
    DecidableRel D.stepGraph.Adj :=
  fun j₁ j₂ ↦ inferInstanceAs (Decidable (j₁ ≠ j₂ ∧ ¬ Disjoint (D.triEdges j₁) (D.triEdges j₂)))

@[simp]
theorem TriDiagram.stepGraph_adj_iff {k : ℕ} (D : TriDiagram k) (j₁ j₂ : Fin k) :
    D.stepGraph.Adj j₁ j₂ ↔ j₁ ≠ j₂ ∧ ¬ Disjoint (D.triEdges j₁) (D.triEdges j₂) := by
  unfold TriDiagram.stepGraph; rfl

/-- A normalized triangle diagram `D` is e-connected if `D.stepGraph` is connected. -/
def TriDiagram.IsEConnected {k : ℕ} (D : TriDiagram k) : Prop := D.stepGraph.Connected

/-- Decidability of `TriDiagram.IsEConnected`. -/
noncomputable instance instDecidableIsEConnected {k : ℕ} (D : TriDiagram k) :
    Decidable D.IsEConnected := Classical.propDecidable _

theorem TriDiagram.isEConnected_def {k : ℕ} (D : TriDiagram k) :
    D.IsEConnected = D.stepGraph.Connected := by unfold TriDiagram.IsEConnected; rfl

theorem TriDiagram.one_le_k_of_isEConnected {k : ℕ} {D : TriDiagram k} (h : D.IsEConnected) :
    1 ≤ k := by rw [isEConnected_def] at h; obtain ⟨j⟩ := h.nonempty; exact Nat.succ_le_of_lt j.pos

theorem TriDiagram.three_le_V {k : ℕ} (hk : 1 ≤ k) (D : TriDiagram k) : 3 ≤ D.V := by
  simpa [D.card_triVerts ⟨0, hk⟩] using Finset.card_le_univ (D.triVerts ⟨0, hk⟩)

theorem TriDiagram.IsEConnected.graph_connected {k : ℕ} {D : TriDiagram k} (h : D.IsEConnected) :
    D.graph.Connected := by
  have hV : 3 ≤ D.V := D.three_le_V (D.one_le_k_of_isEConnected h)
  rw [TriDiagram.isEConnected_def] at h
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨⟨0, by omega⟩⟩ }
  obtain ⟨ju, au, rfl⟩ := D.surj u; obtain ⟨jv, av, rfl⟩ := D.surj v
  have htri : ∀ (j : Fin k) (a b : Fin 3), D.graph.Reachable (D.vmap j a) (D.vmap j b) :=
    fun j a b ↦ if hab : a = b then hab ▸ SimpleGraph.Reachable.rfl else
      SimpleGraph.Adj.reachable ((D.graph_adj_iff _ _).mpr ⟨j,
        (D.mem_triEdges_iff_mem_triVerts j _).mpr ⟨_, (D.mem_triVerts j _).mpr ⟨a, rfl⟩,
          _, (D.mem_triVerts j _).mpr ⟨b, rfl⟩, D.proper j a b hab, rfl⟩⟩)
  have hwalk : ∀ {j₁ j₂ : Fin k}, D.stepGraph.Walk j₁ j₂ →
      ∀ a b : Fin 3, D.graph.Reachable (D.vmap j₁ a) (D.vmap j₂ b) := by
    intro j₁ j₂ w; induction w with
    | nil => exact htri _
    | @cons j₁ j₂ _ hadj _ ih =>
      intro a b; obtain ⟨⟨x, y⟩, he1, he2⟩ := Finset.not_disjoint_iff.mp
        ((D.stepGraph_adj_iff j₁ j₂).mp hadj).2
      have hx : ∀ {j}, s(x, y) ∈ D.triEdges j → x ∈ D.triVerts j := fun {j} he ↦ by
        obtain ⟨c, hc⟩ := (D.mem_triEdges j _).mp he
        exact (Sym2.eq_iff.mp hc).elim (fun h ↦ (D.mem_triVerts j x).mpr ⟨c, h.1.symm⟩)
          (fun h ↦ (D.mem_triVerts j x).mpr ⟨c + 1, h.1.symm⟩)
      obtain ⟨c₁, hc₁⟩ := (D.mem_triVerts j₁ x).mp (hx he1)
      obtain ⟨c₂, hc₂⟩ := (D.mem_triVerts j₂ x).mp (hx he2)
      exact (htri j₁ a c₁).trans (by rw [hc₁, ← hc₂]; exact ih c₂ b)
  obtain ⟨w⟩ := h.preconnected ju jv
  exact hwalk w au av

/-- Canonical equivalence between proper triangle realizations and pairs `(D, s)` of a
normalized triangle diagram `D` together with an injective vertex embedding `Fin D.V ↪ Vertex n`.
-/
noncomputable def properTrisEquiv (k n : ℕ) :
    {T : TriRealization k n // IsProperTriTuple T} ≃
      Σ D : TriDiagram k, (Fin D.V ↪ Vertex n) := by
  classical
  let toFun : {T : TriRealization k n // IsProperTriTuple T} →
      Σ D : TriDiagram k, (Fin D.V ↪ Vertex n) := fun ⟨T, hT⟩ ↦
    let g : Fin (3 * k) → Vertex n :=
      fun i ↦ T ((triFlatEquiv k).symm i).1 ((triFlatEquiv k).symm i).2
    let hdec := canonicalDecompositionNat g
    let V := hdec.choose
    let f := hdec.choose_spec.choose
    let s := hdec.choose_spec.choose_spec.choose
    let hspec := hdec.choose_spec.choose_spec.choose_spec
    let vmap : Fin k → Fin 3 → Fin V := fun j a ↦ f (triFlatEquiv k (j, a))
    ⟨⟨V, vmap, fun v ↦ let ⟨i, hi⟩ := hspec.2.1 v
        ⟨((triFlatEquiv k).symm i).1, ((triFlatEquiv k).symm i).2, by simpa [vmap] using hi⟩,
      fun j a v hv ↦ let ⟨i', hi'lt, hi'eq⟩ := hspec.2.2 (triFlatEquiv k (j, a)) v.1 hv
        ⟨((triFlatEquiv k).symm i').1, ((triFlatEquiv k).symm i').2,
          by rwa [← (triFlatEquiv k).apply_symm_apply i', triFlatEquiv_lt_iff] at hi'lt,
          Fin.ext (by simpa [vmap] using hi'eq)⟩,
      fun j a b hab h ↦ by
        have h1 : s (vmap j a) = T j a := by simpa [g] using hspec.1 (triFlatEquiv k (j, a))
        have h2 : s (vmap j b) = T j b := by simpa [g] using hspec.1 (triFlatEquiv k (j, b))
        exact hT j a b hab (by rw [← h1, ← h2, h])⟩, s⟩
  refine { toFun := toFun
           invFun := fun ⟨D, s⟩ ↦ ⟨fun j a ↦ s (D.vmap j a),
             fun j a b hab h ↦ D.proper j a b hab (s.injective h)⟩
           left_inv := ?_, right_inv := ?_ }
  · rintro ⟨T, hT⟩; apply Subtype.ext; funext j a; dsimp only [toFun]
    let g : Fin (3 * k) → Vertex n :=
      fun i ↦ T ((triFlatEquiv k).symm i).1 ((triFlatEquiv k).symm i).2
    simpa [g] using (canonicalDecompositionNat g).choose_spec.choose_spec.choose_spec.1
      (triFlatEquiv k (j, a))
  · rintro ⟨D, s⟩
    let T : TriRealization k n := fun j a ↦ s (D.vmap j a)
    have hT : IsProperTriTuple T := fun j a b hab h ↦ D.proper j a b hab (s.injective h)
    let D' := (toFun ⟨T, hT⟩).1; let s' := (toFun ⟨T, hT⟩).2
    let g : Fin (3 * k) → Vertex n :=
      fun i ↦ T ((triFlatEquiv k).symm i).1 ((triFlatEquiv k).symm i).2
    have hs'_eq : ∀ j a, s' (D'.vmap j a) = s (D.vmap j a) := fun j a ↦ by
      simpa [toFun, D', s', g, T] using
        (canonicalDecompositionNat g).choose_spec.choose_spec.choose_spec.1 (triFlatEquiv k (j, a))
    have hDeq : D' = D := triDiagram_eq_of_vmap_ker fun j₁ a₁ j₂ a₂ ↦
      ⟨fun h ↦ s.injective (by rw [← hs'_eq, ← hs'_eq, h]),
       fun h ↦ s'.injective (by rw [hs'_eq, hs'_eq, h])⟩
    refine Sigma.ext hDeq ?_
    have hcast : ∀ (E : TriDiagram k) (_ : E = D) (sE : Fin E.V ↪ Vertex n),
        (∀ j a, sE (E.vmap j a) = s (D.vmap j a)) → HEq sE s := by
      rintro E rfl sE hsE; refine heq_of_eq (DFunLike.ext sE s fun v ↦ ?_)
      obtain ⟨j, a, rfl⟩ := E.surj v; exact hsE j a
    exact hcast D' hDeq s' hs'_eq

/-! ### 2. Diagram Weights, Partition Weights, and Lemmas 3.1–3.3 -/

/-- Pre-limiting weight `W_{N,c,R}^{(α, 3)}(D)` of a normalized triangle diagram `D` (`(3.9)`). -/
noncomputable def triDiagramWeight {k : ℕ} (n : ℕ) (c α R : ℝ) (ψ : ℝ → ℝ)
    (D : TriDiagram k) : ℝ :=
  ∑ s : Fin D.V ↪ Vertex n,
    ∫ G, (∏ j : Fin k, triTerm n α R ψ G (fun a ↦ s (D.vmap j a)))
      ∂(erdosRenyiRadiusMeasure n c R ψ)

/-- Definitional unfolding of `triDiagramWeight`. -/
theorem triDiagramWeight_def {k : ℕ} (n : ℕ) (c α R : ℝ) (ψ : ℝ → ℝ) (D : TriDiagram k) :
    triDiagramWeight n c α R ψ D =
      ∑ s : Fin D.V ↪ Vertex n,
        ∫ G, (∏ j : Fin k, triTerm n α R ψ G (fun a ↦ s (D.vmap j a)))
          ∂(erdosRenyiRadiusMeasure n c R ψ) := by
  unfold triDiagramWeight; rfl

/-- Partition-conditioned weight `W_{N,c,R}^{(α, 3)}(D(P))` for a partition `P` of `Fin k`
(`(3.12)`). -/
noncomputable def triPartWeight {k : ℕ} (n : ℕ) (c α R : ℝ) (ψ : ℝ → ℝ) (D : TriDiagram k)
    (P : Finpartition (Finset.univ : Finset (Fin k))) : ℝ :=
  ∑ s : Fin D.V ↪ Vertex n,
    ∏ B ∈ P.parts, ∫ G, (∏ j ∈ B, triTerm n α R ψ G (fun a ↦ s (D.vmap j a)))
      ∂(erdosRenyiRadiusMeasure n c R ψ)

/-- Definitional unfolding of `triPartWeight`. -/
theorem triPartWeight_def {k : ℕ} (n : ℕ) (c α R : ℝ) (ψ : ℝ → ℝ) (D : TriDiagram k)
    (P : Finpartition (Finset.univ : Finset (Fin k))) :
    triPartWeight n c α R ψ D P =
      ∑ s : Fin D.V ↪ Vertex n,
        ∏ B ∈ P.parts, ∫ G, (∏ j ∈ B, triTerm n α R ψ G (fun a ↦ s (D.vmap j a)))
          ∂(erdosRenyiRadiusMeasure n c R ψ) := by
  unfold triPartWeight; rfl

private lemma sum_mixedCumulant_fiber_eq_sum_triPartWeight {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) (c α R : ℝ) (ψ : ℝ → ℝ) (D : TriDiagram k) :
    (∑ s : Fin D.V ↪ Vertex n,
      mixedCumulant (erdosRenyiRadiusMeasure n c R ψ)
        (fun j G ↦ triTerm n α R ψ G (fun a ↦ s (D.vmap j a)))) =
      ∑ P : Finpartition (Finset.univ : Finset (Fin k)),
        (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ) *
          triPartWeight n c α R ψ D P := by
  simp_rw [mixedCumulant_of_pos hk, triPartWeight_def, Finset.mul_sum]
  exact Finset.sum_comm

/-- **Diagram-partition cumulant expansion `(3.11)` / `(5.2)`**: for `1 ≤ k`, the `k`-th cumulant
of `closedWalkCount n 3 α R ψ` expands over normalized triangle diagrams and partitions of `Fin k`.
-/
theorem cumulant_closedWalkCount_three_eq_sum_diagrams {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) (c α R : ℝ) (ψ : ℝ → ℝ) :
    cumulant (closedWalkCount n 3 α R ψ) k (erdosRenyiRadiusMeasure n c R ψ) =
      ∑ D : TriDiagram k, ∑ P : Finpartition (Finset.univ : Finset (Fin k)),
        (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ) *
          triPartWeight n c α R ψ D P := by
  classical
  rw [cumulant_closedWalkCount_three_eq_sum_proper,
    ← Finset.sum_coe_sort (Finset.univ.filter (IsProperTriTuple (k := k) (n := n)))]
  let eSub : (Finset.univ.filter (IsProperTriTuple (k := k) (n := n))) ≃
      {T : TriRealization k n // IsProperTriTuple T} :=
    Equiv.subtypeEquivRight fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  rw [← Equiv.sum_comp (eSub.trans (properTrisEquiv k n)).symm, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  have hterm : ∀ s : Fin D.V ↪ Vertex n,
      mixedCumulant (erdosRenyiRadiusMeasure n c R ψ)
        (fun j G ↦ triTerm n α R ψ G
          (((eSub.trans (properTrisEquiv k n)).symm ⟨D, s⟩).1 j)) =
      mixedCumulant (erdosRenyiRadiusMeasure n c R ψ)
        (fun j G ↦ triTerm n α R ψ G (fun a ↦ s (D.vmap j a))) := fun _ ↦ rfl
  simp_rw [hterm]
  exact sum_mixedCumulant_fiber_eq_sum_triPartWeight hk n c α R ψ D

theorem triPartWeight_indiscrete {k : ℕ} {h : (Finset.univ : Finset (Fin k)) ≠ ⊥}
    (n : ℕ) (c α R : ℝ) (ψ : ℝ → ℝ) (D : TriDiagram k) :
    triPartWeight n c α R ψ D (Finpartition.indiscrete h) =
      triDiagramWeight n c α R ψ D := by
  rw [triPartWeight_def, triDiagramWeight_def]; simp [Finpartition.indiscrete_parts]

theorem card_parts_eq_one_iff_indiscrete {k : ℕ} {h : (Finset.univ : Finset (Fin k)) ≠ ⊥}
    (P : Finpartition (Finset.univ : Finset (Fin k))) :
    P.parts.card = 1 ↔ P = Finpartition.indiscrete h := by
  constructor
  · intro h1
    obtain ⟨B, hB⟩ := Finset.card_eq_one.mp h1
    ext C; rw [hB, Finpartition.indiscrete_parts, Finset.mem_singleton, Finset.mem_singleton]
    have hsup := P.sup_parts; rw [hB, Finset.sup_singleton] at hsup
    exact hsup ▸ Iff.rfl
  · rintro rfl; simp [Finpartition.indiscrete_parts]

/-- **Triangle Lemma 3.1 (`(3.13)`)**: if `D` is not e-connected, its total Möbius-weighted
partition sum vanishes identically. -/
theorem sum_triPartWeight_eq_zero_of_not_isEConnected {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) (c α R : ℝ) (ψ : ℝ → ℝ) {D : TriDiagram k} (hD : ¬ D.IsEConnected) :
    ∑ P : Finpartition (Finset.univ : Finset (Fin k)),
      (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ) *
        triPartWeight n c α R ψ D P = 0 := by
  classical
  rw [← sum_mixedCumulant_fiber_eq_sum_triPartWeight hk]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [TriDiagram.isEConnected_def] at hD
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hnot_pre : ¬ D.stepGraph.Preconnected := fun hp ↦ hD ⟨hp⟩
  unfold SimpleGraph.Preconnected at hnot_pre; push Not at hnot_pre
  obtain ⟨j₀, j₁, hnot_reach⟩ := hnot_pre
  let A : Finset (Fin k) := Finset.univ.filter fun j ↦ D.stepGraph.Reachable j₀ j
  let B : Finset (Fin k) := Finset.univ.filter fun j ↦ ¬ D.stepGraph.Reachable j₀ j
  have hAB : A ∪ B = Finset.univ := Finset.filter_union_filter_not_eq _ _
  have hdisj : Disjoint A B := Finset.disjoint_filter_filter_not _ _ _
  have hA : A.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩⟩
  have hB : B.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_reach⟩⟩
  let κ := {e : Sym2 (Vertex n) // ¬ e.IsDiag}
  let wLift : Sym2 (Vertex n) → ℝ :=
    Sym2.lift ⟨fun (u v : Vertex n) ↦ 1 + α * (ψ (|((u : ℝ) - (v : ℝ))| / R)) ^ 2,
      fun u v ↦ by simp only [abs_sub_comm]⟩
  let ξ : κ → SimpleGraph (Vertex n) → ℝ := fun e G ↦ if edgeBool e.1 G then wLift e.1 else 0
  have hξ_indep : iIndepFun ξ (erdosRenyiRadiusMeasure n c R ψ) :=
    (iIndepFun_edgeBool_erdosRenyiRadiusMeasure n c R ψ).comp
      (fun e b ↦ if b then wLift e.1 else 0) fun _ ↦ measurable_of_countable _
  have hξ_meas : ∀ e, AEMeasurable (ξ e) (erdosRenyiRadiusMeasure n c R ψ) :=
    fun _ ↦ Measurable.of_discrete.aemeasurable
  have hemb_nondiag : ∀ {j : Fin k} {e : Sym2 (Fin D.V)}, e ∈ D.triEdges j →
      ¬ (Sym2.map s e).IsDiag := fun {j} {e} he ↦ by
    obtain ⟨a, rfl⟩ := (D.mem_triEdges j e).mp he
    simp only [Sym2.map_mk, Sym2.mk_isDiag_iff]
    exact fun h ↦ D.proper j a (a + 1) (by fin_cases a <;> decide) (s.injective h)
  let E : Fin k → Finset κ := fun j ↦
    (D.triEdges j).attach.image fun e ↦ ⟨Sym2.map s e.1, hemb_nondiag e.2⟩
  have hmemE : ∀ (j : Fin k) (a : Fin 3),
      (⟨s(s (D.vmap j a), s (D.vmap j (a + 1))),
        hemb_nondiag ((D.mem_triEdges j _).mpr ⟨a, rfl⟩)⟩ : κ) ∈ E j := fun j a ↦
    Finset.mem_image.mpr ⟨⟨s(D.vmap j a, D.vmap j (a + 1)),
      (D.mem_triEdges j _).mpr ⟨a, rfl⟩⟩, Finset.mem_attach _ _, rfl⟩
  let g : ∀ j : Fin k, (E j → ℝ) → ℝ := fun j u ↦
    u ⟨_, hmemE j 0⟩ * u ⟨_, hmemE j 1⟩ * u ⟨_, hmemE j 2⟩
  have hg : ∀ j, Measurable (g j) := fun j ↦ by unfold g; fun_prop
  have hedgeBool : ∀ (e : Sym2 (Vertex n)) (G : SimpleGraph (Vertex n)),
      edgeBool e G = true ↔ e ∈ G.edgeSet := fun e G ↦ by
    classical exact @decide_eq_true_iff (e ∈ G.edgeSet) _
  have hX : ∀ (j : Fin k) (G : SimpleGraph (Vertex n)),
      triTerm n α R ψ G (fun a ↦ s (D.vmap j a)) = g j (fun e : E j ↦ ξ e.1 G) := fun j G ↦ by
    have h1 : ∀ a : Fin 3, weightedAdjMatrix n α R ψ G (s (D.vmap j a)) (s (D.vmap j (a + 1))) =
        ξ ⟨s(s (D.vmap j a), s (D.vmap j (a + 1))),
          hemb_nondiag ((D.mem_triEdges j _).mpr ⟨a, rfl⟩)⟩ G := fun a ↦ by
      rw [weightedAdjMatrix_apply]; dsimp only [ξ]
      have hw : wLift s(s (D.vmap j a), s (D.vmap j (a + 1))) =
          1 + α * (ψ (|((s (D.vmap j a) : ℝ) - (s (D.vmap j (a + 1)) : ℝ))| / R)) ^ 2 := rfl
      rw [hw]
      by_cases hadj : G.Adj (s (D.vmap j a)) (s (D.vmap j (a + 1)))
      · have hb : edgeBool s(s (D.vmap j a), s (D.vmap j (a + 1))) G = true :=
          (hedgeBool _ G).mpr hadj
        simp [hadj, hb]
      · have hb : edgeBool s(s (D.vmap j a), s (D.vmap j (a + 1))) G = false := by
          rwa [Bool.eq_false_iff, ne_eq, hedgeBool]
        simp [hadj, hb]
    rw [triTerm_def]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (h1 0) (h1 1)) (h1 2)
  have hE_disj : Disjoint (A.biUnion E) (B.biUnion E) := by
    rw [Finset.disjoint_left]
    intro e heA heB
    obtain ⟨ja, hjaA, heja⟩ := Finset.mem_biUnion.mp heA
    obtain ⟨jb, hjbB, hejb⟩ := Finset.mem_biUnion.mp heB
    obtain ⟨ea, _, hea_eq⟩ := Finset.mem_image.mp heja
    obtain ⟨eb, _, heb_eq⟩ := Finset.mem_image.mp hejb
    have he_eq : ea.1 = eb.1 :=
      Sym2.map.injective s.injective (congrArg Subtype.val (hea_eq.trans heb_eq.symm))
    have hja : D.stepGraph.Reachable j₀ ja := (Finset.mem_filter.mp hjaA).2
    have hjb : ¬ D.stepGraph.Reachable j₀ jb := (Finset.mem_filter.mp hjbB).2
    have hadj : D.stepGraph.Adj ja jb := (D.stepGraph_adj_iff ja jb).mpr
      ⟨fun h ↦ hjb (h ▸ hja), Finset.not_disjoint_iff.mpr ⟨ea.1, ea.2, he_eq ▸ eb.2⟩⟩
    exact hjb (hja.trans hadj.reachable)
  rw [mixedCumulant_def]
  exact mixedCumulantOn_eq_zero_of_iIndepFun_disjoint _ hξ_indep hξ_meas E g hg hX
    hAB hdisj hA hB hE_disj

private lemma prod_triTerm_subset_eq {k n : ℕ} (α R : ℝ) (ψ : ℝ → ℝ)
    (G : SimpleGraph (Vertex n)) (D : TriDiagram k) (s : Fin D.V ↪ Vertex n)
    (B : Finset (Fin k)) :
    (∏ j ∈ B, triTerm n α R ψ G (fun a ↦ s (D.vmap j a))) =
      ∏ e ∈ (B.biUnion D.triEdges).map s.sym2Map,
        sym2EdgeWeight n α R ψ G e ^
          (B.filter fun j ↦ e ∈ (D.triEdges j).map s.sym2Map).card := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert j₀ B hj₀ ih =>
    rw [Finset.prod_insert hj₀, ih]
    let Ej₀ : Finset (Sym2 (Vertex n)) := (D.triEdges j₀).map s.sym2Map
    let EB : Finset (Sym2 (Vertex n)) := (B.biUnion D.triEdges).map s.sym2Map
    have htri_j₀ : triTerm n α R ψ G (fun a ↦ s (D.vmap j₀ a)) =
        ∏ e ∈ Ej₀, sym2EdgeWeight n α R ψ G e := by
      have h01 : s(D.vmap j₀ 0, D.vmap j₀ 1) ≠ s(D.vmap j₀ 1, D.vmap j₀ 2) := fun h ↦
        (Sym2.eq_iff.mp h).elim (D.proper j₀ 0 1 (by decide) ∘ And.left)
          (D.proper j₀ 0 2 (by decide) ∘ And.left)
      have h02 : s(D.vmap j₀ 0, D.vmap j₀ 1) ≠ s(D.vmap j₀ 2, D.vmap j₀ 0) := fun h ↦
        (Sym2.eq_iff.mp h).elim (D.proper j₀ 0 2 (by decide) ∘ And.left)
          (D.proper j₀ 1 2 (by decide) ∘ And.right)
      have h12 : s(D.vmap j₀ 1, D.vmap j₀ 2) ≠ s(D.vmap j₀ 2, D.vmap j₀ 0) := fun h ↦
        (Sym2.eq_iff.mp h).elim (D.proper j₀ 1 2 (by decide) ∘ And.left)
          (D.proper j₀ 1 0 (by decide) ∘ And.left)
      dsimp only [Ej₀]
      rw [D.triEdges_def j₀, Finset.prod_map, Finset.prod_insert (by simp [h01, h02]),
        Finset.prod_insert (by simp [h12]), Finset.prod_singleton]
      simp only [Embedding.sym2Map_apply, Sym2.map_mk, sym2EdgeWeight_mk, triTerm_def]; ring
    rw [htri_j₀, Finset.biUnion_insert, Finset.map_union]
    let U := Ej₀ ∪ EB
    have h1 : (∏ e ∈ Ej₀, sym2EdgeWeight n α R ψ G e) =
        ∏ e ∈ U, sym2EdgeWeight n α R ψ G e ^ (if e ∈ Ej₀ then 1 else 0) := by
      rw [← Finset.prod_sdiff (Finset.subset_union_left : Ej₀ ⊆ U)]
      have hr : ∏ x ∈ U \ Ej₀, sym2EdgeWeight n α R ψ G x ^ (if x ∈ Ej₀ then 1 else 0) = 1 :=
        Finset.prod_eq_one fun x hx ↦ by simp [(Finset.mem_sdiff.mp hx).2]
      rw [hr, one_mul]; exact Finset.prod_congr rfl fun x hx ↦ by simp [hx]
    have h2 : (∏ e ∈ EB, sym2EdgeWeight n α R ψ G e ^
          (B.filter fun j ↦ e ∈ (D.triEdges j).map s.sym2Map).card) =
        ∏ e ∈ U, sym2EdgeWeight n α R ψ G e ^
          (B.filter fun j ↦ e ∈ (D.triEdges j).map s.sym2Map).card := by
      rw [← Finset.prod_sdiff (Finset.subset_union_right : EB ⊆ U)]
      have hr : ∏ x ∈ U \ EB, sym2EdgeWeight n α R ψ G x ^
          (B.filter fun j ↦ x ∈ (D.triEdges j).map s.sym2Map).card = 1 := by
        refine Finset.prod_eq_one fun x hx ↦ ?_
        have hnot : (B.filter fun j ↦ x ∈ (D.triEdges j).map s.sym2Map) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro j hj hmem
          obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp hmem
          exact (Finset.mem_sdiff.mp hx).2
            (Finset.mem_map_of_mem _ (Finset.mem_biUnion.mpr ⟨j, hj, he'⟩))
        rw [hnot, Finset.card_empty, pow_zero]
      rw [hr, one_mul]
    rw [h1, h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [← pow_add, Finset.filter_insert]
    split_ifs with he
    · rw [Finset.card_insert_of_notMem (by simp [hj₀]), add_comm]
    · simp

private lemma integral_prod_triTerm_subset_eq {k n : ℕ} {c : ℝ} (hc0 : 0 ≤ c)
    (hcN : c ≤ 2 * (n : ℝ) + 1) (α R : ℝ) {ψ : ℝ → ℝ} (hψ : Function.Even ψ)
    (D : TriDiagram k) (s : Fin D.V ↪ Vertex n) (B : Finset (Fin k)) :
    (∫ G, (∏ j ∈ B, triTerm n α R ψ G (fun a ↦ s (D.vmap j a)))
      ∂(erdosRenyiRadiusMeasure n c R ψ)) =
      ∏ e ∈ B.biUnion D.triEdges,
        (c / (2 * (n : ℝ) + 1)) *
          sym2EdgeKernel α ψ (B.filter fun j ↦ e ∈ D.triEdges j).card R
            (fun v ↦ (s v : ℤ)) e := by
  classical
  simp_rw [prod_triTerm_subset_eq α R ψ _ D s B]
  let S := (B.biUnion D.triEdges).map s.sym2Map
  let mS : Sym2 (Vertex n) → ℕ :=
    fun e ↦ (B.filter fun j ↦ e ∈ (D.triEdges j).map s.sym2Map).card
  have hS : S ⊆ SimpleGraph.nonDiagSym2Finset (Vertex n) := fun e he ↦ by
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨j, _, hej⟩ := Finset.mem_biUnion.mp he₀
    obtain ⟨a, rfl⟩ := (D.mem_triEdges j e₀).mp hej
    rw [SimpleGraph.mem_nonDiagSym2Finset_iff, Embedding.sym2Map_apply, Sym2.map_mk,
      Sym2.mk_isDiag_iff]
    exact fun h ↦ D.proper j a (a + 1) (by fin_cases a <;> decide) (s.injective h)
  have hmS : ∀ e ∈ S, 1 ≤ mS e := fun e he ↦ by
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨j, hjB, hej⟩ := Finset.mem_biUnion.mp he₀
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjB, Finset.mem_map_of_mem _ hej⟩⟩
  rw [integral_prod_edgeWeight_pow hc0 hcN α R hψ S hS mS hmS, Finset.prod_map]
  refine Finset.prod_congr rfl fun e₀ _ ↦ ?_
  have hm_eq : mS (s.sym2Map e₀) = (B.filter fun j ↦ e₀ ∈ D.triEdges j).card := by
    dsimp only [mS]; congr 1; ext j
    simp only [Finset.mem_filter, and_congr_right_iff]
    exact fun _ ↦ Finset.mem_map' s.sym2Map
  rw [hm_eq]; congr 1
  rcases e₀ with ⟨u, v⟩
  rw [Embedding.sym2Map_apply, Sym2.map_mk, sym2EdgeKernel_mk]
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(s u, s v)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, abs_sub_comm]

/-- **Explicit lattice-sum formula `(3.10)` for `triDiagramWeight`**. -/
theorem triDiagramWeight_eq_sum_prod {k n : ℕ} {c : ℝ} (hc0 : 0 ≤ c)
    (hcN : c ≤ 2 * (n : ℝ) + 1) (α R : ℝ) {ψ : ℝ → ℝ} (hψ : Function.Even ψ)
    (D : TriDiagram k) :
    triDiagramWeight n c α R ψ D =
      ∑ s : Fin D.V ↪ Vertex n,
        ∏ e ∈ D.graph.edgeFinset,
          (c / (2 * (n : ℝ) + 1)) *
            sym2EdgeKernel α ψ (D.mult e) R (fun v ↦ (s v : ℤ)) e := by
  rw [triDiagramWeight_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_prod_triTerm_subset_eq hc0 hcN α R hψ D s Finset.univ, D.edgeFinset_eq_biUnion]
  rfl

/-- **Explicit lattice-sum formula `(3.12)` for `triPartWeight`**. -/
theorem triPartWeight_eq_sum_prod {k n : ℕ} {c : ℝ} (hc0 : 0 ≤ c)
    (hcN : c ≤ 2 * (n : ℝ) + 1) (α R : ℝ) {ψ : ℝ → ℝ} (hψ : Function.Even ψ)
    (D : TriDiagram k) (P : Finpartition (Finset.univ : Finset (Fin k))) :
    triPartWeight n c α R ψ D P =
      ∑ s : Fin D.V ↪ Vertex n,
        ∏ B ∈ P.parts, ∏ e ∈ B.biUnion D.triEdges,
          (c / (2 * (n : ℝ) + 1)) *
            sym2EdgeKernel α ψ (B.filter fun j ↦ e ∈ D.triEdges j).card R
              (fun v ↦ (s v : ℤ)) e := by
  rw [triPartWeight_def]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.prod_congr rfl fun B _ ↦
    integral_prod_triTerm_subset_eq hc0 hcN α R hψ D s B

theorem triDiagramWeight_nonneg {k n : ℕ} {c : ℝ} (hc0 : 0 ≤ c)
    (hcN : c ≤ 2 * (n : ℝ) + 1) {α : ℝ} (hα : 0 ≤ α) (R : ℝ)
    {ψ : ℝ → ℝ} (hψ : Function.Even ψ) (D : TriDiagram k) :
    0 ≤ triDiagramWeight n c α R ψ D := by
  rw [triDiagramWeight_eq_sum_prod hc0 hcN α R hψ D]
  refine Finset.sum_nonneg fun s _ ↦ Finset.prod_nonneg fun e _ ↦ mul_nonneg (by positivity) ?_
  rcases e with ⟨u, v⟩; rw [sym2EdgeKernel_mk]; exact edgeKernel_nonneg hα ψ _ _

/-- **Triangle Lemma 3.2 (`(5.6)`)**: for any e-connected normalized triangle diagram `D`,
`|triDiagramWeight n c α R ψ D| ≤ C * N * R^{V - 1} * (c / N)^E` uniformly for `0 ≤ c ≤ N` and
`1 ≤ R`. -/
theorem exists_triDiagramWeight_le {k : ℕ} {D : TriDiagram k} (hD : D.IsEConnected)
    {α : ℝ} {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : α = 0 ∨ HasAllProfileMoments ψ) :
    ∃ C > 0, ∀ (n : ℕ) ⦃c R : ℝ⦄, 0 ≤ c → c ≤ 2 * (n : ℝ) + 1 → 1 ≤ R →
      |triDiagramWeight n c α R ψ D| ≤
        C * (2 * (n : ℝ) + 1) * R ^ (D.V - 1) *
          (c / (2 * (n : ℝ) + 1)) ^ D.graph.edgeFinset.card := by
  classical
  have hk : 1 ≤ k := D.one_le_k_of_isEConnected hD
  have hV : 3 ≤ D.V := D.three_le_V hk
  have hV_eq : (D.V - 1) + 1 = D.V := by omega
  let eFin : Fin ((D.V - 1) + 1) ≃ Fin D.V := finCongr hV_eq
  let G' : SimpleGraph (Fin ((D.V - 1) + 1)) := D.graph.comap eFin
  have hiso : G' ≃g D.graph := { toEquiv := eFin, map_rel_iff' := Iff.rfl }
  have hG'_conn : G'.Connected := hiso.symm.connected_iff.mp hD.graph_connected
  let mult' : Sym2 (Fin ((D.V - 1) + 1)) → ℕ := fun e ↦ D.mult (e.map eFin)
  have hmom' : ∀ e ∈ G'.edgeSet, α = 0 ∨ mult' e = 0 ∨ HasAllProfileMoments ψ :=
    fun _ _ ↦ hmom.elim Or.inl (fun h ↦ Or.inr (Or.inr h))
  obtain ⟨C, hCpos, hC⟩ := exists_sum_connectedGraph_abs_edgeKernel_le G' hG'_conn hψ mult' hmom'
  refine ⟨C, hCpos, fun n c R hc0 hcN hR1 ↦ ?_⟩
  rw [triDiagramWeight_eq_sum_prod hc0 hcN α R hψ.even D]
  have hp_nn : 0 ≤ c / (2 * (n : ℝ) + 1) := by positivity
  calc |∑ s : Fin D.V ↪ Vertex n,
        ∏ e ∈ D.graph.edgeFinset,
          (c / (2 * (n : ℝ) + 1)) * sym2EdgeKernel α ψ (D.mult e) R (fun v ↦ (s v : ℤ)) e|
      ≤ ∑ s : Fin D.V ↪ Vertex n,
          |∏ e ∈ D.graph.edgeFinset,
            (c / (2 * (n : ℝ) + 1)) * sym2EdgeKernel α ψ (D.mult e) R (fun v ↦ (s v : ℤ)) e| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = (c / (2 * (n : ℝ) + 1)) ^ D.graph.edgeFinset.card *
          ∑ s : Fin D.V ↪ Vertex n,
            ∏ e ∈ D.graph.edgeFinset,
              |sym2EdgeKernel α ψ (D.mult e) R (fun v ↦ (s v : ℤ)) e| := by
        simp_rw [Finset.abs_prod, abs_mul, abs_of_nonneg hp_nn, Finset.prod_mul_distrib,
          Finset.prod_const]
        rw [← Finset.mul_sum]
    _ ≤ (c / (2 * (n : ℝ) + 1)) ^ D.graph.edgeFinset.card *
          (C * (2 * (n : ℝ) + 1) * R ^ (D.V - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp_nn _)
        have hmap_edges : D.graph.edgeFinset = G'.edgeFinset.map eFin.toEmbedding.sym2Map := by
          ext e; rcases e with ⟨u, v⟩
          simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_map]
          constructor
          · intro huv
            refine ⟨s(eFin.symm u, eFin.symm v), ?_, by simp⟩
            change D.graph.Adj (eFin (eFin.symm u)) (eFin (eFin.symm v)); simpa using huv
          · rintro ⟨⟨u', v'⟩, hu'v', heq⟩
            simp only [Embedding.sym2Map_apply, Sym2.map_mk, Equiv.coe_toEmbedding] at heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hu'v'
            · exact hu'v'.symm
        let gSum : (Fin ((D.V - 1) + 1) → Vertex n) → ℝ := fun f ↦
          ∏ e' ∈ G'.edgeFinset, |sym2EdgeKernel α ψ (mult' e') R (fun i ↦ (f i : ℤ)) e'|
        have hsum_inj : (∑ s : Fin D.V ↪ Vertex n,
            ∏ e ∈ D.graph.edgeFinset,
              |sym2EdgeKernel α ψ (D.mult e) R (fun v ↦ (s v : ℤ)) e|) ≤
            ∑ f : Fin ((D.V - 1) + 1) → Vertex n, gSum f := by
          let injMap : (Fin D.V ↪ Vertex n) → (Fin ((D.V - 1) + 1) → Vertex n) :=
            fun s i ↦ s (eFin i)
          have hrew : ∀ s : Fin D.V ↪ Vertex n,
              (∏ e ∈ D.graph.edgeFinset,
                |sym2EdgeKernel α ψ (D.mult e) R (fun v ↦ (s v : ℤ)) e|) =
              gSum (injMap s) := fun s ↦ by
            dsimp only [gSum, injMap]
            rw [hmap_edges, Finset.prod_map]
            refine Finset.prod_congr rfl fun e' _ ↦ ?_
            rcases e' with ⟨u', v'⟩; simp [mult']
          simp_rw [hrew]
          have hinj : Function.Injective injMap := fun s₁ s₂ h ↦ DFunLike.ext s₁ s₂ fun v ↦ by
            simpa [injMap] using congrFun h (eFin.symm v)
          rw [← Finset.sum_image (f := gSum) (g := injMap) (fun _ _ _ _ h ↦ hinj h)]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
        exact hsum_inj.trans (hC n hR1)
    _ = C * (2 * (n : ℝ) + 1) * R ^ (D.V - 1) *
          (c / (2 * (n : ℝ) + 1)) ^ D.graph.edgeFinset.card := by ring

private lemma prod_edgeKernel_abs_le_sum {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (α : ℝ) (ψ : ℝ → ℝ) (m : ι → ℕ) (x : ℝ) :
    (∏ b ∈ S, edgeKernel |α| ψ (m b) x) ≤ edgeKernel |α| ψ (∑ b ∈ S, m b) x := by
  classical
  induction S using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | @cons a S ha ih =>
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    · rw [Finset.prod_cons, Finset.sum_cons]
      have h1 := ih hSne
      have hexp_le : Real.exp (-(ψ x) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
      calc edgeKernel |α| ψ (m a) x * ∏ b ∈ S, edgeKernel |α| ψ (m b) x
          ≤ edgeKernel |α| ψ (m a) x * edgeKernel |α| ψ (∑ b ∈ S, m b) x :=
            mul_le_mul_of_nonneg_left h1 (edgeKernel_nonneg (abs_nonneg α) ψ _ _)
        _ = ((1 + |α| * (ψ x) ^ 2) ^ (m a + ∑ b ∈ S, m b) *
              Real.exp (-(ψ x) ^ 2)) * Real.exp (-(ψ x) ^ 2) := by
            simp only [edgeKernel_def, pow_add]; ring
        _ ≤ ((1 + |α| * (ψ x) ^ 2) ^ (m a + ∑ b ∈ S, m b) * Real.exp (-(ψ x) ^ 2)) * 1 :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = edgeKernel |α| ψ (m a + ∑ b ∈ S, m b) x := by
            rw [mul_one, edgeKernel_def]

/-- **Pointwise partition suppression bound `(3.18)`**: for any non-trivial partition `P`
(`2 ≤ P.parts.card`) of an e-connected triangle diagram `D` and `0 ≤ c ≤ 2n + 1`,
`|triPartWeight n c α R ψ D P| ≤ (c / (2n + 1)) * triDiagramWeight n c |α| R ψ D`. -/
theorem abs_triPartWeight_le {k n : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hcN : c ≤ 2 * (n : ℝ) + 1)
    (α R : ℝ) {ψ : ℝ → ℝ} (hψ : Function.Even ψ) {D : TriDiagram k} (hD : D.IsEConnected)
    {P : Finpartition (Finset.univ : Finset (Fin k))} (hP : 2 ≤ P.parts.card) :
    |triPartWeight n c α R ψ D P| ≤
      (c / (2 * (n : ℝ) + 1)) * triDiagramWeight n c |α| R ψ D := by
  classical
  rw [triPartWeight_eq_sum_prod hc0 hcN α R hψ D P,
    triDiagramWeight_eq_sum_prod hc0 hcN |α| R hψ D, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
  have hp0 : 0 ≤ c / (2 * (n : ℝ) + 1) := by positivity
  have hp1 : c / (2 * (n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hcN (by positivity)
  obtain ⟨B₀, hB₀⟩ : P.parts.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j₀, hj₀⟩ := P.nonempty_of_mem_parts hB₀
  have hcompl_ne : (Finset.univ \ B₀).Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h_empty
    have hBu : B₀ = Finset.univ := Finset.eq_univ_of_forall fun x ↦ h_empty (Finset.mem_univ x)
    have hsingle : P.parts = {B₀} := by
      ext C; simp only [Finset.mem_singleton]
      refine ⟨fun hC ↦ ?_, fun hC ↦ hC ▸ hB₀⟩
      by_contra hne
      obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hC
      exact Finset.disjoint_left.mp (P.disjoint hC hB₀ hne) hx (hBu ▸ Finset.mem_univ x)
    rw [hsingle, Finset.card_singleton] at hP; omega
  obtain ⟨j₁, hj₁⟩ := hcompl_ne
  rw [TriDiagram.isEConnected_def] at hD
  obtain ⟨w⟩ := hD.preconnected j₀ j₁
  have hex_cut : ∃ (ja jb : Fin k), ja ∈ B₀ ∧ jb ∉ B₀ ∧ D.stepGraph.Adj ja jb := by
    have hw : ∀ {u v : Fin k}, D.stepGraph.Walk u v → u ∈ B₀ → v ∉ B₀ →
        ∃ ja jb, ja ∈ B₀ ∧ jb ∉ B₀ ∧ D.stepGraph.Adj ja jb := by
      intro u v walk
      induction walk with
      | nil => intro hu hv; exact (hv hu).elim
      | @cons u m v hadj _ ih =>
        intro hu hv; by_cases hm : m ∈ B₀
        · exact ih hm hv
        · exact ⟨u, m, hu, hm, hadj⟩
    exact hw w hj₀ (Finset.mem_sdiff.mp hj₁).2
  obtain ⟨ja, jb, hjaB₀, hjb_not, hadj_ab⟩ := hex_cut
  let B₁ := P.part jb
  have hB₁ : B₁ ∈ P.parts := P.part_mem.mpr (Finset.mem_univ jb)
  have hjbB₁ : jb ∈ B₁ := P.mem_part (Finset.mem_univ jb)
  obtain ⟨ecut, he_ja, he_jb⟩ := Finset.not_disjoint_iff.mp
    ((D.stepGraph_adj_iff ja jb).mp hadj_ab).2
  have hecut_mem : ecut ∈ D.graph.edgeFinset := (D.mem_edgeFinset_iff ecut).mpr ⟨ja, he_ja⟩
  let S_e : Sym2 (Fin D.V) → Finset (Finset (Fin k)) :=
    fun e ↦ P.parts.filter fun B ↦ e ∈ B.biUnion D.triEdges
  have hSe_nonempty : ∀ e ∈ D.graph.edgeFinset, (S_e e).Nonempty := fun e he ↦ by
    obtain ⟨j, hj⟩ := (D.mem_edgeFinset_iff e).mp he
    exact ⟨P.part j, Finset.mem_filter.mpr
      ⟨P.part_mem.mpr (Finset.mem_univ j),
        Finset.mem_biUnion.mpr ⟨j, P.mem_part (Finset.mem_univ j), hj⟩⟩⟩
  have hSe_cut : 2 ≤ (S_e ecut).card :=
    Finset.one_lt_card.mpr ⟨B₀, Finset.mem_filter.mpr ⟨hB₀, Finset.mem_biUnion.mpr
      ⟨ja, hjaB₀, he_ja⟩⟩, B₁, Finset.mem_filter.mpr ⟨hB₁, Finset.mem_biUnion.mpr
      ⟨jb, hjbB₁, he_jb⟩⟩, fun h ↦ hjb_not (h ▸ hjbB₁)⟩
  have hsum_Se : ∑ e ∈ D.graph.edgeFinset, (S_e e).card ≥ D.graph.edgeFinset.card + 1 := by
    rw [← Finset.add_sum_erase _ _ hecut_mem]
    have hrest : ∑ e ∈ D.graph.edgeFinset.erase ecut, 1 ≤
        ∑ e ∈ D.graph.edgeFinset.erase ecut, (S_e e).card :=
      Finset.sum_le_sum fun e he ↦
        Finset.card_pos.mpr (hSe_nonempty e (Finset.mem_of_mem_erase he))
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hecut_mem] at hrest
    have hcard_pos : 1 ≤ D.graph.edgeFinset.card := Finset.card_pos.mpr ⟨ecut, hecut_mem⟩
    omega
  let f : Finset (Fin k) → Sym2 (Fin D.V) → ℝ := fun B e ↦
    (c / (2 * (n : ℝ) + 1)) *
      |sym2EdgeKernel α ψ (B.filter fun j ↦ e ∈ D.triEdges j).card R (fun v ↦ (s v : ℤ)) e|
  have hswap : (∏ B ∈ P.parts, ∏ e ∈ B.biUnion D.triEdges, f B e) =
      ∏ e ∈ D.graph.edgeFinset, ∏ B ∈ S_e e, f B e := by
    have h1 : ∀ B ∈ P.parts, (∏ e ∈ B.biUnion D.triEdges, f B e) =
        ∏ e ∈ D.graph.edgeFinset, if e ∈ B.biUnion D.triEdges then f B e else 1 := fun B _ ↦ by
      have hsub : B.biUnion D.triEdges ⊆ D.graph.edgeFinset := fun e he ↦ by
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp he; exact D.triEdges_subset_edgeFinset j hj
      rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    rw [Finset.prod_congr rfl h1, Finset.prod_comm]
    exact Finset.prod_congr rfl fun e _ ↦ by rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  simp_rw [Finset.abs_prod, abs_mul, abs_of_nonneg hp0]
  change (∏ B ∈ P.parts, ∏ e ∈ B.biUnion D.triEdges, f B e) ≤ _
  rw [hswap]
  have hedge_le : ∀ e ∈ D.graph.edgeFinset,
      (∏ B ∈ S_e e, f B e) ≤
        (c / (2 * (n : ℝ) + 1)) ^ (S_e e).card *
          sym2EdgeKernel |α| ψ (D.mult e) R (fun v ↦ (s v : ℤ)) e := fun e he ↦ by
    dsimp only [f]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0 _)
    rcases e with ⟨u, v⟩
    simp_rw [sym2EdgeKernel_mk]
    have hle1 : (∏ B ∈ S_e s(u, v),
          |edgeKernel α ψ (B.filter fun j ↦ s(u, v) ∈ D.triEdges j).card
            (|(s u : ℝ) - (s v : ℝ)| / R)|) ≤
        ∏ B ∈ S_e s(u, v),
          edgeKernel |α| ψ (B.filter fun j ↦ s(u, v) ∈ D.triEdges j).card
            (|(s u : ℝ) - (s v : ℝ)| / R) := by
      gcongr with B
      exact abs_edgeKernel_le_abs _ _ _ _
    have hsum_mult : (∑ B ∈ S_e s(u, v), (B.filter fun j ↦ s(u, v) ∈ D.triEdges j).card) =
        D.mult s(u, v) := by
      have h0 : ∑ B ∈ P.parts \ S_e s(u, v),
          (B.filter fun j ↦ s(u, v) ∈ D.triEdges j).card = 0 := by
        refine Finset.sum_eq_zero fun B hB ↦ Finset.card_eq_zero.mpr ?_
        rw [Finset.filter_eq_empty_iff]; intro j hj hmem
        exact (Finset.mem_sdiff.mp hB).2 (Finset.mem_filter.mpr
          ⟨(Finset.mem_sdiff.mp hB).1, Finset.mem_biUnion.mpr ⟨j, hj, hmem⟩⟩)
      have htot : ∑ B ∈ P.parts, (B.filter fun j ↦ s(u, v) ∈ D.triEdges j).card =
          D.mult s(u, v) := by
        rw [D.mult_def]
        have hbi : Finset.univ.filter (fun j ↦ s(u, v) ∈ D.triEdges j) =
            P.parts.biUnion (fun B ↦ B.filter fun j ↦ s(u, v) ∈ D.triEdges j) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          exact ⟨fun hj ↦ ⟨P.part j, P.part_mem.mpr (Finset.mem_univ j),
            P.mem_part (Finset.mem_univ j), hj⟩, fun ⟨_, _, _, hj⟩ ↦ hj⟩
        rw [hbi, Finset.card_biUnion]
        intro B₁ hB₁ B₂ hB₂ hne
        exact (P.disjoint hB₁ hB₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [← htot, ← Finset.sum_sdiff (Finset.filter_subset (fun B ↦ s(u, v) ∈ B.biUnion D.triEdges)
        P.parts), h0, zero_add]
    exact hle1.trans (hsum_mult ▸ prod_edgeKernel_abs_le_sum _ (hSe_nonempty _ he) α ψ _ _)
  calc (∏ e ∈ D.graph.edgeFinset, ∏ B ∈ S_e e, f B e)
      ≤ ∏ e ∈ D.graph.edgeFinset,
          (c / (2 * (n : ℝ) + 1)) ^ (S_e e).card *
            sym2EdgeKernel |α| ψ (D.mult e) R (fun v ↦ (s v : ℤ)) e := by
        gcongr with e he
        exact hedge_le e he
    _ = (c / (2 * (n : ℝ) + 1)) ^ (∑ e ∈ D.graph.edgeFinset, (S_e e).card) *
          ∏ e ∈ D.graph.edgeFinset,
            sym2EdgeKernel |α| ψ (D.mult e) R (fun v ↦ (s v : ℤ)) e := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    _ ≤ (c / (2 * (n : ℝ) + 1)) ^ (D.graph.edgeFinset.card + 1) *
          ∏ e ∈ D.graph.edgeFinset,
            sym2EdgeKernel |α| ψ (D.mult e) R (fun v ↦ (s v : ℤ)) e := by
        refine mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp0 hp1 hsum_Se) ?_
        refine Finset.prod_nonneg fun e _ ↦ ?_
        rcases e with ⟨u, v⟩; rw [sym2EdgeKernel_mk]
        exact edgeKernel_nonneg (abs_nonneg α) ψ _ _
    _ = (c / (2 * (n : ℝ) + 1)) *
          ∏ e ∈ D.graph.edgeFinset,
            (c / (2 * (n : ℝ) + 1)) *
              sym2EdgeKernel |α| ψ (D.mult e) R (fun v ↦ (s v : ℤ)) e := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, pow_succ']; ring

/-- **Triangle Lemma 3.3 (`(3.19)` / `(5.3)`)**: the difference between the `k`-th cumulant of
`closedWalkCount n 3 α R ψ` and the sum of unpartitioned weights over e-connected diagrams is
suppressed by an extra factor `c / (2n + 1)`. -/
theorem abs_cumulant_closedWalkCount_three_sub_sum_connected_le {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hcN : c ≤ 2 * (n : ℝ) + 1) (α R : ℝ)
    {ψ : ℝ → ℝ} (hψ : Function.Even ψ) :
    |cumulant (closedWalkCount n 3 α R ψ) k (erdosRenyiRadiusMeasure n c R ψ) -
      ∑ D ∈ Finset.univ.filter (fun D : TriDiagram k ↦ D.IsEConnected),
        triDiagramWeight n c α R ψ D| ≤
      ((Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦
          2 ≤ P.parts.card).sum fun P ↦ ((P.parts.card - 1).factorial : ℝ)) *
        (c / (2 * (n : ℝ) + 1)) *
        ∑ D ∈ Finset.univ.filter (fun D : TriDiagram k ↦ D.IsEConnected),
          triDiagramWeight n c |α| R ψ D := by
  classical
  rw [cumulant_closedWalkCount_three_eq_sum_diagrams hk n c α R ψ,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun D : TriDiagram k ↦ D.IsEConnected)]
  have hdisc : ∑ D ∈ Finset.univ.filter (fun D : TriDiagram k ↦ ¬ D.IsEConnected),
      ∑ P : Finpartition (Finset.univ : Finset (Fin k)),
        (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ) *
          triPartWeight n c α R ψ D P = 0 :=
    Finset.sum_eq_zero fun D hD ↦
      sum_triPartWeight_eq_zero_of_not_isEConnected hk n c α R ψ (Finset.mem_filter.mp hD).2
  rw [hdisc, add_zero]
  have huniv_ne : (Finset.univ : Finset (Fin k)) ≠ ⊥ :=
    Finset.nonempty_iff_ne_empty.mp ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let P₀ : Finpartition (Finset.univ : Finset (Fin k)) := Finpartition.indiscrete huniv_ne
  have hsplit : ∀ D : TriDiagram k,
      (∑ P : Finpartition (Finset.univ : Finset (Fin k)),
        (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ) *
          triPartWeight n c α R ψ D P) =
      triDiagramWeight n c α R ψ D +
        ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦
            2 ≤ P.parts.card),
          (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ) *
            triPartWeight n c α R ψ D P := fun D ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦ 2 ≤ P.parts.card), add_comm]
    congr 1
    have hflt1 : (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦
        ¬ 2 ≤ P.parts.card) = {P₀} := by
      ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hlt ↦ ?_, fun h ↦ h ▸ by simp [P₀, Finpartition.indiscrete_parts]⟩
      have hpos : 1 ≤ P.parts.card := Finset.card_pos.mpr (P.parts_nonempty huniv_ne)
      exact (card_parts_eq_one_iff_indiscrete (h := huniv_ne) P).mp (by omega)
    rw [hflt1, Finset.sum_singleton]
    have hcard1 : P₀.parts.card = 1 := by simp [P₀, Finpartition.indiscrete_parts]
    rw [hcard1, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, one_mul,
      triPartWeight_indiscrete]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, add_sub_cancel_left]
  calc |∑ D ∈ Finset.univ.filter (fun D : TriDiagram k ↦ D.IsEConnected),
        ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦
            2 ≤ P.parts.card),
          (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ) *
            triPartWeight n c α R ψ D P|
      ≤ ∑ D ∈ Finset.univ.filter (fun D : TriDiagram k ↦ D.IsEConnected),
          ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦
              2 ≤ P.parts.card),
            ((P.parts.card - 1).factorial : ℝ) *
              ((c / (2 * (n : ℝ) + 1)) * triDiagramWeight n c |α| R ψ D) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun D hD ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun P hP ↦ ?_)
        rw [abs_mul, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left
          (abs_triPartWeight_le hc0 hcN α R hψ (Finset.mem_filter.mp hD).2
            (Finset.mem_filter.mp hP).2) (Nat.cast_nonneg _)
    _ = ((Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦
            2 ≤ P.parts.card).sum fun P ↦ ((P.parts.card - 1).factorial : ℝ)) *
          (c / (2 * (n : ℝ) + 1)) *
          ∑ D ∈ Finset.univ.filter (fun D : TriDiagram k ↦ D.IsEConnected),
            triDiagramWeight n c |α| R ψ D := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; ring

end Papers.arxiv_2407_11667
