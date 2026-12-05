module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Guo, Hongliang Lu, "A Stability
   Result for Almost Perfect Matchings", arXiv:2404.09720, https://arxiv.org/abs/2404.09720,
   DOI: https://doi.org/10.1002/jgt.70007. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_09720/README.md.
-/

public import PaperLib.Combinatorics.SetFamily.ErdosMatching
public import PaperLib.Combinatorics.SetFamily.MatchingSaturation
public import PaperLib.Combinatorics.SetFamily.Shifting
public import PaperLib.Combinatorics.SetFamily.UpwardShift

import PaperLib.Combinatorics.SetFamily.SunflowerShift
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Induced Subgraphs, Link Families, and Shifting Reachability (*arXiv:2404.09720*)

This module provides the shared definitions and API for induced sub-hypergraphs, link
families, and shifting reachability in Mingyang Guo and Hongliang Lu, *"A Stability Result
for Almost Perfect Matchings"* (`arXiv:2404.09720`, *J. Graph Theory* 2026):

1. **Induced sub-hypergraphs**: `induceSubfamily` (`ℱ[S]`) and `induceSubtype`, with
   uniformity, matching/clique bounds, and edge-loss bounds from deleting `univ \ S`.
2. **Link families**: `linkOne` (`N_ℱ(x)`), `linkTwo` (`N_ℱ(x, y)`), and `linkOneAvoid`
   (`N_ℱ(x, ȳ)`), with degree counting identities, bijection equivariance, and elementary
   coordinate-shift link formulas.
3. **Shifting predicates and reachability**: `degreeSqSum`, `IsMeaningfulShift`,
   `IsShiftedOn`, `IsShiftPermStep`, and `IsShiftPermReachable`.
-/

public section

open Finset

namespace Papers.arxiv_2404_09720

/-! ### 1. Induced sub-hypergraphs -/

section InducedSubfamilies

/-- Induced sub-hypergraph `ℱ[S]`: members of `ℱ` contained in `S`. -/
noncomputable def induceSubfamily {α : Type*} (ℱ : Finset (Finset α)) (S : Finset α) :
    Finset (Finset α) := by
  classical
  exact ℱ.filter fun F ↦ F ⊆ S

/-- Definitional unfolding of `induceSubfamily`. -/
theorem induceSubfamily_def {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) (S : Finset α) :
    induceSubfamily ℱ S = ℱ.filter (fun F ↦ F ⊆ S) := by
  classical
  unfold induceSubfamily; congr

/-- Membership characterization for `induceSubfamily`. -/
@[simp, grind =]
theorem mem_induceSubfamily {α : Type*} {ℱ : Finset (Finset α)} {S F : Finset α} :
    F ∈ induceSubfamily ℱ S ↔ F ∈ ℱ ∧ F ⊆ S := by
  classical
  unfold induceSubfamily; simp

/-- `induceSubfamily ℱ S` is a subfamily of `ℱ`. -/
theorem induceSubfamily_subset {α : Type*} (ℱ : Finset (Finset α)) (S : Finset α) :
    induceSubfamily ℱ S ⊆ ℱ := fun _ hF ↦ (mem_induceSubfamily.mp hF).1

/-- `induceSubfamily` preserves `Set.Sized k`. -/
theorem sized_induceSubfamily {α : Type*} {k : ℕ} {ℱ : Finset (Finset α)} (S : Finset α)
    (hsz : (ℱ : Set (Finset α)).Sized k) : (induceSubfamily ℱ S : Set (Finset α)).Sized k :=
  fun _ hF ↦ hsz (induceSubfamily_subset ℱ S hF)

/-- `setMatchingNum (induceSubfamily ℱ S) ≤ setMatchingNum ℱ`. -/
theorem setMatchingNum_induceSubfamily_le {α : Type*} (ℱ : Finset (Finset α)) (S : Finset α) :
    setMatchingNum (induceSubfamily ℱ S) ≤ setMatchingNum ℱ :=
  setMatchingNum_mono (induceSubfamily_subset ℱ S)

/-- A `k`-clique `U` of `ℱ` contained in `S` is a `k`-clique of `induceSubfamily ℱ S`. -/
theorem isSetClique_of_subset_induceSubfamily {α : Type*} {k : ℕ} {ℱ : Finset (Finset α)}
    {S U : Finset α} (hUS : U ⊆ S) (hU : IsSetClique k ℱ U) :
    IsSetClique k (induceSubfamily ℱ S) U :=
  isSetClique_iff.mpr fun _ hAU hAk ↦
    mem_induceSubfamily.mpr ⟨isSetClique_iff.mp hU hAU hAk, hAU.trans hUS⟩

/-- Any `k`-clique of `induceSubfamily ℱ S` is a `k`-clique of `ℱ`. -/
theorem isSetClique_of_induceSubfamily {α : Type*} {k : ℕ} {ℱ : Finset (Finset α)}
    {S U : Finset α} (hU : IsSetClique k (induceSubfamily ℱ S) U) : IsSetClique k ℱ U :=
  hU.mono (induceSubfamily_subset ℱ S)

/-- `setCliqueNum k (induceSubfamily ℱ S) ≤ setCliqueNum k ℱ`. -/
theorem setCliqueNum_induceSubfamily_le {α : Type*} [Fintype α] (k : ℕ) (ℱ : Finset (Finset α))
    (S : Finset α) : setCliqueNum k (induceSubfamily ℱ S) ≤ setCliqueNum k ℱ :=
  setCliqueNum_mono (induceSubfamily_subset ℱ S)

/-- Edge-deletion bound: removing `univ \ S` from a `k`-uniform family `ℱ` on `Fin n` deletes at
most `#(univ \ S) * (n - 1).choose (k - 1)` edges. -/
theorem card_sub_card_induceSubfamily_le {n k : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k) (S : Finset (Fin n)) :
    #ℱ - #(induceSubfamily ℱ S) ≤ #(univ \ S) * (n - 1).choose (k - 1) := by
  have hsub_compl : ℱ \ induceSubfamily ℱ S ⊆
      (univ \ S).biUnion fun x ↦ ℱ.filter fun F ↦ x ∈ F := by
    intro F hF; obtain ⟨hFℱ, hFnot⟩ := mem_sdiff.mp hF
    obtain ⟨x, hxF, hxS⟩ := not_subset.mp fun hFS ↦ hFnot (mem_induceSubfamily.mpr ⟨hFℱ, hFS⟩)
    exact mem_biUnion.mpr ⟨x, mem_sdiff.mpr ⟨mem_univ x, hxS⟩, mem_filter.mpr ⟨hFℱ, hxF⟩⟩
  have hdeg_le : ∀ x : Fin n, #(ℱ.filter fun F ↦ x ∈ F) ≤ (n - 1).choose (k - 1) := fun x ↦ by
    have hsub_in : ℱ.filter (fun F ↦ x ∈ F) ⊆ ((univ.erase x).powersetCard (k - 1)).image
        (insert x) := fun F hF ↦ by
      obtain ⟨hFℱ, hxF⟩ := mem_filter.mp hF
      exact mem_image.mpr ⟨F.erase x, mem_powersetCard.mpr
        ⟨fun y hy ↦ mem_erase.mpr ⟨(mem_erase.mp hy).1, mem_univ y⟩,
          by rw [card_erase_of_mem hxF, hsz hFℱ]⟩, insert_erase hxF⟩
    calc #(ℱ.filter fun F ↦ x ∈ F)
        ≤ #(((univ.erase x).powersetCard (k - 1)).image (insert x)) := card_le_card hsub_in
      _ ≤ #((univ.erase x).powersetCard (k - 1)) := card_image_le
      _ = (n - 1).choose (k - 1) := by
          rw [card_powersetCard, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
  calc #ℱ - #(induceSubfamily ℱ S)
      = #(ℱ \ induceSubfamily ℱ S) := (card_sdiff_of_subset (induceSubfamily_subset ℱ S)).symm
    _ ≤ #((univ \ S).biUnion fun x ↦ ℱ.filter fun F ↦ x ∈ F) := card_le_card hsub_compl
    _ ≤ ∑ x ∈ univ \ S, #(ℱ.filter fun F ↦ x ∈ F) := card_biUnion_le
    _ ≤ ∑ _x ∈ univ \ S, (n - 1).choose (k - 1) := sum_le_sum fun x _ ↦ hdeg_le x
    _ = #(univ \ S) * (n - 1).choose (k - 1) := by simp

/-- Induced sub-hypergraph on the subtype `S` (`Finset (Finset S)`). -/
noncomputable def induceSubtype {α : Type*} [DecidableEq α] (S : Finset α)
    (ℱ : Finset (Finset α)) : Finset (Finset S) := by
  classical
  exact (induceSubfamily ℱ S).image fun F ↦ F.subtype (· ∈ S)

/-- Definitional unfolding of `induceSubtype`. -/
theorem induceSubtype_def {α : Type*} [DecidableEq α] (S : Finset α) (ℱ : Finset (Finset α)) :
    induceSubtype S ℱ = (induceSubfamily ℱ S).image fun F ↦ F.subtype (· ∈ S) := by
  classical
  unfold induceSubtype; congr

private lemma map_val_subtype {α : Type*} [DecidableEq α] {S F : Finset α} (hFS : F ⊆ S) :
    (F.subtype (· ∈ S)).map ⟨Subtype.val, Subtype.val_injective⟩ = F := by
  ext x
  simp only [mem_map, Function.Embedding.coeFn_mk, mem_subtype, Subtype.exists, exists_and_right,
    exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hFS hx, hx⟩⟩

private lemma subtype_map_val {α : Type*} [DecidableEq α] {S : Finset α} (A : Finset S) :
    (A.map ⟨Subtype.val, Subtype.val_injective⟩).subtype (· ∈ S) = A := by
  ext ⟨x, hx⟩
  simp only [mem_subtype, mem_map, Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right,
    exists_eq_right]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩

/-- Membership characterization for `induceSubtype`. -/
@[simp, grind =]
theorem mem_induceSubtype {α : Type*} [DecidableEq α] {S : Finset α} {ℱ : Finset (Finset α)}
    {A : Finset S} :
    A ∈ induceSubtype S ℱ ↔ A.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ ℱ := by
  classical
  rw [induceSubtype_def, mem_image]
  constructor
  · rintro ⟨F, hF, rfl⟩
    rw [map_val_subtype (mem_induceSubfamily.mp hF).2]; exact (mem_induceSubfamily.mp hF).1
  · intro hA
    refine ⟨A.map ⟨Subtype.val, Subtype.val_injective⟩,
      mem_induceSubfamily.mpr ⟨hA, fun x hx ↦ ?_⟩, subtype_map_val A⟩
    obtain ⟨y, _, rfl⟩ := mem_map.mp hx; exact y.2

/-- Exact cardinality of `induceSubtype`. -/
theorem card_induceSubtype {α : Type*} [DecidableEq α] (S : Finset α) (ℱ : Finset (Finset α)) :
    #(induceSubtype S ℱ) = #(induceSubfamily ℱ S) := by
  classical
  rw [induceSubtype_def, card_image_of_injOn]
  intro F₁ hF₁ F₂ hF₂ hEq; dsimp only at hEq
  rw [← map_val_subtype (mem_induceSubfamily.mp hF₁).2,
    ← map_val_subtype (mem_induceSubfamily.mp hF₂).2, hEq]

/-- `induceSubtype` preserves `Set.Sized k`. -/
theorem sized_induceSubtype {α : Type*} [DecidableEq α] {k : ℕ} (S : Finset α)
    {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k) :
    (induceSubtype S ℱ : Set (Finset S)).Sized k := fun A hA ↦ by
  simpa only [card_map] using hsz (mem_induceSubtype.mp hA)

/-- Matching number of `induceSubtype S ℱ` equals `setMatchingNum (induceSubfamily ℱ S)`. -/
theorem setMatchingNum_induceSubtype_eq {α : Type*} [DecidableEq α] (S : Finset α)
    (ℱ : Finset (Finset α)) :
    setMatchingNum (induceSubtype S ℱ) = setMatchingNum (induceSubfamily ℱ S) := by
  classical
  let emb : S ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  refine le_antisymm ?_ ?_
  · rw [setMatchingNum_le_iff]; intro M hM
    let N : Finset (Finset α) := M.image (Finset.map emb)
    have hN : IsSetMatching N (induceSubfamily ℱ S) := by
      rw [isSetMatching_iff]; refine ⟨fun B hB ↦ ?_, fun A hA B hB hAB ↦ ?_⟩
      · obtain ⟨A, hAM, rfl⟩ := mem_image.mp hB
        exact mem_induceSubfamily.mpr ⟨mem_induceSubtype.mp (hM.1 hAM), fun x hx ↦ by
          obtain ⟨y, _, rfl⟩ := mem_map.mp hx; exact y.2⟩
      · obtain ⟨A', hA'M, rfl⟩ := mem_image.mp hA
        obtain ⟨B', hB'M, rfl⟩ := mem_image.mp hB
        exact (disjoint_map emb).mpr (hM.2 hA'M hB'M fun h ↦ hAB (congrArg (Finset.map emb) h))
    calc #M = #N := (card_image_of_injective _ (Finset.map_injective emb)).symm
      _ ≤ setMatchingNum (induceSubfamily ℱ S) := le_setMatchingNum_of_isSetMatching hN
  · rw [setMatchingNum_le_iff]; intro M hM
    let N : Finset (Finset S) := M.image fun F ↦ F.subtype (· ∈ S)
    have hinj : Set.InjOn (fun F : Finset α ↦ F.subtype (· ∈ S)) (M : Set (Finset α)) :=
      fun F₁ hF₁ F₂ hF₂ hEq ↦ by
        dsimp only at hEq
        rw [← map_val_subtype (mem_induceSubfamily.mp (hM.1 hF₁)).2,
          ← map_val_subtype (mem_induceSubfamily.mp (hM.1 hF₂)).2, hEq]
    have hN : IsSetMatching N (induceSubtype S ℱ) := by
      rw [isSetMatching_iff]; refine ⟨fun A hA ↦ ?_, fun A hA B hB hAB ↦ ?_⟩
      · obtain ⟨F, hFM, rfl⟩ := mem_image.mp hA
        rw [induceSubtype_def]; exact mem_image_of_mem _ (hM.1 hFM)
      · obtain ⟨F₁, hF₁M, rfl⟩ := mem_image.mp hA
        obtain ⟨F₂, hF₂M, rfl⟩ := mem_image.mp hB
        have hne : F₁ ≠ F₂ := fun h ↦ hAB (congrArg (fun F : Finset α ↦ F.subtype (· ∈ S)) h)
        exact disjoint_left.mpr fun ⟨x, hx⟩ h1 h2 ↦
          Finset.disjoint_left.mp (hM.2 hF₁M hF₂M hne) (mem_subtype.mp h1) (mem_subtype.mp h2)
    calc #M = #N := (card_image_of_injOn hinj).symm
      _ ≤ setMatchingNum (induceSubtype S ℱ) := le_setMatchingNum_of_isSetMatching hN

/-- `setMatchingNum (induceSubtype S ℱ) ≤ setMatchingNum ℱ`. -/
theorem setMatchingNum_induceSubtype_le {α : Type*} [DecidableEq α] (S : Finset α)
    (ℱ : Finset (Finset α)) : setMatchingNum (induceSubtype S ℱ) ≤ setMatchingNum ℱ :=
  (setMatchingNum_induceSubtype_eq S ℱ).trans_le (setMatchingNum_induceSubfamily_le ℱ S)

end InducedSubfamilies

/-! ### 2. Link families `N_ℱ(x)`, `N_ℱ(x, y)`, `N_ℱ(x, ȳ)` and shift identities -/

section Links

variable {α : Type*} [DecidableEq α]

/-- Single-vertex link `N_ℱ(x) = {F \ {x} : x ∈ F ∈ ℱ}`. -/
def linkOne (ℱ : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  (ℱ.filter fun F ↦ x ∈ F).image fun F ↦ F.erase x

/-- Two-vertex link `N_ℱ(x, y) = {F \ {x, y} : x, y ∈ F ∈ ℱ}`. -/
def linkTwo (ℱ : Finset (Finset α)) (x y : α) : Finset (Finset α) :=
  (ℱ.filter fun F ↦ x ∈ F ∧ y ∈ F).image fun F ↦ (F.erase x).erase y

/-- Avoidance link `N_ℱ(x, ȳ) = {F \ {x} : x ∈ F ∈ ℱ, y ∉ F}`. -/
def linkOneAvoid (ℱ : Finset (Finset α)) (x y : α) : Finset (Finset α) :=
  (ℱ.filter fun F ↦ x ∈ F ∧ y ∉ F).image fun F ↦ F.erase x

/-- Definitional unfolding of `linkOne`. -/
theorem linkOne_def (ℱ : Finset (Finset α)) (x : α) :
    linkOne ℱ x = (ℱ.filter fun F ↦ x ∈ F).image fun F ↦ F.erase x := by
  unfold linkOne; rfl

/-- Definitional unfolding of `linkTwo`. -/
theorem linkTwo_def (ℱ : Finset (Finset α)) (x y : α) :
    linkTwo ℱ x y = (ℱ.filter fun F ↦ x ∈ F ∧ y ∈ F).image fun F ↦ (F.erase x).erase y := by
  unfold linkTwo; rfl

/-- Definitional unfolding of `linkOneAvoid`. -/
theorem linkOneAvoid_def (ℱ : Finset (Finset α)) (x y : α) :
    linkOneAvoid ℱ x y = (ℱ.filter fun F ↦ x ∈ F ∧ y ∉ F).image fun F ↦ F.erase x := by
  unfold linkOneAvoid; rfl

/-- Membership characterization for `linkOne`. -/
@[simp, grind =]
theorem mem_linkOne {ℱ : Finset (Finset α)} {x : α} {A : Finset α} :
    A ∈ linkOne ℱ x ↔ x ∉ A ∧ insert x A ∈ ℱ := by
  rw [linkOne_def, mem_image]
  refine ⟨fun ⟨F, hF, hFA⟩ ↦ ?_, fun ⟨hxA, hins⟩ ↦ ?_⟩
  · obtain ⟨hFℱ, hxF⟩ := mem_filter.mp hF
    rw [← hFA]; exact ⟨notMem_erase x F, (insert_erase hxF).symm ▸ hFℱ⟩
  · exact ⟨insert x A, mem_filter.mpr ⟨hins, mem_insert_self x A⟩, erase_insert hxA⟩

/-- Membership characterization for `linkTwo`. -/
@[simp, grind =]
theorem mem_linkTwo {ℱ : Finset (Finset α)} {x y : α} {A : Finset α} :
    A ∈ linkTwo ℱ x y ↔ x ∉ A ∧ y ∉ A ∧ insert x (insert y A) ∈ ℱ := by
  rw [linkTwo_def, mem_image]
  refine ⟨fun ⟨F, hF, hFA⟩ ↦ ?_, fun ⟨hxA, hyA, hins⟩ ↦ ?_⟩
  · obtain ⟨hFℱ, hxF, hyF⟩ := mem_filter.mp hF
    rw [← hFA]
    refine ⟨fun h ↦ notMem_erase x F (mem_of_mem_erase h), notMem_erase y _, ?_⟩
    by_cases hxy : x = y
    · subst hxy; rwa [erase_idem, insert_idem, insert_erase hxF]
    · rw [insert_erase (mem_erase.mpr ⟨Ne.symm hxy, hyF⟩), insert_erase hxF]
      exact hFℱ
  · refine ⟨insert x (insert y A),
      mem_filter.mpr ⟨hins, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩, ?_⟩
    by_cases hxy : x = y
    · subst hxy; rw [insert_idem, erase_idem, erase_insert hxA]
    · rw [erase_insert (by simp [hxy, hxA]), erase_insert hyA]

/-- Membership characterization for `linkOneAvoid`. -/
@[simp, grind =]
theorem mem_linkOneAvoid {ℱ : Finset (Finset α)} {x y : α} {A : Finset α} :
    A ∈ linkOneAvoid ℱ x y ↔ x ∉ A ∧ y ∉ A ∧ x ≠ y ∧ insert x A ∈ ℱ := by
  rw [linkOneAvoid_def, mem_image]
  refine ⟨fun ⟨F, hF, hFA⟩ ↦ ?_, fun ⟨hxA, hyA, hxy, hins⟩ ↦ ?_⟩
  · obtain ⟨hFℱ, hxF, hyF⟩ := mem_filter.mp hF; rw [← hFA]
    exact ⟨notMem_erase x F, fun h ↦ hyF (mem_of_mem_erase h), fun h ↦ hyF (h ▸ hxF),
      (insert_erase hxF).symm ▸ hFℱ⟩
  · exact ⟨insert x A, mem_filter.mpr ⟨hins, mem_insert_self x A, by simp [hxy.symm, hyA]⟩,
      erase_insert hxA⟩

/-- `linkTwo` is symmetric in its two vertex arguments. -/
theorem linkTwo_comm (ℱ : Finset (Finset α)) (x y : α) : linkTwo ℱ x y = linkTwo ℱ y x := by
  ext A; simp only [mem_linkTwo, insert_comm x y]; tauto

/-- `linkOne` maps a `k`-uniform family to a `(k - 1)`-uniform family. -/
theorem sized_linkOne {k : ℕ} {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k)
    (x : α) : (linkOne ℱ x : Set (Finset α)).Sized (k - 1) := fun A hA ↦ by
  obtain ⟨hxA, hins⟩ := mem_linkOne.mp hA
  have := hsz hins; rw [card_insert_of_notMem hxA] at this; omega

/-- `linkOne ℱ x` is nonempty iff some edge of `ℱ` contains `x`. -/
theorem linkOne_nonempty_iff (ℱ : Finset (Finset α)) (x : α) :
    (linkOne ℱ x).Nonempty ↔ ∃ F ∈ ℱ, x ∈ F := by
  simp only [Finset.Nonempty, mem_linkOne]
  refine ⟨fun ⟨A, _, h⟩ ↦ ⟨insert x A, h, mem_insert_self _ _⟩,
    fun ⟨F, hF, hxF⟩ ↦ ⟨F.erase x, notMem_erase x F, (insert_erase hxF).symm ▸ hF⟩⟩

/-- `HasNoIsolatedVertex ℱ` holds iff every single-vertex link `linkOne ℱ x` is nonempty. -/
theorem hasNoIsolatedVertex_iff_forall_linkOne_nonempty {ℱ : Finset (Finset α)} :
    HasNoIsolatedVertex ℱ ↔ ∀ x : α, (linkOne ℱ x).Nonempty := by
  simp only [hasNoIsolatedVertex_iff, linkOne_nonempty_iff]

/-- `#(linkOne ℱ x) = #{F ∈ ℱ | x ∈ F}`. -/
theorem card_linkOne_eq_card_filter (ℱ : Finset (Finset α)) (x : α) :
    #(linkOne ℱ x) = #{F ∈ ℱ | x ∈ F} := by
  rw [linkOne_def, card_image_of_injOn]
  intro F₁ hF₁ F₂ hF₂ hEq; dsimp only at hEq
  rw [← insert_erase (mem_filter.mp hF₁).2, ← insert_erase (mem_filter.mp hF₂).2, hEq]

/-- Degree bound for a `k`-uniform family on a finite ground type. -/
theorem card_linkOne_le [Fintype α] {k : ℕ} {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) (x : α) :
    #(linkOne ℱ x) ≤ (Fintype.card α - 1).choose (k - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hem : linkOne ℱ x = ∅ := eq_empty_iff_forall_notMem.mpr fun A hA ↦ by
      have := hsz (mem_linkOne.mp hA).2; simp at this
    simp [hem]
  · have hsub : linkOne ℱ x ⊆ (univ.erase x).powersetCard (k - 1) := fun A hA ↦
      mem_powersetCard.mpr ⟨fun y hy ↦ mem_erase.mpr
        ⟨fun hyx ↦ (mem_linkOne.mp hA).1 (hyx ▸ hy), mem_univ y⟩, sized_linkOne hsz x hA⟩
    calc #(linkOne ℱ x) ≤ #((univ.erase x).powersetCard (k - 1)) := card_le_card hsub
      _ = (Fintype.card α - 1).choose (k - 1) := by
          rw [card_powersetCard, card_erase_of_mem (mem_univ x), card_univ]

/-- For `x ≠ y`, `#(linkOne ℱ x) = #(linkTwo ℱ x y) + #(linkOneAvoid ℱ x y)`. -/
theorem card_linkOne_eq_card_linkTwo_add_card_linkOneAvoid (ℱ : Finset (Finset α)) {x y : α}
    (hxy : x ≠ y) : #(linkOne ℱ x) = #(linkTwo ℱ x y) + #(linkOneAvoid ℱ x y) := by
  have h1 : linkOne ℱ x = (linkTwo ℱ x y).image (insert y) ∪ linkOneAvoid ℱ x y := by
    ext A; simp only [mem_union, mem_image, mem_linkOne, mem_linkTwo, mem_linkOneAvoid]
    constructor
    · rintro ⟨hxA, hins⟩
      by_cases hyA : y ∈ A
      · refine Or.inl ⟨A.erase y, ⟨fun h ↦ hxA (mem_of_mem_erase h), notMem_erase y A, ?_⟩,
          insert_erase hyA⟩
        rwa [insert_erase hyA]
      · exact Or.inr ⟨hxA, hyA, hxy, hins⟩
    · rintro (⟨B, ⟨hxB, hyB, hins⟩, rfl⟩ | ⟨hxA, _, _, hins⟩)
      · exact ⟨fun h ↦ ((mem_insert.mp h).elim (fun hxy' ↦ hxy hxy') hxB),
          (insert_comm x y B) ▸ hins⟩
      · exact ⟨hxA, hins⟩
  have hdisj : Disjoint ((linkTwo ℱ x y).image (insert y)) (linkOneAvoid ℱ x y) :=
    disjoint_left.mpr fun A h1' h2' ↦ by
      obtain ⟨B, _, rfl⟩ := mem_image.mp h1'
      exact (mem_linkOneAvoid.mp h2').2.1 (mem_insert_self y B)
  have hinj : Set.InjOn (insert y) (linkTwo ℱ x y : Set (Finset α)) := fun B₁ hB₁ B₂ hB₂ hEq ↦ by
    have := congrArg (fun C ↦ C.erase y) hEq
    rwa [erase_insert (mem_linkTwo.mp hB₁).2.1, erase_insert (mem_linkTwo.mp hB₂).2.1] at this
  rw [h1, card_union_of_disjoint hdisj, card_image_of_injOn hinj]

/-- Degree sum identity: for `x ≠ y`, `#(linkOne ℱ x) + #(linkOne ℱ y) =
2 * #(linkTwo ℱ x y) + #(linkOneAvoid ℱ x y) + #(linkOneAvoid ℱ y x)`. -/
theorem card_linkOne_add_card_linkOne_eq (ℱ : Finset (Finset α)) {x y : α} (hxy : x ≠ y) :
    #(linkOne ℱ x) + #(linkOne ℱ y) =
      2 * #(linkTwo ℱ x y) + #(linkOneAvoid ℱ x y) + #(linkOneAvoid ℱ y x) := by
  rw [card_linkOne_eq_card_linkTwo_add_card_linkOneAvoid ℱ hxy,
    card_linkOne_eq_card_linkTwo_add_card_linkOneAvoid ℱ hxy.symm, linkTwo_comm ℱ y x]
  omega

/-- Bijection equivariance of `linkOne`. -/
theorem linkOne_image_equiv {β : Type*} [DecidableEq β] (e : α ≃ β) (ℱ : Finset (Finset α))
    (x : α) :
    linkOne (ℱ.image (Finset.map e.toEmbedding)) (e x) =
      (linkOne ℱ x).image (Finset.map e.toEmbedding) := by
  ext B; simp only [mem_linkOne, mem_image]
  constructor
  · rintro ⟨hexB, F, hF, hFeq⟩
    refine ⟨F.erase x, ⟨notMem_erase x F, ?_⟩, ?_⟩
    · have hxF : x ∈ F := by
        obtain ⟨y, hyF, hyx⟩ := mem_map.mp (hFeq ▸ mem_insert_self (e x) B)
        exact (e.injective hyx) ▸ hyF
      rwa [insert_erase hxF]
    · rw [map_erase, hFeq]; exact erase_insert hexB
  · rintro ⟨A, ⟨hxA, hins⟩, rfl⟩
    refine ⟨by simpa using hxA, insert x A, hins, by rw [map_insert]; rfl⟩

/-- `linkOne` cardinality is invariant under equivalences. -/
theorem card_linkOne_image_equiv {β : Type*} [DecidableEq β] (e : α ≃ β)
    (ℱ : Finset (Finset α)) (x : α) :
    #(linkOne (ℱ.image (Finset.map e.toEmbedding)) (e x)) = #(linkOne ℱ x) := by
  rw [linkOne_image_equiv, card_image_of_injective _ (Finset.map_injective e.toEmbedding)]

private lemma insert_insert_erase_comm {x y i : α} (hiy : i ≠ y) (A : Finset α) :
    insert x ((insert i A).erase y) = insert i (insert x (A.erase y)) := by
  rw [erase_insert_of_ne hiy, insert_comm x i]

/-- For `i ≠ x, y`, `linkOne (coordShift x y ℱ) i = coordShift x y (linkOne ℱ i)`. -/
theorem linkOne_coordShift_of_ne {x y i : α} (hix : i ≠ x) (hiy : i ≠ y)
    (ℱ : Finset (Finset α)) : linkOne (coordShift x y ℱ) i = coordShift x y (linkOne ℱ i) := by
  ext A; simp only [mem_linkOne, mem_coordShift]
  constructor
  · rintro ⟨hiA, ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩⟩
    · refine Or.inl ⟨⟨hiA, h1⟩, fun hx hy ↦ ?_⟩
      have hmem := h2 (fun h ↦ hx ((mem_insert.mp h).elim (fun h' ↦ (hix h'.symm).elim) id))
        (mem_insert_of_mem hy)
      rw [insert_insert_erase_comm hiy A] at hmem
      exact ⟨fun h ↦ hiA ((mem_insert.mp h).elim (fun h' ↦ (hix h').elim) mem_of_mem_erase),
        hmem⟩
    · refine Or.inr ⟨fun h ↦ h1 h.2, (mem_insert.mp h2).resolve_left hix.symm,
        fun hy ↦ h3 (mem_insert_of_mem hy), fun h ↦ hiA ?_,
        by rwa [← insert_insert_erase_comm hix A]⟩
      exact (mem_insert.mp h).elim (fun h' ↦ (hiy h').elim) mem_of_mem_erase
  · rintro (⟨⟨hiA, hins⟩, himp⟩ | ⟨hnot, hxA, hyA, hi', hins⟩)
    · refine ⟨hiA, Or.inl ⟨hins, fun hx hy ↦ ?_⟩⟩
      rw [insert_insert_erase_comm hiy A]
      exact (himp (fun h ↦ hx (mem_insert_of_mem h)) ((mem_insert.mp hy).resolve_left hiy.symm)).2
    · have hiA : i ∉ A := fun h ↦ hi' (mem_insert_of_mem (mem_erase.mpr ⟨hix, h⟩))
      exact ⟨hiA, Or.inr ⟨fun h ↦ hnot ⟨hiA, h⟩, mem_insert_of_mem hxA,
        by simp [hiy.symm, hyA], by rw [insert_insert_erase_comm hix A]; exact hins⟩⟩

/-- For `x ≠ y`, `linkOne (coordShift x y ℱ) x = linkOne ℱ x ∪ linkOneAvoid ℱ y x`. -/
theorem linkOne_coordShift_left {x y : α} (hxy : x ≠ y) (ℱ : Finset (Finset α)) :
    linkOne (coordShift x y ℱ) x = linkOne ℱ x ∪ linkOneAvoid ℱ y x := by
  ext A; simp only [mem_linkOne, mem_union, mem_linkOneAvoid, mem_coordShift]
  constructor
  · rintro ⟨hxA, ⟨h1, _⟩ | ⟨_, _, hy_not, h4⟩⟩
    · exact Or.inl ⟨hxA, h1⟩
    · rw [erase_insert hxA] at h4
      exact Or.inr ⟨fun h ↦ hy_not (mem_insert_of_mem h), hxA, hxy.symm, h4⟩
  · rintro (⟨hxA, hins⟩ | ⟨hyA, hxA, _, hins⟩)
    · refine ⟨hxA, Or.inl ⟨hins, fun hx' _ ↦ absurd (mem_insert_self x A) hx'⟩⟩
    · by_cases hinsx : insert x A ∈ ℱ
      · exact ⟨hxA, Or.inl ⟨hinsx, fun h _ ↦ absurd (mem_insert_self x A) h⟩⟩
      · refine ⟨hxA, Or.inr ⟨hinsx, mem_insert_self x A, by simp [hxy.symm, hyA], ?_⟩⟩
        rwa [erase_insert hxA]

/-- For `x ≠ y`, `linkOne (coordShift x y ℱ) y` equals
`(linkTwo ℱ x y).image (insert x) ∪ (linkOneAvoid ℱ x y ∩ linkOneAvoid ℱ y x)`. -/
theorem linkOne_coordShift_right {x y : α} (hxy : x ≠ y) (ℱ : Finset (Finset α)) :
    linkOne (coordShift x y ℱ) y =
      (linkTwo ℱ x y).image (insert x) ∪ (linkOneAvoid ℱ x y ∩ linkOneAvoid ℱ y x) := by
  ext A
  simp only [mem_linkOne, mem_union, mem_image, mem_inter, mem_linkTwo, mem_linkOneAvoid,
    mem_coordShift]
  constructor
  · rintro ⟨hyA, ⟨hins, himp⟩ | ⟨_, _, hy_in, _⟩⟩
    · by_cases hxA : x ∈ A
      · refine Or.inl ⟨A.erase x, ⟨notMem_erase x A, fun h ↦ hyA (mem_of_mem_erase h), ?_⟩,
          insert_erase hxA⟩
        rw [insert_comm x y, insert_erase hxA]; exact hins
      · refine Or.inr ⟨⟨hxA, hyA, hxy, ?_⟩, ⟨hyA, hxA, hxy.symm, hins⟩⟩
        have h1 := himp (fun h ↦ (mem_insert.mp h).elim (fun h' ↦ hxy h') hxA)
          (mem_insert_self y A)
        rwa [erase_insert hyA] at h1
    · exact absurd (mem_insert_self y A) hy_in
  · rintro (⟨B, ⟨hxB, hyB, hins⟩, rfl⟩ | ⟨⟨_, hyA, _, _⟩, ⟨_, _, _, hinsy⟩⟩)
    · refine ⟨by simp [hxy.symm, hyB], Or.inl ⟨by rwa [insert_comm y x], fun hx' _ ↦
        absurd (mem_insert_of_mem (mem_insert_self x B)) hx'⟩⟩
    · refine ⟨hyA, Or.inl ⟨hinsy, fun _ _ ↦ ?_⟩⟩
      rwa [erase_insert hyA]

/-- For `x ≠ y`, `#(linkOne (coordShift x y ℱ) x) + #(linkOne (coordShift x y ℱ) y) =
#(linkOne ℱ x) + #(linkOne ℱ y)`. -/
theorem card_linkOne_coordShift_add {x y : α} (hxy : x ≠ y) (ℱ : Finset (Finset α)) :
    #(linkOne (coordShift x y ℱ) x) + #(linkOne (coordShift x y ℱ) y) =
      #(linkOne ℱ x) + #(linkOne ℱ y) := by
  have h2 : Disjoint ((linkTwo ℱ x y).image (insert x))
      (linkOneAvoid ℱ x y ∩ linkOneAvoid ℱ y x) := disjoint_left.mpr fun A hA1 hA2 ↦ by
    obtain ⟨B, _, rfl⟩ := mem_image.mp hA1
    exact (mem_linkOneAvoid.mp (mem_inter.mp hA2).1).1 (mem_insert_self x B)
  have hinj : Set.InjOn (insert x) (linkTwo ℱ x y : Set (Finset α)) := fun B₁ hB₁ B₂ hB₂ hEq ↦ by
    have := congrArg (fun C ↦ C.erase x) hEq
    rwa [erase_insert (mem_linkTwo.mp hB₁).1, erase_insert (mem_linkTwo.mp hB₂).1] at this
  have hR : #(linkOne (coordShift x y ℱ) y) =
      #(linkTwo ℱ x y) + #(linkOneAvoid ℱ x y ∩ linkOneAvoid ℱ y x) := by
    rw [linkOne_coordShift_right hxy, card_union_of_disjoint h2, card_image_of_injOn hinj]
  have hL_split : linkOne ℱ x ∪ linkOneAvoid ℱ y x =
      (linkTwo ℱ x y).image (insert y) ∪ (linkOneAvoid ℱ x y ∪ linkOneAvoid ℱ y x) := by
    ext A; simp only [mem_union, mem_image, mem_linkOne, mem_linkTwo, mem_linkOneAvoid]
    constructor
    · rintro (⟨hxA, hins⟩ | hAv)
      · by_cases hyA : y ∈ A
        · refine Or.inl ⟨A.erase y, ⟨fun h ↦ hxA (mem_of_mem_erase h), notMem_erase y A, ?_⟩,
            insert_erase hyA⟩
          rwa [insert_erase hyA]
        · exact Or.inr (Or.inl ⟨hxA, hyA, hxy, hins⟩)
      · exact Or.inr (Or.inr hAv)
    · rintro (⟨B, ⟨hxB, hyB, hins⟩, rfl⟩ | (⟨hxA, _, _, hins⟩ | hAv))
      · refine Or.inl ⟨fun h ↦ ((mem_insert.mp h).elim (fun h' ↦ hxy h') hxB), hins⟩
      · exact Or.inl ⟨hxA, hins⟩
      · exact Or.inr hAv
  have hdisj_U : Disjoint ((linkTwo ℱ x y).image (insert y))
      (linkOneAvoid ℱ x y ∪ linkOneAvoid ℱ y x) := disjoint_left.mpr fun A hA1 hA2 ↦ by
    obtain ⟨B, _, rfl⟩ := mem_image.mp hA1
    rcases mem_union.mp hA2 with hAv | hAv
    · exact (mem_linkOneAvoid.mp hAv).2.1 (mem_insert_self y B)
    · exact (mem_linkOneAvoid.mp hAv).1 (mem_insert_self y B)
  have hinj_y : Set.InjOn (insert y) (linkTwo ℱ x y : Set (Finset α)) :=
    fun B₁ hB₁ B₂ hB₂ hEq ↦ by
      have := congrArg (fun C ↦ C.erase y) hEq
      rwa [erase_insert (mem_linkTwo.mp hB₁).2.1, erase_insert (mem_linkTwo.mp hB₂).2.1] at this
  have hL' : #(linkOne (coordShift x y ℱ) x) =
      #(linkTwo ℱ x y) + #(linkOneAvoid ℱ x y ∪ linkOneAvoid ℱ y x) := by
    rw [linkOne_coordShift_left hxy, hL_split, card_union_of_disjoint hdisj_U,
      card_image_of_injOn hinj_y]
  have hcap := card_union_add_card_inter (linkOneAvoid ℱ x y) (linkOneAvoid ℱ y x)
  rw [hL', hR, card_linkOne_add_card_linkOne_eq ℱ hxy]; omega

end Links

/-! ### 3. Shifting degree-square potential, shiftedness on `Y`, and shift-perm reachability -/

section ShiftingReachability

/-- Sum of squared degrees `∑ i : Fin n, #(linkOne ℱ i) ^ 2` (Frankl 2020 potential). -/
def degreeSqSum {n : ℕ} (ℱ : Finset (Finset (Fin n))) : ℕ := ∑ i : Fin n, #(linkOne ℱ i) ^ 2

/-- Definitional unfolding of `degreeSqSum`. -/
theorem degreeSqSum_def {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    degreeSqSum ℱ = ∑ i : Fin n, #(linkOne ℱ i) ^ 2 := by
  unfold degreeSqSum; rfl

/-- Trivial upper bound `degreeSqSum ℱ ≤ n * (#ℱ) ^ 2`. -/
theorem degreeSqSum_le {n : ℕ} (ℱ : Finset (Finset (Fin n))) : degreeSqSum ℱ ≤ n * (#ℱ) ^ 2 := by
  rw [degreeSqSum_def]
  have hdeg : ∀ i : Fin n, #(linkOne ℱ i) ≤ #ℱ := fun i ↦ by
    rw [card_linkOne_eq_card_filter]; exact card_filter_le _ _
  calc ∑ i : Fin n, #(linkOne ℱ i) ^ 2
      ≤ ∑ _i : Fin n, (#ℱ) ^ 2 := sum_le_sum fun i _ ↦ Nat.pow_le_pow_left (hdeg i) 2
    _ = n * (#ℱ) ^ 2 := by simp

/-- Bijection invariance of `degreeSqSum`. -/
theorem degreeSqSum_image_equiv {n : ℕ} (σ : Equiv.Perm (Fin n)) (ℱ : Finset (Finset (Fin n))) :
    degreeSqSum (ℱ.image (Finset.map σ.toEmbedding)) = degreeSqSum ℱ := by
  rw [degreeSqSum_def, degreeSqSum_def,
    ← Equiv.sum_comp σ fun i ↦ #(linkOne (ℱ.image (Finset.map σ.toEmbedding)) i) ^ 2]
  exact sum_congr rfl fun i _ ↦ by rw [card_linkOne_image_equiv]

/-- An `(x, y)`-shift is *meaningful* for `ℱ` if it strictly increases `degreeSqSum`. -/
def IsMeaningfulShift {n : ℕ} (x y : Fin n) (ℱ : Finset (Finset (Fin n))) : Prop :=
  degreeSqSum ℱ < degreeSqSum (coordShift x y ℱ)

/-- Definitional unfolding of `IsMeaningfulShift`. -/
theorem isMeaningfulShift_def {n : ℕ} (x y : Fin n) (ℱ : Finset (Finset (Fin n))) :
    IsMeaningfulShift x y ℱ = (degreeSqSum ℱ < degreeSqSum (coordShift x y ℱ)) := by
  unfold IsMeaningfulShift; rfl

/-- Characterization of `IsMeaningfulShift`. -/
@[simp, grind =]
theorem isMeaningfulShift_iff {n : ℕ} {x y : Fin n} {ℱ : Finset (Finset (Fin n))} :
    IsMeaningfulShift x y ℱ ↔ degreeSqSum ℱ < degreeSqSum (coordShift x y ℱ) := by
  rw [isMeaningfulShift_def]

/-- `ℱ` is *shifted on `Y`* if `coordShift i j ℱ = ℱ` for all `i < j` in `Y`. -/
def IsShiftedOn {n : ℕ} (Y : Finset (Fin n)) (ℱ : Finset (Finset (Fin n))) : Prop :=
  ∀ i ∈ Y, ∀ j ∈ Y, i < j → coordShift i j ℱ = ℱ

/-- Definitional unfolding of `IsShiftedOn`. -/
theorem isShiftedOn_def {n : ℕ} (Y : Finset (Fin n)) (ℱ : Finset (Finset (Fin n))) :
    IsShiftedOn Y ℱ = (∀ i ∈ Y, ∀ j ∈ Y, i < j → coordShift i j ℱ = ℱ) := by
  unfold IsShiftedOn; rfl

/-- Characterization of `IsShiftedOn`. -/
@[simp, grind =]
theorem isShiftedOn_iff {n : ℕ} {Y : Finset (Fin n)} {ℱ : Finset (Finset (Fin n))} :
    IsShiftedOn Y ℱ ↔ ∀ i ∈ Y, ∀ j ∈ Y, i < j → coordShift i j ℱ = ℱ := by
  rw [isShiftedOn_def]

/-- Being shifted on `univ` coincides with `IsLeftCompressed`. -/
theorem isShiftedOn_univ_iff {n : ℕ} {ℱ : Finset (Finset (Fin n))} :
    IsShiftedOn (univ : Finset (Fin n)) ℱ ↔ IsLeftCompressed ℱ := by
  simp [isShiftedOn_iff, isLeftCompressed_iff]

/-- Applying a swap inside `Y` preserves membership in a family shifted on `Y`. -/
theorem IsShiftedOn.insert_erase_mem {n : ℕ} {Y : Finset (Fin n)} {ℱ : Finset (Finset (Fin n))}
    (hY : IsShiftedOn Y ℱ) {i j : Fin n} (hiY : i ∈ Y) (hjY : j ∈ Y) (hij : i < j)
    {A : Finset (Fin n)} (hA : A ∈ ℱ) (hjA : j ∈ A) (hiA : i ∉ A) :
    insert i (A.erase j) ∈ ℱ := by
  have hshift : coordShift i j ℱ = ℱ := isShiftedOn_iff.mp hY i hiY j hjY hij
  rcases mem_coordShift.mp (hshift.symm ▸ hA) with ⟨_, himp⟩ | ⟨hnot, _⟩
  · exact himp hiA hjA
  · exact (hnot hA).elim

/-- Rewriting projection for `IsShiftedOn`. -/
theorem IsShiftedOn.coordShift_eq {n : ℕ} {Y : Finset (Fin n)} {ℱ : Finset (Finset (Fin n))}
    (hY : IsShiftedOn Y ℱ) {i j : Fin n} (hiY : i ∈ Y) (hjY : j ∈ Y) (hij : i < j) :
    coordShift i j ℱ = ℱ :=
  isShiftedOn_iff.mp hY i hiY j hjY hij

/-- One step of left-shifting or vertex permutation on `Fin n`. -/
def IsShiftPermStep {n : ℕ} (𝒜 ℬ : Finset (Finset (Fin n))) : Prop :=
  (∃ i j : Fin n, i < j ∧ ℬ = coordShift i j 𝒜) ∨
    (∃ σ : Equiv.Perm (Fin n), ℬ = 𝒜.image (Finset.map σ.toEmbedding))

/-- Definitional unfolding of `IsShiftPermStep`. -/
theorem isShiftPermStep_def {n : ℕ} (𝒜 ℬ : Finset (Finset (Fin n))) :
    IsShiftPermStep 𝒜 ℬ =
      ((∃ i j : Fin n, i < j ∧ ℬ = coordShift i j 𝒜) ∨
        (∃ σ : Equiv.Perm (Fin n), ℬ = 𝒜.image (Finset.map σ.toEmbedding))) := by
  unfold IsShiftPermStep; rfl

/-- Characterization of `IsShiftPermStep`. -/
@[simp, grind =]
theorem isShiftPermStep_iff {n : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))} :
    IsShiftPermStep 𝒜 ℬ ↔
      (∃ i j : Fin n, i < j ∧ ℬ = coordShift i j 𝒜) ∨
        (∃ σ : Equiv.Perm (Fin n), ℬ = 𝒜.image (Finset.map σ.toEmbedding)) := by
  rw [isShiftPermStep_def]

/-- Reflexive-transitive reachability via elementary left-shifts and vertex permutations. -/
def IsShiftPermReachable {n : ℕ} (ℱ ℱ' : Finset (Finset (Fin n))) : Prop :=
  Relation.ReflTransGen IsShiftPermStep ℱ ℱ'

/-- Definitional unfolding of `IsShiftPermReachable`. -/
theorem isShiftPermReachable_def {n : ℕ} (ℱ ℱ' : Finset (Finset (Fin n))) :
    IsShiftPermReachable ℱ ℱ' = Relation.ReflTransGen IsShiftPermStep ℱ ℱ' := by
  unfold IsShiftPermReachable; rfl

/-- Characterization of `IsShiftPermReachable`. -/
@[simp, grind =]
theorem isShiftPermReachable_iff {n : ℕ} {ℱ ℱ' : Finset (Finset (Fin n))} :
    IsShiftPermReachable ℱ ℱ' ↔ Relation.ReflTransGen IsShiftPermStep ℱ ℱ' := by
  rw [isShiftPermReachable_def]

/-- Reflexivity of `IsShiftPermReachable`. -/
theorem isShiftPermReachable_refl {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    IsShiftPermReachable ℱ ℱ :=
  isShiftPermReachable_iff.mpr Relation.ReflTransGen.refl

/-- Single left-shift reachability. -/
theorem isShiftPermReachable_coordShift {n : ℕ} {i j : Fin n} (hij : i < j)
    (ℱ : Finset (Finset (Fin n))) : IsShiftPermReachable ℱ (coordShift i j ℱ) :=
  isShiftPermReachable_iff.mpr
    (Relation.ReflTransGen.single (isShiftPermStep_iff.mpr (Or.inl ⟨i, j, hij, rfl⟩)))

/-- Single permutation reachability. -/
theorem isShiftPermReachable_equiv {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ℱ : Finset (Finset (Fin n))) :
    IsShiftPermReachable ℱ (ℱ.image (Finset.map σ.toEmbedding)) :=
  isShiftPermReachable_iff.mpr
    (Relation.ReflTransGen.single (isShiftPermStep_iff.mpr (Or.inr ⟨σ, rfl⟩)))

/-- Transitivity of `IsShiftPermReachable`. -/
theorem IsShiftPermReachable.trans {n : ℕ} {ℱ₁ ℱ₂ ℱ₃ : Finset (Finset (Fin n))}
    (h₁₂ : IsShiftPermReachable ℱ₁ ℱ₂) (h₂₃ : IsShiftPermReachable ℱ₂ ℱ₃) :
    IsShiftPermReachable ℱ₁ ℱ₃ :=
  isShiftPermReachable_iff.mpr
    (Relation.ReflTransGen.trans (isShiftPermReachable_iff.mp h₁₂)
      (isShiftPermReachable_iff.mp h₂₃))

/-- `IsShiftPermReachable` preserves family cardinality. -/
theorem IsShiftPermReachable.card_eq {n : ℕ} {ℱ ℱ' : Finset (Finset (Fin n))}
    (h : IsShiftPermReachable ℱ ℱ') : #ℱ' = #ℱ := by
  rw [isShiftPermReachable_iff] at h
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
      rcases isShiftPermStep_iff.mp hstep with ⟨i, j, _, rfl⟩ | ⟨σ, rfl⟩
      · rwa [card_coordShift]
      · rwa [card_image_of_injective _ (Finset.map_injective σ.toEmbedding)]

/-- `IsShiftPermReachable` preserves `Set.Sized k`. -/
theorem IsShiftPermReachable.sized {n k : ℕ} {ℱ ℱ' : Finset (Finset (Fin n))}
    (h : IsShiftPermReachable ℱ ℱ') (hsz : (ℱ : Set (Finset (Fin n))).Sized k) :
    (ℱ' : Set (Finset (Fin n))).Sized k := by
  rw [isShiftPermReachable_iff] at h
  induction h with
  | refl => exact hsz
  | tail _ hstep ih =>
      rcases isShiftPermStep_iff.mp hstep with ⟨i, j, _, rfl⟩ | ⟨σ, rfl⟩
      · exact ih.coordShift
      · intro A hA
        obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
        simpa only [card_map] using ih hB

/-- `IsShiftPermReachable` never increases `setMatchingNum`. -/
theorem IsShiftPermReachable.setMatchingNum_le {n : ℕ} {ℱ ℱ' : Finset (Finset (Fin n))}
    (h : IsShiftPermReachable ℱ ℱ') : setMatchingNum ℱ' ≤ setMatchingNum ℱ := by
  rw [isShiftPermReachable_iff] at h
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
      rcases isShiftPermStep_iff.mp hstep with ⟨i, j, _, rfl⟩ | ⟨σ, rfl⟩
      · exact (setMatchingNum_coordShift_le i j _).trans ih
      · rwa [setMatchingNum_image_equiv]

end ShiftingReachability

end Papers.arxiv_2404_09720
