module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Michel, Pierre Mathonet, Naïm
   Zénaïdi, "On Minimal and Minimum Cylindrical Algebraic Decompositions", arXiv:2411.13218,
   https://arxiv.org/abs/2411.13218, DOI: https://doi.org/10.1145/3666000.3669704. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13218.Defs
import Mathlib.Data.Set.Card
import Mathlib.Topology.MetricSpace.Basic

/-!
# Minimal Cylindrical Algebraic Decompositions (Section 3)

This module formalizes Section 3 of Michel, Mathonet, and Zénaïdi,
*On Minimal and Minimum Cylindrical Algebraic Decompositions* (`arXiv:2411.13218`):

* `CAD.ncard_lt_of_lt`: strictly coarser CADs have strictly fewer cells.
* `exists_minimalCAD_le` (**Proposition `\ref{prop:existMin}`**, `main.tex:318`): every CAD adapted
  to `S` bounds a minimal CAD adapted to `S`.
* `existsUnique_minimalCAD_iff_exists_minimumCAD` (**Proposition `\ref{prop:uniqueMin}`**,
  `main.tex:331`): uniqueness of a minimal CAD adapted to `S` is equivalent to the existence of a
  minimum CAD adapted to `S`.
* `frontier_fiber_subset_stackFun_range` and `frontier_fiber_eq_stackFun_range_of_minimal`
  (**Proposition `\ref{rem:top-caract}`**, `main.tex:341`): the fiber boundary `∂ S_x` lies in the
  set of last-level section values at `x`, with equality whenever `𝒞` is minimal.
* `stackCount_eq_of_minimal_inter_nonempty` and `stackFun_eq_of_minimal_inter_nonempty`
  (**Corollary `\ref{prop:outil}`**, `main.tex:358`): two minimal CADs adapted to `S` have
  identical section counts and section functions on every nonempty overlap of base cells.
-/

public section

open Function Set Topology

namespace Papers.arxiv_2411_13218

/-! ### Cell count monotonicity and Propositions `\ref{prop:existMin}` / `\ref{prop:uniqueMin}` -/

/-- A strictly coarser CAD has strictly fewer cells than a finer CAD. -/
theorem CAD.ncard_lt_of_lt {n : ℕ} {𝒞' 𝒞 : CAD n} (h : 𝒞' < 𝒞) :
    𝒞'.cells.ncard < 𝒞.cells.ncard := by
  classical
  have hle : 𝒞' ≤ 𝒞 := h.le
  have hne : 𝒞' ≠ 𝒞 := h.ne
  rw [CAD.le_iff_forall_exists_subset] at hle
  -- Map each cell of `𝒞` to the unique cell of `𝒞'` containing it.
  let f : 𝒞.cells → 𝒞'.cells := fun E ↦
    ⟨(hle E.1 E.2).choose, (hle E.1 E.2).choose_spec.1⟩
  have hf_sub (E : 𝒞.cells) : E.1 ⊆ (f E).1 := (hle E.1 E.2).choose_spec.2
  have hsurj : Surjective f := by
    intro E'
    obtain ⟨x, hx⟩ := 𝒞'.isCAD.nonempty_of_mem E'.2
    obtain ⟨E, ⟨hE, hxE⟩, -⟩ := 𝒞.isCAD.isPartition.2 x
    refine ⟨⟨E, hE⟩, Subtype.ext ?_⟩
    exact 𝒞'.isCAD.isPartition.pairwiseDisjoint.elim (f ⟨E, hE⟩).2 E'.2
      (not_disjoint_iff.2 ⟨x, hf_sub ⟨E, hE⟩ hxE, hx⟩)
  have hfin : Finite 𝒞.cells := 𝒞.isCAD.finite.to_subtype
  have hfin' : Finite 𝒞'.cells := 𝒞'.isCAD.finite.to_subtype
  have := Fintype.ofFinite 𝒞.cells
  have := Fintype.ofFinite 𝒞'.cells
  have hcard_le : 𝒞'.cells.ncard ≤ 𝒞.cells.ncard := by
    rw [Set.ncard_def, Set.ncard_def]
    exact Nat.card_le_card_of_surjective f hsurj
  refine lt_of_le_of_ne hcard_le fun heq ↦ hne ?_
  have hcard_eq : Fintype.card 𝒞.cells = Fintype.card 𝒞'.cells := by
    simpa [Set.ncard_def, Nat.card_eq_fintype_card] using heq.symm
  have hbij : Bijective f := (Fintype.bijective_iff_surjective_and_card f).2 ⟨hsurj, hcard_eq⟩
  -- Since `f` is bijective, every cell of `𝒞'` equals the unique cell of `𝒞` contained in it.
  ext E'
  constructor
  · intro hE'
    obtain ⟨E, hEeq⟩ := hsurj ⟨E', hE'⟩
    have hEq : E.1 = E' := by
      have hEsub : E.1 ⊆ E' := by
        have h := hf_sub E
        rwa [hEeq] at h
      refine Subset.antisymm hEsub fun x hx ↦ ?_
      obtain ⟨D, ⟨hD, hxD⟩, -⟩ := 𝒞.isCAD.isPartition.2 x
      have hfD : f ⟨D, hD⟩ = ⟨E', hE'⟩ := Subtype.ext <|
        𝒞'.isCAD.isPartition.pairwiseDisjoint.elim (f ⟨D, hD⟩).2 hE'
          (not_disjoint_iff.2 ⟨x, hf_sub ⟨D, hD⟩ hxD, hx⟩)
      have hDE : (⟨D, hD⟩ : 𝒞.cells) = E := hbij.1 (hfD.trans hEeq.symm)
      have hval : D = E.1 := congrArg Subtype.val hDE
      exact hval ▸ hxD
    rw [← hEq]
    exact E.2
  · intro hE
    have hEq : E' = (f ⟨E', hE⟩).1 := by
      refine Subset.antisymm (hf_sub ⟨E', hE⟩) fun x hx ↦ ?_
      obtain ⟨D, ⟨hD, hxD⟩, -⟩ := 𝒞.isCAD.isPartition.2 x
      have hfD : f ⟨D, hD⟩ = f ⟨E', hE⟩ := Subtype.ext <|
        𝒞'.isCAD.isPartition.pairwiseDisjoint.elim (f ⟨D, hD⟩).2 (f ⟨E', hE⟩).2
          (not_disjoint_iff.2 ⟨x, hf_sub ⟨D, hD⟩ hxD, hx⟩)
      have hDE : (⟨D, hD⟩ : 𝒞.cells) = ⟨E', hE⟩ := hbij.1 hfD
      have hval : D = E' := congrArg Subtype.val hDE
      exact hval ▸ hxD
    rw [hEq]
    exact (f ⟨E', hE⟩).2

/-- **Proposition `\ref{prop:existMin}`** (`main.tex:318`): if `𝒞` is a CAD adapted to `S`, then
there exists a minimal CAD adapted to `S` that is coarser than or equal to `𝒞`. -/
theorem exists_minimalCAD_le {n : ℕ} {S : Set (Fin n → ℝ)} (𝒞 : AdaptedCAD S) :
    ∃ ℳ : AdaptedCAD S, IsMinimalCAD ℳ ∧ ℳ ≤ 𝒞 := by
  suffices h : ∀ (m : ℕ) (𝒞 : AdaptedCAD S), 𝒞.toCAD.cells.ncard = m →
      ∃ ℳ : AdaptedCAD S, IsMinimalCAD ℳ ∧ ℳ ≤ 𝒞 from h _ 𝒞 rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro 𝒞 hm
    by_cases hmin : IsMinimalCAD 𝒞
    · exact ⟨𝒞, hmin, le_rfl⟩
    · rw [isMinimalCAD_iff] at hmin
      push Not at hmin
      obtain ⟨𝒞', hle, hne⟩ := hmin
      have hlt : 𝒞' < 𝒞 := lt_of_le_of_ne hle hne
      have hcard : 𝒞'.toCAD.cells.ncard < m := hm ▸ CAD.ncard_lt_of_lt hlt
      obtain ⟨ℳ, hℳmin, hℳle⟩ := ih _ hcard 𝒞' rfl
      exact ⟨ℳ, hℳmin, hℳle.trans hle⟩

/-- **Proposition `\ref{prop:uniqueMin}`** (`main.tex:331`): there is a unique minimal CAD adapted
to `S` if and only if there exists a minimum CAD adapted to `S`. -/
theorem existsUnique_minimalCAD_iff_exists_minimumCAD {n : ℕ} {S : Set (Fin n → ℝ)} :
    (∃! ℳ : AdaptedCAD S, IsMinimalCAD ℳ) ↔ (∃ ℳ : AdaptedCAD S, IsMinimumCAD ℳ) := by
  constructor
  · rintro ⟨ℳ, hℳmin, hℳuniq⟩
    refine ⟨ℳ, isMinimumCAD_iff.2 fun 𝒞 ↦ ?_⟩
    obtain ⟨ℳ', hℳ'min, hℳ'le⟩ := exists_minimalCAD_le 𝒞
    rwa [hℳuniq ℳ' hℳ'min] at hℳ'le
  · rintro ⟨ℳ, hℳmin⟩
    rw [isMinimumCAD_iff] at hℳmin
    have hmin : IsMinimalCAD ℳ :=
      isMinimalCAD_iff.2 fun 𝒞 hle ↦ le_antisymm hle (hℳmin 𝒞)
    refine ⟨ℳ, hmin, fun ℳ' hℳ'min ↦ ((isMinimalCAD_iff.1 hℳ'min) ℳ (hℳmin ℳ')).symm⟩

/-! ### Building CADs from stacks and removing a single section -/

/-- Build a CAD of `ℝⁿ⁺¹` from a base CAD `𝒟` of `ℝⁿ` and a semialgebraic stack over each base
cell. -/
noncomputable def CAD.ofStacks {n : ℕ} (𝒟 : CAD n)
    (k : Set (Fin n → ℝ) → ℕ)
    (θ : ∀ C : Set (Fin n → ℝ), Fin (k C) → C → ℝ)
    (hθ : ∀ C ∈ 𝒟.cells, IsSnocSemialgebraicStack C (θ C)) : CAD (n + 1) where
  cells := ⋃ C ∈ 𝒟.cells, snocStackCells C (θ C)
  isCAD := by
    rw [isCAD_succ_iff_exists_stack]
    have hproj : Set.image Fin.init '' (⋃ C ∈ 𝒟.cells, snocStackCells C (θ C)) = 𝒟.cells := by
      ext D
      simp only [mem_image, mem_iUnion₂]
      constructor
      · rintro ⟨E, ⟨C, hC, hE⟩, rfl⟩
        rwa [image_init_of_mem_snocStackCells (hθ C hC).strictMono hE]
      · intro hD
        refine ⟨snocSector D (θ D) 0, ⟨D, hD, snocSector_mem_snocStackCells (θ D) 0⟩, ?_⟩
        exact image_init_of_mem_snocStackCells (hθ D hD).strictMono
          (snocSector_mem_snocStackCells (θ D) 0)
    rw [hproj]
    refine ⟨𝒟.isCAD, fun C hC ↦ ⟨k C, θ C, hθ C hC, ?_⟩⟩
    ext E
    simp only [mem_iUnion₂]
    constructor
    · rintro ⟨⟨C', hC', hE⟩, hEC⟩
      rw [image_init_of_mem_snocStackCells (hθ C' hC').strictMono hE] at hEC
      exact hEC ▸ hE
    · intro hE
      exact ⟨⟨C, hC, hE⟩, image_init_of_mem_snocStackCells (hθ C hC).strictMono hE⟩

/-- The cells of `CAD.ofStacks 𝒟 k θ hθ` are the union of all stack cells over `C ∈ 𝒟.cells`. -/
theorem CAD.ofStacks_cells {n : ℕ} (𝒟 : CAD n)
    (k : Set (Fin n → ℝ) → ℕ)
    (θ : ∀ C : Set (Fin n → ℝ), Fin (k C) → C → ℝ)
    (hθ : ∀ C ∈ 𝒟.cells, IsSnocSemialgebraicStack C (θ C)) :
    (CAD.ofStacks 𝒟 k θ hθ).cells = ⋃ C ∈ 𝒟.cells, snocStackCells C (θ C) := by
  rfl

/-- The projection of `CAD.ofStacks 𝒟 k θ hθ` is `𝒟`. -/
theorem CAD.project_ofStacks {n : ℕ} (𝒟 : CAD n)
    (k : Set (Fin n → ℝ) → ℕ)
    (θ : ∀ C : Set (Fin n → ℝ), Fin (k C) → C → ℝ)
    (hθ : ∀ C ∈ 𝒟.cells, IsSnocSemialgebraicStack C (θ C)) :
    (CAD.ofStacks 𝒟 k θ hθ).project = 𝒟 := by
  ext D
  rw [CAD.project_cells]
  simp only [CAD.ofStacks, mem_image, mem_iUnion₂]
  constructor
  · rintro ⟨E, ⟨C, hC, hE⟩, rfl⟩
    rwa [image_init_of_mem_snocStackCells (hθ C hC).strictMono hE]
  · intro hD
    exact ⟨snocSector D (θ D) 0, ⟨D, hD, snocSector_mem_snocStackCells (θ D) 0⟩,
      image_init_of_mem_snocStackCells (hθ D hD).strictMono
        (snocSector_mem_snocStackCells (θ D) 0)⟩

/-- Removing section `i₀` from a stack `θ : Fin (k + 1) → C → ℝ` leaves sectors before `i₀`
unchanged. -/
theorem snocSector_succAbove_of_lt {n k : ℕ} {C : Set (Fin n → ℝ)} {θ : Fin (k + 1) → C → ℝ}
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (i₀ j : Fin (k + 1)) (hji : j < i₀) :
    snocSector C (fun i ↦ θ (i₀.succAbove i)) j = snocSector C θ j.castSucc := by
  ext y
  simp only [mem_snocSector]
  refine exists_congr fun h ↦ ?_
  set x : C := ⟨Fin.init y, h⟩
  set t : ℝ := y (Fin.last n)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · have hri : r < i₀ := (Fin.castSucc_lt_castSucc_iff.1 hr).trans hji
      let i : Fin k := ⟨r.val, by omega⟩
      have hsucc : i₀.succAbove i = r := by
        rw [Fin.succAbove_of_castSucc_lt i₀ i (show i.castSucc < i₀ from hri)]
        ext; rfl
      rw [← hsucc]
      exact h1 i (show i.castSucc < j from Fin.castSucc_lt_castSucc_iff.1 hr)
    · by_cases hri : r < i₀
      · let i : Fin k := ⟨r.val, by omega⟩
        have hsucc : i₀.succAbove i = r := by
          rw [Fin.succAbove_of_castSucc_lt i₀ i (show i.castSucc < i₀ from hri)]
          ext; rfl
        rw [← hsucc]
        exact h2 i (show j ≤ i.castSucc from Fin.castSucc_le_castSucc_iff.1 hr)
      · let i : Fin k := ⟨j.val, by omega⟩
        have hsucc : i₀.succAbove i = j := by
          rw [Fin.succAbove_of_castSucc_lt i₀ i (show i.castSucc < i₀ from hji)]
          ext; rfl
        have htj : t < θ j x := hsucc ▸ h2 i (show j ≤ i.castSucc from le_rfl)
        have hjr : j < r := lt_of_lt_of_le hji (not_lt.1 hri)
        exact htj.trans (hθ x hjr)
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hi0 : i.castSucc < i₀ := hi.trans hji
      rw [Fin.succAbove_of_castSucc_lt i₀ i hi0]
      exact h1 i.castSucc (Fin.castSucc_lt_castSucc_iff.2 hi)
    · by_cases hi0 : i.castSucc < i₀
      · rw [Fin.succAbove_of_castSucc_lt i₀ i hi0]
        exact h2 i.castSucc (Fin.castSucc_le_castSucc_iff.2 hi)
      · rw [Fin.succAbove_of_le_castSucc i₀ i (not_lt.1 hi0)]
        have hjlt : j.castSucc ≤ i.succ.castSucc := by
          rw [Fin.castSucc_le_castSucc_iff]
          exact hi.trans (Fin.castSucc_lt_succ).le
        exact h2 i.succ hjlt

/-- Removing section `i₀` from a stack `θ : Fin (k + 1) → C → ℝ` shifts sectors after `i₀` by
one. -/
theorem snocSector_succAbove_of_gt {n k : ℕ} {C : Set (Fin n → ℝ)} {θ : Fin (k + 1) → C → ℝ}
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (i₀ j : Fin (k + 1)) (hij : i₀ < j) :
    snocSector C (fun i ↦ θ (i₀.succAbove i)) j = snocSector C θ j.succ := by
  ext y
  simp only [mem_snocSector]
  refine exists_congr fun h ↦ ?_
  set x : C := ⟨Fin.init y, h⟩
  set t : ℝ := y (Fin.last n)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · by_cases hri : i₀ < r
      · let i : Fin k := ⟨r.val - 1, by omega⟩
        have hle : i₀ ≤ i.castSucc := by rw [Fin.le_def]; change i₀.val ≤ r.val - 1; omega
        have hsucc : i₀.succAbove i = r := by
          rw [Fin.succAbove_of_le_castSucc i₀ i hle]
          ext; change r.val - 1 + 1 = r.val; omega
        rw [← hsucc]
        exact h1 i (by
          rw [Fin.lt_def] at hr ⊢
          simp only [Fin.val_castSucc, Fin.val_succ] at hr ⊢
          change r.val - 1 < j.val
          omega)
      · let i : Fin k := ⟨j.val - 1, by omega⟩
        have hle : i₀ ≤ i.castSucc := by
          rw [Fin.le_def]; rw [Fin.lt_def] at hij; change i₀.val ≤ j.val - 1; omega
        have hsucc : i₀.succAbove i = j := by
          rw [Fin.succAbove_of_le_castSucc i₀ i hle]
          ext; change j.val - 1 + 1 = j.val; rw [Fin.lt_def] at hij; omega
        have hjt : θ j x < t := hsucc ▸ h1 i (by
          rw [Fin.lt_def]; change j.val - 1 < j.val; rw [Fin.lt_def] at hij; omega)
        have hrj : r < j := lt_of_le_of_lt (not_lt.1 hri) hij
        exact (hθ x hrj).trans hjt
    · have hri : i₀ < r := by
        rw [Fin.lt_def] at hij ⊢; rw [Fin.le_def] at hr; simp at hr; omega
      let i : Fin k := ⟨r.val - 1, by omega⟩
      have hle : i₀ ≤ i.castSucc := by
        rw [Fin.le_def]; rw [Fin.lt_def] at hri; change i₀.val ≤ r.val - 1; omega
      have hsucc : i₀.succAbove i = r := by
        rw [Fin.succAbove_of_le_castSucc i₀ i hle]
        ext; change r.val - 1 + 1 = r.val; omega
      rw [← hsucc]
      exact h2 i (by
        rw [Fin.le_def] at hr ⊢; change j.val ≤ r.val - 1; simp at hr; omega)
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · by_cases hi0 : i.castSucc < i₀
      · rw [Fin.succAbove_of_castSucc_lt i₀ i hi0]
        exact h1 i.castSucc (by rw [Fin.lt_def] at hi ⊢; simp at hi ⊢; omega)
      · rw [Fin.succAbove_of_le_castSucc i₀ i (not_lt.1 hi0)]
        exact h1 i.succ (by rw [Fin.lt_def] at hi ⊢; simp at hi ⊢; omega)
    · have hle : i₀ ≤ i.castSucc := hij.le.trans hi
      rw [Fin.succAbove_of_le_castSucc i₀ i hle]
      exact h2 i.succ (by rw [Fin.le_def] at hi ⊢; simp at hi ⊢; omega)

/-- Removing section `i₀` merges the three consecutive cells `sector i₀.castSucc`, `section i₀`,
and `sector i₀.succ` into sector `i₀` of the reduced stack. -/
theorem snocSector_succAbove_self {n k : ℕ} {C : Set (Fin n → ℝ)} {θ : Fin (k + 1) → C → ℝ}
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (i₀ : Fin (k + 1)) :
    snocSector C (fun i ↦ θ (i₀.succAbove i)) i₀ =
      snocSector C θ i₀.castSucc ∪ snocSection C θ i₀ ∪ snocSector C θ i₀.succ := by
  ext y
  simp only [mem_union, mem_snocSector, mem_snocSection]
  constructor
  · rintro ⟨h, h1, h2⟩
    set x : C := ⟨Fin.init y, h⟩
    set t : ℝ := y (Fin.last n)
    have hlt (r : Fin (k + 1)) (hr : r < i₀) : θ r x < t := by
      let i : Fin k := ⟨r.val, by omega⟩
      have hsucc : i₀.succAbove i = r := by
        rw [Fin.succAbove_of_castSucc_lt i₀ i (show i.castSucc < i₀ from hr)]
        ext; rfl
      exact hsucc ▸ h1 i hr
    have hgt (r : Fin (k + 1)) (hr : i₀ < r) : t < θ r x := by
      let i : Fin k := ⟨r.val - 1, by omega⟩
      have hle : i₀ ≤ i.castSucc := by
        rw [Fin.le_def]; rw [Fin.lt_def] at hr; change i₀.val ≤ r.val - 1; omega
      have hsucc : i₀.succAbove i = r := by
        rw [Fin.succAbove_of_le_castSucc i₀ i hle]
        ext; change r.val - 1 + 1 = r.val; omega
      exact hsucc ▸ h2 i hle
    rcases lt_trichotomy t (θ i₀ x) with hlt0 | heq0 | hgt0
    · left; left
      refine ⟨h, fun r hr ↦ hlt r (Fin.castSucc_lt_castSucc_iff.1 hr), fun r hr ↦ ?_⟩
      rcases eq_or_lt_of_le (Fin.castSucc_le_castSucc_iff.1 hr) with rfl | hgt'
      · exact hlt0
      · exact hgt r hgt'
    · left; right
      exact ⟨h, heq0.symm⟩
    · right
      refine ⟨h, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
      · have hrle : r ≤ i₀ := by rw [Fin.lt_def] at hr; rw [Fin.le_def]; simp at hr; omega
        rcases eq_or_lt_of_le hrle with rfl | hlt'
        · exact hgt0
        · exact hlt r hlt'
      · exact hgt r (by rw [Fin.le_def] at hr; rw [Fin.lt_def]; simp at hr; omega)
  · rintro ((⟨h, h1, h2⟩ | ⟨h, heq⟩) | ⟨h, h1, h2⟩)
    · refine ⟨h, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rw [Fin.succAbove_of_castSucc_lt i₀ i hi]
        exact h1 i.castSucc (Fin.castSucc_lt_castSucc_iff.2 hi)
      · rw [Fin.succAbove_of_le_castSucc i₀ i hi]
        exact h2 i.succ (Fin.castSucc_le_castSucc_iff.2 (hi.trans (Fin.castSucc_lt_succ).le))
    · refine ⟨h, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rw [Fin.succAbove_of_castSucc_lt i₀ i hi, ← heq]
        exact hθ ⟨Fin.init y, h⟩ hi
      · rw [Fin.succAbove_of_le_castSucc i₀ i hi, ← heq]
        exact hθ ⟨Fin.init y, h⟩ (lt_of_le_of_lt hi Fin.castSucc_lt_succ)
    · refine ⟨h, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rw [Fin.succAbove_of_castSucc_lt i₀ i hi]
        exact h1 i.castSucc (by rw [Fin.lt_def] at hi ⊢; simp at hi ⊢; omega)
      · rw [Fin.succAbove_of_le_castSucc i₀ i hi]
        exact h2 i.succ (by rw [Fin.le_def] at hi ⊢; simp at hi ⊢; omega)

/-- Reindexing sections by a map on indices commutes with `snocSection`. -/
theorem snocSection_comp {n k k' : ℕ} {C : Set (Fin n → ℝ)} (θ : Fin k → C → ℝ)
    (f : Fin k' → Fin k) (i : Fin k') :
    snocSection C (fun r ↦ θ (f r)) i = snocSection C θ (f i) := by
  ext y
  simp only [mem_snocSection]

/-- Removing a single section `i₀` from a semialgebraic stack yields a semialgebraic stack. -/
theorem IsSnocSemialgebraicStack.removeSection {n k : ℕ} {C : Set (Fin n → ℝ)}
    {θ : Fin (k + 1) → C → ℝ} (hθ : IsSnocSemialgebraicStack C θ) (i₀ : Fin (k + 1)) :
    IsSnocSemialgebraicStack C (fun i ↦ θ (i₀.succAbove i)) where
  continuous i := hθ.continuous (i₀.succAbove i)
  strictMono x := (hθ.strictMono x).comp (Fin.strictMono_succAbove i₀)
  isSemialgebraic_section i := by
    rw [snocSection_comp]
    exact hθ.isSemialgebraic_section (i₀.succAbove i)
  isSemialgebraic_sector j := by
    rcases lt_trichotomy j i₀ with hlt | heq | hgt
    · rw [snocSector_succAbove_of_lt hθ.strictMono i₀ j hlt]
      exact hθ.isSemialgebraic_sector j.castSucc
    · subst heq
      rw [snocSector_succAbove_self hθ.strictMono j]
      exact ((hθ.isSemialgebraic_sector j.castSucc).union
        (hθ.isSemialgebraic_section j)).union (hθ.isSemialgebraic_sector j.succ)
    · rw [snocSector_succAbove_of_gt hθ.strictMono i₀ j hgt]
      exact hθ.isSemialgebraic_sector j.succ

/-- If a section `j₀` over a base cell `C ∈ 𝒞.project.cells` has its surrounding triple
`sector j₀.castSucc ∪ section j₀ ∪ sector j₀.succ` entirely contained in `S` or disjoint from `S`,
then removing `j₀` yields a strictly coarser CAD adapted to `S`. -/
theorem exists_removeSection_lt {n k' : ℕ} {S : Set (Fin (n + 1) → ℝ)}
    (𝒞 : AdaptedCAD S) {C : Set (Fin n → ℝ)} (hC : C ∈ 𝒞.toCAD.project.cells)
    (hk' : 𝒞.toCAD.stackCount C = k' + 1) (j₀ : Fin (k' + 1))
    (hthree :
      (let θ' : Fin (k' + 1) → C → ℝ := fun i ↦ 𝒞.toCAD.stackFun C (i.cast hk'.symm)
       snocSector C θ' j₀.castSucc ∪ snocSection C θ' j₀ ∪ snocSector C θ' j₀.succ ⊆ S ∨
       Disjoint (snocSector C θ' j₀.castSucc ∪ snocSection C θ' j₀ ∪ snocSector C θ' j₀.succ) S)) :
    ∃ 𝒞' : AdaptedCAD S, 𝒞' < 𝒞 := by
  classical
  set θ := 𝒞.toCAD.stackFun C
  let θ' : Fin (k' + 1) → C → ℝ := fun i ↦ θ (i.cast hk'.symm)
  have hstack := 𝒞.toCAD.isSnocSemialgebraicStack_stackFun hC
  have hθ'_stack : IsSnocSemialgebraicStack C θ' := hstack.cast hk'
  have hcells_eq : snocStackCells C θ' = snocStackCells C θ := snocStackCells_cast hk' C θ
  have hcell_mem (E : Set (Fin (n + 1) → ℝ)) (hE : E ∈ snocStackCells C θ') :
      E ∈ 𝒞.toCAD.cells := by
    rw [hcells_eq, ← 𝒞.toCAD.cells_over_eq_snocStackCells hC] at hE
    exact hE.1
  let kNew : Set (Fin n → ℝ) → ℕ := fun D ↦ if D = C then k' else 𝒞.toCAD.stackCount D
  let θNew : ∀ D : Set (Fin n → ℝ), Fin (kNew D) → D → ℝ := fun D ↦
    if hDC : D = C then
      fun i z ↦ θ' (j₀.succAbove (i.cast (by simp [kNew, hDC]))) ⟨z.1, hDC ▸ z.2⟩
    else
      fun i z ↦ 𝒞.toCAD.stackFun D (i.cast (by simp [kNew, hDC])) z
  have hθNew_C : ∀ (i : Fin (kNew C)) (z : C),
      θNew C i z = θ' (j₀.succAbove (i.cast (by simp [kNew]))) z := by
    intro i z; simp [θNew]
  have hθNew_C_eq : θNew C =
      fun i : Fin (kNew C) ↦ (fun r ↦ θ' (j₀.succAbove r)) (i.cast (by simp [kNew])) := by
    funext i z; exact hθNew_C i z
  have hθNew_ne_eq (D : Set (Fin n → ℝ)) (hDC : D ≠ C) :
      θNew D = fun i : Fin (kNew D) ↦ 𝒞.toCAD.stackFun D (i.cast (by simp [kNew, hDC])) := by
    funext i z; simp [θNew, hDC]
  have hθNew : ∀ D ∈ 𝒞.toCAD.project.cells, IsSnocSemialgebraicStack D (θNew D) := by
    intro D hD
    by_cases hDC : D = C
    · subst hDC
      rw [hθNew_C_eq]
      exact (hθ'_stack.removeSection j₀).cast (by simp [kNew])
    · rw [hθNew_ne_eq D hDC]
      exact (𝒞.toCAD.isSnocSemialgebraicStack_stackFun hD).cast (by simp [kNew, hDC])
  let 𝒞'CAD : CAD (n + 1) := CAD.ofStacks 𝒞.toCAD.project kNew θNew hθNew
  have hcells_C : snocStackCells C (θNew C) =
      snocStackCells C (fun i ↦ θ' (j₀.succAbove i)) := by
    rw [hθNew_C_eq]
    exact snocStackCells_cast (by simp [kNew]) C (fun i ↦ θ' (j₀.succAbove i))
  have hcells_ne (D : Set (Fin n → ℝ)) (hDC : D ≠ C) :
      snocStackCells D (θNew D) = snocStackCells D (𝒞.toCAD.stackFun D) := by
    rw [hθNew_ne_eq D hDC]
    exact snocStackCells_cast (by simp [kNew, hDC]) D (𝒞.toCAD.stackFun D)
  have h𝒞'adapted : 𝒞'CAD.IsAdapted S := by
    rw [CAD.isAdapted_iff_subset_or_disjoint]
    intro E hE
    obtain ⟨D, hD, hED⟩ := mem_iUnion₂.1 hE
    by_cases hDC : D = C
    · subst hDC
      rw [hcells_C, mem_snocStackCells] at hED
      rcases hED with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [snocSection_comp]
        exact (CAD.isAdapted_iff_subset_or_disjoint.1 𝒞.adapted) _
          (hcell_mem _ (snocSection_mem_snocStackCells θ' (j₀.succAbove i)))
      · rcases lt_trichotomy j j₀ with hlt | rfl | hgt
        · rw [snocSector_succAbove_of_lt hθ'_stack.strictMono j₀ j hlt]
          exact (CAD.isAdapted_iff_subset_or_disjoint.1 𝒞.adapted) _
            (hcell_mem _ (snocSector_mem_snocStackCells θ' j.castSucc))
        · rw [snocSector_succAbove_self hθ'_stack.strictMono j]
          exact hthree
        · rw [snocSector_succAbove_of_gt hθ'_stack.strictMono j₀ j hgt]
          exact (CAD.isAdapted_iff_subset_or_disjoint.1 𝒞.adapted) _
            (hcell_mem _ (snocSector_mem_snocStackCells θ' j.succ))
    · rw [hcells_ne D hDC, ← 𝒞.toCAD.cells_over_eq_snocStackCells hD] at hED
      exact (CAD.isAdapted_iff_subset_or_disjoint.1 𝒞.adapted) _ hED.1
  have hle : 𝒞'CAD ≤ 𝒞.toCAD := by
    rw [CAD.le_iff_exists_sUnion]
    intro E hE
    obtain ⟨D, hD, hED⟩ := mem_iUnion₂.1 hE
    by_cases hDC : D = C
    · subst hDC
      rw [hcells_C, mem_snocStackCells] at hED
      rcases hED with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [snocSection_comp]
        exact ⟨{snocSection D θ' (j₀.succAbove i)},
          singleton_subset_iff.2 (hcell_mem _ (snocSection_mem_snocStackCells θ' (j₀.succAbove i))),
          (sUnion_singleton _).symm⟩
      · rcases lt_trichotomy j j₀ with hlt | rfl | hgt
        · rw [snocSector_succAbove_of_lt hθ'_stack.strictMono j₀ j hlt]
          exact ⟨{snocSector D θ' j.castSucc},
            singleton_subset_iff.2 (hcell_mem _ (snocSector_mem_snocStackCells θ' j.castSucc)),
            (sUnion_singleton _).symm⟩
        · rw [snocSector_succAbove_self hθ'_stack.strictMono j]
          refine ⟨{snocSector D θ' j.castSucc, snocSection D θ' j, snocSector D θ' j.succ},
            ?_, ?_⟩
          · intro F hF
            rcases hF with rfl | rfl | rfl
            · exact hcell_mem _ (snocSector_mem_snocStackCells θ' j.castSucc)
            · exact hcell_mem _ (snocSection_mem_snocStackCells θ' j)
            · exact hcell_mem _ (snocSector_mem_snocStackCells θ' j.succ)
          · simp [union_assoc]
        · rw [snocSector_succAbove_of_gt hθ'_stack.strictMono j₀ j hgt]
          exact ⟨{snocSector D θ' j.succ},
            singleton_subset_iff.2 (hcell_mem _ (snocSector_mem_snocStackCells θ' j.succ)),
            (sUnion_singleton _).symm⟩
    · rw [hcells_ne D hDC, ← 𝒞.toCAD.cells_over_eq_snocStackCells hD] at hED
      exact ⟨{E}, singleton_subset_iff.2 hED.1, (sUnion_singleton _).symm⟩
  refine ⟨⟨𝒞'CAD, h𝒞'adapted⟩, lt_of_le_of_ne hle ?_⟩
  intro hEq
  have hcells_eq' : {E ∈ 𝒞'CAD.cells | Fin.init '' E = C} =
      snocStackCells C (fun i ↦ θ' (j₀.succAbove i)) := by
    rw [← hcells_C]
    ext E
    simp only [𝒞'CAD, CAD.ofStacks, mem_iUnion₂]
    constructor
    · rintro ⟨⟨D, hD, hED⟩, hEC⟩
      rw [image_init_of_mem_snocStackCells (hθNew D hD).strictMono hED] at hEC
      exact hEC ▸ hED
    · intro hE
      exact ⟨⟨C, hC, hE⟩, image_init_of_mem_snocStackCells (hθNew C hC).strictMono hE⟩
  have hEq_cells : 𝒞'CAD.cells = 𝒞.toCAD.cells := congrArg (fun A ↦ A.toCAD.cells) hEq
  rw [hEq_cells, 𝒞.toCAD.cells_over_eq_snocStackCells hC] at hcells_eq'
  obtain ⟨hcount, -⟩ := snocStack_unique (𝒞.toCAD.project.isCAD.nonempty_of_mem hC)
    hstack.strictMono (hθ'_stack.removeSection j₀).strictMono hcells_eq'
  omega

/-! ### Proposition `\ref{rem:top-caract}` and Corollary `\ref{prop:outil}` -/

/-- The vertical fiber of a sector over a base point is open in `ℝ`. -/
theorem isOpen_fiber_snocSector {n k : ℕ} {C : Set (Fin n → ℝ)} (θ : Fin k → C → ℝ)
    (j : Fin (k + 1)) {x : Fin n → ℝ} (hx : x ∈ C) :
    IsOpen (fiber (snocSector C θ j) x) := by
  have heq : fiber (snocSector C θ j) x =
      (⋂ i : Fin k, ⋂ (_ : i.castSucc < j), Ioi (θ i ⟨x, hx⟩)) ∩
      (⋂ i : Fin k, ⋂ (_ : j ≤ i.castSucc), Iio (θ i ⟨x, hx⟩)) := by
    ext y
    simp only [mem_fiber, mem_snocSector, Fin.init_snoc, Fin.snoc_last, mem_inter_iff, mem_iInter,
      mem_Ioi, mem_Iio]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩
  rw [heq]
  exact (isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦ isOpen_Ioi).inter
    (isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦ isOpen_Iio)

/-- **Proposition `\ref{rem:top-caract}`, Part 1** (`main.tex:341`): for any CAD `𝒞` adapted to
`S ⊆ ℝⁿ⁺¹` and any base point `x ∈ C ∈ 𝒞.project.cells`, the boundary `∂ S_x` of the vertical
fiber `S_x` is contained in the set of section values `{ξ_{I:2j}(x)}`. -/
theorem frontier_fiber_subset_stackFun_range {n : ℕ} {S : Set (Fin (n + 1) → ℝ)}
    (𝒞 : AdaptedCAD S) {C : Set (Fin n → ℝ)} (hC : C ∈ 𝒞.toCAD.project.cells)
    {x : Fin n → ℝ} (hx : x ∈ C) :
    frontier (fiber S x) ⊆ range (fun j ↦ 𝒞.toCAD.stackFun C j ⟨x, hx⟩) := by
  intro y hy
  by_contra hnot
  set θ := 𝒞.toCAD.stackFun C
  have hstack := 𝒞.toCAD.isSnocSemialgebraicStack_stackFun hC
  have hcover : Fin.snoc x y ∈ ⋃₀ snocStackCells C θ := by
    rw [sUnion_snocStackCells (fun z ↦ (hstack.strictMono z).monotone)]
    simp [hx]
  obtain ⟨E, hE, hyE⟩ := mem_sUnion.1 hcover
  have hE𝒞 : E ∈ 𝒞.toCAD.cells := by
    rw [← 𝒞.toCAD.cells_over_eq_snocStackCells hC] at hE
    exact hE.1
  rw [mem_snocStackCells] at hE
  rcases hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [mem_snocSection] at hyE
    obtain ⟨_, hi⟩ := hyE
    simp only [Fin.init_snoc, Fin.snoc_last] at hi
    exact hnot ⟨i, hi⟩
  · have hopen : IsOpen (fiber (snocSector C θ j) x) := isOpen_fiber_snocSector θ j hx
    have hyU : y ∈ fiber (snocSector C θ j) x := mem_fiber.2 hyE
    have hmeetS : (fiber (snocSector C θ j) x ∩ fiber S x).Nonempty :=
      mem_closure_iff.1 hy.1 _ hopen hyU
    have hmeetSc : (fiber (snocSector C θ j) x ∩ (fiber S x)ᶜ).Nonempty := by
      have hyc : y ∈ closure (fiber S x)ᶜ := by
        rw [closure_compl]
        exact hy.2
      exact mem_closure_iff.1 hyc _ hopen hyU
    obtain ⟨z, hzE, hzS⟩ := hmeetS
    obtain ⟨z', hz'E, hz'S⟩ := hmeetSc
    rcases (CAD.isAdapted_iff_subset_or_disjoint.1 𝒞.adapted) _ hE𝒞 with hsub | hdisj
    · exact hz'S (mem_fiber.2 (hsub (mem_fiber.1 hz'E)))
    · exact disjoint_left.1 hdisj (mem_fiber.1 hzE) (mem_fiber.1 hzS)

/-- **Proposition `\ref{rem:top-caract}`, Part 2** (`main.tex:341`): if `𝒞` is a minimal CAD
adapted to `S ⊆ ℝⁿ⁺¹`, then for every base cell `C ∈ 𝒞.project.cells` and `x ∈ C`, the boundary
`∂ S_x` equals the set of section values `{ξ_{I:2j}(x)}`. -/
theorem frontier_fiber_eq_stackFun_range_of_minimal {n : ℕ} {S : Set (Fin (n + 1) → ℝ)}
    {𝒞 : AdaptedCAD S} (hmin : IsMinimalCAD 𝒞)
    {C : Set (Fin n → ℝ)} (hC : C ∈ 𝒞.toCAD.project.cells)
    {x : Fin n → ℝ} (hx : x ∈ C) :
    frontier (fiber S x) = range (fun j ↦ 𝒞.toCAD.stackFun C j ⟨x, hx⟩) := by
  classical
  refine Subset.antisymm (frontier_fiber_subset_stackFun_range 𝒞 hC hx) ?_
  rintro _ ⟨i₀, rfl⟩
  by_contra hnot
  let k := 𝒞.toCAD.stackCount C
  let θ := 𝒞.toCAD.stackFun C
  have hstack := 𝒞.toCAD.isSnocSemialgebraicStack_stackFun hC
  have hkpos : 0 < k := Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (h ▸ i₀))
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
  let θ' : Fin (k' + 1) → C → ℝ := fun i ↦ θ (i.cast hk'.symm)
  let j₀ : Fin (k' + 1) := i₀.cast hk'
  have hθ'_stack : IsSnocSemialgebraicStack C θ' := hstack.cast hk'
  have hcells_eq : snocStackCells C θ' = snocStackCells C θ := snocStackCells_cast hk' C θ
  set y₀ : ℝ := θ' j₀ ⟨x, hx⟩
  have hy₀_not : y₀ ∉ frontier (fiber S x) := by
    have heq : y₀ = 𝒞.toCAD.stackFun C i₀ ⟨x, hx⟩ := by
      change θ (j₀.cast hk'.symm) ⟨x, hx⟩ = θ i₀ ⟨x, hx⟩
      simp [j₀]
    rw [heq]
    exact hnot
  have hball : ∃ ε > 0, Metric.ball y₀ ε ⊆ fiber S x ∨ Metric.ball y₀ ε ⊆ (fiber S x)ᶜ := by
    have hcase : y₀ ∈ interior (fiber S x) ∨ y₀ ∈ interior (fiber S x)ᶜ := by
      by_cases hcl : y₀ ∈ closure (fiber S x)
      · left
        by_contra hint
        exact hy₀_not ⟨hcl, hint⟩
      · right
        rwa [interior_compl]
    rcases hcase with hint | hint
    · obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 isOpen_interior y₀ hint
      exact ⟨ε, hε, Or.inl (hsub.trans interior_subset)⟩
    · obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 isOpen_interior y₀ hint
      exact ⟨ε, hε, Or.inr (hsub.trans interior_subset)⟩
  obtain ⟨ε, hε, hε_sub⟩ := hball
  have hlower : ∃ δ₁ > 0, ∀ r : Fin (k' + 1), r < j₀ → θ' r ⟨x, hx⟩ < y₀ - δ₁ := by
    by_cases h0 : j₀.val = 0
    · exact ⟨1, one_pos, fun r hr ↦ by rw [Fin.lt_def] at hr; omega⟩
    · let r₀ : Fin (k' + 1) := ⟨j₀.val - 1, by omega⟩
      have hr₀lt : r₀ < j₀ := by rw [Fin.lt_def]; change j₀.val - 1 < j₀.val; omega
      have hgap : 0 < y₀ - θ' r₀ ⟨x, hx⟩ := sub_pos.2 (hθ'_stack.strictMono ⟨x, hx⟩ hr₀lt)
      refine ⟨(y₀ - θ' r₀ ⟨x, hx⟩) / 2, half_pos hgap, fun r hr ↦ ?_⟩
      have hrr₀ : r ≤ r₀ := by
        rw [Fin.le_def]; rw [Fin.lt_def] at hr; change r.val ≤ j₀.val - 1; omega
      have hle := (hθ'_stack.strictMono ⟨x, hx⟩).monotone hrr₀
      linarith
  have hupper : ∃ δ₂ > 0, ∀ r : Fin (k' + 1), j₀ < r → y₀ + δ₂ < θ' r ⟨x, hx⟩ := by
    by_cases hlast : j₀.val = k'
    · exact ⟨1, one_pos, fun r hr ↦ by rw [Fin.lt_def] at hr; omega⟩
    · let r₁ : Fin (k' + 1) := ⟨j₀.val + 1, by omega⟩
      have hr₁gt : j₀ < r₁ := by rw [Fin.lt_def]; change j₀.val < j₀.val + 1; omega
      have hgap : 0 < θ' r₁ ⟨x, hx⟩ - y₀ := sub_pos.2 (hθ'_stack.strictMono ⟨x, hx⟩ hr₁gt)
      refine ⟨(θ' r₁ ⟨x, hx⟩ - y₀) / 2, half_pos hgap, fun r hr ↦ ?_⟩
      have hr₁r : r₁ ≤ r := by
        rw [Fin.le_def]; rw [Fin.lt_def] at hr; change j₀.val + 1 ≤ r.val; omega
      have hle := (hθ'_stack.strictMono ⟨x, hx⟩).monotone hr₁r
      linarith
  obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := hlower
  obtain ⟨δ₂, hδ₂, hδ₂_gt⟩ := hupper
  set η := min (ε / 2) (min δ₁ δ₂)
  have hηpos : 0 < η := lt_min (half_pos hε) (lt_min hδ₁ hδ₂)
  have hηε : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hηδ₁ : η ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hηδ₂ : η ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hmem_low : Fin.snoc x (y₀ - η) ∈ snocSector C θ' j₀.castSucc := by
    simp only [mem_snocSector, Fin.init_snoc, Fin.snoc_last]
    refine ⟨hx, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · exact (hδ₁_lt r (Fin.castSucc_lt_castSucc_iff.1 hr)).trans_le (by linarith)
    · have hle := (hθ'_stack.strictMono ⟨x, hx⟩).monotone (Fin.castSucc_le_castSucc_iff.1 hr)
      linarith
  have hmem_mid : Fin.snoc x y₀ ∈ snocSection C θ' j₀ := by
    simp only [mem_snocSection, Fin.init_snoc, Fin.snoc_last]
    exact ⟨hx, rfl⟩
  have hmem_high : Fin.snoc x (y₀ + η) ∈ snocSector C θ' j₀.succ := by
    simp only [mem_snocSector, Fin.init_snoc, Fin.snoc_last]
    refine ⟨hx, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · have hr' : r ≤ j₀ := by rw [Fin.lt_def] at hr; rw [Fin.le_def]; simp at hr; omega
      have hle := (hθ'_stack.strictMono ⟨x, hx⟩).monotone hr'
      linarith
    · have hr' : j₀ < r := by rw [Fin.le_def] at hr; rw [Fin.lt_def]; simp at hr; omega
      exact (by linarith : y₀ + η ≤ y₀ + δ₂).trans_lt (hδ₂_gt r hr')
  have hcell_mem (E : Set (Fin (n + 1) → ℝ)) (hE : E ∈ snocStackCells C θ') :
      E ∈ 𝒞.toCAD.cells := by
    rw [hcells_eq, ← 𝒞.toCAD.cells_over_eq_snocStackCells hC] at hE
    exact hE.1
  have hthree :
      snocSector C θ' j₀.castSucc ∪ snocSection C θ' j₀ ∪ snocSector C θ' j₀.succ ⊆ S ∨
      Disjoint (snocSector C θ' j₀.castSucc ∪ snocSection C θ' j₀ ∪ snocSector C θ' j₀.succ) S := by
    have hlow_in : y₀ - η ∈ Metric.ball y₀ ε := by
      rw [Metric.mem_ball, Real.dist_eq, show y₀ - η - y₀ = -η by ring, abs_neg, abs_of_pos hηpos]
      exact hηε
    have hmid_in : y₀ ∈ Metric.ball y₀ ε := Metric.mem_ball_self hε
    have hhigh_in : y₀ + η ∈ Metric.ball y₀ ε := by
      rw [Metric.mem_ball, Real.dist_eq, show y₀ + η - y₀ = η by ring, abs_of_pos hηpos]
      exact hηε
    have hadapt := CAD.isAdapted_iff_subset_or_disjoint.1 𝒞.adapted
    rcases hε_sub with hsub | hsub
    · left
      have h1 : snocSector C θ' j₀.castSucc ⊆ S :=
        (hadapt _ (hcell_mem _ (snocSector_mem_snocStackCells θ' j₀.castSucc))).resolve_right
          (not_disjoint_iff.2 ⟨_, hmem_low, mem_fiber.1 (hsub hlow_in)⟩)
      have h2 : snocSection C θ' j₀ ⊆ S :=
        (hadapt _ (hcell_mem _ (snocSection_mem_snocStackCells θ' j₀))).resolve_right
          (not_disjoint_iff.2 ⟨_, hmem_mid, mem_fiber.1 (hsub hmid_in)⟩)
      have h3 : snocSector C θ' j₀.succ ⊆ S :=
        (hadapt _ (hcell_mem _ (snocSector_mem_snocStackCells θ' j₀.succ))).resolve_right
          (not_disjoint_iff.2 ⟨_, hmem_high, mem_fiber.1 (hsub hhigh_in)⟩)
      exact union_subset (union_subset h1 h2) h3
    · right
      have h1 : Disjoint (snocSector C θ' j₀.castSucc) S :=
        (hadapt _ (hcell_mem _ (snocSector_mem_snocStackCells θ' j₀.castSucc))).resolve_left
          (fun h ↦ hsub hlow_in (mem_fiber.2 (h hmem_low)))
      have h2 : Disjoint (snocSection C θ' j₀) S :=
        (hadapt _ (hcell_mem _ (snocSection_mem_snocStackCells θ' j₀))).resolve_left
          (fun h ↦ hsub hmid_in (mem_fiber.2 (h hmem_mid)))
      have h3 : Disjoint (snocSector C θ' j₀.succ) S :=
        (hadapt _ (hcell_mem _ (snocSector_mem_snocStackCells θ' j₀.succ))).resolve_left
          (fun h ↦ hsub hhigh_in (mem_fiber.2 (h hmem_high)))
      exact (h1.union_left h2).union_left h3
  obtain ⟨𝒞', hlt⟩ := exists_removeSection_lt 𝒞 hC hk' j₀ hthree
  exact hlt.ne ((isMinimalCAD_iff.1 hmin) 𝒞' hlt.le)

/-- **Corollary `\ref{prop:outil}`, Part 1** (`main.tex:358`): if `𝒞` and `𝒞'` are two minimal
CADs adapted to `S ⊆ ℝⁿ⁺¹` and base cells `C ∈ 𝒞.project.cells` and `C' ∈ 𝒞'.project.cells`
intersect nontrivially, then they have the same number of sections `u_I = u'_{I'}`. -/
theorem stackCount_eq_of_minimal_inter_nonempty {n : ℕ} {S : Set (Fin (n + 1) → ℝ)}
    {𝒞 𝒞' : AdaptedCAD S} (hmin : IsMinimalCAD 𝒞) (hmin' : IsMinimalCAD 𝒞')
    {C C' : Set (Fin n → ℝ)} (hC : C ∈ 𝒞.toCAD.project.cells)
    (hC' : C' ∈ 𝒞'.toCAD.project.cells) (hne : (C ∩ C').Nonempty) :
    𝒞.toCAD.stackCount C = 𝒞'.toCAD.stackCount C' := by
  obtain ⟨x, hxC, hxC'⟩ := hne
  have hrange : range (fun j ↦ 𝒞.toCAD.stackFun C j ⟨x, hxC⟩) =
      range (fun j ↦ 𝒞'.toCAD.stackFun C' j ⟨x, hxC'⟩) := by
    rw [← frontier_fiber_eq_stackFun_range_of_minimal hmin hC hxC,
      ← frontier_fiber_eq_stackFun_range_of_minimal hmin' hC' hxC']
  have h1 := Set.ncard_range_of_injective
    ((𝒞.toCAD.isSnocSemialgebraicStack_stackFun hC).strictMono ⟨x, hxC⟩).injective
  have h2 := Set.ncard_range_of_injective
    ((𝒞'.toCAD.isSnocSemialgebraicStack_stackFun hC').strictMono ⟨x, hxC'⟩).injective
  rw [hrange] at h1
  simpa [Nat.card_eq_fintype_card] using h1.symm.trans h2

/-- **Corollary `\ref{prop:outil}`, Part 2** (`main.tex:358`): under the same hypotheses, every
corresponding pair of section functions `ξ_{I:2j}` and `ξ'_{I':2j}` coincides on `C ∩ C'`. -/
theorem stackFun_eq_of_minimal_inter_nonempty {n : ℕ} {S : Set (Fin (n + 1) → ℝ)}
    {𝒞 𝒞' : AdaptedCAD S} (hmin : IsMinimalCAD 𝒞) (hmin' : IsMinimalCAD 𝒞')
    {C C' : Set (Fin n → ℝ)} (hC : C ∈ 𝒞.toCAD.project.cells)
    (hC' : C' ∈ 𝒞'.toCAD.project.cells) {x : Fin n → ℝ} (hxC : x ∈ C) (hxC' : x ∈ C')
    (j : Fin (𝒞.toCAD.stackCount C)) :
    𝒞.toCAD.stackFun C j ⟨x, hxC⟩ =
      𝒞'.toCAD.stackFun C' (j.cast (stackCount_eq_of_minimal_inter_nonempty hmin hmin' hC hC'
        ⟨x, hxC, hxC'⟩)) ⟨x, hxC'⟩ := by
  have hk := stackCount_eq_of_minimal_inter_nonempty hmin hmin' hC hC' ⟨x, hxC, hxC'⟩
  have hrange : range (fun i ↦ 𝒞.toCAD.stackFun C i ⟨x, hxC⟩) =
      range (fun i : Fin (𝒞.toCAD.stackCount C) ↦ 𝒞'.toCAD.stackFun C' (i.cast hk) ⟨x, hxC'⟩) := by
    rw [← frontier_fiber_eq_stackFun_range_of_minimal hmin hC hxC,
      frontier_fiber_eq_stackFun_range_of_minimal hmin' hC' hxC']
    ext y
    simp only [mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast hk.symm i, by simpa using hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨Fin.cast hk i, hi⟩⟩
  have hmono₁ : StrictMono fun i ↦ 𝒞.toCAD.stackFun C i ⟨x, hxC⟩ :=
    (𝒞.toCAD.isSnocSemialgebraicStack_stackFun hC).strictMono ⟨x, hxC⟩
  have hmono₂ : StrictMono fun i : Fin (𝒞.toCAD.stackCount C) ↦
      𝒞'.toCAD.stackFun C' (i.cast hk) ⟨x, hxC'⟩ :=
    fun _ _ hab ↦ (𝒞'.toCAD.isSnocSemialgebraicStack_stackFun hC').strictMono ⟨x, hxC'⟩ hab
  suffices h : ∀ (m : ℕ) (i : Fin (𝒞.toCAD.stackCount C)), i.val = m →
      𝒞.toCAD.stackFun C i ⟨x, hxC⟩ = 𝒞'.toCAD.stackFun C' (i.cast hk) ⟨x, hxC'⟩ from
    h j.val j rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i him
    have hle1 : 𝒞'.toCAD.stackFun C' (i.cast hk) ⟨x, hxC'⟩ ≤ 𝒞.toCAD.stackFun C i ⟨x, hxC⟩ := by
      have hmem : 𝒞.toCAD.stackFun C i ⟨x, hxC⟩ ∈
          range (fun r : Fin (𝒞.toCAD.stackCount C) ↦
            𝒞'.toCAD.stackFun C' (r.cast hk) ⟨x, hxC'⟩) :=
        hrange ▸ mem_range_self i
      obtain ⟨r, hr⟩ := hmem
      have hir : i ≤ r := by
        by_contra hlt
        push Not at hlt
        have heq := ih r.val (him ▸ hlt) r rfl
        exact ((hmono₁ hlt).ne (heq.trans hr)).elim
      exact hmono₂.monotone hir |>.trans hr.le
    have hle2 : 𝒞.toCAD.stackFun C i ⟨x, hxC⟩ ≤ 𝒞'.toCAD.stackFun C' (i.cast hk) ⟨x, hxC'⟩ := by
      have hmem : 𝒞'.toCAD.stackFun C' (i.cast hk) ⟨x, hxC'⟩ ∈
          range (fun r ↦ 𝒞.toCAD.stackFun C r ⟨x, hxC⟩) :=
        hrange.symm ▸ mem_range_self i
      obtain ⟨r, hr⟩ := hmem
      have hir : i ≤ r := by
        by_contra hlt
        push Not at hlt
        have heq := ih r.val (him ▸ hlt) r rfl
        exact ((hmono₂ hlt).ne (heq.symm.trans hr)).elim
      exact hmono₁.monotone hir |>.trans hr.le
    exact le_antisymm hle2 hle1

end Papers.arxiv_2411_13218
