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

public import Papers.arxiv_2411_13218.ExplicitHelpers
import Papers.arxiv_2411_13218.Minimal
import Papers.arxiv_2411_13218.Restrict
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

/-!
# The Trousers `𝕋`, Non-Existence of Minimum CADs in Dimension `n ≥ 3`, and Non-Confluence

This module formalizes Section 3.3 (Trousers `𝕋` and `𝕋_n`) and Section 4.3–4.4 (Example
`\ref{ex:trousers2}` and non-confluence of `𝕋`) of *On Minimal and Minimum Cylindrical Algebraic
Decompositions* (`arXiv:2411.13218`, `main.tex:416–492, 665–701`):

## Main definitions

* `Papers.arxiv_2411_13218.trousers`: the 3D semi-algebraic Trousers `𝕋 ⊆ ℝ³` (`main.tex:417`).
* `Papers.arxiv_2411_13218.trousersCAD₁`, `trousersCAD₂`: the two distinct minimal CADs `𝒞` (9
  cells) and `𝒞'` (15 cells) adapted to `𝕋` (`main.tex:439–465`).
* `Papers.arxiv_2411_13218.trousersN`: the `n`-dimensional extension `𝕋_n ⊆ ℝⁿ` for `n ≥ 3`
  (`main.tex:477`).

## Main results

* `Papers.arxiv_2411_13218.isTreeRedRule_trousersCAD₁_iff`, `isTreeRedRule_trousersCAD₂_iff`,
  `not_exists_cadRedRule_trousersCAD₁`, `not_exists_cadRedRule_trousersCAD₂`: **Example
  `\ref{ex:trousers2}`** (`Red(Tree(𝒞)) = {[1, 2]}`, `Red(Tree(𝒞')) = {[3, 2]}`, neither lifts).
* `Papers.arxiv_2411_13218.not_exists_minimumCAD_trousers`: **Proposition `\ref{ex:trousers1}`**,
  there is no minimum CAD adapted to `𝕋`.
* `Papers.arxiv_2411_13218.not_confluent_cadRed_trousers`: non-confluence of `CADRed trousers`
  (`main.tex:692–701`).
* `Papers.arxiv_2411_13218.not_exists_minimumCAD_trousersN`: **Corollary (`main.tex:476`)**,
  for all `n ≥ 3`, `𝕋_n` admits no minimum adapted CAD.
-/

open Set Function Filter Topology

public section

namespace Papers.arxiv_2411_13218

/-! ### The Trousers `𝕋` (Section 3.3 and Example `\ref{ex:trousers2}`) -/

/-- **Definition (`main.tex:416`)**: the Trousers `𝕋 ⊆ ℝ³`,
`𝕋 = {(x, y, z) | (x ≤ 0 ∨ y ≤ 0) ∧ z = 0} ∪ {(x, y, z) | x > 0 ∧ y > 0 ∧ z = -x / 2}`. -/
def trousers : Set (Fin 3 → ℝ) :=
  {p | ((p 0 ≤ 0 ∨ p 1 ≤ 0) ∧ p 2 = 0) ∨ (0 < p 0 ∧ 0 < p 1 ∧ p 2 = -p 0 / 2)}

/-- The Trousers `𝕋` is semialgebraic (defined by linear inequalities). -/
theorem isSemialgebraic_trousers : TauCeti.IsSemialgebraic trousers := by
  have heq : trousers =
      (({p : Fin 3 → ℝ | p 0 ≤ 0} ∪ {p | p 1 ≤ 0}) ∩ {p | p 2 = 0}) ∪
      ({p | 0 < p 0} ∩ {p | 0 < p 1} ∩
        {p | MvPolynomial.eval p (2 * MvPolynomial.X 2 + MvPolynomial.X 0) = 0}) := by
    ext p
    simp only [trousers, mem_ofPred_eq, mem_union, mem_inter_iff, map_add, map_mul,
      MvPolynomial.eval_X, map_ofNat]
    constructor
    · rintro (h | ⟨h0, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨h0, h1⟩, by linarith⟩
    · rintro (h | ⟨⟨h0, h1⟩, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h0, h1, by linarith⟩
  rw [heq]
  exact (((isSemialgebraic_coord_le 0 0).union (isSemialgebraic_coord_le 1 0)).inter
      (isSemialgebraic_coord_eq 2 0)).union
    (((isSemialgebraic_coord_gt 0 0).inter (isSemialgebraic_coord_gt 1 0)).inter
      (TauCeti.isSemialgebraic_eval_eq_zero _))

/-- Depth-1 tree with labels `(false, true, false)`. -/
def ftftTree : CADTree 1 :=
  .node 1 ![.leaf false, .leaf true, .leaf false]

private noncomputable def trousersRoof {C : Set (Fin 2 → ℝ)} (p : C) : ℝ :=
  -max (p.1 0) 0 / 2

private theorem continuous_trousersRoof {C : Set (Fin 2 → ℝ)} :
    Continuous (@trousersRoof C) := by
  unfold trousersRoof
  exact ((((continuous_apply 0).comp continuous_subtype_val).max continuous_const).neg).div_const 2

private theorem isSnocSemialgebraicStack_trousersRoof {C : Set (Fin 2 → ℝ)}
    (hC : TauCeti.IsSemialgebraic C) :
    IsSnocSemialgebraicStack C (fun _ : Fin 1 ↦ @trousersRoof C) := by
  refine isSnocSemialgebraicStack_single trousersRoof continuous_trousersRoof ?_ ?_ ?_
  · have heq : snocSection C (fun _ : Fin 1 ↦ @trousersRoof C) 0 =
        Fin.init ⁻¹' C ∩
          (({p : Fin 3 → ℝ | p 0 ≤ 0} ∩ {p | p 2 = 0}) ∪
            ({p : Fin 3 → ℝ | 0 < p 0} ∩
              {p | MvPolynomial.eval p (2 * MvPolynomial.X 2 + MvPolynomial.X 0) = 0})) := by
      ext p
      simp only [mem_snocSection, mem_inter_iff, mem_preimage, mem_union, mem_ofPred_eq,
        map_add, map_mul, map_ofNat, MvPolynomial.eval_X, trousersRoof]
      change (∃ _ : Fin.init p ∈ C, -max (p 0) 0 / 2 = p 2) ↔ _
      constructor
      · rintro ⟨hpC, hval⟩
        refine ⟨hpC, ?_⟩
        by_cases h0 : p 0 ≤ 0
        · left; refine ⟨h0, ?_⟩; rw [max_eq_right h0] at hval; linarith
        · right; have hgt : 0 < p 0 := not_le.1 h0
          refine ⟨hgt, ?_⟩; rw [max_eq_left hgt.le] at hval; linarith
      · rintro ⟨hpC, ⟨h0, h2⟩ | ⟨h0, h2⟩⟩
        · refine ⟨hpC, ?_⟩; rw [max_eq_right h0]; linarith
        · refine ⟨hpC, ?_⟩; rw [max_eq_left h0.le]; linarith
    rw [heq]
    exact (isSemialgebraic_preimage_init hC).inter
      (((isSemialgebraic_coord_le 0 0).inter (isSemialgebraic_coord_eq 2 0)).union
        ((isSemialgebraic_coord_gt 0 0).inter (TauCeti.isSemialgebraic_eval_eq_zero _)))
  · have heq : snocSector C (fun _ : Fin 1 ↦ @trousersRoof C) 0 =
        Fin.init ⁻¹' C ∩
          (({p : Fin 3 → ℝ | p 0 ≤ 0} ∩ {p | p 2 < 0}) ∪
            ({p : Fin 3 → ℝ | 0 < p 0} ∩
              {p | MvPolynomial.eval p (2 * MvPolynomial.X 2 + MvPolynomial.X 0) < 0})) := by
      ext p
      simp only [mem_snocSector, mem_inter_iff, mem_preimage, mem_union, mem_ofPred_eq,
        map_add, map_mul, map_ofNat, MvPolynomial.eval_X, trousersRoof, Fin.init]
      constructor
      · rintro ⟨hpC, -, h2⟩
        have hlt : p 2 < -max (p 0) 0 / 2 := h2 0 le_rfl
        refine ⟨hpC, ?_⟩
        by_cases h0 : p 0 ≤ 0
        · left; refine ⟨h0, ?_⟩; rw [max_eq_right h0] at hlt; linarith
        · right; have hgt : 0 < p 0 := not_le.1 h0
          refine ⟨hgt, ?_⟩; rw [max_eq_left hgt.le] at hlt; linarith
      · rintro ⟨hpC, hcond⟩
        refine ⟨hpC, fun i hi ↦ absurd hi (by rw [Fin.lt_def]; simp), fun i _ ↦ ?_⟩
        have hi0 : i = 0 := Fin.eq_zero i
        subst hi0
        rcases hcond with ⟨h0, h2⟩ | ⟨h0, h2⟩
        · change p 2 < -max (p 0) 0 / 2; rw [max_eq_right h0]; linarith
        · change p 2 < -max (p 0) 0 / 2; rw [max_eq_left h0.le]; linarith
    rw [heq]
    exact (isSemialgebraic_preimage_init hC).inter
      (((isSemialgebraic_coord_le 0 0).inter (isSemialgebraic_coord_lt 2 0)).union
        ((isSemialgebraic_coord_gt 0 0).inter (TauCeti.isSemialgebraic_eval_neg _)))
  · have heq : snocSector C (fun _ : Fin 1 ↦ @trousersRoof C) 1 =
        Fin.init ⁻¹' C ∩
          (({p : Fin 3 → ℝ | p 0 ≤ 0} ∩ {p | 0 < p 2}) ∪
            ({p : Fin 3 → ℝ | 0 < p 0} ∩
              {p | 0 < MvPolynomial.eval p (2 * MvPolynomial.X 2 + MvPolynomial.X 0)})) := by
      ext p
      simp only [mem_snocSector, mem_inter_iff, mem_preimage, mem_union, mem_ofPred_eq,
        map_add, map_mul, map_ofNat, MvPolynomial.eval_X, trousersRoof, Fin.init]
      constructor
      · rintro ⟨hpC, h1, -⟩
        have hgt : -max (p 0) 0 / 2 < p 2 := h1 0 (by decide)
        refine ⟨hpC, ?_⟩
        by_cases h0 : p 0 ≤ 0
        · left; refine ⟨h0, ?_⟩; rw [max_eq_right h0] at hgt; linarith
        · right; have hgt0 : 0 < p 0 := not_le.1 h0
          refine ⟨hgt0, ?_⟩; rw [max_eq_left hgt0.le] at hgt; linarith
      · rintro ⟨hpC, hcond⟩
        refine ⟨hpC, fun i _ ↦ ?_, fun i hi ↦ ?_⟩
        · have hi0 : i = 0 := Fin.eq_zero i
          subst hi0
          rcases hcond with ⟨h0, h2⟩ | ⟨h0, h2⟩
          · change -max (p 0) 0 / 2 < p 2; rw [max_eq_right h0]; linarith
          · change -max (p 0) 0 / 2 < p 2; rw [max_eq_left h0.le]; linarith
        · exfalso; have hi0 : i = 0 := Fin.eq_zero i; subst hi0; rw [Fin.le_def] at hi; simp at hi
    rw [heq]
    exact (isSemialgebraic_preimage_init hC).inter
      (((isSemialgebraic_coord_le 0 0).inter (isSemialgebraic_coord_gt 2 0)).union
        ((isSemialgebraic_coord_gt 0 0).inter (TauCeti.isSemialgebraic_eval_pos _)))

private theorem trousersCAD₁_cell_rel {C : Set (Fin 2 → ℝ)} (hC : C ∈ trousersCAD₁_lvl2.cells) :
    let θ : Fin 1 → C → ℝ := fun _ p ↦ if C = yPos then trousersRoof p else 0
    Disjoint (snocStackCell C θ 0) trousers ∧
    snocStackCell C θ 1 ⊆ trousers ∧
    Disjoint (snocStackCell C θ 2) trousers := by
  dsimp only
  rcases mem_trousersCAD₁_lvl2_cells.1 hC with rfl | rfl | rfl
  · refine ⟨disjoint_left.2 fun p hp1 hp2 ↦ ?_, fun p hp ↦ ?_, disjoint_left.2 fun p hp1 hp2 ↦ ?_⟩
    · rw [snocStackCell_single_zero, mem_snocSector] at hp1
      obtain ⟨hy, -, hlt⟩ := hp1
      have h1 : p 1 < 0 := mem_yNeg.1 hy
      have h2 : p 2 < 0 := by simpa [yNeg_ne_yPos] using hlt 0 le_rfl
      rcases hp2 with ⟨_, hz⟩ | ⟨_, h1', _⟩ <;> linarith
    · rw [snocStackCell_single_one, mem_snocSection] at hp
      obtain ⟨hy, hval⟩ := hp
      exact Or.inl ⟨Or.inr (mem_yNeg.1 hy).le, by simpa [yNeg_ne_yPos] using hval.symm⟩
    · rw [snocStackCell_single_two, mem_snocSector] at hp1
      obtain ⟨hy, hgt, -⟩ := hp1
      have h1 : p 1 < 0 := mem_yNeg.1 hy
      have h2 : 0 < p 2 := by simpa [yNeg_ne_yPos] using hgt 0 (by decide)
      rcases hp2 with ⟨_, hz⟩ | ⟨_, h1', _⟩ <;> linarith
  · refine ⟨disjoint_left.2 fun p hp1 hp2 ↦ ?_, fun p hp ↦ ?_, disjoint_left.2 fun p hp1 hp2 ↦ ?_⟩
    · rw [snocStackCell_single_zero, mem_snocSector] at hp1
      obtain ⟨hy, -, hlt⟩ := hp1
      have h1 : p 1 = 0 := mem_yZero.1 hy
      have h2 : p 2 < 0 := by simpa [yZero_ne_yPos] using hlt 0 le_rfl
      rcases hp2 with ⟨_, hz⟩ | ⟨_, h1', _⟩ <;> linarith
    · rw [snocStackCell_single_one, mem_snocSection] at hp
      obtain ⟨hy, hval⟩ := hp
      exact Or.inl ⟨Or.inr (mem_yZero.1 hy).le, by simpa [yZero_ne_yPos] using hval.symm⟩
    · rw [snocStackCell_single_two, mem_snocSector] at hp1
      obtain ⟨hy, hgt, -⟩ := hp1
      have h1 : p 1 = 0 := mem_yZero.1 hy
      have h2 : 0 < p 2 := by simpa [yZero_ne_yPos] using hgt 0 (by decide)
      rcases hp2 with ⟨_, hz⟩ | ⟨_, h1', _⟩ <;> linarith
  · refine ⟨disjoint_left.2 fun p hp1 hp2 ↦ ?_, fun p hp ↦ ?_, disjoint_left.2 fun p hp1 hp2 ↦ ?_⟩
    · rw [snocStackCell_single_zero, mem_snocSector] at hp1
      obtain ⟨hy, -, hlt⟩ := hp1
      have h1 : 0 < p 1 := mem_yPos.1 hy
      have h2 : p 2 < -max (p 0) 0 / 2 := by simpa [trousersRoof, Fin.init] using hlt 0 le_rfl
      rcases hp2 with ⟨h0 | h1', hz⟩ | ⟨h0, _, hz⟩
      · rw [max_eq_right h0] at h2; linarith
      · linarith
      · rw [max_eq_left h0.le] at h2; linarith
    · rw [snocStackCell_single_one, mem_snocSection] at hp
      obtain ⟨hy, hval⟩ := hp
      have h1 : 0 < p 1 := mem_yPos.1 hy
      have h2 : -max (p 0) 0 / 2 = p 2 := by simpa [trousersRoof, Fin.init] using hval
      by_cases h0 : p 0 ≤ 0
      · rw [max_eq_right h0] at h2; exact Or.inl ⟨Or.inl h0, by linarith⟩
      · have hgt : 0 < p 0 := not_le.1 h0
        rw [max_eq_left hgt.le] at h2; exact Or.inr ⟨hgt, h1, by linarith⟩
    · rw [snocStackCell_single_two, mem_snocSector] at hp1
      obtain ⟨hy, hgt, -⟩ := hp1
      have h1 : 0 < p 1 := mem_yPos.1 hy
      have h2 : -max (p 0) 0 / 2 < p 2 := by simpa [trousersRoof, Fin.init] using hgt 0 (by decide)
      rcases hp2 with ⟨h0 | h1', hz⟩ | ⟨h0, _, hz⟩
      · rw [max_eq_right h0] at h2; linarith
      · linarith
      · rw [max_eq_left h0.le] at h2; linarith

/-- **First minimal CAD `𝒞` adapted to `𝕋`** (9 cells, `main.tex:439–465`). -/
noncomputable def trousersCAD₁ : AdaptedCAD trousers where
  toCAD :=
    CAD.ofStacks trousersCAD₁_lvl2 (fun _ ↦ 1)
      (fun C _ p ↦ if C = yPos then trousersRoof p else 0)
      (fun C hC ↦ by
        by_cases h : C = yPos
        · subst h
          simpa using isSnocSemialgebraicStack_trousersRoof
            (trousersCAD₁_lvl2.isCAD.isSemialgebraic hC)
        · simpa [h] using isSnocSemialgebraicStack_const
            (trousersCAD₁_lvl2.isCAD.isSemialgebraic hC) (fun _ : Fin 1 ↦ 0)
            (fun a b hab ↦ absurd hab (by omega)))
  adapted := by
    rw [CAD.isAdapted_iff_subset_or_disjoint]
    intro E hE
    simp only [CAD.ofStacks_cells, mem_iUnion₂] at hE
    obtain ⟨C, hC, hEst⟩ := hE
    rw [← range_snocStackCell] at hEst
    obtain ⟨idx, rfl⟩ := hEst
    obtain ⟨hd0, hs1, hd2⟩ := trousersCAD₁_cell_rel hC
    fin_cases idx
    · exact Or.inr hd0
    · exact Or.inl hs1
    · exact Or.inr hd2

private theorem trousersCAD₁_toCAD_eq :
    trousersCAD₁.toCAD =
      CAD.ofStacks trousersCAD₁_lvl2 (fun _ ↦ 1)
        (fun C _ p ↦ if C = yPos then trousersRoof p else 0)
        (fun C hC ↦ by
          by_cases h : C = yPos
          · subst h
            simpa using isSnocSemialgebraicStack_trousersRoof
              (trousersCAD₁_lvl2.isCAD.isSemialgebraic hC)
          · simpa [h] using isSnocSemialgebraicStack_const
              (trousersCAD₁_lvl2.isCAD.isSemialgebraic hC) (fun _ : Fin 1 ↦ 0)
              (fun a b hab ↦ absurd hab (by omega))) :=
  rfl

private theorem trousersCAD₁_tree_eq :
    trousersCAD₁.tree = .node 0 ![.node 1 ![ftftTree, ftftTree, ftftTree]] := by
  have hproj : trousersCAD₁.toCAD.project = trousersCAD₁_lvl2 := by
    rw [trousersCAD₁_toCAD_eq, CAD.project_ofStacks]
  refine tree_eq_of_over_trousersCAD₁_lvl2 trousersCAD₁ hproj ftftTree fun C hC ↦ ?_
  rw [AdaptedCAD.subtreeFrom_succ, CAD.level_self]
  obtain ⟨hcnt, hcell⟩ := CAD.stackCount_and_cell_of_eq_ofStacks trousersCAD₁_toCAD_eq hC
  obtain ⟨hd0, hs1, hd2⟩ := trousersCAD₁_cell_rel hC
  refine CADTree.node_eq_of_eq hcnt fun j ↦ ?_
  rw [AdaptedCAD.subtreeFrom_zero]
  have hmem := trousersCAD₁.toCAD.stackCell_mem (by rw [hproj]; exact hC) j
  have hne := trousersCAD₁.toCAD.isCAD.nonempty_of_mem hmem
  have h012 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
  rcases h012 with hj | hj | hj
  · have hjc : j.cast (by omega) = (0 : Fin 3) := Fin.ext hj
    have hnot : ¬ (trousersCAD₁.toCAD.stackCell C j ⊆ trousers) := fun hsub ↦ by
      obtain ⟨p, hp⟩ := hne
      exact disjoint_left.1 hd0 (hjc ▸ hcell j ▸ hp) (hsub hp)
    rw [hjc]; simpa [ftftTree, decide_eq_false_iff_not] using hnot
  · have hjc : j.cast (by omega) = (1 : Fin 3) := Fin.ext hj
    have hsub : trousersCAD₁.toCAD.stackCell C j ⊆ trousers := by
      rw [hcell j, hjc]; exact hs1
    rw [hjc]; simpa [ftftTree, decide_eq_true_eq] using hsub
  · have hjc : j.cast (by omega) = (2 : Fin 3) := Fin.ext hj
    have hnot : ¬ (trousersCAD₁.toCAD.stackCell C j ⊆ trousers) := fun hsub ↦ by
      obtain ⟨p, hp⟩ := hne
      exact disjoint_left.1 hd2 (hjc ▸ hcell j ▸ hp) (hsub hp)
    rw [hjc]; simpa [ftftTree, decide_eq_false_iff_not] using hnot

/-- **Example `\ref{ex:trousers2}` (Part 1, `main.tex:668`)**: `Red(Tree(𝒞)) = {[1, 2]}`. -/
theorem isTreeRedRule_trousersCAD₁_iff (A : List ℕ) :
    IsTreeRedRule trousersCAD₁.tree A ↔ A = [1, 2] := by
  rw [trousersCAD₁_tree_eq]
  exact isTreeRedRule_trousers1_shape (not_isTreeRedRule_depth1 (Or.inl (by decide))) A

/-- **Example `\ref{ex:trousers2}` (Part 1, `main.tex:672`)**: the unique CAD tree reduction rule
`Ψ₁₂` of `trousersCAD₁` does NOT lift to a CAD reduction rule. -/
theorem not_exists_cadRedRule_trousersCAD₁ :
    ¬ ∃ 𝒟 : AdaptedCAD trousers, CADRedRule trousersCAD₁ [1, 2] 𝒟 := by
  rintro ⟨𝒟, hrule⟩
  have hmem := merged_section_mem_of_cadRedRule_trousers1 trousersCAD₁_tree_eq hrule
  rw [sUnion_trousers1_sections_eq _ _ trousersCAD₁_toCAD_eq] at hmem
  have hEq : (⋃ C ∈ trousersCAD₁_lvl2.cells,
      snocSection C (fun (_ : Fin 1) p ↦ if C = yPos then trousersRoof p else 0) 0) = trousers := by
    ext p
    simp only [mem_iUnion₂]
    constructor
    · rintro ⟨C, hC, hp⟩
      exact (trousersCAD₁_cell_rel hC).2.1 (snocStackCell_single_one C _ ▸ hp)
    · intro hp
      rcases lt_trichotomy (p 1) 0 with h1 | h1 | h1
      · refine ⟨yNeg, mem_trousersCAD₁_lvl2_cells.2 (Or.inl rfl), ?_⟩
        rw [mem_snocSection]
        refine ⟨mem_yNeg.2 h1, ?_⟩
        simp only [yNeg_ne_yPos, ↓reduceIte]
        rcases hp with ⟨_, hz⟩ | ⟨_, h1', _⟩
        · exact hz.symm
        · linarith
      · refine ⟨yZero, mem_trousersCAD₁_lvl2_cells.2 (Or.inr (Or.inl rfl)), ?_⟩
        rw [mem_snocSection]
        refine ⟨mem_yZero.2 h1, ?_⟩
        simp only [yZero_ne_yPos, ↓reduceIte]
        rcases hp with ⟨_, hz⟩ | ⟨_, h1', _⟩
        · exact hz.symm
        · linarith
      · refine ⟨yPos, mem_trousersCAD₁_lvl2_cells.2 (Or.inr (Or.inr rfl)), ?_⟩
        rw [mem_snocSection]
        refine ⟨mem_yPos.2 h1, ?_⟩
        simp only [↓reduceIte, trousersRoof]
        change -max (p 0) 0 / 2 = p 2
        rcases hp with ⟨h0 | h1', hz⟩ | ⟨h0, _, hz⟩
        · rw [max_eq_right h0]; linarith
        · linarith
        · rw [max_eq_left h0.le]; linarith
  rw [hEq] at hmem
  have himg : Fin.init '' trousers = univ := by
    refine eq_univ_of_forall fun q ↦ ?_
    by_cases h : 0 < q 0 ∧ 0 < q 1
    · exact ⟨Fin.snoc q (-q 0 / 2), Or.inr ⟨by simpa using h.1,
        by simpa [snoc2_one] using h.2, by simp [snoc2_two]⟩, by simp⟩
    · exact ⟨Fin.snoc q 0, Or.inl ⟨by
        push Not at h
        by_cases h0 : q 0 ≤ 0
        · exact Or.inl (by simpa using h0)
        · exact Or.inr (by simpa [snoc2_one] using h (not_le.1 h0)), by simp [snoc2_two]⟩,
        by simp⟩
  have hfib : ∀ q ∈ Fin.init '' trousers, ∃! z : ℝ, Fin.snoc q z ∈ trousers := by
    intro q _
    by_cases h : 0 < q 0 ∧ 0 < q 1
    · refine ⟨-q 0 / 2, Or.inr ⟨by simpa using h.1,
        by simpa [snoc2_one] using h.2, by simp [snoc2_two]⟩, fun z hz ↦ ?_⟩
      rcases hz with ⟨h0 | h1, _⟩ | ⟨_, _, hz'⟩
      · simp at h0; linarith [h.1]
      · simp [snoc2_one] at h1; linarith [h.2]
      · simpa [snoc2_two] using hz'
    · refine ⟨0, Or.inl ⟨by
        push Not at h
        by_cases h0 : q 0 ≤ 0
        · exact Or.inl (by simpa using h0)
        · exact Or.inr (by simpa [snoc2_one] using h (not_le.1 h0)), by simp [snoc2_two]⟩,
        fun z hz ↦ ?_⟩
      rcases hz with ⟨_, hz'⟩ | ⟨h0, h1, _⟩
      · simpa [snoc2_two] using hz'
      · rw [snoc2_zero] at h0; rw [snoc2_one] at h1; exact absurd ⟨h0, h1⟩ h
  let x₀ : Fin 2 → ℝ := ![1, 0]
  let u : ℕ → Fin 2 → ℝ := fun k ↦ ![1, 1 / ((k : ℝ) + 1)]
  have hu_lim : Tendsto u atTop (𝓝 x₀) := by
    rw [tendsto_pi_nhds]
    intro i; fin_cases i
    · simp [u, x₀]
    · simpa [u, x₀] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hz₀ : Fin.snoc x₀ 0 ∈ trousers :=
    Or.inl ⟨Or.inr (by simp [snoc2_one, x₀]), by simp [snoc2_two]⟩
  have hw_mem : ∀ k : ℕ, Fin.snoc (u k) (-1 / 2) ∈ trousers := fun k ↦
    Or.inr ⟨by simp [u],
      by rw [snoc2_one]; simp only [u, Matrix.cons_val_one, Matrix.cons_val_zero]; positivity,
      by simp [snoc2_two, u]⟩
  have hw_not : ¬ Tendsto (fun _ : ℕ ↦ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
    intro h
    have heq : (-1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
    norm_num at heq
  exact not_mem_cells_of_discontinuous_graph hmem hfib (himg ▸ mem_univ x₀) hz₀
    (fun k ↦ himg ▸ mem_univ (u k)) hu_lim hw_mem hw_not

/-- `trousersCAD₁` is minimal in `CAD(𝕋)`. -/
theorem isMinimalCAD_trousersCAD₁ : IsMinimalCAD trousersCAD₁ := by
  rw [isMinimalCAD_iff_normal]
  rintro ⟨𝒟, hred⟩
  obtain ⟨A, hrule⟩ := cadRed_iff.1 hred
  have hA : A = [1, 2] := (isTreeRedRule_trousersCAD₁_iff A).1 (cadRedRule_iff.1 hrule).1
  subst hA
  exact not_exists_cadRedRule_trousersCAD₁ ⟨𝒟, hrule⟩

/-- **Example `\ref{ex:trousers2}`**: Algorithm `Minimal(𝒞, 𝕋)` returns `𝒞`. -/
theorem minimalAlgo_trousersCAD₁ : minimalAlgo trousersCAD₁ = trousersCAD₁ :=
  minimalAlgo_eq_self_of_isMinimal isMinimalCAD_trousersCAD₁

/-! ### Second minimal CAD `𝒞'` (15 cells) adapted to `𝕋` -/

private theorem trousersCAD₂_cell_rel {C : Set (Fin 2 → ℝ)} (hC : C ∈ trousersCAD₂_lvl2.cells) :
    let θ : Fin 1 → C → ℝ := fun _ p ↦ if C = xPosYPos then trousersRoof p else 0
    Disjoint (snocStackCell C θ 0) trousers ∧
    snocStackCell C θ 1 ⊆ trousers ∧
    Disjoint (snocStackCell C θ 2) trousers := by
  dsimp only
  rcases mem_trousersCAD₂_lvl2_cells.1 hC with rfl | rfl | rfl | rfl | rfl
  · refine ⟨disjoint_left.2 fun p hp1 hp2 ↦ ?_, fun p hp ↦ ?_, disjoint_left.2 fun p hp1 hp2 ↦ ?_⟩
    · rw [snocStackCell_single_zero, mem_snocSector] at hp1
      obtain ⟨h0, -, hlt⟩ := hp1
      have h0' : p 0 < 0 := mem_xNegAll.1 h0
      have h2' : p 2 < 0 := by simpa [xNegAll_ne_xPosYPos] using hlt 0 le_rfl
      rcases hp2 with ⟨_, hz⟩ | ⟨h0'', _, _⟩ <;> linarith
    · rw [snocStackCell_single_one, mem_snocSection] at hp
      obtain ⟨h0, hval⟩ := hp
      exact Or.inl ⟨Or.inl (mem_xNegAll.1 h0).le,
        by simpa [xNegAll_ne_xPosYPos] using hval.symm⟩
    · rw [snocStackCell_single_two, mem_snocSector] at hp1
      obtain ⟨h0, hgt, -⟩ := hp1
      have h0' : p 0 < 0 := mem_xNegAll.1 h0
      have h2' : 0 < p 2 := by simpa [xNegAll_ne_xPosYPos] using hgt 0 (by decide)
      rcases hp2 with ⟨_, hz⟩ | ⟨h0'', _, _⟩ <;> linarith
  · refine ⟨disjoint_left.2 fun p hp1 hp2 ↦ ?_, fun p hp ↦ ?_, disjoint_left.2 fun p hp1 hp2 ↦ ?_⟩
    · rw [snocStackCell_single_zero, mem_snocSector] at hp1
      obtain ⟨h0, -, hlt⟩ := hp1
      have h0' : p 0 = 0 := mem_xZeroAll.1 h0
      have h2' : p 2 < 0 := by simpa [xZeroAll_ne_xPosYPos] using hlt 0 le_rfl
      rcases hp2 with ⟨_, hz⟩ | ⟨h0'', _, _⟩ <;> linarith
    · rw [snocStackCell_single_one, mem_snocSection] at hp
      obtain ⟨h0, hval⟩ := hp
      exact Or.inl ⟨Or.inl (mem_xZeroAll.1 h0).le,
        by simpa [xZeroAll_ne_xPosYPos] using hval.symm⟩
    · rw [snocStackCell_single_two, mem_snocSector] at hp1
      obtain ⟨h0, hgt, -⟩ := hp1
      have h0' : p 0 = 0 := mem_xZeroAll.1 h0
      have h2' : 0 < p 2 := by simpa [xZeroAll_ne_xPosYPos] using hgt 0 (by decide)
      rcases hp2 with ⟨_, hz⟩ | ⟨h0'', _, _⟩ <;> linarith
  · refine ⟨disjoint_left.2 fun p hp1 hp2 ↦ ?_, fun p hp ↦ ?_, disjoint_left.2 fun p hp1 hp2 ↦ ?_⟩
    · rw [snocStackCell_single_zero, mem_snocSector] at hp1
      obtain ⟨hxy, -, hlt⟩ := hp1
      have h1' : p 1 < 0 := (mem_xPosYNeg.1 hxy).2
      have h2' : p 2 < 0 := by simpa [xPosYNeg_ne_xPosYPos] using hlt 0 le_rfl
      rcases hp2 with ⟨_, hz⟩ | ⟨_, h1'', _⟩ <;> linarith
    · rw [snocStackCell_single_one, mem_snocSection] at hp
      obtain ⟨hxy, hval⟩ := hp
      exact Or.inl ⟨Or.inr (mem_xPosYNeg.1 hxy).2.le,
        by simpa [xPosYNeg_ne_xPosYPos] using hval.symm⟩
    · rw [snocStackCell_single_two, mem_snocSector] at hp1
      obtain ⟨hxy, hgt, -⟩ := hp1
      have h1' : p 1 < 0 := (mem_xPosYNeg.1 hxy).2
      have h2' : 0 < p 2 := by simpa [xPosYNeg_ne_xPosYPos] using hgt 0 (by decide)
      rcases hp2 with ⟨_, hz⟩ | ⟨_, h1'', _⟩ <;> linarith
  · refine ⟨disjoint_left.2 fun p hp1 hp2 ↦ ?_, fun p hp ↦ ?_, disjoint_left.2 fun p hp1 hp2 ↦ ?_⟩
    · rw [snocStackCell_single_zero, mem_snocSector] at hp1
      obtain ⟨hxy, -, hlt⟩ := hp1
      have h1' : p 1 = 0 := (mem_xPosYZero.1 hxy).2
      have h2' : p 2 < 0 := by simpa [xPosYZero_ne_xPosYPos] using hlt 0 le_rfl
      rcases hp2 with ⟨_, hz⟩ | ⟨_, h1'', _⟩ <;> linarith
    · rw [snocStackCell_single_one, mem_snocSection] at hp
      obtain ⟨hxy, hval⟩ := hp
      exact Or.inl ⟨Or.inr (mem_xPosYZero.1 hxy).2.le,
        by simpa [xPosYZero_ne_xPosYPos] using hval.symm⟩
    · rw [snocStackCell_single_two, mem_snocSector] at hp1
      obtain ⟨hxy, hgt, -⟩ := hp1
      have h1' : p 1 = 0 := (mem_xPosYZero.1 hxy).2
      have h2' : 0 < p 2 := by simpa [xPosYZero_ne_xPosYPos] using hgt 0 (by decide)
      rcases hp2 with ⟨_, hz⟩ | ⟨_, h1'', _⟩ <;> linarith
  · refine ⟨disjoint_left.2 fun p hp1 hp2 ↦ ?_, fun p hp ↦ ?_, disjoint_left.2 fun p hp1 hp2 ↦ ?_⟩
    · rw [snocStackCell_single_zero, mem_snocSector] at hp1
      obtain ⟨hxy, -, hlt⟩ := hp1
      have h0' : 0 < p 0 := (mem_xPosYPos.1 hxy).1
      have h1' : 0 < p 1 := (mem_xPosYPos.1 hxy).2
      have h2' : p 2 < -max (p 0) 0 / 2 := by simpa [trousersRoof, Fin.init] using hlt 0 le_rfl
      rw [max_eq_left h0'.le] at h2'
      rcases hp2 with ⟨h0'' | h1'', _⟩ | ⟨_, _, hz⟩ <;> linarith
    · rw [snocStackCell_single_one, mem_snocSection] at hp
      obtain ⟨hxy, hval⟩ := hp
      have h0' : 0 < p 0 := (mem_xPosYPos.1 hxy).1
      have h1' : 0 < p 1 := (mem_xPosYPos.1 hxy).2
      have h2' : -max (p 0) 0 / 2 = p 2 := by simpa [trousersRoof, Fin.init] using hval
      rw [max_eq_left h0'.le] at h2'
      exact Or.inr ⟨h0', h1', by linarith⟩
    · rw [snocStackCell_single_two, mem_snocSector] at hp1
      obtain ⟨hxy, hgt, -⟩ := hp1
      have h0' : 0 < p 0 := (mem_xPosYPos.1 hxy).1
      have h1' : 0 < p 1 := (mem_xPosYPos.1 hxy).2
      have h2' : -max (p 0) 0 / 2 < p 2 := by
        simpa [trousersRoof, Fin.init] using hgt 0 (by decide)
      rw [max_eq_left h0'.le] at h2'
      rcases hp2 with ⟨h0'' | h1'', _⟩ | ⟨_, _, hz⟩ <;> linarith

/-- **Second minimal CAD `𝒞'` adapted to `𝕋`** (15 cells, `main.tex:446–465`). -/
noncomputable def trousersCAD₂ : AdaptedCAD trousers where
  toCAD :=
    CAD.ofStacks trousersCAD₂_lvl2 (fun _ ↦ 1)
      (fun C _ p ↦ if C = xPosYPos then trousersRoof p else 0)
      (fun C hC ↦ by
        by_cases h : C = xPosYPos
        · subst h
          simpa using isSnocSemialgebraicStack_trousersRoof
            (trousersCAD₂_lvl2.isCAD.isSemialgebraic hC)
        · simpa [h] using isSnocSemialgebraicStack_const
            (trousersCAD₂_lvl2.isCAD.isSemialgebraic hC) (fun _ : Fin 1 ↦ 0)
            (fun a b hab ↦ absurd hab (by omega)))
  adapted := by
    rw [CAD.isAdapted_iff_subset_or_disjoint]
    intro E hE
    simp only [CAD.ofStacks_cells, mem_iUnion₂] at hE
    obtain ⟨C, hC, hEst⟩ := hE
    rw [← range_snocStackCell] at hEst
    obtain ⟨idx, rfl⟩ := hEst
    obtain ⟨hd0, hs1, hd2⟩ := trousersCAD₂_cell_rel hC
    fin_cases idx
    · exact Or.inr hd0
    · exact Or.inl hs1
    · exact Or.inr hd2

private theorem trousersCAD₂_toCAD_eq :
    trousersCAD₂.toCAD =
      CAD.ofStacks trousersCAD₂_lvl2 (fun _ ↦ 1)
        (fun C _ p ↦ if C = xPosYPos then trousersRoof p else 0)
        (fun C hC ↦ by
          by_cases h : C = xPosYPos
          · subst h
            simpa using isSnocSemialgebraicStack_trousersRoof
              (trousersCAD₂_lvl2.isCAD.isSemialgebraic hC)
          · simpa [h] using isSnocSemialgebraicStack_const
              (trousersCAD₂_lvl2.isCAD.isSemialgebraic hC) (fun _ : Fin 1 ↦ 0)
              (fun a b hab ↦ absurd hab (by omega))) :=
  rfl

private theorem trousersCAD₂_tree_eq :
    trousersCAD₂.tree =
      .node 1 ![.node 0 ![ftftTree], .node 0 ![ftftTree],
        .node 1 ![ftftTree, ftftTree, ftftTree]] := by
  have hproj : trousersCAD₂.toCAD.project = trousersCAD₂_lvl2 := by
    rw [trousersCAD₂_toCAD_eq, CAD.project_ofStacks]
  refine tree_eq_of_over_trousersCAD₂_lvl2 trousersCAD₂ hproj ftftTree fun C hC ↦ ?_
  rw [AdaptedCAD.subtreeFrom_succ, CAD.level_self]
  obtain ⟨hcnt, hcell⟩ := CAD.stackCount_and_cell_of_eq_ofStacks trousersCAD₂_toCAD_eq hC
  obtain ⟨hd0, hs1, hd2⟩ := trousersCAD₂_cell_rel hC
  refine CADTree.node_eq_of_eq hcnt fun j ↦ ?_
  rw [AdaptedCAD.subtreeFrom_zero]
  have hmem := trousersCAD₂.toCAD.stackCell_mem (by rw [hproj]; exact hC) j
  have hne := trousersCAD₂.toCAD.isCAD.nonempty_of_mem hmem
  have h012 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
  rcases h012 with hj | hj | hj
  · have hjc : j.cast (by omega) = (0 : Fin 3) := Fin.ext hj
    have hnot : ¬ (trousersCAD₂.toCAD.stackCell C j ⊆ trousers) := fun hsub ↦ by
      obtain ⟨p, hp⟩ := hne
      exact disjoint_left.1 hd0 (hjc ▸ hcell j ▸ hp) (hsub hp)
    rw [hjc]; simpa [ftftTree, decide_eq_false_iff_not] using hnot
  · have hjc : j.cast (by omega) = (1 : Fin 3) := Fin.ext hj
    have hsub : trousersCAD₂.toCAD.stackCell C j ⊆ trousers := by
      rw [hcell j, hjc]; exact hs1
    rw [hjc]; simpa [ftftTree, decide_eq_true_eq] using hsub
  · have hjc : j.cast (by omega) = (2 : Fin 3) := Fin.ext hj
    have hnot : ¬ (trousersCAD₂.toCAD.stackCell C j ⊆ trousers) := fun hsub ↦ by
      obtain ⟨p, hp⟩ := hne
      exact disjoint_left.1 hd2 (hjc ▸ hcell j ▸ hp) (hsub hp)
    rw [hjc]; simpa [ftftTree, decide_eq_false_iff_not] using hnot

/-- **Example `\ref{ex:trousers2}` (Part 2, `main.tex:669`)**: `Red(Tree(𝒞')) = {[3, 2]}`. -/
theorem isTreeRedRule_trousersCAD₂_iff (A : List ℕ) :
    IsTreeRedRule trousersCAD₂.tree A ↔ A = [3, 2] := by
  rw [trousersCAD₂_tree_eq]
  exact isTreeRedRule_trousers2_shape (not_isTreeRedRule_depth1 (Or.inl (by decide))) A

/-- **Example `\ref{ex:trousers2}` (Part 2, `main.tex:674`)**: the unique CAD tree reduction rule
`Ψ₃₂` of `trousersCAD₂` does NOT lift to a CAD reduction rule. -/
theorem not_exists_cadRedRule_trousersCAD₂ :
    ¬ ∃ 𝒟 : AdaptedCAD trousers, CADRedRule trousersCAD₂ [3, 2] 𝒟 := by
  rintro ⟨𝒟, hrule⟩
  have hmem := merged_section_mem_of_cadRedRule_trousers2 trousersCAD₂_tree_eq hrule
  rw [sUnion_trousers2_sections_eq _ _ trousersCAD₂_toCAD_eq] at hmem
  let E_pos : Set (Fin 3 → ℝ) := trousers ∩ {p | 0 < p 0}
  have hEq :
      snocSection xPosYNeg
          (fun (_ : Fin 1) p ↦ if xPosYNeg = xPosYPos then trousersRoof p else 0) 0 ∪
        snocSection xPosYZero
          (fun (_ : Fin 1) p ↦ if xPosYZero = xPosYPos then trousersRoof p else 0) 0 ∪
        snocSection xPosYPos
          (fun (_ : Fin 1) p ↦ if xPosYPos = xPosYPos then trousersRoof p else 0) 0 =
      E_pos := by
    ext p
    simp only [mem_union, E_pos, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ((hp | hp) | hp)
      · exact ⟨(trousersCAD₂_cell_rel
          (mem_trousersCAD₂_lvl2_cells.2 (Or.inr (Or.inr (Or.inl rfl))))).2.1
          (snocStackCell_single_one _ _ ▸ hp), (mem_xPosYNeg.1 (mem_snocSection.1 hp).1).1⟩
      · exact ⟨(trousersCAD₂_cell_rel
          (mem_trousersCAD₂_lvl2_cells.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2.1
          (snocStackCell_single_one _ _ ▸ hp), (mem_xPosYZero.1 (mem_snocSection.1 hp).1).1⟩
      · exact ⟨(trousersCAD₂_cell_rel
          (mem_trousersCAD₂_lvl2_cells.2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).2.1
          (by simpa [snocStackCell_single_one] using hp),
          (mem_xPosYPos.1 (mem_snocSection.1 hp).1).1⟩
    · rintro ⟨hp, hp0⟩
      rcases lt_trichotomy (p 1) 0 with h1 | h1 | h1
      · left; left
        rw [mem_snocSection]; refine ⟨mem_xPosYNeg.2 ⟨hp0, h1⟩, ?_⟩
        simp only [xPosYNeg_ne_xPosYPos, ↓reduceIte]
        rcases hp with ⟨_, hz⟩ | ⟨_, h1', _⟩
        · exact hz.symm
        · linarith
      · left; right
        rw [mem_snocSection]; refine ⟨mem_xPosYZero.2 ⟨hp0, h1⟩, ?_⟩
        simp only [xPosYZero_ne_xPosYPos, ↓reduceIte]
        rcases hp with ⟨_, hz⟩ | ⟨_, h1', _⟩
        · exact hz.symm
        · linarith
      · right
        rw [mem_snocSection]; refine ⟨mem_xPosYPos.2 ⟨hp0, h1⟩, ?_⟩
        simp only [↓reduceIte, trousersRoof]
        change -max (p 0) 0 / 2 = p 2
        rw [max_eq_left hp0.le]
        rcases hp with ⟨h0 | h1', _⟩ | ⟨_, _, hz⟩ <;> linarith
  rw [hEq] at hmem
  have himg : Fin.init '' E_pos = {q : Fin 2 → ℝ | 0 < q 0} := by
    ext q
    simp only [mem_image, E_pos, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨p, ⟨_, h0⟩, rfl⟩; exact h0
    · intro h0
      by_cases h1 : 0 < q 1
      · exact ⟨Fin.snoc q (-q 0 / 2), ⟨Or.inr ⟨by simpa using h0,
          by simpa [snoc2_one] using h1, by simp [snoc2_two]⟩,
          by simpa using h0⟩, by simp⟩
      · exact ⟨Fin.snoc q 0, ⟨Or.inl ⟨Or.inr (by simpa [snoc2_one] using not_lt.1 h1),
          by simp [snoc2_two]⟩, by simpa using h0⟩, by simp⟩
  have hfib : ∀ q ∈ Fin.init '' E_pos, ∃! z : ℝ, Fin.snoc q z ∈ E_pos := by
    intro q hq
    rw [himg] at hq
    have h0 : 0 < q 0 := hq
    by_cases h1 : 0 < q 1
    · refine ⟨-q 0 / 2, ⟨Or.inr ⟨by simpa using h0,
        by simpa [snoc2_one] using h1, by simp [snoc2_two]⟩,
        by simpa using h0⟩, fun z ⟨hz, _⟩ ↦ ?_⟩
      rcases hz with ⟨h0' | h1', _⟩ | ⟨_, _, hz'⟩
      · simp at h0'; linarith
      · simp [snoc2_one] at h1'; linarith
      · simpa [snoc2_two] using hz'
    · refine ⟨0, ⟨Or.inl ⟨Or.inr (by simpa [snoc2_one] using not_lt.1 h1),
        by simp [snoc2_two]⟩, by simpa using h0⟩, fun z ⟨hz, _⟩ ↦ ?_⟩
      rcases hz with ⟨_, hz'⟩ | ⟨_, h1', _⟩
      · simpa [snoc2_two] using hz'
      · rw [snoc2_one] at h1'; exact absurd h1' h1
  let x₀ : Fin 2 → ℝ := ![1, 0]
  let u : ℕ → Fin 2 → ℝ := fun k ↦ ![1, 1 / ((k : ℝ) + 1)]
  have hu_lim : Tendsto u atTop (𝓝 x₀) := by
    rw [tendsto_pi_nhds]
    intro i; fin_cases i
    · simp [u, x₀]
    · simpa [u, x₀] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hx₀ : x₀ ∈ Fin.init '' E_pos := by rw [himg]; simp [x₀]
  have hu_mem : ∀ k, u k ∈ Fin.init '' E_pos := fun k ↦ by rw [himg]; simp [u]
  have hz₀ : Fin.snoc x₀ 0 ∈ E_pos :=
    ⟨Or.inl ⟨Or.inr (by simp [snoc2_one, x₀]), by simp [snoc2_two]⟩, by simp [x₀]⟩
  have hw_mem : ∀ k : ℕ, Fin.snoc (u k) (-1 / 2) ∈ E_pos := fun k ↦
    ⟨Or.inr ⟨by simp [u],
      by rw [snoc2_one]; simp only [u, Matrix.cons_val_one, Matrix.cons_val_zero]; positivity,
      by simp [snoc2_two, u]⟩, by simp [u]⟩
  have hw_not : ¬ Tendsto (fun _ : ℕ ↦ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
    intro h
    have heq : (-1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
    norm_num at heq
  exact not_mem_cells_of_discontinuous_graph hmem hfib hx₀ hz₀ hu_mem hu_lim hw_mem hw_not

/-- `trousersCAD₂` is minimal in `CAD(𝕋)`. -/
theorem isMinimalCAD_trousersCAD₂ : IsMinimalCAD trousersCAD₂ := by
  rw [isMinimalCAD_iff_normal]
  rintro ⟨𝒟, hred⟩
  obtain ⟨A, hrule⟩ := cadRed_iff.1 hred
  have hA : A = [3, 2] := (isTreeRedRule_trousersCAD₂_iff A).1 (cadRedRule_iff.1 hrule).1
  subst hA
  exact not_exists_cadRedRule_trousersCAD₂ ⟨𝒟, hrule⟩

/-- **Example `\ref{ex:trousers2}`**: Algorithm `Minimal(𝒞', 𝕋)` returns `𝒞'`. -/
theorem minimalAlgo_trousersCAD₂ : minimalAlgo trousersCAD₂ = trousersCAD₂ :=
  minimalAlgo_eq_self_of_isMinimal isMinimalCAD_trousersCAD₂

/-- The two minimal CADs `trousersCAD₁` and `trousersCAD₂` adapted to `𝕋` are distinct. -/
theorem trousersCAD₁_ne_trousersCAD₂ : trousersCAD₁ ≠ trousersCAD₂ := by
  intro h
  have htree : trousersCAD₁.tree = trousersCAD₂.tree := congrArg AdaptedCAD.tree h
  rw [trousersCAD₁_tree_eq, trousersCAD₂_tree_eq] at htree
  cases htree

/-- **Proposition `\ref{ex:trousers1}`** (`main.tex:434`): there is no minimum CAD adapted to the
Trousers `𝕋`. -/
theorem not_exists_minimumCAD_trousers :
    ¬ ∃ ℳ : AdaptedCAD trousers, IsMinimumCAD ℳ := by
  rw [← existsUnique_minimalCAD_iff_exists_minimumCAD]
  rintro ⟨ℳ, _, huniq⟩
  exact trousersCAD₁_ne_trousersCAD₂
    ((huniq trousersCAD₁ isMinimalCAD_trousersCAD₁).trans
      (huniq trousersCAD₂ isMinimalCAD_trousersCAD₂).symm)

/-- **Non-confluence of the Trousers (`main.tex:692–701`)**: the reduction system `CADRed trousers`
is not confluent. -/
theorem not_confluent_cadRed_trousers : ¬ Relation.Confluent (CADRed trousers) := by
  rw [← exists_minimumCAD_iff_confluent isSemialgebraic_trousers]
  exact not_exists_minimumCAD_trousers

/-- Explicit non-confluence witness (`main.tex:692–701`): there exists a common finer CAD
`𝒞bar ∈ CAD(𝕋)` reducing to both `trousersCAD₁` and `trousersCAD₂`, with no common reduct. -/
theorem exists_nonconfluent_peak_trousers :
    ∃ 𝒞bar : AdaptedCAD trousers,
      Relation.ReflTransGen (CADRed trousers) 𝒞bar trousersCAD₁ ∧
      Relation.ReflTransGen (CADRed trousers) 𝒞bar trousersCAD₂ ∧
      ¬ Relation.Join (Relation.ReflTransGen (CADRed trousers)) trousersCAD₁ trousersCAD₂ := by
  obtain ⟨𝒞bar, h1, h2⟩ := exists_common_refinement trousersCAD₁ trousersCAD₂
  refine ⟨𝒞bar, reflTransGen_cadRed_iff_le.2 h1, reflTransGen_cadRed_iff_le.2 h2, ?_⟩
  rintro ⟨𝒟, h𝒟1, h𝒟2⟩
  have heq1 : 𝒟 = trousersCAD₁ :=
    (isMinimalCAD_iff.1 isMinimalCAD_trousersCAD₁) 𝒟 (reflTransGen_cadRed_iff_le.1 h𝒟1)
  have heq2 : 𝒟 = trousersCAD₂ :=
    (isMinimalCAD_iff.1 isMinimalCAD_trousersCAD₂) 𝒟 (reflTransGen_cadRed_iff_le.1 h𝒟2)
  exact trousersCAD₁_ne_trousersCAD₂ (heq1.symm.trans heq2)

/-! ### Higher-dimensional Trousers `𝕋_n` for `n ≥ 3` (Corollary, `main.tex:476`) -/

/-- **Corollary (`main.tex:476`)**: the `n`-dimensional Trousers `𝕋_n ⊆ ℝⁿ` for `n ≥ 3`,
defined as the cylinder over `𝕋 ⊆ ℝ³`. -/
def trousersN (n : ℕ) (hn : 3 ≤ n) : Set (Fin n → ℝ) :=
  projFirst 3 hn ⁻¹' trousers

/-- `trousersN n hn` is semialgebraic for all `n ≥ 3`. -/
theorem isSemialgebraic_trousersN (n : ℕ) (hn : 3 ≤ n) :
    TauCeti.IsSemialgebraic (trousersN n hn) :=
  isSemialgebraic_preimage_projFirst hn isSemialgebraic_trousers

/-- Trivial one-coordinate cylinder lift of a CAD `𝒞` of `ℝᵐ` to `ℝᵐ⁺¹` (0 sections above every
base cell, matching `𝒟_k = {D × ℝ | D ∈ 𝒟_{k-1}}` at `main.tex:486`). -/
noncomputable def CAD.trivialCylinder {m : ℕ} (𝒞 : CAD m) : CAD (m + 1) :=
  CAD.ofStacks 𝒞 (fun _ ↦ 0) (fun _ ↦ Fin.elim0)
    (fun _ hC ↦ isSnocSemialgebraicStack_empty (𝒞.isCAD.isSemialgebraic hC))

/-- The cells of `𝒞.trivialCylinder` are `{Fin.init ⁻¹' C | C ∈ 𝒞.cells}`. -/
theorem CAD.trivialCylinder_cells {m : ℕ} (𝒞 : CAD m) :
    𝒞.trivialCylinder.cells = (fun C ↦ Fin.init ⁻¹' C) '' 𝒞.cells := by
  ext E
  simp only [CAD.trivialCylinder, CAD.ofStacks_cells, mem_iUnion₂, mem_image,
    mem_snocStackCells]
  constructor
  · rintro ⟨C, hC, (⟨i, _⟩ | ⟨j, rfl⟩)⟩
    · exact Fin.elim0 i
    · refine ⟨C, hC, ?_⟩
      ext y; simp only [mem_snocSector, mem_preimage]
      exact ⟨fun h ↦ ⟨h, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩, fun ⟨h, _, _⟩ ↦ h⟩
  · rintro ⟨C, hC, rfl⟩
    refine ⟨C, hC, Or.inr ⟨0, ?_⟩⟩
    ext y; simp only [mem_snocSector, mem_preimage]
    exact ⟨fun ⟨h, _, _⟩ ↦ h, fun h ↦ ⟨h, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩

/-- Lifting an adapted CAD of `S ⊆ ℝᵐ` to a CAD adapted to `Fin.init ⁻¹' S ⊆ ℝᵐ⁺¹`. -/
noncomputable def AdaptedCAD.trivialCylinder {m : ℕ} {S : Set (Fin m → ℝ)} (𝒞 : AdaptedCAD S) :
    AdaptedCAD (Fin.init ⁻¹' S) where
  toCAD := 𝒞.toCAD.trivialCylinder
  adapted := by
    rw [CAD.isAdapted_iff_subset_or_disjoint, CAD.trivialCylinder_cells]
    rintro _ ⟨C, hC, rfl⟩
    rcases (CAD.isAdapted_iff_subset_or_disjoint.1 𝒞.adapted) C hC with hsub | hdisj
    · exact Or.inl (preimage_mono hsub)
    · exact Or.inr (hdisj.preimage Fin.init)

/-- Trivial cylinder lifting preserves minimality of adapted CADs (`main.tex:487`). -/
theorem isMinimalCAD_trivialCylinder {m : ℕ} {S : Set (Fin m → ℝ)} {𝒞 : AdaptedCAD S}
    (hmin : IsMinimalCAD 𝒞) : IsMinimalCAD 𝒞.trivialCylinder := by
  rw [isMinimalCAD_iff] at hmin ⊢
  intro 𝒟 h𝒟le
  have hproj_le : 𝒟.toCAD.project ≤ 𝒞.toCAD := by
    have h := CAD.project_mono h𝒟le
    rwa [show 𝒞.trivialCylinder.toCAD.project = 𝒞.toCAD from CAD.project_ofStacks _ _ _ _] at h
  have hproj_adap : 𝒟.toCAD.project.IsAdapted S := by
    rw [CAD.isAdapted_iff_subset_or_disjoint]
    intro D hD
    have hE_mem := 𝒟.toCAD.stackCell_mem hD 0
    have hE_init := 𝒟.toCAD.image_init_stackCell hD 0
    rcases (CAD.isAdapted_iff_subset_or_disjoint.1 𝒟.adapted) _ hE_mem with hsub | hdisj
    · left
      intro x hx
      rw [← hE_init] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact hsub hy
    · right
      rw [disjoint_left]
      intro x hxD hxS
      rw [← hE_init] at hxD
      rcases hxD with ⟨y, hy, rfl⟩
      exact disjoint_left.1 hdisj hy hxS
  have hproj_eq : 𝒟.toCAD.project = 𝒞.toCAD :=
    congrArg AdaptedCAD.toCAD (hmin ⟨𝒟.toCAD.project, hproj_adap⟩ hproj_le)
  apply le_antisymm h𝒟le
  rw [AdaptedCAD.le_iff, CAD.le_iff_forall_exists_subset]
  intro E hE
  have hC : Fin.init '' E ∈ 𝒞.toCAD.cells := by
    rw [← hproj_eq, CAD.project_cells]; exact mem_image_of_mem _ hE
  refine ⟨Fin.init ⁻¹' (Fin.init '' E), ?_, fun y hy ↦ mem_image_of_mem _ hy⟩
  rw [show 𝒞.trivialCylinder.toCAD = 𝒞.toCAD.trivialCylinder from rfl, CAD.trivialCylinder_cells]
  exact mem_image_of_mem _ hC

/-- Cylinder lifting preserves non-existence of a minimum adapted CAD when two distinct minimal
CADs exist. -/
theorem not_exists_minimumCAD_preimage_projFirst {m : ℕ} {S : Set (Fin m → ℝ)}
    (h1 : ∃ 𝒞₁ 𝒞₂ : AdaptedCAD S, IsMinimalCAD 𝒞₁ ∧ IsMinimalCAD 𝒞₂ ∧ 𝒞₁ ≠ 𝒞₂)
    (n : ℕ) (hmn : m ≤ n) :
    ¬ ∃ ℳ : AdaptedCAD (projFirst m hmn ⁻¹' S), IsMinimumCAD ℳ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := Nat.exists_eq_add_of_le hmn
  suffices ∀ d : ℕ, ∃ 𝒞₁ 𝒞₂ : AdaptedCAD (projFirst m (Nat.le_add_right m d) ⁻¹' S),
      IsMinimalCAD 𝒞₁ ∧ IsMinimalCAD 𝒞₂ ∧ 𝒞₁ ≠ 𝒞₂ by
    rw [← existsUnique_minimalCAD_iff_exists_minimumCAD]
    rintro ⟨ℳ, _, huniq⟩
    obtain ⟨𝒞₁, 𝒞₂, hmin1, hmin2, hne⟩ := this k
    exact hne ((huniq 𝒞₁ hmin1).trans (huniq 𝒞₂ hmin2).symm)
  intro d
  induction d with
  | zero =>
    have heq : projFirst m (Nat.le_add_right m 0) ⁻¹' S = S := by
      ext x; simp [projFirst_self]
    rw [heq]
    exact h1
  | succ d ihd =>
    obtain ⟨𝒞₁, 𝒞₂, hmin1, hmin2, hne⟩ := ihd
    have heq : projFirst m (Nat.le_add_right m (d + 1)) ⁻¹' S =
        Fin.init ⁻¹' (projFirst m (Nat.le_add_right m d) ⁻¹' S) := by
      ext x; simp [projFirst_init]
    rw [heq]
    refine ⟨𝒞₁.trivialCylinder, 𝒞₂.trivialCylinder,
      isMinimalCAD_trivialCylinder hmin1, isMinimalCAD_trivialCylinder hmin2, ?_⟩
    intro hEq
    apply hne
    have hp := congrArg (fun 𝒞 ↦ 𝒞.toCAD.project) hEq
    have hp1 : 𝒞₁.trivialCylinder.toCAD.project = 𝒞₁.toCAD := CAD.project_ofStacks _ _ _ _
    have hp2 : 𝒞₂.trivialCylinder.toCAD.project = 𝒞₂.toCAD := CAD.project_ofStacks _ _ _ _
    rw [hp1, hp2] at hp
    exact AdaptedCAD.ext hp

/-- **Corollary (`main.tex:476`)**: for every `n ≥ 3`, the `n`-dimensional Trousers `𝕋_n ⊆ ℝⁿ`
admits no minimum adapted CAD. -/
theorem not_exists_minimumCAD_trousersN (n : ℕ) (hn : 3 ≤ n) :
    ¬ ∃ ℳ : AdaptedCAD (trousersN n hn), IsMinimumCAD ℳ :=
  not_exists_minimumCAD_preimage_projFirst
    ⟨trousersCAD₁, trousersCAD₂, isMinimalCAD_trousersCAD₁, isMinimalCAD_trousersCAD₂,
      trousersCAD₁_ne_trousersCAD₂⟩ n hn

end Papers.arxiv_2411_13218
