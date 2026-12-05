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
import Papers.arxiv_2411_13218.Trousers
import Papers.arxiv_2411_13218.Minimal
import Papers.arxiv_2411_13218.Restrict
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Closed Unbounded Example `𝒰` Admitting No Minimum Adapted CAD

This module formalizes the closed unbounded semialgebraic example `𝒰 ⊆ ℝ³` (Example,
`main.tex:495–503`) of *On Minimal and Minimum Cylindrical Algebraic Decompositions*
(`arXiv:2411.13218`):

```
𝒰 = {(x, y, z) ∈ ℝ³ | (x ≤ 0 ∨ y ≤ 0) ∧ z ≤ 0}
  ∪ {(x, y, z) ∈ ℝ³ | x ≥ 0 ∧ y ≥ 0 ∧ x + y z ≤ 0 ∧ z ≤ 0}
```

## Main definitions

* `Papers.arxiv_2411_13218.closedTrousers`: the closed unbounded semialgebraic set `𝒰 ⊆ ℝ³`.
* `Papers.arxiv_2411_13218.closedTrousersCAD₁`, `closedTrousersCAD₂`: the two distinct minimal
  CADs adapted to `𝒰` obtained from the Trousers CADs by replacing `-x / 2` with `-x / y`.

## Main results

* `Papers.arxiv_2411_13218.isSemialgebraic_closedTrousers`, `isClosed_closedTrousers`,
  `not_isBounded_closedTrousers`: `𝒰` is closed, unbounded, and semialgebraic.
* `Papers.arxiv_2411_13218.isMinimalCAD_closedTrousersCAD₁`,
  `isMinimalCAD_closedTrousersCAD₂`, `closedTrousersCAD₁_ne_closedTrousersCAD₂`: both CADs are
  minimal and distinct.
* `Papers.arxiv_2411_13218.not_exists_minimumCAD_closedTrousers`: `𝒰` admits no minimum
  adapted CAD.
* `Papers.arxiv_2411_13218.not_exists_minimumCAD_closedTrousersN`: cylinder extension to `ℝⁿ`
  for all `n ≥ 3`.
-/

open Set Function Filter Topology

public section

namespace Papers.arxiv_2411_13218

/-- **Example (`main.tex:500`)**: the closed unbounded semialgebraic set `𝒰 ⊆ ℝ³`,
`𝒰 = {(x, y, z) | (x ≤ 0 ∨ y ≤ 0) ∧ z ≤ 0} ∪ {(x, y, z) | x ≥ 0 ∧ y ≥ 0 ∧ x + y z ≤ 0 ∧ z ≤ 0}`. -/
def closedTrousers : Set (Fin 3 → ℝ) :=
  {p | ((p 0 ≤ 0 ∨ p 1 ≤ 0) ∧ p 2 ≤ 0) ∨
    (0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 * p 2 ≤ 0 ∧ p 2 ≤ 0)}

/-- `𝒰` is semialgebraic. -/
theorem isSemialgebraic_closedTrousers : TauCeti.IsSemialgebraic closedTrousers := by
  have heq : closedTrousers =
      (({p : Fin 3 → ℝ | p 0 ≤ 0} ∪ {p | p 1 ≤ 0}) ∩ {p | p 2 ≤ 0}) ∪
      ({p | 0 ≤ p 0} ∩ {p | 0 ≤ p 1} ∩
        {p | MvPolynomial.eval p (MvPolynomial.X 0 + MvPolynomial.X 1 * MvPolynomial.X 2) ≤
          MvPolynomial.eval p 0} ∩
        {p | p 2 ≤ 0}) := by
    ext p
    simp only [closedTrousers, mem_ofPred_eq, mem_union, mem_inter_iff, map_add, map_mul,
      MvPolynomial.eval_X, map_zero, and_assoc]
  rw [heq]
  exact (((isSemialgebraic_coord_le 0 0).union (isSemialgebraic_coord_le 1 0)).inter
      (isSemialgebraic_coord_le 2 0)).union
    ((((isSemialgebraic_coord_ge 0 0).inter (isSemialgebraic_coord_ge 1 0)).inter
      (TauCeti.isSemialgebraic_eval_le _ _)).inter (isSemialgebraic_coord_le 2 0))

/-- `𝒰` is a closed subset of `ℝ³`. -/
theorem isClosed_closedTrousers : IsClosed closedTrousers := by
  have heq : closedTrousers =
      (({p : Fin 3 → ℝ | p 0 ≤ 0} ∪ {p | p 1 ≤ 0}) ∩ {p | p 2 ≤ 0}) ∪
      ({p | 0 ≤ p 0} ∩ {p | 0 ≤ p 1} ∩ {p | p 0 + p 1 * p 2 ≤ 0} ∩ {p | p 2 ≤ 0}) := by
    ext p
    simp only [closedTrousers, mem_ofPred_eq, mem_union, mem_inter_iff, and_assoc]
  rw [heq]
  refine ((isClosed_le (continuous_apply 0) continuous_const).union
      (isClosed_le (continuous_apply 1) continuous_const)).inter
      (isClosed_le (continuous_apply 2) continuous_const) |>.union ?_
  refine (((isClosed_le continuous_const (continuous_apply 0)).inter
      (isClosed_le continuous_const (continuous_apply 1))).inter
      (isClosed_le ((continuous_apply 0).add ((continuous_apply 1).mul (continuous_apply 2)))
        continuous_const)).inter
      (isClosed_le (continuous_apply 2) continuous_const)

/-- `𝒰` is unbounded in `ℝ³`. -/
theorem not_isBounded_closedTrousers : ¬ Bornology.IsBounded closedTrousers := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 3 → ℝ)]
  rintro ⟨R, hR⟩
  let x : Fin 3 → ℝ := ![-(max R 0 + 1), 0, 0]
  have hx : x ∈ closedTrousers :=
    Or.inl ⟨Or.inl (by simp only [x, Matrix.cons_val_zero]; linarith [le_max_right R 0]),
      by simp [x]⟩
  have hdist : dist x 0 ≤ R := Metric.mem_closedBall.1 (hR hx)
  rw [dist_zero_right] at hdist
  have h0 : ‖x 0‖ ≤ ‖x‖ := norm_le_pi_norm x 0
  have hval : ‖x 0‖ = max R 0 + 1 := by
    simp only [x, Matrix.cons_val_zero, Real.norm_eq_abs, abs_neg]
    exact abs_of_pos (by linarith [le_max_right R 0])
  linarith [le_max_left R 0]

/-- Depth-1 tree `(true, true, false)` shared by every level-3 cylinder of `closedTrousersCAD₁`
and `closedTrousersCAD₂`. -/
def ttftTree : CADTree 1 :=
  .node 1 ![.leaf true, .leaf true, .leaf false]

private noncomputable def closedRoof {C : Set (Fin 2 → ℝ)} (p : C) : ℝ :=
  -max (p.1 0) 0 / p.1 1

private theorem continuous_closedRoof {C : Set (Fin 2 → ℝ)} (hCpos : ∀ q ∈ C, 0 < q 1) :
    Continuous (@closedRoof C) := by
  unfold closedRoof
  exact ((((continuous_apply 0).comp continuous_subtype_val).max continuous_const).neg).div
    ((continuous_apply 1).comp continuous_subtype_val) (fun p ↦ ne_of_gt (hCpos p.1 p.2))

private theorem isSnocSemialgebraicStack_closedRoof {C : Set (Fin 2 → ℝ)}
    (hC : TauCeti.IsSemialgebraic C) (hCpos : ∀ q ∈ C, 0 < q 1) :
    IsSnocSemialgebraicStack C (fun _ : Fin 1 ↦ @closedRoof C) := by
  let P : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.X 0 + MvPolynomial.X 1 * MvPolynomial.X 2
  have hP : ∀ p : Fin 3 → ℝ, MvPolynomial.eval p P = p 0 + p 1 * p 2 := fun p ↦ by simp [P]
  refine isSnocSemialgebraicStack_single closedRoof (continuous_closedRoof hCpos) ?_ ?_ ?_
  · have heq : snocSection C (fun _ : Fin 1 ↦ @closedRoof C) 0 =
        Fin.init ⁻¹' C ∩
          (({p : Fin 3 → ℝ | p 0 ≤ 0} ∩ {p | p 2 = 0}) ∪
            ({p : Fin 3 → ℝ | 0 < p 0} ∩ {p | MvPolynomial.eval p P = 0})) := by
      ext p
      simp only [mem_snocSection, mem_inter_iff, mem_preimage, mem_union, mem_ofPred_eq, hP,
        closedRoof]
      change (∃ _ : Fin.init p ∈ C, -max (p 0) 0 / p 1 = p 2) ↔ _
      constructor
      · rintro ⟨hpC, hval⟩
        have h1 : 0 < p 1 := hCpos _ hpC
        refine ⟨hpC, ?_⟩
        by_cases h0 : p 0 ≤ 0
        · left; refine ⟨h0, ?_⟩; rw [max_eq_right h0] at hval; simp at hval; exact hval.symm
        · right; have hgt : 0 < p 0 := not_le.1 h0
          rw [max_eq_left hgt.le] at hval
          have hm : -p 0 = p 2 * p 1 := (div_eq_iff (ne_of_gt h1)).1 hval
          exact ⟨hgt, by linarith⟩
      · rintro ⟨hpC, ⟨h0, h2⟩ | ⟨h0, h2⟩⟩
        · refine ⟨hpC, ?_⟩; rw [max_eq_right h0]; simp [h2]
        · have h1 : 0 < p 1 := hCpos _ hpC
          refine ⟨hpC, ?_⟩; rw [max_eq_left h0.le, div_eq_iff (ne_of_gt h1)]; linarith
    rw [heq]
    exact (isSemialgebraic_preimage_init hC).inter
      (((isSemialgebraic_coord_le 0 0).inter (isSemialgebraic_coord_eq 2 0)).union
        ((isSemialgebraic_coord_gt 0 0).inter (TauCeti.isSemialgebraic_eval_eq_zero P)))
  · have heq : snocSector C (fun _ : Fin 1 ↦ @closedRoof C) 0 =
        Fin.init ⁻¹' C ∩
          (({p : Fin 3 → ℝ | p 0 ≤ 0} ∩ {p | p 2 < 0}) ∪
            ({p : Fin 3 → ℝ | 0 < p 0} ∩ {p | MvPolynomial.eval p P < 0})) := by
      ext p
      simp only [mem_snocSector, mem_inter_iff, mem_preimage, mem_union, mem_ofPred_eq, hP,
        closedRoof]
      constructor
      · rintro ⟨hpC, -, h2⟩
        have h1 : 0 < p 1 := hCpos _ hpC
        have hlt : p 2 < -max (p 0) 0 / p 1 := by simpa [Fin.init] using h2 0 le_rfl
        refine ⟨hpC, ?_⟩
        by_cases h0 : p 0 ≤ 0
        · left; rw [max_eq_right h0, neg_zero, zero_div] at hlt; exact ⟨h0, hlt⟩
        · right; have hgt : 0 < p 0 := not_le.1 h0
          rw [max_eq_left hgt.le, lt_div_iff₀ h1] at hlt
          exact ⟨hgt, by linarith⟩
      · rintro ⟨hpC, hcond⟩
        have h1 : 0 < p 1 := hCpos _ hpC
        refine ⟨hpC, fun i hi ↦ absurd hi (by rw [Fin.lt_def]; simp), fun i _ ↦ ?_⟩
        have hi0 : i = 0 := Fin.eq_zero i; subst hi0
        change p 2 < -max (p 0) 0 / p 1
        rcases hcond with ⟨h0, h2⟩ | ⟨h0, h2⟩
        · rw [max_eq_right h0]; simpa using h2
        · rw [max_eq_left h0.le, lt_div_iff₀ h1]; linarith
    rw [heq]
    exact (isSemialgebraic_preimage_init hC).inter
      (((isSemialgebraic_coord_le 0 0).inter (isSemialgebraic_coord_lt 2 0)).union
        ((isSemialgebraic_coord_gt 0 0).inter (TauCeti.isSemialgebraic_eval_neg P)))
  · have heq : snocSector C (fun _ : Fin 1 ↦ @closedRoof C) 1 =
        Fin.init ⁻¹' C ∩
          (({p : Fin 3 → ℝ | p 0 ≤ 0} ∩ {p | 0 < p 2}) ∪
            ({p : Fin 3 → ℝ | 0 < p 0} ∩ {p | 0 < MvPolynomial.eval p P})) := by
      ext p
      simp only [mem_snocSector, mem_inter_iff, mem_preimage, mem_union, mem_ofPred_eq, hP,
        closedRoof]
      constructor
      · rintro ⟨hpC, h1', -⟩
        have h1 : 0 < p 1 := hCpos _ hpC
        have hgt : -max (p 0) 0 / p 1 < p 2 := by simpa [Fin.init] using h1' 0 (by decide)
        refine ⟨hpC, ?_⟩
        by_cases h0 : p 0 ≤ 0
        · left; rw [max_eq_right h0, neg_zero, zero_div] at hgt; exact ⟨h0, hgt⟩
        · right; have hgt0 : 0 < p 0 := not_le.1 h0
          rw [max_eq_left hgt0.le, div_lt_iff₀ h1] at hgt
          exact ⟨hgt0, by linarith⟩
      · rintro ⟨hpC, hcond⟩
        have h1 : 0 < p 1 := hCpos _ hpC
        refine ⟨hpC, fun i _ ↦ ?_, fun i hi ↦ ?_⟩
        · have hi0 : i = 0 := Fin.eq_zero i; subst hi0
          change -max (p 0) 0 / p 1 < p 2
          rcases hcond with ⟨h0, h2⟩ | ⟨h0, h2⟩
          · rw [max_eq_right h0]; simpa using h2
          · rw [max_eq_left h0.le, div_lt_iff₀ h1]; linarith
        · exfalso; have hi0 : i = 0 := Fin.eq_zero i; subst hi0; rw [Fin.le_def] at hi; simp at hi
    rw [heq]
    exact (isSemialgebraic_preimage_init hC).inter
      (((isSemialgebraic_coord_le 0 0).inter (isSemialgebraic_coord_gt 2 0)).union
        ((isSemialgebraic_coord_gt 0 0).inter (TauCeti.isSemialgebraic_eval_pos P)))

private theorem closedRoof_cell_rel {C : Set (Fin 2 → ℝ)} (hCpos : ∀ q ∈ C, 0 < q 1) :
    let θ : Fin 1 → C → ℝ := fun _ ↦ closedRoof
    snocStackCell C θ 0 ⊆ closedTrousers ∧
    snocStackCell C θ 1 ⊆ closedTrousers ∧
    Disjoint (snocStackCell C θ 2) closedTrousers := by
  dsimp only
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, disjoint_left.2 fun p hp1 hp2 ↦ ?_⟩
  · rw [snocStackCell_single_zero, mem_snocSector] at hp
    obtain ⟨hpC, -, hlt⟩ := hp
    have h1 : 0 < p 1 := hCpos _ hpC
    have h2 : p 2 < -max (p 0) 0 / p 1 := by simpa [closedRoof, Fin.init] using hlt 0 le_rfl
    by_cases h0 : p 0 ≤ 0
    · rw [max_eq_right h0] at h2; simp at h2; exact Or.inl ⟨Or.inl h0, h2.le⟩
    · have hgt : 0 < p 0 := not_le.1 h0
      rw [max_eq_left hgt.le, lt_div_iff₀ h1] at h2
      have hz : p 2 ≤ 0 := by nlinarith
      exact Or.inr ⟨hgt.le, h1.le, by linarith, hz⟩
  · rw [snocStackCell_single_one, mem_snocSection] at hp
    obtain ⟨hpC, hval⟩ := hp
    have h1 : 0 < p 1 := hCpos _ hpC
    have h2 : -max (p 0) 0 / p 1 = p 2 := by simpa [closedRoof, Fin.init] using hval
    by_cases h0 : p 0 ≤ 0
    · rw [max_eq_right h0] at h2; simp at h2; exact Or.inl ⟨Or.inl h0, by linarith⟩
    · have hgt : 0 < p 0 := not_le.1 h0
      rw [max_eq_left hgt.le, div_eq_iff (ne_of_gt h1)] at h2
      have hz : p 2 ≤ 0 := by nlinarith
      exact Or.inr ⟨hgt.le, h1.le, by linarith, hz⟩
  · rw [snocStackCell_single_two, mem_snocSector] at hp1
    obtain ⟨hpC, hgt, -⟩ := hp1
    have h1 : 0 < p 1 := hCpos _ hpC
    have h2 : -max (p 0) 0 / p 1 < p 2 := by simpa [closedRoof, Fin.init] using hgt 0 (by decide)
    rcases hp2 with ⟨h0 | h1', hz⟩ | ⟨h0, _, hxy, hz⟩
    · rw [max_eq_right h0] at h2; simp at h2; linarith
    · linarith
    · rw [max_eq_left h0, div_lt_iff₀ h1] at h2; linarith

private theorem closedZero_cell_rel {C : Set (Fin 2 → ℝ)} (hCle : ∀ q ∈ C, q 0 ≤ 0 ∨ q 1 ≤ 0) :
    let θ : Fin 1 → C → ℝ := fun _ _ ↦ 0
    snocStackCell C θ 0 ⊆ closedTrousers ∧
    snocStackCell C θ 1 ⊆ closedTrousers ∧
    Disjoint (snocStackCell C θ 2) closedTrousers := by
  dsimp only
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, disjoint_left.2 fun p hp1 hp2 ↦ ?_⟩
  · rw [snocStackCell_single_zero, mem_snocSector] at hp
    obtain ⟨hpC, -, hlt⟩ := hp
    have h2 : p 2 < 0 := by simpa using hlt 0 le_rfl
    exact Or.inl ⟨hCle _ hpC, h2.le⟩
  · rw [snocStackCell_single_one, mem_snocSection] at hp
    obtain ⟨hpC, hval⟩ := hp
    have h2 : p 2 = 0 := by simpa using hval.symm
    exact Or.inl ⟨hCle _ hpC, h2.le⟩
  · rw [snocStackCell_single_two, mem_snocSector] at hp1
    obtain ⟨-, hgt, -⟩ := hp1
    have h2 : 0 < p 2 := by simpa using hgt 0 (by decide)
    rcases hp2 with ⟨_, hz⟩ | ⟨_, _, _, hz⟩ <;> linarith

/-! ### First minimal CAD `closedTrousersCAD₁` (9 cells) -/

private theorem closedTrousersCAD₁_cell_rel {C : Set (Fin 2 → ℝ)}
    (hC : C ∈ trousersCAD₁_lvl2.cells) :
    let θ : Fin 1 → C → ℝ := fun _ p ↦ if C = yPos then closedRoof p else 0
    snocStackCell C θ 0 ⊆ closedTrousers ∧
    snocStackCell C θ 1 ⊆ closedTrousers ∧
    Disjoint (snocStackCell C θ 2) closedTrousers := by
  dsimp only
  rcases mem_trousersCAD₁_lvl2_cells.1 hC with rfl | rfl | rfl
  · simpa [yNeg_ne_yPos] using
      closedZero_cell_rel (C := yNeg) (fun q hq ↦ Or.inr (mem_yNeg.1 hq).le)
  · simpa [yZero_ne_yPos] using
      closedZero_cell_rel (C := yZero) (fun q hq ↦ Or.inr (mem_yZero.1 hq).le)
  · simpa using closedRoof_cell_rel (C := yPos) (fun q hq ↦ mem_yPos.1 hq)

/-- **First minimal CAD adapted to `𝒰`** (9 cells, `main.tex:503`). -/
noncomputable def closedTrousersCAD₁ : AdaptedCAD closedTrousers where
  toCAD :=
    CAD.ofStacks trousersCAD₁_lvl2 (fun _ ↦ 1)
      (fun C _ p ↦ if C = yPos then closedRoof p else 0)
      (fun C hC ↦ by
        by_cases h : C = yPos
        · subst h
          simpa using isSnocSemialgebraicStack_closedRoof
            (trousersCAD₁_lvl2.isCAD.isSemialgebraic hC) (fun q hq ↦ mem_yPos.1 hq)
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
    obtain ⟨hs0, hs1, hd2⟩ := closedTrousersCAD₁_cell_rel hC
    fin_cases idx
    · exact Or.inl hs0
    · exact Or.inl hs1
    · exact Or.inr hd2

private theorem closedTrousersCAD₁_toCAD_eq :
    closedTrousersCAD₁.toCAD =
      CAD.ofStacks trousersCAD₁_lvl2 (fun _ ↦ 1)
        (fun C _ p ↦ if C = yPos then closedRoof p else 0)
        (fun C hC ↦ by
          by_cases h : C = yPos
          · subst h
            simpa using isSnocSemialgebraicStack_closedRoof
              (trousersCAD₁_lvl2.isCAD.isSemialgebraic hC) (fun q hq ↦ mem_yPos.1 hq)
          · simpa [h] using isSnocSemialgebraicStack_const
              (trousersCAD₁_lvl2.isCAD.isSemialgebraic hC) (fun _ : Fin 1 ↦ 0)
              (fun a b hab ↦ absurd hab (by omega))) :=
  rfl

private theorem closedTrousersCAD₁_tree_eq :
    closedTrousersCAD₁.tree = .node 0 ![.node 1 ![ttftTree, ttftTree, ttftTree]] := by
  have hproj : closedTrousersCAD₁.toCAD.project = trousersCAD₁_lvl2 := by
    rw [closedTrousersCAD₁_toCAD_eq, CAD.project_ofStacks]
  refine tree_eq_of_over_trousersCAD₁_lvl2 closedTrousersCAD₁ hproj ttftTree fun C hC ↦ ?_
  rw [AdaptedCAD.subtreeFrom_succ, CAD.level_self]
  obtain ⟨hcnt, hcell⟩ := CAD.stackCount_and_cell_of_eq_ofStacks closedTrousersCAD₁_toCAD_eq hC
  obtain ⟨hs0, hs1, hd2⟩ := closedTrousersCAD₁_cell_rel hC
  refine CADTree.node_eq_of_eq hcnt fun j ↦ ?_
  rw [AdaptedCAD.subtreeFrom_zero]
  have hmem := closedTrousersCAD₁.toCAD.stackCell_mem (by rw [hproj]; exact hC) j
  have hne := closedTrousersCAD₁.toCAD.isCAD.nonempty_of_mem hmem
  have h012 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
  rcases h012 with hj | hj | hj
  · have hjc : j.cast (by omega) = (0 : Fin 3) := Fin.ext hj
    have hs : closedTrousersCAD₁.toCAD.stackCell C j ⊆ closedTrousers := by
      rw [hcell j, hjc]; exact hs0
    rw [hjc]; simpa [ttftTree, decide_eq_true_eq] using hs
  · have hjc : j.cast (by omega) = (1 : Fin 3) := Fin.ext hj
    have hs : closedTrousersCAD₁.toCAD.stackCell C j ⊆ closedTrousers := by
      rw [hcell j, hjc]; exact hs1
    rw [hjc]; simpa [ttftTree, decide_eq_true_eq] using hs
  · have hjc : j.cast (by omega) = (2 : Fin 3) := Fin.ext hj
    have hnot : ¬ (closedTrousersCAD₁.toCAD.stackCell C j ⊆ closedTrousers) := fun hsub ↦ by
      obtain ⟨p, hp⟩ := hne
      exact disjoint_left.1 hd2 (hjc ▸ hcell j ▸ hp) (hsub hp)
    rw [hjc]; simpa [ttftTree, decide_eq_false_iff_not] using hnot

private theorem not_tendsto_neg_nat_succ_zero :
    ¬ Tendsto (fun k : ℕ ↦ -((k : ℝ) + 1)) atTop (𝓝 0) := by
  intro h
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h 1 zero_lt_one
  have hdist := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)] at hdist
  have hge : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  linarith

/-- `closedTrousersCAD₁` is minimal in `CAD(𝒰)`. -/
theorem isMinimalCAD_closedTrousersCAD₁ : IsMinimalCAD closedTrousersCAD₁ := by
  rw [isMinimalCAD_iff_normal]
  rintro ⟨𝒟, hred⟩
  obtain ⟨A, hrule⟩ := cadRed_iff.1 hred
  have hA : A = [1, 2] := by
    have hr := (cadRedRule_iff.1 hrule).1
    rw [closedTrousersCAD₁_tree_eq] at hr
    exact (isTreeRedRule_trousers1_shape
      (not_isTreeRedRule_depth1 (Or.inr (by decide))) A).1 hr
  subst hA
  have hmem := merged_section_mem_of_cadRedRule_trousers1 closedTrousersCAD₁_tree_eq hrule
  rw [sUnion_trousers1_sections_eq _ _ closedTrousersCAD₁_toCAD_eq] at hmem
  let E := ⋃ C ∈ trousersCAD₁_lvl2.cells,
    snocSection C (fun (_ : Fin 1) p ↦ if C = yPos then closedRoof p else 0) 0
  have hmemE : ∀ p : Fin 3 → ℝ,
      p ∈ E ↔ p 2 = if 0 < p 0 ∧ 0 < p 1 then -p 0 / p 1 else 0 := by
    intro p
    simp only [E, mem_iUnion₂]
    constructor
    · rintro ⟨C, hC, hp⟩
      rcases mem_trousersCAD₁_lvl2_cells.1 hC with rfl | rfl | rfl
      · rw [mem_snocSection] at hp
        have h1 : p 1 < 0 := mem_yNeg.1 hp.1
        have hval : p 2 = 0 := by simpa [yNeg_ne_yPos] using hp.2.symm
        have hnot : ¬ (0 < p 0 ∧ 0 < p 1) := fun h ↦ by linarith [h.2]
        simp [hnot, hval]
      · rw [mem_snocSection] at hp
        have h1 : p 1 = 0 := mem_yZero.1 hp.1
        have hval : p 2 = 0 := by simpa [yZero_ne_yPos] using hp.2.symm
        have hnot : ¬ (0 < p 0 ∧ 0 < p 1) := fun h ↦ by linarith [h.2]
        simp [hnot, hval]
      · rw [mem_snocSection] at hp
        have h1 : 0 < p 1 := mem_yPos.1 hp.1
        have hval : -max (p 0) 0 / p 1 = p 2 := by simpa [closedRoof, Fin.init] using hp.2
        by_cases h0 : 0 < p 0
        · rw [max_eq_left h0.le] at hval; simp [h0, h1, hval.symm]
        · have hle : p 0 ≤ 0 := not_lt.1 h0
          rw [max_eq_right hle] at hval; simp [h0, hval.symm]
    · intro hp
      rcases lt_trichotomy (p 1) 0 with h1 | h1 | h1
      · refine ⟨yNeg, mem_trousersCAD₁_lvl2_cells.2 (Or.inl rfl), ?_⟩
        rw [mem_snocSection]; refine ⟨mem_yNeg.2 h1, ?_⟩
        have hnot : ¬ (0 < p 0 ∧ 0 < p 1) := fun h ↦ by linarith [h.2]
        simp only [hnot, ↓reduceIte] at hp
        simp only [yNeg_ne_yPos, ↓reduceIte]
        exact hp.symm
      · refine ⟨yZero, mem_trousersCAD₁_lvl2_cells.2 (Or.inr (Or.inl rfl)), ?_⟩
        rw [mem_snocSection]; refine ⟨mem_yZero.2 h1, ?_⟩
        have hnot : ¬ (0 < p 0 ∧ 0 < p 1) := fun h ↦ by linarith [h.2]
        simp only [hnot, ↓reduceIte] at hp
        simp only [yZero_ne_yPos, ↓reduceIte]
        exact hp.symm
      · refine ⟨yPos, mem_trousersCAD₁_lvl2_cells.2 (Or.inr (Or.inr rfl)), ?_⟩
        rw [mem_snocSection]; refine ⟨mem_yPos.2 h1, ?_⟩
        simp only [↓reduceIte, closedRoof]
        change -max (p 0) 0 / p 1 = p 2
        by_cases h0 : 0 < p 0
        · rw [max_eq_left h0.le]; simp [h0, h1] at hp; exact hp.symm
        · rw [max_eq_right (not_lt.1 h0)]; simp [h0] at hp; simpa using hp.symm
  have himg : Fin.init '' E = univ := eq_univ_of_forall fun q ↦
    ⟨Fin.snoc q (if 0 < q 0 ∧ 0 < q 1 then -q 0 / q 1 else 0),
      (hmemE _).2 (by rw [snoc2_two, snoc2_zero, snoc2_one]), by simp⟩
  have hfib : ∀ q ∈ Fin.init '' E, ∃! z : ℝ, Fin.snoc q z ∈ E := fun q _ ↦
    ⟨if 0 < q 0 ∧ 0 < q 1 then -q 0 / q 1 else 0,
      (hmemE _).2 (by rw [snoc2_two, snoc2_zero, snoc2_one]),
      fun z hz ↦ by
        have h := (hmemE _).1 hz
        rwa [snoc2_two, snoc2_zero, snoc2_one] at h⟩
  let x₀ : Fin 2 → ℝ := ![1, 0]
  let u : ℕ → Fin 2 → ℝ := fun k ↦ ![1, 1 / ((k : ℝ) + 1)]
  have hu_lim : Tendsto u atTop (𝓝 x₀) := by
    rw [tendsto_pi_nhds]
    intro i; fin_cases i
    · simp [u, x₀]
    · simpa [u, x₀] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hz₀ : Fin.snoc x₀ 0 ∈ E :=
    (hmemE _).2 (by rw [snoc2_two, snoc2_zero, snoc2_one]; simp [x₀])
  have hw_mem : ∀ k : ℕ, Fin.snoc (u k) (-((k : ℝ) + 1)) ∈ E := fun k ↦ by
    refine (hmemE _).2 ?_
    rw [snoc2_two, snoc2_zero, snoc2_one]
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    simp [u, hpos]
  exact not_mem_cells_of_discontinuous_graph hmem hfib (himg ▸ mem_univ x₀) hz₀
    (fun k ↦ himg ▸ mem_univ (u k)) hu_lim hw_mem not_tendsto_neg_nat_succ_zero

/-! ### Second minimal CAD `closedTrousersCAD₂` (15 cells) -/

private theorem closedTrousersCAD₂_cell_rel {C : Set (Fin 2 → ℝ)}
    (hC : C ∈ trousersCAD₂_lvl2.cells) :
    let θ : Fin 1 → C → ℝ := fun _ p ↦ if C = xPosYPos then closedRoof p else 0
    snocStackCell C θ 0 ⊆ closedTrousers ∧
    snocStackCell C θ 1 ⊆ closedTrousers ∧
    Disjoint (snocStackCell C θ 2) closedTrousers := by
  dsimp only
  rcases mem_trousersCAD₂_lvl2_cells.1 hC with rfl | rfl | rfl | rfl | rfl
  · simpa [xNegAll_ne_xPosYPos] using
      closedZero_cell_rel (C := xNegAll) (fun q hq ↦ Or.inl (mem_xNegAll.1 hq).le)
  · simpa [xZeroAll_ne_xPosYPos] using
      closedZero_cell_rel (C := xZeroAll) (fun q hq ↦ Or.inl (mem_xZeroAll.1 hq).le)
  · simpa [xPosYNeg_ne_xPosYPos] using
      closedZero_cell_rel (C := xPosYNeg) (fun q hq ↦ Or.inr (mem_xPosYNeg.1 hq).2.le)
  · simpa [xPosYZero_ne_xPosYPos] using
      closedZero_cell_rel (C := xPosYZero) (fun q hq ↦ Or.inr (mem_xPosYZero.1 hq).2.le)
  · simpa using closedRoof_cell_rel (C := xPosYPos) (fun q hq ↦ (mem_xPosYPos.1 hq).2)

/-- **Second minimal CAD adapted to `𝒰`** (15 cells, `main.tex:503`). -/
noncomputable def closedTrousersCAD₂ : AdaptedCAD closedTrousers where
  toCAD :=
    CAD.ofStacks trousersCAD₂_lvl2 (fun _ ↦ 1)
      (fun C _ p ↦ if C = xPosYPos then closedRoof p else 0)
      (fun C hC ↦ by
        by_cases h : C = xPosYPos
        · subst h
          simpa using isSnocSemialgebraicStack_closedRoof
            (trousersCAD₂_lvl2.isCAD.isSemialgebraic hC) (fun q hq ↦ (mem_xPosYPos.1 hq).2)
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
    obtain ⟨hs0, hs1, hd2⟩ := closedTrousersCAD₂_cell_rel hC
    fin_cases idx
    · exact Or.inl hs0
    · exact Or.inl hs1
    · exact Or.inr hd2

private theorem closedTrousersCAD₂_toCAD_eq :
    closedTrousersCAD₂.toCAD =
      CAD.ofStacks trousersCAD₂_lvl2 (fun _ ↦ 1)
        (fun C _ p ↦ if C = xPosYPos then closedRoof p else 0)
        (fun C hC ↦ by
          by_cases h : C = xPosYPos
          · subst h
            simpa using isSnocSemialgebraicStack_closedRoof
              (trousersCAD₂_lvl2.isCAD.isSemialgebraic hC) (fun q hq ↦ (mem_xPosYPos.1 hq).2)
          · simpa [h] using isSnocSemialgebraicStack_const
              (trousersCAD₂_lvl2.isCAD.isSemialgebraic hC) (fun _ : Fin 1 ↦ 0)
              (fun a b hab ↦ absurd hab (by omega))) :=
  rfl

private theorem closedTrousersCAD₂_tree_eq :
    closedTrousersCAD₂.tree =
      .node 1 ![.node 0 ![ttftTree], .node 0 ![ttftTree],
        .node 1 ![ttftTree, ttftTree, ttftTree]] := by
  have hproj : closedTrousersCAD₂.toCAD.project = trousersCAD₂_lvl2 := by
    rw [closedTrousersCAD₂_toCAD_eq, CAD.project_ofStacks]
  refine tree_eq_of_over_trousersCAD₂_lvl2 closedTrousersCAD₂ hproj ttftTree fun C hC ↦ ?_
  rw [AdaptedCAD.subtreeFrom_succ, CAD.level_self]
  obtain ⟨hcnt, hcell⟩ := CAD.stackCount_and_cell_of_eq_ofStacks closedTrousersCAD₂_toCAD_eq hC
  obtain ⟨hs0, hs1, hd2⟩ := closedTrousersCAD₂_cell_rel hC
  refine CADTree.node_eq_of_eq hcnt fun j ↦ ?_
  rw [AdaptedCAD.subtreeFrom_zero]
  have hmem := closedTrousersCAD₂.toCAD.stackCell_mem (by rw [hproj]; exact hC) j
  have hne := closedTrousersCAD₂.toCAD.isCAD.nonempty_of_mem hmem
  have h012 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
  rcases h012 with hj | hj | hj
  · have hjc : j.cast (by omega) = (0 : Fin 3) := Fin.ext hj
    have hs : closedTrousersCAD₂.toCAD.stackCell C j ⊆ closedTrousers := by
      rw [hcell j, hjc]; exact hs0
    rw [hjc]; simpa [ttftTree, decide_eq_true_eq] using hs
  · have hjc : j.cast (by omega) = (1 : Fin 3) := Fin.ext hj
    have hs : closedTrousersCAD₂.toCAD.stackCell C j ⊆ closedTrousers := by
      rw [hcell j, hjc]; exact hs1
    rw [hjc]; simpa [ttftTree, decide_eq_true_eq] using hs
  · have hjc : j.cast (by omega) = (2 : Fin 3) := Fin.ext hj
    have hnot : ¬ (closedTrousersCAD₂.toCAD.stackCell C j ⊆ closedTrousers) := fun hsub ↦ by
      obtain ⟨p, hp⟩ := hne
      exact disjoint_left.1 hd2 (hjc ▸ hcell j ▸ hp) (hsub hp)
    rw [hjc]; simpa [ttftTree, decide_eq_false_iff_not] using hnot

/-- `closedTrousersCAD₂` is minimal in `CAD(𝒰)`. -/
theorem isMinimalCAD_closedTrousersCAD₂ : IsMinimalCAD closedTrousersCAD₂ := by
  rw [isMinimalCAD_iff_normal]
  rintro ⟨𝒟, hred⟩
  obtain ⟨A, hrule⟩ := cadRed_iff.1 hred
  have hA : A = [3, 2] := by
    have hr := (cadRedRule_iff.1 hrule).1
    rw [closedTrousersCAD₂_tree_eq] at hr
    exact (isTreeRedRule_trousers2_shape
      (not_isTreeRedRule_depth1 (Or.inr (by decide))) A).1 hr
  subst hA
  have hmem := merged_section_mem_of_cadRedRule_trousers2 closedTrousersCAD₂_tree_eq hrule
  rw [sUnion_trousers2_sections_eq _ _ closedTrousersCAD₂_toCAD_eq] at hmem
  let E :=
    snocSection xPosYNeg
        (fun (_ : Fin 1) p ↦ if xPosYNeg = xPosYPos then closedRoof p else 0) 0 ∪
      snocSection xPosYZero
        (fun (_ : Fin 1) p ↦ if xPosYZero = xPosYPos then closedRoof p else 0) 0 ∪
      snocSection xPosYPos
        (fun (_ : Fin 1) p ↦ if xPosYPos = xPosYPos then closedRoof p else 0) 0
  have hmemE : ∀ p : Fin 3 → ℝ,
      p ∈ E ↔ 0 < p 0 ∧ p 2 = if 0 < p 1 then -p 0 / p 1 else 0 := by
    intro p
    simp only [E, mem_union]
    constructor
    · rintro ((hp | hp) | hp)
      · rw [mem_snocSection] at hp
        have h0 : 0 < p 0 := (mem_xPosYNeg.1 hp.1).1
        have h1 : p 1 < 0 := (mem_xPosYNeg.1 hp.1).2
        have hval : p 2 = 0 := by simpa [xPosYNeg_ne_xPosYPos] using hp.2.symm
        have hnot : ¬ (0 < p 1) := by linarith
        exact ⟨h0, by simp [hnot, hval]⟩
      · rw [mem_snocSection] at hp
        have h0 : 0 < p 0 := (mem_xPosYZero.1 hp.1).1
        have h1 : p 1 = 0 := (mem_xPosYZero.1 hp.1).2
        have hval : p 2 = 0 := by simpa [xPosYZero_ne_xPosYPos] using hp.2.symm
        have hnot : ¬ (0 < p 1) := by linarith
        exact ⟨h0, by simp [hnot, hval]⟩
      · rw [mem_snocSection] at hp
        have h0 : 0 < p 0 := (mem_xPosYPos.1 hp.1).1
        have h1 : 0 < p 1 := (mem_xPosYPos.1 hp.1).2
        have hval : -max (p 0) 0 / p 1 = p 2 := by simpa [closedRoof, Fin.init] using hp.2
        rw [max_eq_left h0.le] at hval
        exact ⟨h0, by simp [h1, hval.symm]⟩
    · rintro ⟨h0, hp⟩
      rcases lt_trichotomy (p 1) 0 with h1 | h1 | h1
      · left; left; rw [mem_snocSection]; refine ⟨mem_xPosYNeg.2 ⟨h0, h1⟩, ?_⟩
        have hnot : ¬ (0 < p 1) := by linarith
        simp only [hnot, ↓reduceIte] at hp
        simp only [xPosYNeg_ne_xPosYPos, ↓reduceIte]
        exact hp.symm
      · left; right; rw [mem_snocSection]; refine ⟨mem_xPosYZero.2 ⟨h0, h1⟩, ?_⟩
        have hnot : ¬ (0 < p 1) := by linarith
        simp only [hnot, ↓reduceIte] at hp
        simp only [xPosYZero_ne_xPosYPos, ↓reduceIte]
        exact hp.symm
      · right; rw [mem_snocSection]; refine ⟨mem_xPosYPos.2 ⟨h0, h1⟩, ?_⟩
        simp only [↓reduceIte, closedRoof]
        change -max (p 0) 0 / p 1 = p 2
        rw [max_eq_left h0.le]; simp [h1] at hp; exact hp.symm
  have himg : Fin.init '' E = {q : Fin 2 → ℝ | 0 < q 0} := by
    ext q
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ((hmemE p).1 hp).1
    · intro h0
      exact ⟨Fin.snoc q (if 0 < q 1 then -q 0 / q 1 else 0),
        (hmemE _).2 ⟨by simpa [snoc2_zero] using h0,
          by rw [snoc2_two, snoc2_zero, snoc2_one]⟩, by simp⟩
  have hfib : ∀ q ∈ Fin.init '' E, ∃! z : ℝ, Fin.snoc q z ∈ E := by
    intro q hq
    rw [himg] at hq
    refine ⟨if 0 < q 1 then -q 0 / q 1 else 0,
      (hmemE _).2 ⟨by simpa [snoc2_zero] using hq,
        by rw [snoc2_two, snoc2_zero, snoc2_one]⟩,
      fun z hz ↦ ?_⟩
    have h := ((hmemE _).1 hz).2
    rwa [snoc2_two, snoc2_zero, snoc2_one] at h
  let x₀ : Fin 2 → ℝ := ![1, 0]
  let u : ℕ → Fin 2 → ℝ := fun k ↦ ![1, 1 / ((k : ℝ) + 1)]
  have hu_lim : Tendsto u atTop (𝓝 x₀) := by
    rw [tendsto_pi_nhds]
    intro i; fin_cases i
    · simp [u, x₀]
    · simpa [u, x₀] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hx₀ : x₀ ∈ Fin.init '' E := by rw [himg]; simp [x₀]
  have hu_mem : ∀ k, u k ∈ Fin.init '' E := fun k ↦ by rw [himg]; simp [u]
  have hz₀ : Fin.snoc x₀ 0 ∈ E :=
    (hmemE _).2 ⟨by simp [x₀], by rw [snoc2_two, snoc2_zero, snoc2_one]; simp [x₀]⟩
  have hw_mem : ∀ k : ℕ, Fin.snoc (u k) (-((k : ℝ) + 1)) ∈ E := fun k ↦ by
    refine (hmemE _).2 ⟨by simp [u], ?_⟩
    rw [snoc2_two, snoc2_zero, snoc2_one]
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    simp [u, hpos]
  exact not_mem_cells_of_discontinuous_graph hmem hfib hx₀ hz₀ hu_mem hu_lim hw_mem
    not_tendsto_neg_nat_succ_zero

/-- The two minimal CADs `closedTrousersCAD₁` and `closedTrousersCAD₂` adapted to `𝒰` are
distinct. -/
theorem closedTrousersCAD₁_ne_closedTrousersCAD₂ :
    closedTrousersCAD₁ ≠ closedTrousersCAD₂ := by
  intro h
  have htree := congrArg AdaptedCAD.tree h
  rw [closedTrousersCAD₁_tree_eq, closedTrousersCAD₂_tree_eq] at htree
  cases htree

/-- **Example (`main.tex:495`, closed unbounded `𝒰`)**: the closed unbounded semialgebraic set
`𝒰 ⊆ ℝ³` admits no minimum adapted CAD. -/
theorem not_exists_minimumCAD_closedTrousers :
    ¬ ∃ ℳ : AdaptedCAD closedTrousers, IsMinimumCAD ℳ := by
  rw [← existsUnique_minimalCAD_iff_exists_minimumCAD]
  rintro ⟨ℳ, _, huniq⟩
  exact closedTrousersCAD₁_ne_closedTrousersCAD₂
    ((huniq closedTrousersCAD₁ isMinimalCAD_closedTrousersCAD₁).trans
      (huniq closedTrousersCAD₂ isMinimalCAD_closedTrousersCAD₂).symm)

/-- Higher-dimensional cylinder extension of the closed unbounded example `𝒰` (`main.tex:494`):
for every `n ≥ 3`, `projFirst 3 hn ⁻¹' closedTrousers` admits no minimum adapted CAD. -/
theorem not_exists_minimumCAD_closedTrousersN (n : ℕ) (hn : 3 ≤ n) :
    ¬ ∃ ℳ : AdaptedCAD (projFirst 3 hn ⁻¹' closedTrousers), IsMinimumCAD ℳ :=
  not_exists_minimumCAD_preimage_projFirst
    ⟨closedTrousersCAD₁, closedTrousersCAD₂, isMinimalCAD_closedTrousersCAD₁,
      isMinimalCAD_closedTrousersCAD₂, closedTrousersCAD₁_ne_closedTrousersCAD₂⟩ n hn

end Papers.arxiv_2411_13218
