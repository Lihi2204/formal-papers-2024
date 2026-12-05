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

public import Papers.arxiv_2411_13218.CutBase
import Papers.arxiv_2411_13218.Trousers
import Papers.arxiv_2411_13218.Minimal
import Papers.arxiv_2411_13218.Restrict
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Closed Bounded Example `ℬ` Admitting No Minimum Adapted CAD

This module formalizes the closed bounded semialgebraic example `ℬ ⊆ ℝ³` (Example,
`main.tex:495–503`) of *On Minimal and Minimum Cylindrical Algebraic Decompositions*
(`arXiv:2411.13218`):

```
ℬ = [-1, 1] × [-1, 1] × [0, 1]
  ∪ {(x, y, z) ∈ ℝ³ | y = 0, 0 ≤ x ≤ 1, 1 ≤ z ≤ x + 1}
```

## Main definitions

* `Papers.arxiv_2411_13218.boxHorn`: the closed bounded semialgebraic set `ℬ ⊆ ℝ³`.
* `Papers.arxiv_2411_13218.boxHornCAD₁`, `boxHornCAD₂`: two distinct minimal CADs adapted to
  `ℬ` (over `x ∈ {-1, 1}` and over `x ∈ {-1, 0, 1}`, respectively).

## Main results

* `Papers.arxiv_2411_13218.isSemialgebraic_boxHorn`, `isClosed_boxHorn`, `isBounded_boxHorn`:
  `ℬ` is closed, bounded, and semialgebraic.
* `Papers.arxiv_2411_13218.isMinimalCAD_boxHornCAD₁`, `isMinimalCAD_boxHornCAD₂`,
  `boxHornCAD₁_ne_boxHornCAD₂`: both CADs are minimal and distinct.
* `Papers.arxiv_2411_13218.not_exists_minimumCAD_boxHorn`: `ℬ` admits no minimum adapted CAD.
* `Papers.arxiv_2411_13218.not_exists_minimumCAD_boxHornN`: cylinder extension to `ℝⁿ` for
  all `n ≥ 3`.
-/

open Set Function Filter Topology

public section

namespace Papers.arxiv_2411_13218

/-- **Example (`main.tex:498`)**: the closed bounded semialgebraic set `ℬ ⊆ ℝ³`,
`ℬ = [-1, 1] × [-1, 1] × [0, 1] ∪ {(x, y, z) | y = 0 ∧ 0 ≤ x ≤ 1 ∧ 1 ≤ z ≤ x + 1}`. -/
def boxHorn : Set (Fin 3 → ℝ) :=
  {p | (-1 ≤ p 0 ∧ p 0 ≤ 1 ∧ -1 ≤ p 1 ∧ p 1 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1) ∨
    (p 1 = 0 ∧ 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 1 ≤ p 2 ∧ p 2 ≤ p 0 + 1)}

/-- `ℬ` is semialgebraic. -/
theorem isSemialgebraic_boxHorn : TauCeti.IsSemialgebraic boxHorn := by
  let P : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2 - MvPolynomial.X 0 - 1
  have hP : ∀ p : Fin 3 → ℝ, MvPolynomial.eval p P = p 2 - p 0 - 1 := fun p ↦ by simp [P]
  have heq : boxHorn =
      ({p : Fin 3 → ℝ | -1 ≤ p 0} ∩ {p | p 0 ≤ 1} ∩ {p | -1 ≤ p 1} ∩
        {p | p 1 ≤ 1} ∩ {p | 0 ≤ p 2} ∩ {p | p 2 ≤ 1}) ∪
      ({p | p 1 = 0} ∩ {p | 0 ≤ p 0} ∩ {p | p 0 ≤ 1} ∩ {p | 1 ≤ p 2} ∩
        {p | MvPolynomial.eval p P ≤ MvPolynomial.eval p 0}) := by
    ext p
    simp only [boxHorn, mem_ofPred_eq, mem_union, mem_inter_iff, hP, map_zero]
    constructor
    · rintro (⟨h0l, h0u, h1l, h1u, h2l, h2u⟩ | ⟨h1, h0l, h0u, h2l, h2u⟩)
      · exact Or.inl ⟨⟨⟨⟨⟨h0l, h0u⟩, h1l⟩, h1u⟩, h2l⟩, h2u⟩
      · exact Or.inr ⟨⟨⟨⟨h1, h0l⟩, h0u⟩, h2l⟩, by linarith⟩
    · rintro (⟨⟨⟨⟨⟨h0l, h0u⟩, h1l⟩, h1u⟩, h2l⟩, h2u⟩ | ⟨⟨⟨⟨h1, h0l⟩, h0u⟩, h2l⟩, h2u⟩)
      · exact Or.inl ⟨h0l, h0u, h1l, h1u, h2l, h2u⟩
      · exact Or.inr ⟨h1, h0l, h0u, h2l, by linarith⟩
  rw [heq]
  exact ((((((isSemialgebraic_coord_ge 0 (-1)).inter (isSemialgebraic_coord_le 0 1)).inter
      (isSemialgebraic_coord_ge 1 (-1))).inter (isSemialgebraic_coord_le 1 1)).inter
      (isSemialgebraic_coord_ge 2 0)).inter (isSemialgebraic_coord_le 2 1)).union
    (((((isSemialgebraic_coord_eq 1 0).inter (isSemialgebraic_coord_ge 0 0)).inter
      (isSemialgebraic_coord_le 0 1)).inter (isSemialgebraic_coord_ge 2 1)).inter
      (TauCeti.isSemialgebraic_eval_le P 0))

/-- `ℬ` is a closed subset of `ℝ³`. -/
theorem isClosed_boxHorn : IsClosed boxHorn := by
  have heq : boxHorn =
      ({p : Fin 3 → ℝ | -1 ≤ p 0} ∩ {p | p 0 ≤ 1} ∩ {p | -1 ≤ p 1} ∩
        {p | p 1 ≤ 1} ∩ {p | 0 ≤ p 2} ∩ {p | p 2 ≤ 1}) ∪
      ({p | p 1 = 0} ∩ {p | 0 ≤ p 0} ∩ {p | p 0 ≤ 1} ∩ {p | 1 ≤ p 2} ∩
        {p | p 2 ≤ p 0 + 1}) := by
    ext p
    simp only [boxHorn, mem_ofPred_eq, mem_union, mem_inter_iff, and_assoc]
  rw [heq]
  refine ((((((isClosed_le continuous_const (continuous_apply 0)).inter
      (isClosed_le (continuous_apply 0) continuous_const)).inter
      (isClosed_le continuous_const (continuous_apply 1))).inter
      (isClosed_le (continuous_apply 1) continuous_const)).inter
      (isClosed_le continuous_const (continuous_apply 2))).inter
      (isClosed_le (continuous_apply 2) continuous_const)).union ?_
  exact ((((isClosed_eq (continuous_apply 1) continuous_const).inter
      (isClosed_le continuous_const (continuous_apply 0))).inter
      (isClosed_le (continuous_apply 0) continuous_const)).inter
      (isClosed_le continuous_const (continuous_apply 2))).inter
      (isClosed_le (continuous_apply 2) ((continuous_apply 0).add continuous_const))

/-- `ℬ` is bounded in `ℝ³` (contained in the closed ball of radius `2` around `0`). -/
theorem isBounded_boxHorn : Bornology.IsBounded boxHorn := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 3 → ℝ)]
  refine ⟨2, fun p hp ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  rcases hp with ⟨h0l, h0u, h1l, h1u, h2l, h2u⟩ | ⟨h1, h0l, h0u, h2l, h2u⟩ <;> fin_cases i
  · exact ⟨by change -2 ≤ p 0; linarith, by change p 0 ≤ 2; linarith⟩
  · exact ⟨by change -2 ≤ p 1; linarith, by change p 1 ≤ 2; linarith⟩
  · exact ⟨by change -2 ≤ p 2; linarith, by change p 2 ≤ 2; linarith⟩
  · exact ⟨by change -2 ≤ p 0; linarith, by change p 0 ≤ 2; linarith⟩
  · exact ⟨by change -2 ≤ p 1; linarith, by change p 1 ≤ 2; linarith⟩
  · exact ⟨by change -2 ≤ p 2; linarith, by change p 2 ≤ 2; linarith⟩

/-! ### Shared level-2 and level-3 CAD constructions for `boxHornCAD₁` and `boxHornCAD₂` -/

private def boxSquare : Set (Fin 2 → ℝ) :=
  {q | -1 ≤ q 0 ∧ q 0 ≤ 1 ∧ -1 ≤ q 1 ∧ q 1 ≤ 1}

private noncomputable def hornRoof {D : Set (Fin 2 → ℝ)} (p : D) : ℝ :=
  1 + max (p.1 0) 0

private theorem hornStack_ok {D : Set (Fin 2 → ℝ)} (hD : TauCeti.IsSemialgebraic D) :
    IsSnocSemialgebraicStack D (![fun _ ↦ 0, hornRoof] : Fin 2 → D → ℝ) := by
  let P : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2 - MvPolynomial.X 0 - 1
  have hP : ∀ p : Fin 3 → ℝ, MvPolynomial.eval p P = p 2 - p 0 - 1 := fun p ↦ by simp [P]
  refine ⟨fun i ↦ ?_, fun x i j hij ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    · exact continuous_const
    · exact continuous_const.add
        (((continuous_apply 0).comp continuous_subtype_val).max continuous_const)
  · fin_cases i <;> fin_cases j <;> simp_all
    dsimp [hornRoof]; linarith [le_max_right (x.1 0) 0]
  · fin_cases i
    · change TauCeti.IsSemialgebraic (snocSection D (![fun _ ↦ 0, hornRoof] : Fin 2 → D → ℝ) 0)
      have heq : snocSection D (![fun _ ↦ 0, hornRoof] : Fin 2 → D → ℝ) 0 =
          Fin.init ⁻¹' D ∩ {p | p 2 = 0} := by
        ext p; simp [mem_snocSection, eq_comm]
      rw [heq]; exact (isSemialgebraic_preimage_init hD).inter (isSemialgebraic_coord_eq 2 0)
    · change TauCeti.IsSemialgebraic (snocSection D (![fun _ ↦ 0, hornRoof] : Fin 2 → D → ℝ) 1)
      have heq : snocSection D (![fun _ ↦ 0, hornRoof] : Fin 2 → D → ℝ) 1 =
          Fin.init ⁻¹' D ∩
            (({p : Fin 3 → ℝ | p 0 ≤ 0} ∩ {p | p 2 = 1}) ∪
              ({p : Fin 3 → ℝ | 0 < p 0} ∩ {p | MvPolynomial.eval p P = 0})) := by
        ext p
        simp only [mem_snocSection, mem_inter_iff, mem_preimage, mem_union, mem_ofPred_eq,
          Matrix.cons_val_one, hP]
        change (∃ _ : Fin.init p ∈ D, 1 + max (p 0) 0 = p 2) ↔ _
        constructor
        · rintro ⟨hpD, hval⟩
          refine ⟨hpD, ?_⟩
          by_cases h0 : p 0 ≤ 0
          · left; rw [max_eq_right h0] at hval; exact ⟨h0, by linarith⟩
          · right; have hgt : 0 < p 0 := not_le.1 h0
            rw [max_eq_left hgt.le] at hval; exact ⟨hgt, by linarith⟩
        · rintro ⟨hpD, ⟨h0, h2⟩ | ⟨h0, h2⟩⟩
          · refine ⟨hpD, ?_⟩; rw [max_eq_right h0]; linarith
          · refine ⟨hpD, ?_⟩; rw [max_eq_left h0.le]; linarith
      rw [heq]
      exact (isSemialgebraic_preimage_init hD).inter
        (((isSemialgebraic_coord_le 0 0).inter (isSemialgebraic_coord_eq 2 1)).union
          ((isSemialgebraic_coord_gt 0 0).inter (TauCeti.isSemialgebraic_eval_eq_zero P)))
  · fin_cases j
    · change TauCeti.IsSemialgebraic (snocSector D (![fun _ ↦ 0, hornRoof] : Fin 2 → D → ℝ) 0)
      have heq : snocSector D (![fun _ ↦ 0, hornRoof] : Fin 2 → D → ℝ) 0 =
          Fin.init ⁻¹' D ∩ {p | p 2 < 0} := by
        ext p; simp only [mem_snocSector, mem_inter_iff, mem_preimage, mem_ofPred_eq]
        constructor
        · rintro ⟨hpD, -, h2⟩; exact ⟨hpD, by simpa using h2 0 (by decide)⟩
        · rintro ⟨hpD, h2⟩
          refine ⟨hpD, fun i hi ↦ by exfalso; fin_cases i <;> simp at hi, fun i _ ↦ ?_⟩
          fin_cases i
          · simpa using h2
          · change p 2 < 1 + max (p 0) 0; linarith [le_max_right (p 0) 0]
      rw [heq]; exact (isSemialgebraic_preimage_init hD).inter (isSemialgebraic_coord_lt 2 0)
    · change TauCeti.IsSemialgebraic (snocSector D (![fun _ ↦ 0, hornRoof] : Fin 2 → D → ℝ) 1)
      have heq : snocSector D (![fun _ ↦ 0, hornRoof] : Fin 2 → D → ℝ) 1 =
          Fin.init ⁻¹' D ∩ {p | 0 < p 2} ∩
            (({p : Fin 3 → ℝ | p 0 ≤ 0} ∩ {p | p 2 < 1}) ∪
              ({p : Fin 3 → ℝ | 0 < p 0} ∩ {p | MvPolynomial.eval p P < 0})) := by
        ext p
        simp only [mem_snocSector, mem_inter_iff, mem_preimage, mem_union, mem_ofPred_eq, hP]
        constructor
        · rintro ⟨hpD, h1, h2⟩
          have hlo : 0 < p 2 := by simpa using h1 0 (by decide)
          have hhi : p 2 < 1 + max (p 0) 0 := by simpa [hornRoof, Fin.init] using h2 1 (by decide)
          refine ⟨⟨hpD, hlo⟩, ?_⟩
          by_cases h0 : p 0 ≤ 0
          · left; rw [max_eq_right h0] at hhi; exact ⟨h0, by linarith⟩
          · right; have hgt : 0 < p 0 := not_le.1 h0
            rw [max_eq_left hgt.le] at hhi; exact ⟨hgt, by linarith⟩
        · rintro ⟨⟨hpD, hlo⟩, hhi⟩
          have hlt : p 2 < 1 + max (p 0) 0 := by
            rcases hhi with ⟨h0, h2⟩ | ⟨h0, h2⟩
            · rw [max_eq_right h0]; linarith
            · rw [max_eq_left h0.le]; linarith
          refine ⟨hpD, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
          · fin_cases i
            · simpa using hlo
            · simp at hi
          · fin_cases i
            · simp at hi
            · simpa [hornRoof, Fin.init] using hlt
      rw [heq]
      exact ((isSemialgebraic_preimage_init hD).inter (isSemialgebraic_coord_gt 2 0)).inter
        (((isSemialgebraic_coord_le 0 0).inter (isSemialgebraic_coord_lt 2 1)).union
          ((isSemialgebraic_coord_gt 0 0).inter (TauCeti.isSemialgebraic_eval_neg P)))
    · change TauCeti.IsSemialgebraic (snocSector D (![fun _ ↦ 0, hornRoof] : Fin 2 → D → ℝ) 2)
      have heq : snocSector D (![fun _ ↦ 0, hornRoof] : Fin 2 → D → ℝ) 2 =
          Fin.init ⁻¹' D ∩
            (({p : Fin 3 → ℝ | p 0 ≤ 0} ∩ {p | 1 < p 2}) ∪
              ({p : Fin 3 → ℝ | 0 < p 0} ∩ {p | 0 < MvPolynomial.eval p P})) := by
        ext p
        simp only [mem_snocSector, mem_inter_iff, mem_preimage, mem_union, mem_ofPred_eq, hP]
        constructor
        · rintro ⟨hpD, h1, -⟩
          have hgt : 1 + max (p 0) 0 < p 2 := by simpa [hornRoof, Fin.init] using h1 1 (by decide)
          refine ⟨hpD, ?_⟩
          by_cases h0 : p 0 ≤ 0
          · left; rw [max_eq_right h0] at hgt; exact ⟨h0, by linarith⟩
          · right; have hgt0 : 0 < p 0 := not_le.1 h0
            rw [max_eq_left hgt0.le] at hgt; exact ⟨hgt0, by linarith⟩
        · rintro ⟨hpD, hgt⟩
          have hgt' : 1 + max (p 0) 0 < p 2 := by
            rcases hgt with ⟨h0, h2⟩ | ⟨h0, h2⟩
            · rw [max_eq_right h0]; linarith
            · rw [max_eq_left h0.le]; linarith
          refine ⟨hpD, fun i _ ↦ ?_, fun i hi ↦ by exfalso; fin_cases i <;> simp at hi⟩
          fin_cases i
          · change 0 < p 2; linarith [le_max_right (p 0) 0]
          · simpa [hornRoof, Fin.init] using hgt'
      rw [heq]
      exact (isSemialgebraic_preimage_init hD).inter
        (((isSemialgebraic_coord_le 0 0).inter (isSemialgebraic_coord_gt 2 1)).union
          ((isSemialgebraic_coord_gt 0 0).inter (TauCeti.isSemialgebraic_eval_pos P)))

private theorem strictMono_01 : StrictMono (![0, 1] : Fin 2 → ℝ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private def isSplit3 (splitZero : Bool) (C : Set (Fin 1 → ℝ)) : Prop :=
  (splitZero = true ∧ (C = xOpen01 ∨ C = xEq1)) ∨
    (splitZero = false ∧ (C = xOpenM11 ∨ C = xEq1))

private noncomputable def boxLvl2Count (splitZero : Bool) (C : Set (Fin 1 → ℝ)) : ℕ :=
  @ite _ (C = xLtM1 ∨ C = xGt1) (Classical.propDecidable _) 0
    (@ite _ (isSplit3 splitZero C) (Classical.propDecidable _) 3 2)

private noncomputable def boxLvl2Theta (splitZero : Bool) (C : Set (Fin 1 → ℝ)) :
    Fin (boxLvl2Count splitZero C) → C → ℝ :=
  @dite _ (C = xLtM1 ∨ C = xGt1) (Classical.propDecidable _)
    (fun h1 ↦ fun i ↦ Fin.elim0 (i.cast (by simp [boxLvl2Count, h1])))
    (fun h1 ↦
      @dite _ (isSplit3 splitZero C) (Classical.propDecidable _)
        (fun h2 ↦ fun i _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) (i.cast (by simp [boxLvl2Count, h1, h2])))
        (fun h2 ↦ fun i _ ↦ (![-1, 1] : Fin 2 → ℝ) (i.cast (by simp [boxLvl2Count, h1, h2]))))

private theorem boxLvl2Stack_ok (splitZero : Bool) {C : Set (Fin 1 → ℝ)}
    (hC : TauCeti.IsSemialgebraic C) :
    IsSnocSemialgebraicStack C (boxLvl2Theta splitZero C) := by
  by_cases h1 : C = xLtM1 ∨ C = xGt1
  · have hst := isSnocSemialgebraicStack_empty hC
    have heq : boxLvl2Theta splitZero C =
        fun i ↦ Fin.elim0 (i.cast (by simp [boxLvl2Count, h1])) := by
      funext i x; simp [boxLvl2Theta, h1]
    rw [heq]; exact hst.cast (by simp [boxLvl2Count, h1])
  · by_cases h2 : isSplit3 splitZero C
    · have hst := isSnocSemialgebraicStack_const hC (![-1, 0, 1] : Fin 3 → ℝ) strictMono_m101
      have heq : boxLvl2Theta splitZero C =
          fun i ↦ (fun r _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) r)
            (i.cast (by simp [boxLvl2Count, h1, h2])) := by
        funext i x; simp [boxLvl2Theta, h1, h2]
      rw [heq]; exact hst.cast (by simp [boxLvl2Count, h1, h2])
    · have hst := isSnocSemialgebraicStack_const hC (![-1, 1] : Fin 2 → ℝ) strictMono_m11
      have heq : boxLvl2Theta splitZero C =
          fun i ↦ (fun r _ ↦ (![-1, 1] : Fin 2 → ℝ) r)
            (i.cast (by simp [boxLvl2Count, h1, h2])) := by
        funext i x; simp [boxLvl2Theta, h1, h2]
      rw [heq]; exact hst.cast (by simp [boxLvl2Count, h1, h2])

private noncomputable def boxLvl1CAD (splitZero : Bool) : CAD 1 :=
  if splitZero then cutM101CAD else cutM11CAD

private noncomputable def boxLvl2CAD (splitZero : Bool) : CAD 2 :=
  CAD.ofStacks (boxLvl1CAD splitZero) (boxLvl2Count splitZero) (boxLvl2Theta splitZero)
    (fun _ hC ↦ boxLvl2Stack_ok splitZero ((boxLvl1CAD splitZero).isCAD.isSemialgebraic hC))

private noncomputable def boxLvl3Count (D : Set (Fin 2 → ℝ)) : ℕ :=
  @ite _ (D ⊆ boxSquare) (Classical.propDecidable _) 2 0

private noncomputable def boxLvl3Theta (D : Set (Fin 2 → ℝ)) : Fin (boxLvl3Count D) → D → ℝ :=
  @dite _ (D ⊆ boxSquare) (Classical.propDecidable _)
    (fun h1 ↦
      @ite _ (D ⊆ yZero) (Classical.propDecidable _)
        (fun i ↦ (![fun _ ↦ 0, hornRoof] : Fin 2 → D → ℝ) (i.cast (by simp [boxLvl3Count, h1])))
        (fun i _ ↦ (![0, 1] : Fin 2 → ℝ) (i.cast (by simp [boxLvl3Count, h1]))))
    (fun h1 ↦ fun i ↦ Fin.elim0 (i.cast (by simp [boxLvl3Count, h1])))

private theorem boxLvl3Stack_ok {D : Set (Fin 2 → ℝ)} (hD : TauCeti.IsSemialgebraic D) :
    IsSnocSemialgebraicStack D (boxLvl3Theta D) := by
  by_cases h1 : D ⊆ boxSquare
  · by_cases h2 : D ⊆ yZero
    · have hst := hornStack_ok hD
      have heq : boxLvl3Theta D = fun i ↦ (![fun _ ↦ 0, hornRoof] : Fin 2 → D → ℝ)
          (i.cast (by simp [boxLvl3Count, h1])) := by
        funext i x; simp [boxLvl3Theta, h1, h2]
      rw [heq]; exact hst.cast (by simp [boxLvl3Count, h1])
    · have hst := isSnocSemialgebraicStack_const hD (![0, 1] : Fin 2 → ℝ) strictMono_01
      have heq : boxLvl3Theta D = fun i ↦ (fun r _ ↦ (![0, 1] : Fin 2 → ℝ) r)
          (i.cast (by simp [boxLvl3Count, h1])) := by
        funext i x; simp [boxLvl3Theta, h1, h2]
      rw [heq]; exact hst.cast (by simp [boxLvl3Count, h1])
  · have hst := isSnocSemialgebraicStack_empty hD
    have heq : boxLvl3Theta D = fun i ↦ Fin.elim0 (i.cast (by simp [boxLvl3Count, h1])) := by
      funext i x; simp [boxLvl3Theta, h1]
    rw [heq]; exact hst.cast (by simp [boxLvl3Count, h1])

private theorem horn_cell_rel {D : Set (Fin 2 → ℝ)} (hsq : D ⊆ boxSquare) (hy0 : D ⊆ yZero) :
    let θ : Fin 2 → D → ℝ := ![fun _ ↦ 0, hornRoof]
    Disjoint (snocStackCell D θ 0) boxHorn ∧
    snocStackCell D θ 1 ⊆ boxHorn ∧
    snocStackCell D θ 2 ⊆ boxHorn ∧
    snocStackCell D θ 3 ⊆ boxHorn ∧
    Disjoint (snocStackCell D θ 4) boxHorn := by
  dsimp only
  have hsq' : ∀ {p : Fin 3 → ℝ}, Fin.init p ∈ D → -1 ≤ p 0 ∧ p 0 ≤ 1 ∧ -1 ≤ p 1 ∧ p 1 ≤ 1 :=
    fun {p} hpD ↦ hsq hpD
  have hy0' : ∀ {p : Fin 3 → ℝ}, Fin.init p ∈ D → p 1 = 0 := fun {p} hpD ↦ mem_yZero.1 (hy0 hpD)
  refine ⟨disjoint_left.2 fun p hp1 hp2 ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_,
    disjoint_left.2 fun p hp1 hp2 ↦ ?_⟩
  · rw [snocStackCell_of_even _ _ 0 (by decide), mem_snocSector] at hp1
    have hlt : p 2 < 0 := by simpa using hp1.2.2 0 (by decide)
    rcases hp2 with ⟨_, _, _, _, h2l, _⟩ | ⟨_, _, _, h2l, _⟩ <;> linarith
  · rw [snocStackCell_of_odd _ _ 1 (by decide), mem_snocSection] at hp
    obtain ⟨h0l, h0u, h1l, h1u⟩ := hsq' hp.1
    have h2 : p 2 = 0 := by simpa using hp.2.symm
    exact Or.inl ⟨h0l, h0u, h1l, h1u, by linarith, by linarith⟩
  · rw [snocStackCell_of_even _ _ 2 (by decide), mem_snocSector] at hp
    obtain ⟨h0l, h0u, h1l, h1u⟩ := hsq' hp.1
    have hy : p 1 = 0 := hy0' hp.1
    have hlo : 0 < p 2 := by simpa using hp.2.1 0 (by decide)
    have hhi : p 2 < 1 + max (p 0) 0 := by simpa [hornRoof, Fin.init] using hp.2.2 1 (by decide)
    by_cases h2le : p 2 ≤ 1
    · exact Or.inl ⟨h0l, h0u, h1l, h1u, hlo.le, h2le⟩
    · have h0pos : 0 < p 0 := by
        by_contra hle; rw [max_eq_right (not_lt.1 hle)] at hhi; linarith
      rw [max_eq_left h0pos.le] at hhi
      exact Or.inr ⟨hy, h0pos.le, h0u, (not_le.1 h2le).le, by linarith⟩
  · rw [snocStackCell_of_odd _ _ 3 (by decide), mem_snocSection] at hp
    obtain ⟨h0l, h0u, h1l, h1u⟩ := hsq' hp.1
    have hy : p 1 = 0 := hy0' hp.1
    have hval : 1 + max (p 0) 0 = p 2 := by simpa [hornRoof, Fin.init] using hp.2
    by_cases h0 : p 0 ≤ 0
    · rw [max_eq_right h0] at hval
      exact Or.inl ⟨h0l, h0u, h1l, h1u, by linarith, by linarith⟩
    · have hgt : 0 < p 0 := not_le.1 h0
      rw [max_eq_left hgt.le] at hval
      exact Or.inr ⟨hy, hgt.le, h0u, by linarith, by linarith⟩
  · rw [snocStackCell_of_even _ _ 4 (by decide), mem_snocSector] at hp1
    have hgt : 1 + max (p 0) 0 < p 2 := by simpa [hornRoof, Fin.init] using hp1.2.1 1 (by decide)
    rcases hp2 with ⟨_, _, _, _, _, h2u⟩ | ⟨_, h0l, _, _, h2u⟩
    · linarith [le_max_right (p 0) 0]
    · rw [max_eq_left h0l] at hgt; linarith

private theorem flat_cell_rel {D : Set (Fin 2 → ℝ)} (hsq : D ⊆ boxSquare)
    (hno : ∀ q ∈ D, q 1 ≠ 0 ∨ q 0 ≤ 0) :
    let θ : Fin 2 → D → ℝ := fun i _ ↦ (![0, 1] : Fin 2 → ℝ) i
    Disjoint (snocStackCell D θ 0) boxHorn ∧
    snocStackCell D θ 1 ⊆ boxHorn ∧
    snocStackCell D θ 2 ⊆ boxHorn ∧
    snocStackCell D θ 3 ⊆ boxHorn ∧
    Disjoint (snocStackCell D θ 4) boxHorn := by
  dsimp only
  have hsq' : ∀ {p : Fin 3 → ℝ}, Fin.init p ∈ D → -1 ≤ p 0 ∧ p 0 ≤ 1 ∧ -1 ≤ p 1 ∧ p 1 ≤ 1 :=
    fun {p} hpD ↦ hsq hpD
  have hno' : ∀ {p : Fin 3 → ℝ}, Fin.init p ∈ D → p 1 ≠ 0 ∨ p 0 ≤ 0 := fun {p} hpD ↦ hno _ hpD
  refine ⟨disjoint_left.2 fun p hp1 hp2 ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_,
    disjoint_left.2 fun p hp1 hp2 ↦ ?_⟩
  · rw [snocStackCell_of_even _ _ 0 (by decide), mem_snocSector] at hp1
    have hlt : p 2 < 0 := by simpa using hp1.2.2 0 (by decide)
    rcases hp2 with ⟨_, _, _, _, h2l, _⟩ | ⟨_, _, _, h2l, _⟩ <;> linarith
  · rw [snocStackCell_of_odd _ _ 1 (by decide), mem_snocSection] at hp
    obtain ⟨h0l, h0u, h1l, h1u⟩ := hsq' hp.1
    have h2 : p 2 = 0 := by simpa using hp.2.symm
    exact Or.inl ⟨h0l, h0u, h1l, h1u, by linarith, by linarith⟩
  · rw [snocStackCell_of_even _ _ 2 (by decide), mem_snocSector] at hp
    obtain ⟨h0l, h0u, h1l, h1u⟩ := hsq' hp.1
    have hlo : 0 < p 2 := by simpa using hp.2.1 0 (by decide)
    have hhi : p 2 < 1 := by simpa using hp.2.2 1 (by decide)
    exact Or.inl ⟨h0l, h0u, h1l, h1u, hlo.le, hhi.le⟩
  · rw [snocStackCell_of_odd _ _ 3 (by decide), mem_snocSection] at hp
    obtain ⟨h0l, h0u, h1l, h1u⟩ := hsq' hp.1
    have h2 : p 2 = 1 := by simpa using hp.2.symm
    exact Or.inl ⟨h0l, h0u, h1l, h1u, by linarith, by linarith⟩
  · rw [snocStackCell_of_even _ _ 4 (by decide), mem_snocSector] at hp1
    have hgt : 1 < p 2 := by simpa using hp1.2.1 1 (by decide)
    have hn := hno' hp1.1
    rcases hp2 with ⟨_, _, _, _, _, h2u⟩ | ⟨hy, _, _, _, h2u⟩
    · linarith
    · rcases hn with hne | hle
      · exact hne hy
      · linarith

private theorem outside_cell_rel {D : Set (Fin 2 → ℝ)} (hout : Disjoint D boxSquare) :
    Disjoint (snocStackCell D (Fin.elim0 : Fin 0 → D → ℝ) 0) boxHorn := by
  rw [snocStackCell_of_even _ _ 0 (by decide), disjoint_left]
  intro p hp1 hp2
  rw [mem_snocSector] at hp1
  refine disjoint_left.1 hout hp1.1 ?_
  change -1 ≤ p 0 ∧ p 0 ≤ 1 ∧ -1 ≤ p 1 ∧ p 1 ≤ 1
  rcases hp2 with ⟨h0l, h0u, h1l, h1u, _, _⟩ | ⟨hy, h0l, h0u, _, _⟩
  · exact ⟨h0l, h0u, h1l, h1u⟩
  · exact ⟨by linarith, h0u, by linarith, by linarith⟩

/-! ### Characterization of cells of `boxLvl2CAD` and adaptedness of `boxHornCAD₁/₂` -/

private theorem boxLvl1_sub_Icc (splitZero : Bool) {C : Set (Fin 1 → ℝ)}
    (hC : C ∈ (boxLvl1CAD splitZero).cells) (h1 : ¬ (C = xLtM1 ∨ C = xGt1)) :
    ∀ q ∈ C, -1 ≤ q 0 ∧ q 0 ≤ 1 := by
  cases splitZero
  · rcases mem_cutM11CAD_cells.1 hC with rfl | rfl | rfl | rfl | rfl
    · exact absurd (Or.inl rfl) h1
    · intro q hq; have h := mem_xEqM1.1 hq; exact ⟨by linarith, by linarith⟩
    · intro q hq; obtain ⟨a, b⟩ := mem_xOpenM11.1 hq; exact ⟨a.le, b.le⟩
    · intro q hq; have h := mem_xEq1.1 hq; exact ⟨by linarith, by linarith⟩
    · exact absurd (Or.inr rfl) h1
  · rcases mem_cutM101CAD_cells.1 hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (Or.inl rfl) h1
    · intro q hq; have h := mem_xEqM1.1 hq; exact ⟨by linarith, by linarith⟩
    · intro q hq; obtain ⟨a, b⟩ := mem_xOpenM10.1 hq; exact ⟨a.le, by linarith⟩
    · intro q hq; have h := mem_xEq0.1 hq; exact ⟨by linarith, by linarith⟩
    · intro q hq; obtain ⟨a, b⟩ := mem_xOpen01.1 hq; exact ⟨by linarith, b.le⟩
    · intro q hq; have h := mem_xEq1.1 hq; exact ⟨by linarith, by linarith⟩
    · exact absurd (Or.inr rfl) h1

private theorem boxLvl2_const3_sub_boxSquare {C : Set (Fin 1 → ℝ)}
    (hCx : ∀ q ∈ C, -1 ≤ q 0 ∧ q 0 ≤ 1) (j : Fin 7) :
    let D := snocStackCell C (fun r _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) r) j
    if j.val = 0 ∨ j.val = 6 then Disjoint D boxSquare
    else D ⊆ boxSquare ∧ (if j.val = 3 then D ⊆ yZero else ∀ q ∈ D, q 1 ≠ 0) := by
  dsimp only
  fin_cases j
  · change Disjoint (snocStackCell C (fun r _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) r) 0) boxSquare
    rw [snocStackCell_of_even _ _ 0 (by decide), disjoint_left]
    intro q hq hsq; rw [mem_snocSector] at hq
    have hy : q 1 < -1 := by simpa using hq.2.2 0 (by decide)
    linarith [hsq.2.2.1]
  · change snocStackCell C (fun r _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) r) 1 ⊆ boxSquare ∧
      ∀ q ∈ snocStackCell C (fun r _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) r) 1, q 1 ≠ 0
    rw [snocStackCell_of_odd _ _ 1 (by decide)]
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · rw [mem_snocSection] at hq; obtain ⟨a, b⟩ := hCx _ hq.1
      have hy : q 1 = -1 := by simpa using hq.2.symm
      exact ⟨a, b, by linarith, by linarith⟩
    · rw [mem_snocSection] at hq
      have hy : q 1 = -1 := by simpa using hq.2.symm
      linarith
  · change snocStackCell C (fun r _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) r) 2 ⊆ boxSquare ∧
      ∀ q ∈ snocStackCell C (fun r _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) r) 2, q 1 ≠ 0
    rw [snocStackCell_of_even _ _ 2 (by decide)]
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · rw [mem_snocSector] at hq; obtain ⟨a, b⟩ := hCx _ hq.1
      have hy1 : -1 < q 1 := by simpa using hq.2.1 0 (by decide)
      have hy2 : q 1 < 0 := by simpa using hq.2.2 1 (by decide)
      exact ⟨a, b, hy1.le, by linarith⟩
    · rw [mem_snocSector] at hq
      have hy2 : q 1 < 0 := by simpa using hq.2.2 1 (by decide)
      linarith
  · change snocStackCell C (fun r _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) r) 3 ⊆ boxSquare ∧
      snocStackCell C (fun r _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) r) 3 ⊆ yZero
    rw [snocStackCell_of_odd _ _ 3 (by decide)]
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · rw [mem_snocSection] at hq; obtain ⟨a, b⟩ := hCx _ hq.1
      have hy : q 1 = 0 := by simpa using hq.2.symm
      exact ⟨a, b, by linarith, by linarith⟩
    · rw [mem_snocSection] at hq; exact mem_yZero.2 (by simpa using hq.2.symm)
  · change snocStackCell C (fun r _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) r) 4 ⊆ boxSquare ∧
      ∀ q ∈ snocStackCell C (fun r _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) r) 4, q 1 ≠ 0
    rw [snocStackCell_of_even _ _ 4 (by decide)]
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · rw [mem_snocSector] at hq; obtain ⟨a, b⟩ := hCx _ hq.1
      have hy1 : 0 < q 1 := by simpa using hq.2.1 1 (by decide)
      have hy2 : q 1 < 1 := by simpa using hq.2.2 2 (by decide)
      exact ⟨a, b, by linarith, hy2.le⟩
    · rw [mem_snocSector] at hq
      have hy1 : 0 < q 1 := by simpa using hq.2.1 1 (by decide)
      linarith
  · change snocStackCell C (fun r _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) r) 5 ⊆ boxSquare ∧
      ∀ q ∈ snocStackCell C (fun r _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) r) 5, q 1 ≠ 0
    rw [snocStackCell_of_odd _ _ 5 (by decide)]
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · rw [mem_snocSection] at hq; obtain ⟨a, b⟩ := hCx _ hq.1
      have hy : q 1 = 1 := by simpa using hq.2.symm
      exact ⟨a, b, by linarith, by linarith⟩
    · rw [mem_snocSection] at hq
      have hy : q 1 = 1 := by simpa using hq.2.symm
      linarith
  · change Disjoint (snocStackCell C (fun r _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) r) 6) boxSquare
    rw [snocStackCell_of_even _ _ 6 (by decide), disjoint_left]
    intro q hq hsq; rw [mem_snocSector] at hq
    have hy : 1 < q 1 := by simpa using hq.2.1 2 (by decide)
    linarith [hsq.2.2.2]

private theorem boxLvl2_const2_sub_boxSquare {C : Set (Fin 1 → ℝ)}
    (hCx : ∀ q ∈ C, -1 ≤ q 0 ∧ q 0 ≤ 1) (j : Fin 5) :
    let D := snocStackCell C (fun r _ ↦ (![-1, 1] : Fin 2 → ℝ) r) j
    if j.val = 0 ∨ j.val = 4 then Disjoint D boxSquare else D ⊆ boxSquare := by
  dsimp only
  fin_cases j
  · change Disjoint (snocStackCell C (fun r _ ↦ (![-1, 1] : Fin 2 → ℝ) r) 0) boxSquare
    rw [snocStackCell_of_even _ _ 0 (by decide), disjoint_left]
    intro q hq hsq; rw [mem_snocSector] at hq
    have hy : q 1 < -1 := by simpa using hq.2.2 0 (by decide)
    linarith [hsq.2.2.1]
  · change snocStackCell C (fun r _ ↦ (![-1, 1] : Fin 2 → ℝ) r) 1 ⊆ boxSquare
    rw [snocStackCell_of_odd _ _ 1 (by decide)]
    intro q hq; rw [mem_snocSection] at hq; obtain ⟨a, b⟩ := hCx _ hq.1
    have hy : q 1 = -1 := by simpa using hq.2.symm
    exact ⟨a, b, by linarith, by linarith⟩
  · change snocStackCell C (fun r _ ↦ (![-1, 1] : Fin 2 → ℝ) r) 2 ⊆ boxSquare
    rw [snocStackCell_of_even _ _ 2 (by decide)]
    intro q hq; rw [mem_snocSector] at hq; obtain ⟨a, b⟩ := hCx _ hq.1
    have hy1 : -1 < q 1 := by simpa using hq.2.1 0 (by decide)
    have hy2 : q 1 < 1 := by simpa using hq.2.2 1 (by decide)
    exact ⟨a, b, hy1.le, hy2.le⟩
  · change snocStackCell C (fun r _ ↦ (![-1, 1] : Fin 2 → ℝ) r) 3 ⊆ boxSquare
    rw [snocStackCell_of_odd _ _ 3 (by decide)]
    intro q hq; rw [mem_snocSection] at hq; obtain ⟨a, b⟩ := hCx _ hq.1
    have hy : q 1 = 1 := by simpa using hq.2.symm
    exact ⟨a, b, by linarith, by linarith⟩
  · change Disjoint (snocStackCell C (fun r _ ↦ (![-1, 1] : Fin 2 → ℝ) r) 4) boxSquare
    rw [snocStackCell_of_even _ _ 4 (by decide), disjoint_left]
    intro q hq hsq; rw [mem_snocSector] at hq
    have hy : 1 < q 1 := by simpa using hq.2.1 1 (by decide)
    linarith [hsq.2.2.2]

private theorem boxLvl2_cell_trichotomy (splitZero : Bool) {D : Set (Fin 2 → ℝ)}
    (hD : D ∈ (boxLvl2CAD splitZero).cells) :
    (D ⊆ boxSquare ∧ D ⊆ yZero) ∨
    (D ⊆ boxSquare ∧ ¬ D ⊆ yZero ∧ ∀ q ∈ D, q 1 ≠ 0 ∨ q 0 ≤ 0) ∨
    (Disjoint D boxSquare ∧ ¬ D ⊆ boxSquare) := by
  have hDne : D.Nonempty := (boxLvl2CAD splitZero).isCAD.nonempty_of_mem hD
  have hmem : D ∈ (CAD.ofStacks (boxLvl1CAD splitZero) (boxLvl2Count splitZero)
      (boxLvl2Theta splitZero) _).cells := hD
  rw [CAD.ofStacks_cells, mem_iUnion₂] at hmem
  obtain ⟨C, hC, hEst⟩ := hmem
  rw [← range_snocStackCell] at hEst
  obtain ⟨idx, rfl⟩ := hEst
  by_cases h1 : C = xLtM1 ∨ C = xGt1
  · right; right
    have hout : Disjoint (snocStackCell C (boxLvl2Theta splitZero C) idx) boxSquare := by
      rw [disjoint_left]
      intro q hq hsq
      have hqC : Fin.init q ∈ C := by
        have hcnt : boxLvl2Count splitZero C = 0 := by simp [boxLvl2Count, h1]
        have hEq := snocStackCell_eq_of_stackFun_eq (C := C) (θ₁ := boxLvl2Theta splitZero C)
          (θ₂ := (Fin.elim0 : Fin 0 → C → ℝ)) hcnt (fun i _ ↦ Fin.elim0 (i.cast hcnt)) idx
        rw [hEq, show idx.cast (by omega) = (0 : Fin 1) from Fin.ext (by omega),
          snocStackCell_of_even _ _ 0 (by decide), mem_snocSector] at hq
        exact hq.1
      rcases h1 with rfl | rfl
      · have : q 0 < -1 := mem_xLtM1.1 hqC; linarith [hsq.1]
      · have : 1 < q 0 := mem_xGt1.1 hqC; linarith [hsq.2.1]
    exact ⟨hout, fun hsub ↦ by obtain ⟨q, hq⟩ := hDne; exact disjoint_left.1 hout hq (hsub hq)⟩
  · have hCx := boxLvl1_sub_Icc splitZero hC h1
    by_cases h2 : isSplit3 splitZero C
    · have hcnt : boxLvl2Count splitZero C = 3 := by simp [boxLvl2Count, h1, h2]
      have hEq := snocStackCell_eq_of_stackFun_eq (C := C) (θ₁ := boxLvl2Theta splitZero C)
        (θ₂ := fun r _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) r) hcnt
        (fun i x ↦ by simp [boxLvl2Theta, h1, h2]) idx
      set j : Fin 7 := idx.cast (by omega)
      have hrel := boxLvl2_const3_sub_boxSquare hCx j
      rw [← hEq] at hrel
      by_cases hj06 : j.val = 0 ∨ j.val = 6
      · simp only [hj06, ↓reduceIte] at hrel
        exact Or.inr (Or.inr ⟨hrel, fun hsub ↦ by
          obtain ⟨q, hq⟩ := hDne; exact disjoint_left.1 hrel hq (hsub hq)⟩)
      · simp only [hj06, ↓reduceIte] at hrel
        by_cases hj3 : j.val = 3
        · simp only [hj3, ↓reduceIte] at hrel; exact Or.inl hrel
        · simp only [hj3, ↓reduceIte] at hrel
          exact Or.inr (Or.inl ⟨hrel.1,
            fun hy0 ↦ by obtain ⟨q, hq⟩ := hDne; exact hrel.2 q hq (mem_yZero.1 (hy0 hq)),
            fun q hq ↦ Or.inl (hrel.2 q hq)⟩)
    · have hCle0 : ∀ q ∈ C, q 0 ≤ 0 := by
        cases splitZero
        · rcases mem_cutM11CAD_cells.1 hC with rfl | rfl | rfl | rfl | rfl
          · exact absurd (Or.inl rfl) h1
          · intro q hq; have h := mem_xEqM1.1 hq; linarith
          · exact absurd (Or.inr ⟨rfl, Or.inl rfl⟩) h2
          · exact absurd (Or.inr ⟨rfl, Or.inr rfl⟩) h2
          · exact absurd (Or.inr rfl) h1
        · rcases mem_cutM101CAD_cells.1 hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd (Or.inl rfl) h1
          · intro q hq; have h := mem_xEqM1.1 hq; linarith
          · intro q hq; exact (mem_xOpenM10.1 hq).2.le
          · intro q hq; exact (mem_xEq0.1 hq).le
          · exact absurd (Or.inl ⟨rfl, Or.inl rfl⟩) h2
          · exact absurd (Or.inl ⟨rfl, Or.inr rfl⟩) h2
          · exact absurd (Or.inr rfl) h1
      have hcnt : boxLvl2Count splitZero C = 2 := by simp [boxLvl2Count, h1, h2]
      have hEq := snocStackCell_eq_of_stackFun_eq (C := C) (θ₁ := boxLvl2Theta splitZero C)
        (θ₂ := fun r _ ↦ (![-1, 1] : Fin 2 → ℝ) r) hcnt
        (fun i x ↦ by simp [boxLvl2Theta, h1, h2]) idx
      set j : Fin 5 := idx.cast (by omega)
      have hrel := boxLvl2_const2_sub_boxSquare hCx j
      rw [← hEq] at hrel
      by_cases hj04 : j.val = 0 ∨ j.val = 4
      · simp only [hj04, ↓reduceIte] at hrel
        exact Or.inr (Or.inr ⟨hrel, fun hsub ↦ by
          obtain ⟨q, hq⟩ := hDne; exact disjoint_left.1 hrel hq (hsub hq)⟩)
      · simp only [hj04, ↓reduceIte] at hrel
        have hle0 : ∀ q ∈ snocStackCell C (boxLvl2Theta splitZero C) idx, q 0 ≤ 0 := by
          intro q hq; rw [hEq] at hq
          have hj123 : j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases hj123 with h | h | h
          · rw [h, snocStackCell_of_odd _ _ 1 (by decide), mem_snocSection] at hq
            exact hCle0 _ hq.1
          · rw [h, snocStackCell_of_even _ _ 2 (by decide), mem_snocSector] at hq
            exact hCle0 _ hq.1
          · rw [h, snocStackCell_of_odd _ _ 3 (by decide), mem_snocSection] at hq
            exact hCle0 _ hq.1
        have hnoty0 : ¬ snocStackCell C (boxLvl2Theta splitZero C) idx ⊆ yZero := by
          intro hy0
          obtain ⟨q, hq⟩ := hDne
          have hq' := hq; rw [hEq] at hq'
          have hj123 : j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases hj123 with h | h | h
          · rw [h, snocStackCell_of_odd _ _ 1 (by decide), mem_snocSection] at hq'
            have hy : q 1 = -1 := by simpa using hq'.2.symm
            linarith [mem_yZero.1 (hy0 hq)]
          · rw [h, snocStackCell_of_even _ _ 2 (by decide), mem_snocSector] at hq'
            let q' : Fin 2 → ℝ := Fin.snoc (Fin.init q) (1 / 2)
            have hq'mem : q' ∈ snocStackCell C (boxLvl2Theta splitZero C) idx := by
              rw [hEq, h, snocStackCell_of_even _ _ 2 (by decide), mem_snocSector]
              refine ⟨by simpa [q'] using hq'.1, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
              · fin_cases i
                · simp only [q', Fin.snoc_last]; norm_num
                · simp at hi
              · fin_cases i
                · simp at hi
                · simp only [q', Fin.snoc_last]; norm_num
            have hyz : (Fin.snoc (Fin.init q) (1 / 2) : Fin 2 → ℝ) 1 = 0 :=
              mem_yZero.1 (hy0 hq'mem)
            rw [snoc1_one] at hyz; norm_num at hyz
          · rw [h, snocStackCell_of_odd _ _ 3 (by decide), mem_snocSection] at hq'
            have hy : q 1 = 1 := by simpa using hq'.2.symm
            linarith [mem_yZero.1 (hy0 hq)]
        exact Or.inr (Or.inl ⟨hrel, hnoty0, fun q hq ↦ Or.inr (hle0 q hq)⟩)

private theorem fin5_adapted {f : Fin 5 → Set (Fin 3 → ℝ)} {k : ℕ} (hk : k = 2)
    (idx : Fin (2 * k + 1)) (h0 : Disjoint (f 0) boxHorn) (h1 : f 1 ⊆ boxHorn)
    (h2 : f 2 ⊆ boxHorn) (h3 : f 3 ⊆ boxHorn) (h4 : Disjoint (f 4) boxHorn) :
    f (idx.cast (by omega)) ⊆ boxHorn ∨ Disjoint (f (idx.cast (by omega))) boxHorn := by
  have h5 : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 ∨ idx.val = 3 ∨ idx.val = 4 := by omega
  rcases h5 with h | h | h | h | h
  · exact Or.inr (by rw [show idx.cast (by omega) = (0 : Fin 5) from Fin.ext h]; exact h0)
  · exact Or.inl (by rw [show idx.cast (by omega) = (1 : Fin 5) from Fin.ext h]; exact h1)
  · exact Or.inl (by rw [show idx.cast (by omega) = (2 : Fin 5) from Fin.ext h]; exact h2)
  · exact Or.inl (by rw [show idx.cast (by omega) = (3 : Fin 5) from Fin.ext h]; exact h3)
  · exact Or.inr (by rw [show idx.cast (by omega) = (4 : Fin 5) from Fin.ext h]; exact h4)

private noncomputable def boxHornCADOf (splitZero : Bool) : AdaptedCAD boxHorn where
  toCAD := CAD.ofStacks (boxLvl2CAD splitZero) boxLvl3Count boxLvl3Theta
    (fun D hD ↦ boxLvl3Stack_ok ((boxLvl2CAD splitZero).isCAD.isSemialgebraic hD))
  adapted := by
    rw [CAD.isAdapted_iff_subset_or_disjoint]
    intro E hE
    simp only [CAD.ofStacks_cells, mem_iUnion₂] at hE
    obtain ⟨D, hD, hEst⟩ := hE
    rw [← range_snocStackCell] at hEst
    obtain ⟨idx, rfl⟩ := hEst
    rcases boxLvl2_cell_trichotomy splitZero hD with ⟨hsq, hy0⟩ | ⟨hsq, hny0, hno⟩ | ⟨hout, hnsq⟩
    · have hcnt : boxLvl3Count D = 2 := by simp [boxLvl3Count, hsq]
      rw [snocStackCell_eq_of_stackFun_eq (C := D) (θ₁ := boxLvl3Theta D)
        (θ₂ := (![fun _ ↦ 0, hornRoof] : Fin 2 → D → ℝ)) hcnt
        (fun i x ↦ by simp [boxLvl3Theta, hsq, hy0]) idx]
      obtain ⟨hd0, hs1, hs2, hs3, hd4⟩ := horn_cell_rel hsq hy0
      exact fin5_adapted hcnt idx hd0 hs1 hs2 hs3 hd4
    · have hcnt : boxLvl3Count D = 2 := by simp [boxLvl3Count, hsq]
      rw [snocStackCell_eq_of_stackFun_eq (C := D) (θ₁ := boxLvl3Theta D)
        (θ₂ := fun r _ ↦ (![0, 1] : Fin 2 → ℝ) r) hcnt
        (fun i x ↦ by simp [boxLvl3Theta, hsq, hny0]) idx]
      obtain ⟨hd0, hs1, hs2, hs3, hd4⟩ := flat_cell_rel hsq hno
      exact fin5_adapted hcnt idx hd0 hs1 hs2 hs3 hd4
    · have hcnt : boxLvl3Count D = 0 := by simp [boxLvl3Count, hnsq]
      rw [snocStackCell_eq_of_stackFun_eq (C := D) (θ₁ := boxLvl3Theta D)
        (θ₂ := (Fin.elim0 : Fin 0 → D → ℝ)) hcnt (fun i _ ↦ Fin.elim0 (i.cast hcnt)) idx,
        show idx.cast (by omega) = (0 : Fin 1) from Fin.ext (by omega)]
      exact Or.inr (outside_cell_rel hout)

/-- **First minimal CAD adapted to `ℬ`** (built over `x ∈ {-1, 1}`, 73 cells). -/
noncomputable def boxHornCAD₁ : AdaptedCAD boxHorn := boxHornCADOf false

/-- **Second minimal CAD adapted to `ℬ`** (built over `x ∈ {-1, 0, 1}`, 107 cells). -/
noncomputable def boxHornCAD₂ : AdaptedCAD boxHorn := boxHornCADOf true

/-! ### Tree computation and reduction-rule classification for `boxHornCAD₁` and `boxHornCAD₂` -/

private def boxT0 : CADTree 2 := .node 0 ![fTree]
private def boxT2 : CADTree 2 := .node 2 ![fTree, ft3fTree, ft3fTree, ft3fTree, fTree]
private def boxT3 : CADTree 2 :=
  .node 3 ![fTree, ft3fTree, ft3fTree, ft3fTree, ft3fTree, ft3fTree, fTree]

private theorem not_isTreeRedRule_boxT0 (B : List ℕ) : ¬ IsTreeRedRule boxT0 B := by
  cases B with
  | nil => exact not_isTreeRedRule_nil _
  | cons a rest =>
    cases rest with
    | nil => rw [boxT0, isTreeRedRule_singleton_iff]; rintro ⟨ha, _⟩; omega
    | cons b rest' =>
      rw [boxT0, isTreeRedRule_cons_cons_iff]
      rintro ⟨ha, hb⟩
      have ha1 : a = 1 := by omega
      subst ha1
      exact not_isTreeRedRule_fTree _ (by simpa using hb)

private theorem not_isTreeRedRule_boxT2 (B : List ℕ) : ¬ IsTreeRedRule boxT2 B := by
  cases B with
  | nil => exact not_isTreeRedRule_nil _
  | cons a rest =>
    cases rest with
    | nil =>
      rw [boxT2, isTreeRedRule_singleton_iff]
      rintro ⟨ha, h1, h2⟩
      have ha24 : a = 2 ∨ a = 4 := by omega
      rcases ha24 with rfl | rfl
      · simp [fTree_eq, ft3fTree_eq] at h1
      · simp [fTree_eq, ft3fTree_eq] at h2
    | cons b rest' =>
      rw [boxT2, isTreeRedRule_cons_cons_iff]
      rintro ⟨ha, hb⟩
      have ha5 : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
      rcases ha5 with rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact not_isTreeRedRule_fTree _ (by simpa using hb)
        | exact not_isTreeRedRule_ft3fTree _ (by simpa using hb)

private theorem isTreeRedRule_boxT3_iff (B : List ℕ) :
    IsTreeRedRule boxT3 B ↔ B = [4] := by
  cases B with
  | nil => exact ⟨fun h ↦ (not_isTreeRedRule_nil _ h).elim, fun h ↦ by cases h⟩
  | cons a rest =>
    cases rest with
    | nil =>
      rw [boxT3, isTreeRedRule_singleton_iff]
      constructor
      · rintro ⟨ha, h1, h2⟩
        have ha246 : a = 2 ∨ a = 4 ∨ a = 6 := by omega
        rcases ha246 with rfl | rfl | rfl
        · simp [fTree_eq, ft3fTree_eq] at h1
        · rfl
        · simp [fTree_eq, ft3fTree_eq] at h2
      · intro h; rcases List.cons.inj h with ⟨rfl, _⟩; exact ⟨by omega, rfl, rfl⟩
    | cons b rest' =>
      rw [boxT3, isTreeRedRule_cons_cons_iff]
      constructor
      · rintro ⟨ha, hb⟩
        have ha7 : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
        rcases ha7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
          | exact (not_isTreeRedRule_fTree _ (by simpa using hb)).elim
          | exact (not_isTreeRedRule_ft3fTree _ (by simpa using hb)).elim
      · intro h; cases h

private theorem subtreeFrom_ft3fTree_of_rel {𝒞 : AdaptedCAD boxHorn} {D : Set (Fin 2 → ℝ)}
    {θ : Fin 2 → D → ℝ} (hD : D ∈ 𝒞.toCAD.project.cells)
    (hcnt : 𝒞.toCAD.stackCount D = 2)
    (hsc : ∀ j : Fin (2 * 𝒞.toCAD.stackCount D + 1),
      𝒞.toCAD.stackCell D j = snocStackCell D θ (j.cast (by omega)))
    (hrel : Disjoint (snocStackCell D θ 0) boxHorn ∧
      snocStackCell D θ 1 ⊆ boxHorn ∧
      snocStackCell D θ 2 ⊆ boxHorn ∧
      snocStackCell D θ 3 ⊆ boxHorn ∧
      Disjoint (snocStackCell D θ 4) boxHorn) :
    𝒞.subtreeFrom (k := 2) (d := 1) rfl D = ft3fTree := by
  rw [AdaptedCAD.subtreeFrom_succ, CAD.level_self, ft3fTree_eq]
  obtain ⟨hd0, hs1, hs2, hs3, hd4⟩ := hrel
  refine CADTree.node_eq_of_eq hcnt fun j ↦ ?_
  rw [AdaptedCAD.subtreeFrom_zero]
  have hne := 𝒞.toCAD.isCAD.nonempty_of_mem (𝒞.toCAD.stackCell_mem hD j)
  have hdisj : ∀ (k : Fin 5), j.cast (by omega) = k → Disjoint (snocStackCell D θ k) boxHorn →
      ¬ (𝒞.toCAD.stackCell D j ⊆ boxHorn) := fun k hk hd hs ↦ by
    obtain ⟨p, hp⟩ := hne; exact disjoint_left.1 hd (hk ▸ hsc j ▸ hp) (hs hp)
  have hj5 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by omega
  rcases hj5 with hj | hj | hj | hj | hj
  · rw [show j.cast (by omega) = (0 : Fin 5) from Fin.ext hj]
    simpa [decide_eq_false_iff_not] using hdisj 0 (Fin.ext hj) hd0
  · rw [show j.cast (by omega) = (1 : Fin 5) from Fin.ext hj]
    simpa [decide_eq_true_eq] using (show 𝒞.toCAD.stackCell D j ⊆ boxHorn by
      rw [hsc j, show j.cast (by omega) = (1 : Fin 5) from Fin.ext hj]; exact hs1)
  · rw [show j.cast (by omega) = (2 : Fin 5) from Fin.ext hj]
    simpa [decide_eq_true_eq] using (show 𝒞.toCAD.stackCell D j ⊆ boxHorn by
      rw [hsc j, show j.cast (by omega) = (2 : Fin 5) from Fin.ext hj]; exact hs2)
  · rw [show j.cast (by omega) = (3 : Fin 5) from Fin.ext hj]
    simpa [decide_eq_true_eq] using (show 𝒞.toCAD.stackCell D j ⊆ boxHorn by
      rw [hsc j, show j.cast (by omega) = (3 : Fin 5) from Fin.ext hj]; exact hs3)
  · rw [show j.cast (by omega) = (4 : Fin 5) from Fin.ext hj]
    simpa [decide_eq_false_iff_not] using hdisj 4 (Fin.ext hj) hd4

private theorem boxHorn_lvl3_subtree (splitZero : Bool) {D : Set (Fin 2 → ℝ)}
    (hD : D ∈ (boxLvl2CAD splitZero).cells) :
    (boxHornCADOf splitZero).subtreeFrom (k := 2) (d := 1) rfl D =
      @ite _ (D ⊆ boxSquare) (Classical.propDecidable _) ft3fTree fTree := by
  have h𝒞 : (boxHornCADOf splitZero).toCAD =
      CAD.ofStacks (boxLvl2CAD splitZero) boxLvl3Count boxLvl3Theta
        (fun D hD ↦ boxLvl3Stack_ok ((boxLvl2CAD splitZero).isCAD.isSemialgebraic hD)) := rfl
  have hproj : (boxHornCADOf splitZero).toCAD.project = boxLvl2CAD splitZero := by
    rw [h𝒞, CAD.project_ofStacks]
  obtain ⟨hcnt, hcell⟩ := CAD.stackCount_and_cell_of_eq_ofStacks h𝒞 hD
  rcases boxLvl2_cell_trichotomy splitZero hD with ⟨hsq, hy0⟩ | ⟨hsq, hny0, hno⟩ | ⟨hout, hnsq⟩
  · simp only [hsq, ↓reduceIte]
    refine subtreeFrom_ft3fTree_of_rel (hproj.symm ▸ hD) (by rw [hcnt]; simp [boxLvl3Count, hsq])
      (fun j ↦ ?_) (horn_cell_rel hsq hy0)
    rw [hcell j]
    exact snocStackCell_eq_of_stackFun_eq (by simp [boxLvl3Count, hsq])
      (fun i x ↦ by simp [boxLvl3Theta, hsq, hy0]) (j.cast (by omega))
  · simp only [hsq, ↓reduceIte]
    refine subtreeFrom_ft3fTree_of_rel (hproj.symm ▸ hD) (by rw [hcnt]; simp [boxLvl3Count, hsq])
      (fun j ↦ ?_) (flat_cell_rel hsq hno)
    rw [hcell j]
    exact snocStackCell_eq_of_stackFun_eq (by simp [boxLvl3Count, hsq])
      (fun i x ↦ by simp [boxLvl3Theta, hsq, hny0]) (j.cast (by omega))
  · simp only [hnsq, ↓reduceIte]
    rw [AdaptedCAD.subtreeFrom_succ, CAD.level_self, fTree_eq]
    have hcnt' : (boxHornCADOf splitZero).toCAD.stackCount D = 0 := by
      rw [hcnt]; simp [boxLvl3Count, hnsq]
    have hd0 := outside_cell_rel hout
    refine CADTree.node_eq_of_eq hcnt' fun j ↦ ?_
    rw [AdaptedCAD.subtreeFrom_zero]
    have hne := (boxHornCADOf splitZero).toCAD.isCAD.nonempty_of_mem
      ((boxHornCADOf splitZero).toCAD.stackCell_mem (hproj.symm ▸ hD) j)
    have hsc : (boxHornCADOf splitZero).toCAD.stackCell D j =
        snocStackCell D (Fin.elim0 : Fin 0 → D → ℝ) (j.cast (by omega)) := by
      rw [hcell j]
      exact snocStackCell_eq_of_stackFun_eq (by simp [boxLvl3Count, hnsq])
        (fun i _ ↦ Fin.elim0 (i.cast (by simp [boxLvl3Count, hnsq]))) (j.cast (by omega))
    have hjc : j.cast (by omega) = (0 : Fin 1) := Fin.ext (by omega)
    have hnot : ¬ ((boxHornCADOf splitZero).toCAD.stackCell D j ⊆ boxHorn) := fun hs ↦ by
      obtain ⟨p, hp⟩ := hne; exact disjoint_left.1 hd0 (hjc ▸ hsc ▸ hp) (hs hp)
    rw [hjc]; simpa [decide_eq_false_iff_not] using hnot

private theorem boxHorn_lvl2_subtree (splitZero : Bool) {C : Set (Fin 1 → ℝ)}
    (hC : C ∈ (boxLvl1CAD splitZero).cells) :
    (boxHornCADOf splitZero).subtreeFrom (k := 1) (d := 2) rfl C =
      @ite _ (C = xLtM1 ∨ C = xGt1) (Classical.propDecidable _) boxT0
        (@ite _ (isSplit3 splitZero C) (Classical.propDecidable _) boxT3 boxT2) := by
  have hl2 : (boxHornCADOf splitZero).toCAD.level (1 + 1) (by omega) = boxLvl2CAD splitZero := by
    rw [CAD.level_project (boxHornCADOf splitZero).toCAD 2 le_rfl]
    change (CAD.ofStacks (boxLvl2CAD splitZero) _ _ _).project.level 2 le_rfl = _
    rw [CAD.project_ofStacks, CAD.level_self]
  rw [AdaptedCAD.subtreeFrom_succ]
  obtain ⟨hcnt, hcell⟩ := CAD.stackCount_and_cell_of_eq_ofStacks hl2 hC
  have hmemD : ∀ k :
      Fin (2 * ((boxHornCADOf splitZero).toCAD.level (1 + 1) (by omega)).stackCount C + 1),
      ((boxHornCADOf splitZero).toCAD.level (1 + 1) (by omega)).stackCell C k ∈
        (boxLvl2CAD splitZero).cells := fun k ↦
    (Set.ext_iff.mp (congrArg CAD.cells hl2) _).mp
      (((boxHornCADOf splitZero).toCAD.level (1 + 1) (by omega)).stackCell_mem
        (by rw [hl2]; dsimp only [boxLvl2CAD]; rw [CAD.project_ofStacks]; exact hC) k)
  by_cases h1 : C = xLtM1 ∨ C = xGt1
  · simp only [h1, ↓reduceIte]
    have hcnt' : ((boxHornCADOf splitZero).toCAD.level (1 + 1) (by omega)).stackCount C = 0 := by
      rw [hcnt]; simp [boxLvl2Count, h1]
    refine CADTree.node_eq_of_eq hcnt' fun k ↦ ?_
    rw [boxHorn_lvl3_subtree splitZero (hmemD k)]
    have hk0 : k.cast (by omega) = (0 : Fin 1) := Fin.ext (by omega)
    have hnsq : ¬ (((boxHornCADOf splitZero).toCAD.level (1 + 1) (by omega)).stackCell C k ⊆
        boxSquare) := by
      intro hsub
      obtain ⟨q, hq⟩ := (boxLvl2CAD splitZero).isCAD.nonempty_of_mem (hmemD k)
      have hsq := hsub hq
      rw [hcell k] at hq
      have hcnt0 : boxLvl2Count splitZero C = 0 := by simp [boxLvl2Count, h1]
      have hEq := snocStackCell_eq_of_stackFun_eq (C := C) (θ₁ := boxLvl2Theta splitZero C)
        (θ₂ := (Fin.elim0 : Fin 0 → C → ℝ)) hcnt0 (fun i _ ↦ Fin.elim0 (i.cast hcnt0))
        (k.cast (by omega))
      rw [hEq,
        show (k.cast (by omega) : Fin _).cast (by omega) = (0 : Fin 1) from Fin.ext (by omega),
        snocStackCell_of_even _ _ 0 (by decide), mem_snocSector] at hq
      rcases h1 with rfl | rfl
      · have : q 0 < -1 := mem_xLtM1.1 hq.1; linarith [hsq.1]
      · have : 1 < q 0 := mem_xGt1.1 hq.1; linarith [hsq.2.1]
    rw [hk0]; simp [hnsq]
  · simp only [h1, ↓reduceIte]
    have hCx := boxLvl1_sub_Icc splitZero hC h1
    by_cases h2 : isSplit3 splitZero C
    · simp only [h2, ↓reduceIte]
      have hcnt' : ((boxHornCADOf splitZero).toCAD.level (1 + 1) (by omega)).stackCount C = 3 := by
        rw [hcnt]; simp [boxLvl2Count, h1, h2]
      refine CADTree.node_eq_of_eq hcnt' fun k ↦ ?_
      rw [boxHorn_lvl3_subtree splitZero (hmemD k)]
      have hsc : ((boxHornCADOf splitZero).toCAD.level (1 + 1) (by omega)).stackCell C k =
          snocStackCell C (fun r _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) r) (k.cast (by omega)) := by
        rw [hcell k]
        exact snocStackCell_eq_of_stackFun_eq (by simp [boxLvl2Count, h1, h2])
          (fun i x ↦ by simp [boxLvl2Theta, h1, h2]) (k.cast (by omega))
      have hne := (boxLvl2CAD splitZero).isCAD.nonempty_of_mem (hmemD k)
      set j : Fin 7 := k.cast (by omega)
      have hrel := boxLvl2_const3_sub_boxSquare hCx j
      rw [← hsc] at hrel
      by_cases hj06 : j.val = 0 ∨ j.val = 6
      · simp only [hj06, ↓reduceIte] at hrel
        have hnsq : ¬ (((boxHornCADOf splitZero).toCAD.level (1 + 1) (by omega)).stackCell C k ⊆
            boxSquare) := fun hs ↦ by
          obtain ⟨q, hq⟩ := hne; exact disjoint_left.1 hrel hq (hs hq)
        rcases hj06 with hj | hj
        · rw [show j = (0 : Fin 7) from Fin.ext hj]; simp [hnsq]
        · rw [show j = (6 : Fin 7) from Fin.ext hj]; simp [hnsq]
      · simp only [hj06, ↓reduceIte] at hrel
        have hj5 : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
        rcases hj5 with hj | hj | hj | hj | hj <;> (rw [hj]; simp [hrel.1])
    · simp only [h2, ↓reduceIte]
      have hcnt' : ((boxHornCADOf splitZero).toCAD.level (1 + 1) (by omega)).stackCount C = 2 := by
        rw [hcnt]; simp [boxLvl2Count, h1, h2]
      refine CADTree.node_eq_of_eq hcnt' fun k ↦ ?_
      rw [boxHorn_lvl3_subtree splitZero (hmemD k)]
      have hsc : ((boxHornCADOf splitZero).toCAD.level (1 + 1) (by omega)).stackCell C k =
          snocStackCell C (fun r _ ↦ (![-1, 1] : Fin 2 → ℝ) r) (k.cast (by omega)) := by
        rw [hcell k]
        exact snocStackCell_eq_of_stackFun_eq (by simp [boxLvl2Count, h1, h2])
          (fun i x ↦ by simp [boxLvl2Theta, h1, h2]) (k.cast (by omega))
      have hne := (boxLvl2CAD splitZero).isCAD.nonempty_of_mem (hmemD k)
      set j : Fin 5 := k.cast (by omega)
      have hrel := boxLvl2_const2_sub_boxSquare hCx j
      rw [← hsc] at hrel
      by_cases hj04 : j.val = 0 ∨ j.val = 4
      · simp only [hj04, ↓reduceIte] at hrel
        have hnsq : ¬ (((boxHornCADOf splitZero).toCAD.level (1 + 1) (by omega)).stackCell C k ⊆
            boxSquare) := fun hs ↦ by
          obtain ⟨q, hq⟩ := hne; exact disjoint_left.1 hrel hq (hs hq)
        rcases hj04 with hj | hj
        · rw [show j = (0 : Fin 5) from Fin.ext hj]; simp [hnsq]
        · rw [show j = (4 : Fin 5) from Fin.ext hj]; simp [hnsq]
      · simp only [hj04, ↓reduceIte] at hrel
        have hj3 : j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases hj3 with hj | hj | hj <;> (rw [hj]; simp [hrel])

private theorem ne_out_of_mem (C : Set (Fin 1 → ℝ)) {x : ℝ} (hx : (![x] : Fin 1 → ℝ) ∈ C)
    (hlo : -1 ≤ x) (hhi : x ≤ 1) : C ≠ xLtM1 ∧ C ≠ xGt1 :=
  ⟨fun h ↦ by have := mem_xLtM1.1 (h ▸ hx); simp at this; linarith,
   fun h ↦ by have := mem_xGt1.1 (h ▸ hx); simp at this; linarith⟩

private theorem ne_pos_of_mem (C : Set (Fin 1 → ℝ)) {x : ℝ} (hx : (![x] : Fin 1 → ℝ) ∈ C)
    (h0 : x ≤ 0) : C ≠ xOpen01 ∧ C ≠ xEq1 :=
  ⟨fun h ↦ by have := (mem_xOpen01.1 (h ▸ hx)).1; simp at this; linarith,
   fun h ↦ by have := mem_xEq1.1 (h ▸ hx); simp at this; linarith⟩

private theorem boxHornCADOf_level1 (splitZero : Bool) :
    (boxHornCADOf splitZero).toCAD.level (0 + 1) (by omega) = boxLvl1CAD splitZero := by
  rw [CAD.level_project (boxHornCADOf splitZero).toCAD 1 (by omega)]
  change (CAD.ofStacks (boxLvl2CAD splitZero) _ _ _).project.level 1 (by omega) = _
  rw [CAD.project_ofStacks, CAD.level_project (boxLvl2CAD splitZero) 1 le_rfl]
  dsimp only [boxLvl2CAD]; rw [CAD.project_ofStacks, CAD.level_self]

private theorem boxHornCAD₁_tree_eq :
    boxHornCAD₁.tree = .node 2 ![boxT0, boxT2, boxT3, boxT3, boxT0] := by
  rw [AdaptedCAD.tree_eq_subtreeFrom, AdaptedCAD.subtreeFrom_succ]
  have hl1' : boxHornCAD₁.toCAD.level (0 + 1) (by omega) = _ :=
    (boxHornCADOf_level1 false).trans cutM11CAD_eq_ofStacks
  obtain ⟨hcnt1, hcell1⟩ := CAD.stackCount_and_cell_of_eq_ofStacks hl1'
    (by rw [CAD.trivial_cells]; exact rfl)
  refine CADTree.node_eq_of_eq hcnt1 fun j ↦ ?_
  obtain ⟨h0, h1, h2, h3, h4⟩ := cutM11CAD_stackCells
  have hj5 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by omega
  rcases hj5 with hj | hj | hj | hj | hj
  · have hjc : j.cast (by omega) = (0 : Fin 5) := Fin.ext hj
    rw [hcell1 j, hjc, h0, boxHornCAD₁, boxHorn_lvl2_subtree false
      (mem_cutM11CAD_cells.2 (Or.inl rfl))]
    simp
  · have hjc : j.cast (by omega) = (1 : Fin 5) := Fin.ext hj
    rw [hcell1 j, hjc, h1, boxHornCAD₁, boxHorn_lvl2_subtree false
      (mem_cutM11CAD_cells.2 (Or.inr (Or.inl rfl)))]
    obtain ⟨h1', h2'⟩ := ne_out_of_mem xEqM1 (x := -1) (by simp) (by norm_num) (by norm_num)
    have h3' : xEqM1 ≠ xOpenM11 := fun h ↦ by
      have : (![-1] : Fin 1 → ℝ) ∈ xOpenM11 := h ▸ (by simp : (![-1] : Fin 1 → ℝ) ∈ xEqM1)
      simp at this
    have h4' : xEqM1 ≠ xEq1 := (ne_pos_of_mem xEqM1 (x := -1) (by simp) (by norm_num)).2
    simp [isSplit3, h1', h2', h3', h4']
  · have hjc : j.cast (by omega) = (2 : Fin 5) := Fin.ext hj
    rw [hcell1 j, hjc, h2, boxHornCAD₁, boxHorn_lvl2_subtree false
      (mem_cutM11CAD_cells.2 (Or.inr (Or.inr (Or.inl rfl))))]
    obtain ⟨h1', h2'⟩ := ne_out_of_mem xOpenM11 (x := 0)
      (by simp only [mem_xOpenM11, Matrix.cons_val_zero]; norm_num) (by norm_num) (by norm_num)
    simp [isSplit3, h1', h2']
  · have hjc : j.cast (by omega) = (3 : Fin 5) := Fin.ext hj
    rw [hcell1 j, hjc, h3, boxHornCAD₁, boxHorn_lvl2_subtree false
      (mem_cutM11CAD_cells.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]
    obtain ⟨h1', h2'⟩ := ne_out_of_mem xEq1 (x := 1) (by simp) (by norm_num) (by norm_num)
    simp [isSplit3, h1', h2']
  · have hjc : j.cast (by omega) = (4 : Fin 5) := Fin.ext hj
    rw [hcell1 j, hjc, h4, boxHornCAD₁, boxHorn_lvl2_subtree false
      (mem_cutM11CAD_cells.2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]
    simp

private theorem boxHornCAD₂_tree_eq :
    boxHornCAD₂.tree = .node 3 ![boxT0, boxT2, boxT2, boxT2, boxT3, boxT3, boxT0] := by
  rw [AdaptedCAD.tree_eq_subtreeFrom, AdaptedCAD.subtreeFrom_succ]
  have hl1' : boxHornCAD₂.toCAD.level (0 + 1) (by omega) = _ :=
    (boxHornCADOf_level1 true).trans cutM101CAD_eq_ofStacks
  obtain ⟨hcnt1, hcell1⟩ := CAD.stackCount_and_cell_of_eq_ofStacks hl1'
    (by rw [CAD.trivial_cells]; exact rfl)
  refine CADTree.node_eq_of_eq hcnt1 fun j ↦ ?_
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := cutM101CAD_stackCells
  have hj7 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 6 := by
    omega
  rcases hj7 with hj | hj | hj | hj | hj | hj | hj
  · have hjc : j.cast (by omega) = (0 : Fin 7) := Fin.ext hj
    rw [hcell1 j, hjc, h0, boxHornCAD₂, boxHorn_lvl2_subtree true
      (mem_cutM101CAD_cells.2 (Or.inl rfl))]
    simp
  · have hjc : j.cast (by omega) = (1 : Fin 7) := Fin.ext hj
    rw [hcell1 j, hjc, h1, boxHornCAD₂, boxHorn_lvl2_subtree true
      (mem_cutM101CAD_cells.2 (Or.inr (Or.inl rfl)))]
    obtain ⟨h1', h2'⟩ := ne_out_of_mem xEqM1 (x := -1) (by simp) (by norm_num) (by norm_num)
    obtain ⟨h3', h4'⟩ := ne_pos_of_mem xEqM1 (x := -1) (by simp) (by norm_num)
    simp [isSplit3, h1', h2', h3', h4']
  · have hjc : j.cast (by omega) = (2 : Fin 7) := Fin.ext hj
    rw [hcell1 j, hjc, h2, boxHornCAD₂, boxHorn_lvl2_subtree true
      (mem_cutM101CAD_cells.2 (Or.inr (Or.inr (Or.inl rfl))))]
    have hm : (![-1 / 2] : Fin 1 → ℝ) ∈ xOpenM10 := by
      simp only [mem_xOpenM10, Matrix.cons_val_zero]; norm_num
    obtain ⟨h1', h2'⟩ := ne_out_of_mem xOpenM10 hm (by norm_num) (by norm_num)
    obtain ⟨h3', h4'⟩ := ne_pos_of_mem xOpenM10 hm (by norm_num)
    simp [isSplit3, h1', h2', h3', h4']
  · have hjc : j.cast (by omega) = (3 : Fin 7) := Fin.ext hj
    rw [hcell1 j, hjc, h3, boxHornCAD₂, boxHorn_lvl2_subtree true
      (mem_cutM101CAD_cells.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]
    obtain ⟨h1', h2'⟩ := ne_out_of_mem xEq0 (x := 0) (by simp) (by norm_num) (by norm_num)
    obtain ⟨h3', h4'⟩ := ne_pos_of_mem xEq0 (x := 0) (by simp) (by norm_num)
    simp [isSplit3, h1', h2', h3', h4']
  · have hjc : j.cast (by omega) = (4 : Fin 7) := Fin.ext hj
    rw [hcell1 j, hjc, h4, boxHornCAD₂, boxHorn_lvl2_subtree true
      (mem_cutM101CAD_cells.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))]
    obtain ⟨h1', h2'⟩ := ne_out_of_mem xOpen01 (x := 1 / 2)
      (by simp only [mem_xOpen01, Matrix.cons_val_zero]; norm_num) (by norm_num) (by norm_num)
    simp [isSplit3, h1', h2']
  · have hjc : j.cast (by omega) = (5 : Fin 7) := Fin.ext hj
    rw [hcell1 j, hjc, h5, boxHornCAD₂, boxHorn_lvl2_subtree true
      (mem_cutM101CAD_cells.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))]
    obtain ⟨h1', h2'⟩ := ne_out_of_mem xEq1 (x := 1) (by simp) (by norm_num) (by norm_num)
    simp [isSplit3, h1', h2']
  · have hjc : j.cast (by omega) = (6 : Fin 7) := Fin.ext hj
    rw [hcell1 j, hjc, h6, boxHornCAD₂, boxHorn_lvl2_subtree true
      (mem_cutM101CAD_cells.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))]
    simp

/-! ### Unified non-lifting proof for `[i₁, 4]` on `boxHornCAD₁` and `boxHornCAD₂` -/

private theorem not_cadRedRule_boxHorn_4 (splitZero : Bool) (i₁ : ℕ) (C₁ : Set (Fin 1 → ℝ))
    (a₀ : ℝ) (ha₀_pos : 0 < a₀) (ha₀_mem : (![a₀] : Fin 1 → ℝ) ∈ C₁)
    (hC₁_sub : ∀ q ∈ C₁, -1 ≤ q 0 ∧ q 0 ≤ 1)
    (hC₁_split : ¬ (C₁ = xLtM1 ∨ C₁ = xGt1) ∧ isSplit3 splitZero C₁)
    (hi₁_lo : 1 ≤ i₁)
    (hi₁_hi :
      i₁ ≤ 2 * ((boxHornCADOf splitZero).toCAD.level (0 + 1) (by omega)).stackCount univ + 1)
    (hC₁_cell :
      ((boxHornCADOf splitZero).toCAD.level (0 + 1) (by omega)).stackCell univ ⟨i₁ - 1, by omega⟩ =
        C₁)
    (hC₁_mem : C₁ ∈ (boxLvl1CAD splitZero).cells)
    (hsub_tree : (boxHornCADOf splitZero).tree.subtree? [i₁] = some ⟨2, boxT3⟩)
    {𝒟 : AdaptedCAD boxHorn} (hrule : CADRedRule (boxHornCADOf splitZero) [i₁, 4] 𝒟) :
    False := by
  set 𝒞 := boxHornCADOf splitZero
  obtain ⟨hr, hcells⟩ := cadRedRule_iff.1 hrule
  have hleaf34 : [i₁, 3, 4] ∈ (𝒞.tree.reduce [i₁, 4]).leaves := by
    rw [CADTree.mem_leaves_iff, CADTree.memNodes_reduce_iff hr]
    refine ⟨⟨[i₁, 3, 4], ?_, by simp [psiMap_cons_cons, psiMap_singleton_cons]⟩, rfl⟩
    rw [CADTree.memNodes_iff, show [i₁, 3, 4] = [i₁] ++ [3, 4] from rfl,
      CADTree.subtree?_append hsub_tree]
    simp [boxT3, ft3fTree_eq, CADTree.subtree?_node_cons, CADTree.subtree?_nil]
  let E_m : Set (Fin 3 → ℝ) :=
    ⋃₀ {E | ∃ I ∈ 𝒞.tree.leaves, psiMap [i₁, 4] I = [i₁, 3, 4] ∧ 𝒞.toCAD.cellAt I = some E}
  have hEm_mem : E_m ∈ 𝒟.toCAD.cells := by
    rw [hcells, mem_mergedCellsOfRule]; exact ⟨[i₁, 3, 4], hleaf34, rfl⟩
  have hl2 : 𝒞.toCAD.level (0 + 1 + 1) (by omega) = boxLvl2CAD splitZero := by
    rw [CAD.level_project 𝒞.toCAD 2 le_rfl]
    change (CAD.ofStacks (boxLvl2CAD splitZero) _ _ _).project.level 2 le_rfl = _
    rw [CAD.project_ofStacks, CAD.level_self]
  obtain ⟨hcnt2, hcell2⟩ := CAD.stackCount_and_cell_of_eq_ofStacks hl2 hC₁_mem
  have hcnt2' : (𝒞.toCAD.level (0 + 1 + 1) (by omega)).stackCount C₁ = 3 := by
    rw [hcnt2]; simp [boxLvl2Count, hC₁_split.1, hC₁_split.2]
  have hcell_345 : ∀ i₂ ∈ ({3, 4, 5} : Set ℕ),
      ∃ D ∈ (boxLvl2CAD splitZero).cells,
        (∀ q : Fin 2 → ℝ, q ∈ D ↔ Fin.init q ∈ C₁ ∧
          if i₂ = 3 then -1 < q 1 ∧ q 1 < 0
          else if i₂ = 4 then q 1 = 0
          else 0 < q 1 ∧ q 1 < 1) ∧
        𝒞.toCAD.cellAt [i₁, i₂, 4] =
          some {p : Fin 3 → ℝ | Fin.init p ∈ D ∧
            p 2 = if i₂ = 4 then 1 + max (p 0) 0 else 1} := by
    intro i₂ hi₂
    have h1b : 1 ≤ i₁ ∧ i₁ ≤ 2 * (𝒞.toCAD.level (0 + 1) (by omega)).stackCount univ + 1 :=
      ⟨hi₁_lo, hi₁_hi⟩
    have h2b : 1 ≤ i₂ ∧ i₂ ≤ 2 * (𝒞.toCAD.level (0 + 1 + 1) (by omega)).stackCount C₁ + 1 := by
      rcases hi₂ with rfl | rfl | rfl <;> omega
    set D := (𝒞.toCAD.level (0 + 1 + 1) (by omega)).stackCell C₁ ⟨i₂ - 1, by omega⟩
    have hDmem : D ∈ (boxLvl2CAD splitZero).cells :=
      (Set.ext_iff.mp (congrArg CAD.cells hl2) _).mp
        ((𝒞.toCAD.level (0 + 1 + 1) (by omega)).stackCell_mem
          (by rw [hl2]; dsimp only [boxLvl2CAD]; rw [CAD.project_ofStacks]; exact hC₁_mem)
          ⟨i₂ - 1, by omega⟩)
    have hDsc : D = snocStackCell C₁ (fun r _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) r)
        ⟨i₂ - 1, by rcases hi₂ with rfl | rfl | rfl <;> omega⟩ := by
      dsimp only [D]
      rw [hcell2 ⟨i₂ - 1, by omega⟩]
      have hcnt3 : boxLvl2Count splitZero C₁ = 3 := by simp [boxLvl2Count, hC₁_split.1, hC₁_split.2]
      have hEq := snocStackCell_eq_of_stackFun_eq (C := C₁) (θ₁ := boxLvl2Theta splitZero C₁)
        (θ₂ := fun r _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) r) hcnt3
        (fun i x ↦ by simp [boxLvl2Theta, hC₁_split.1, hC₁_split.2])
        ((⟨i₂ - 1, by omega⟩ :
          Fin (2 * (𝒞.toCAD.level (0 + 1 + 1) (by omega)).stackCount C₁ + 1)).cast (by omega))
      simpa using hEq
    have hDchar : ∀ q : Fin 2 → ℝ, q ∈ D ↔ Fin.init q ∈ C₁ ∧
        if i₂ = 3 then -1 < q 1 ∧ q 1 < 0
        else if i₂ = 4 then q 1 = 0
        else 0 < q 1 ∧ q 1 < 1 := by
      intro q
      rw [hDsc]
      rcases hi₂ with rfl | rfl | rfl
      · simp only [↓reduceIte]
        rw [show (⟨3 - 1, _⟩ : Fin 7) = 2 from rfl, snocStackCell_of_even _ _ 2 (by decide),
          mem_snocSector]
        constructor
        · rintro ⟨hqC, h1, h2⟩
          exact ⟨hqC, by simpa using h1 0 (by decide), by simpa using h2 1 (by decide)⟩
        · rintro ⟨hqC, hy1, hy2⟩
          exact ⟨hqC, fun i hi ↦ by fin_cases i <;> simp_all,
            fun i hi ↦ by fin_cases i <;> simp_all; linarith⟩
      · simp only [show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
        rw [show (⟨4 - 1, _⟩ : Fin 7) = 3 from rfl, snocStackCell_of_odd _ _ 3 (by decide),
          mem_snocSection]
        exact ⟨fun ⟨hqC, hv⟩ ↦ ⟨hqC, by simpa using hv.symm⟩,
          fun ⟨hqC, hy⟩ ↦ ⟨hqC, by simpa using hy.symm⟩⟩
      · simp only [show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide, ↓reduceIte]
        rw [show (⟨5 - 1, _⟩ : Fin 7) = 4 from rfl, snocStackCell_of_even _ _ 4 (by decide),
          mem_snocSector]
        constructor
        · rintro ⟨hqC, h1, h2⟩
          exact ⟨hqC, by simpa using h1 1 (by decide), by simpa using h2 2 (by decide)⟩
        · rintro ⟨hqC, hy1, hy2⟩
          exact ⟨hqC, fun i hi ↦ by fin_cases i <;> simp_all; linarith,
            fun i hi ↦ by fin_cases i <;> simp_all⟩
    have hDsq : D ⊆ boxSquare := by
      intro q hq
      obtain ⟨hqC, hy⟩ := (hDchar q).1 hq
      obtain ⟨a, b⟩ := hC₁_sub _ hqC
      rcases hi₂ with rfl | rfl | rfl
      · simp only [↓reduceIte] at hy; exact ⟨a, b, hy.1.le, by linarith⟩
      · simp only [show (4 : ℕ) ≠ 3 by decide, ↓reduceIte] at hy
        exact ⟨a, b, by linarith, by linarith⟩
      · simp only [show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide, ↓reduceIte] at hy
        exact ⟨a, b, by linarith, hy.2.le⟩
    have hl3 : 𝒞.toCAD.level (0 + 1 + 1 + 1) le_rfl =
        CAD.ofStacks (boxLvl2CAD splitZero) boxLvl3Count boxLvl3Theta
          (fun D' hD' ↦ boxLvl3Stack_ok ((boxLvl2CAD splitZero).isCAD.isSemialgebraic hD')) := by
      rw [CAD.level_self]; rfl
    obtain ⟨hcnt3, hcell3⟩ := CAD.stackCount_and_cell_of_eq_ofStacks hl3 hDmem
    have hcnt3' : (𝒞.toCAD.level (0 + 1 + 1 + 1) le_rfl).stackCount D = 2 := by
      rw [hcnt3]; simp [boxLvl3Count, hDsq]
    have h3b : 1 ≤ 4 ∧ 4 ≤ 2 * (𝒞.toCAD.level (0 + 1 + 1 + 1) le_rfl).stackCount D + 1 := by omega
    refine ⟨D, hDmem, hDchar, ?_⟩
    rw [CAD.cellAt_eq_cellFrom, CAD.cellFrom_succ_cons]
    simp only [h1b, and_self, ↓reduceDIte]
    have hC₁_cell' : (𝒞.toCAD.level (0 + 1) (by omega)).stackCell univ ⟨i₁ - 1, by omega⟩ = C₁ :=
      hC₁_cell
    rw [hC₁_cell', CAD.cellFrom_succ_cons]
    simp only [h2b, and_self, ↓reduceDIte]
    change 𝒞.toCAD.cellFrom (k := 2) (d := 1) rfl D [4] = _
    rw [CAD.cellFrom_succ_cons]
    simp only [h3b, and_self, ↓reduceDIte, CAD.cellFrom_zero_nil]
    congr 1
    rw [hcell3 ⟨3, by omega⟩]
    have hcnt3_D : boxLvl3Count D = 2 := by simp [boxLvl3Count, hDsq]
    by_cases hi₂4 : i₂ = 4
    · subst hi₂4
      have hy0 : D ⊆ yZero := fun q hq ↦ by
        have h1 := ((hDchar q).1 hq).2
        simp only [show (4 : ℕ) ≠ 3 by decide, ↓reduceIte] at h1; exact mem_yZero.2 h1
      rw [snocStackCell_eq_of_stackFun_eq (C := D) (θ₁ := boxLvl3Theta D)
          (θ₂ := (![fun _ ↦ 0, hornRoof] : Fin 2 → D → ℝ)) hcnt3_D
          (fun i x ↦ by simp [boxLvl3Theta, hDsq, hy0])
          ((⟨3, by omega⟩ : Fin _).cast (by omega)),
        show (((⟨3, by omega⟩ : Fin _).cast (by omega)).cast (by omega) : Fin 5) = 3 from rfl,
        snocStackCell_of_odd _ _ 3 (by decide)]
      ext p; simp only [mem_snocSection, mem_ofPred_eq, ↓reduceIte]
      exact ⟨fun ⟨hpD, hv⟩ ↦ ⟨hpD, hv.symm⟩, fun ⟨hpD, hv⟩ ↦ ⟨hpD, hv.symm⟩⟩
    · have hny0 : ¬ D ⊆ yZero := fun hy0 ↦ by
        obtain ⟨q, hq⟩ := (boxLvl2CAD splitZero).isCAD.nonempty_of_mem hDmem
        have h1 := ((hDchar q).1 hq).2
        rcases hi₂ with rfl | rfl | rfl
        · simp only [↓reduceIte] at h1; linarith [mem_yZero.1 (hy0 hq)]
        · exact hi₂4 rfl
        · simp only [show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide, ↓reduceIte] at h1
          linarith [mem_yZero.1 (hy0 hq)]
      rw [snocStackCell_eq_of_stackFun_eq (C := D) (θ₁ := boxLvl3Theta D)
          (θ₂ := fun r _ ↦ (![0, 1] : Fin 2 → ℝ) r) hcnt3_D
          (fun i x ↦ by simp [boxLvl3Theta, hDsq, hny0])
          ((⟨3, by omega⟩ : Fin _).cast (by omega)),
        show (((⟨3, by omega⟩ : Fin _).cast (by omega)).cast (by omega) : Fin 5) = 3 from rfl,
        snocStackCell_of_odd _ _ 3 (by decide)]
      ext p; simp [mem_snocSection, hi₂4, eq_comm]
  have hEm_iff : ∀ p : Fin 3 → ℝ,
      p ∈ E_m ↔ Fin.init (Fin.init p) ∈ C₁ ∧ -1 < p 1 ∧ p 1 < 1 ∧
        p 2 = if p 1 = 0 then 1 + max (p 0) 0 else 1 := by
    intro p
    simp only [E_m, mem_sUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨E, ⟨I, hI_leaf, hpsi, hE⟩, hpE⟩
      obtain ⟨hmemI, hlenI⟩ := CADTree.mem_leaves_iff.1 hI_leaf
      rcases I with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
      · simp at hlenI
      · simp at hlenI
      · simp at hlenI
      · cases r with
        | cons _ _ => simp at hlenI
        | nil =>
          rw [psiMap_cons_cons] at hpsi
          have ha : a = i₁ := by
            split_ifs at hpsi with h
            · exact h
            · exact (List.cons.inj hpsi).1
          subst ha
          simp only [↓reduceIte, psiMap_singleton_cons] at hpsi
          have hc : c = 4 := by
            split_ifs at hpsi <;>
              exact (List.cons.inj (List.cons.inj hpsi).2).2 |> List.cons.inj |>.1
          subst hc
          have hb345 : b = 3 ∨ b = 4 ∨ b = 5 := by
            split_ifs at hpsi with h4 h4'
            · exact Or.inr (Or.inl h4)
            · have : b - 2 = 3 := (List.cons.inj (List.cons.inj hpsi).2).1; omega
            · have : b = 3 := (List.cons.inj (List.cons.inj hpsi).2).1; omega
          obtain ⟨D, _, hDchar, hcat⟩ := hcell_345 b (by rcases hb345 with rfl | rfl | rfl <;> simp)
          rw [hcat] at hE
          have hp := Option.some.inj hE ▸ hpE
          obtain ⟨hpD, hp2⟩ := hp
          obtain ⟨hpC, hy⟩ := (hDchar (Fin.init p)).1 hpD
          rcases hb345 with rfl | rfl | rfl
          · simp only [↓reduceIte] at hy hp2
            have hy1 : -1 < p 1 := hy.1
            have hy2 : p 1 < 0 := hy.2
            have hne : p 1 ≠ 0 := by linarith
            exact ⟨hpC, hy1, by linarith, by simp [hne, hp2]⟩
          · simp only [show (4 : ℕ) ≠ 3 by decide, ↓reduceIte] at hy hp2
            have hy0 : p 1 = 0 := hy
            exact ⟨hpC, by linarith, by linarith, by simp [hy0, hp2]⟩
          · simp only [show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide, ↓reduceIte] at hy hp2
            have hy1 : 0 < p 1 := hy.1
            have hy2 : p 1 < 1 := hy.2
            have hne : p 1 ≠ 0 := by linarith
            exact ⟨hpC, by linarith, hy2, by simp [hne, hp2]⟩
    · rintro ⟨hpC, hy1, hy2, hp2⟩
      rcases lt_trichotomy (p 1) 0 with hlt | heq | hgt
      · obtain ⟨D, _, hDchar, hcat⟩ := hcell_345 3 (by simp)
        refine ⟨_, ⟨[i₁, 3, 4], (𝒞.mem_tree_leaves_iff _).2 (by simp [hcat]),
          by simp [psiMap_cons_cons, psiMap_singleton_cons], hcat⟩, ?_⟩
        have hne : p 1 ≠ 0 := by linarith
        refine ⟨(hDchar (Fin.init p)).2 ⟨hpC, by simp [Fin.init, hy1, hlt]⟩, ?_⟩
        simp only [hne, ↓reduceIte] at hp2; exact hp2
      · obtain ⟨D, _, hDchar, hcat⟩ := hcell_345 4 (by simp)
        refine ⟨_, ⟨[i₁, 4, 4], (𝒞.mem_tree_leaves_iff _).2 (by simp [hcat]),
          by simp [psiMap_cons_cons, psiMap_singleton_cons], hcat⟩, ?_⟩
        refine ⟨(hDchar (Fin.init p)).2 ⟨hpC, by simp [Fin.init, heq]⟩, ?_⟩
        simp only [heq, ↓reduceIte] at hp2; exact hp2
      · obtain ⟨D, _, hDchar, hcat⟩ := hcell_345 5 (by simp)
        refine ⟨_, ⟨[i₁, 5, 4], (𝒞.mem_tree_leaves_iff _).2 (by simp [hcat]),
          by simp [psiMap_cons_cons, psiMap_singleton_cons], hcat⟩, ?_⟩
        have hne : p 1 ≠ 0 := by linarith
        refine ⟨(hDchar (Fin.init p)).2 ⟨hpC, by simp [Fin.init, hgt, hy2]⟩, ?_⟩
        simp only [hne, ↓reduceIte] at hp2; exact hp2
  have himg : Fin.init '' E_m = {q : Fin 2 → ℝ | Fin.init q ∈ C₁ ∧ -1 < q 1 ∧ q 1 < 1} := by
    ext q; simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨h1, h2, h3, _⟩ := (hEm_iff p).1 hp
      exact ⟨h1, h2, h3⟩
    · rintro ⟨hqC, hy1, hy2⟩
      refine ⟨Fin.snoc q (if q 1 = 0 then 1 + max (q 0) 0 else 1), ?_, by simp⟩
      refine (hEm_iff _).2 ⟨by simpa using hqC, by rw [snoc2_one]; exact hy1,
        by rw [snoc2_one]; exact hy2, by rw [snoc2_two, snoc2_one, snoc2_zero]⟩
  have hfib : ∀ q ∈ Fin.init '' E_m, ∃! z : ℝ, Fin.snoc q z ∈ E_m := by
    intro q hq
    rw [himg] at hq
    refine ⟨if q 1 = 0 then 1 + max (q 0) 0 else 1,
      (hEm_iff _).2 ⟨by simpa using hq.1, by rw [snoc2_one]; exact hq.2.1,
        by rw [snoc2_one]; exact hq.2.2, by rw [snoc2_two, snoc2_one, snoc2_zero]⟩,
      fun z hz ↦ ?_⟩
    have h := ((hEm_iff _).1 hz).2.2.2
    rwa [snoc2_two, snoc2_one, snoc2_zero] at h
  let x₀ : Fin 2 → ℝ := ![a₀, 0]
  let u : ℕ → Fin 2 → ℝ := fun k ↦ ![a₀, 1 / ((k : ℝ) + 2)]
  have hu_lim : Tendsto u atTop (𝓝 x₀) := by
    rw [tendsto_pi_nhds]
    intro i; fin_cases i
    · simp [u, x₀]
    · have h1 : Tendsto (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have heq : (fun k : ℕ ↦ u k 1) = fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
        funext k; simp only [u, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_add,
          Nat.cast_one]; ring_nf
      simpa [heq, x₀] using h1
  have hinit_x₀ : Fin.init x₀ = ![a₀] := by funext i; fin_cases i; rfl
  have hinit_u : ∀ k, Fin.init (u k) = ![a₀] := fun k ↦ by funext i; fin_cases i; rfl
  have hx₀ : x₀ ∈ Fin.init '' E_m := by
    rw [himg]; exact ⟨hinit_x₀ ▸ ha₀_mem, by simp [x₀], by simp [x₀]⟩
  have hu_mem : ∀ k, u k ∈ Fin.init '' E_m := fun k ↦ by
    rw [himg]
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hlt1 : 1 / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨hinit_u k ▸ ha₀_mem,
      by simp only [u, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith,
      by simp only [u, Matrix.cons_val_one, Matrix.cons_val_zero]; exact hlt1⟩
  have hz₀ : Fin.snoc x₀ (1 + a₀) ∈ E_m := by
    refine (hEm_iff _).2 ⟨by simpa [hinit_x₀] using ha₀_mem,
      by rw [snoc2_one]; simp [x₀], by rw [snoc2_one]; simp [x₀], ?_⟩
    rw [snoc2_two, snoc2_one, snoc2_zero]
    simp [x₀, max_eq_left ha₀_pos.le]
  have hw_mem : ∀ k : ℕ, Fin.snoc (u k) 1 ∈ E_m := fun k ↦ by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hlt1 : 1 / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    refine (hEm_iff _).2 ⟨by simpa [hinit_u k] using ha₀_mem,
      by rw [snoc2_one]; simp only [u, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith,
      by rw [snoc2_one]; simp only [u, Matrix.cons_val_one, Matrix.cons_val_zero]; exact hlt1, ?_⟩
    rw [snoc2_two, snoc2_one]
    have hne : u k 1 ≠ 0 := by
      simp only [u, Matrix.cons_val_one, Matrix.cons_val_zero]; exact ne_of_gt hpos
    simp [hne]
  have hw_not : ¬ Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (1 + a₀)) := fun h ↦ by
    have heq : (1 : ℝ) = 1 + a₀ := tendsto_nhds_unique tendsto_const_nhds h
    linarith
  exact not_mem_cells_of_discontinuous_graph hEm_mem hfib hx₀ hz₀ hu_mem hu_lim hw_mem hw_not

/-- `boxHornCAD₁` is minimal in `CAD(ℬ)`. -/
theorem isMinimalCAD_boxHornCAD₁ : IsMinimalCAD boxHornCAD₁ := by
  rw [isMinimalCAD_iff_normal]
  rintro ⟨𝒟, hred⟩
  obtain ⟨A, hrule⟩ := cadRed_iff.1 hred
  have hr := (cadRedRule_iff.1 hrule).1
  rw [boxHornCAD₁_tree_eq] at hr
  have hA : A = [3, 4] ∨ A = [4, 4] := by
    cases A with
    | nil => exact (not_isTreeRedRule_nil _ hr).elim
    | cons a rest =>
      cases rest with
      | nil =>
        rw [isTreeRedRule_singleton_iff] at hr
        obtain ⟨ha, h1, h2⟩ := hr
        have ha24 : a = 2 ∨ a = 4 := by omega
        rcases ha24 with rfl | rfl
        · cases h1
        · cases h2
      | cons b rest' =>
        rw [isTreeRedRule_cons_cons_iff] at hr
        obtain ⟨ha, hb⟩ := hr
        have ha5 : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
        rcases ha5 with rfl | rfl | rfl | rfl | rfl
        · exact (not_isTreeRedRule_boxT0 _ hb).elim
        · exact (not_isTreeRedRule_boxT2 _ hb).elim
        · rw [(isTreeRedRule_boxT3_iff _).1 hb]; exact Or.inl rfl
        · rw [(isTreeRedRule_boxT3_iff _).1 hb]; exact Or.inr rfl
        · exact (not_isTreeRedRule_boxT0 _ hb).elim
  obtain ⟨hcnt1, hcell1⟩ := CAD.stackCount_and_cell_of_eq_ofStacks
    ((boxHornCADOf_level1 false).trans cutM11CAD_eq_ofStacks)
    (by rw [CAD.trivial_cells]; exact rfl)
  obtain ⟨_, _, h2, h3, _⟩ := cutM11CAD_stackCells
  rcases hA with rfl | rfl
  · have h0m : (![0] : Fin 1 → ℝ) ∈ xOpenM11 := by
      simp only [mem_xOpenM11, Matrix.cons_val_zero]; norm_num
    obtain ⟨h1', h2'⟩ := ne_out_of_mem xOpenM11 h0m (by norm_num) (by norm_num)
    refine not_cadRedRule_boxHorn_4 false 3 xOpenM11 (1 / 2) (by norm_num)
      (by simp only [mem_xOpenM11, Matrix.cons_val_zero]; norm_num)
      (fun q hq ↦ ⟨(mem_xOpenM11.1 hq).1.le, (mem_xOpenM11.1 hq).2.le⟩)
      ⟨not_or.2 ⟨h1', h2'⟩, Or.inr ⟨rfl, Or.inl rfl⟩⟩
      (by omega) (by omega) (by rw [hcell1 ⟨2, by omega⟩]; simpa using h2)
      (mem_cutM11CAD_cells.2 (Or.inr (Or.inr (Or.inl rfl))))
      (by change boxHornCAD₁.tree.subtree? [3] = _; rw [boxHornCAD₁_tree_eq,
        CADTree.subtree?_node_cons]; simp [CADTree.subtree?_nil])
      hrule
  · obtain ⟨h1', h2'⟩ := ne_out_of_mem xEq1 (x := 1) (by simp) (by norm_num) (by norm_num)
    refine not_cadRedRule_boxHorn_4 false 4 xEq1 1 (by norm_num)
      (by simp) (fun q hq ↦ by have h := mem_xEq1.1 hq; exact ⟨by linarith, by linarith⟩)
      ⟨not_or.2 ⟨h1', h2'⟩, Or.inr ⟨rfl, Or.inr rfl⟩⟩
      (by omega) (by omega) (by rw [hcell1 ⟨3, by omega⟩]; simpa using h3)
      (mem_cutM11CAD_cells.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      (by change boxHornCAD₁.tree.subtree? [4] = _; rw [boxHornCAD₁_tree_eq,
        CADTree.subtree?_node_cons]; simp [CADTree.subtree?_nil])
      hrule

/-- `boxHornCAD₂` is minimal in `CAD(ℬ)`. -/
theorem isMinimalCAD_boxHornCAD₂ : IsMinimalCAD boxHornCAD₂ := by
  rw [isMinimalCAD_iff_normal]
  rintro ⟨𝒟, hred⟩
  obtain ⟨A, hrule⟩ := cadRed_iff.1 hred
  have hr := (cadRedRule_iff.1 hrule).1
  rw [boxHornCAD₂_tree_eq] at hr
  have hA : A = [5, 4] ∨ A = [6, 4] := by
    cases A with
    | nil => exact (not_isTreeRedRule_nil _ hr).elim
    | cons a rest =>
      cases rest with
      | nil =>
        rw [isTreeRedRule_singleton_iff] at hr
        obtain ⟨ha, h1, h2⟩ := hr
        have ha246 : a = 2 ∨ a = 4 ∨ a = 6 := by omega
        rcases ha246 with rfl | rfl | rfl
        · cases h1
        · cases h2
        · cases h2
      | cons b rest' =>
        rw [isTreeRedRule_cons_cons_iff] at hr
        obtain ⟨ha, hb⟩ := hr
        have ha7 : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
        rcases ha7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
          | exact (not_isTreeRedRule_boxT0 _ hb).elim
          | exact (not_isTreeRedRule_boxT2 _ hb).elim
          | (rw [(isTreeRedRule_boxT3_iff _).1 hb]; exact Or.inl rfl)
          | (rw [(isTreeRedRule_boxT3_iff _).1 hb]; exact Or.inr rfl)
  obtain ⟨hcnt1, hcell1⟩ := CAD.stackCount_and_cell_of_eq_ofStacks
    ((boxHornCADOf_level1 true).trans cutM101CAD_eq_ofStacks)
    (by rw [CAD.trivial_cells]; exact rfl)
  obtain ⟨_, _, _, _, h4, h5, _⟩ := cutM101CAD_stackCells
  rcases hA with rfl | rfl
  · have hp : (![1 / 2] : Fin 1 → ℝ) ∈ xOpen01 := by
      simp only [mem_xOpen01, Matrix.cons_val_zero]; norm_num
    obtain ⟨h1', h2'⟩ := ne_out_of_mem xOpen01 hp (by norm_num) (by norm_num)
    refine not_cadRedRule_boxHorn_4 true 5 xOpen01 (1 / 2) (by norm_num) hp
      (fun q hq ↦ ⟨by linarith [(mem_xOpen01.1 hq).1], (mem_xOpen01.1 hq).2.le⟩)
      ⟨not_or.2 ⟨h1', h2'⟩, Or.inl ⟨rfl, Or.inl rfl⟩⟩
      (by omega) (by omega) (by rw [hcell1 ⟨4, by omega⟩]; simpa using h4)
      (mem_cutM101CAD_cells.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      (by change boxHornCAD₂.tree.subtree? [5] = _; rw [boxHornCAD₂_tree_eq,
        CADTree.subtree?_node_cons]; simp [CADTree.subtree?_nil])
      hrule
  · obtain ⟨h1', h2'⟩ := ne_out_of_mem xEq1 (x := 1) (by simp) (by norm_num) (by norm_num)
    refine not_cadRedRule_boxHorn_4 true 6 xEq1 1 (by norm_num)
      (by simp) (fun q hq ↦ by have h := mem_xEq1.1 hq; exact ⟨by linarith, by linarith⟩)
      ⟨not_or.2 ⟨h1', h2'⟩, Or.inl ⟨rfl, Or.inr rfl⟩⟩
      (by omega) (by omega) (by rw [hcell1 ⟨5, by omega⟩]; simpa using h5)
      (mem_cutM101CAD_cells.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      (by change boxHornCAD₂.tree.subtree? [6] = _; rw [boxHornCAD₂_tree_eq,
        CADTree.subtree?_node_cons]; simp [CADTree.subtree?_nil])
      hrule

/-- The two minimal CADs `boxHornCAD₁` and `boxHornCAD₂` adapted to `ℬ` are distinct. -/
theorem boxHornCAD₁_ne_boxHornCAD₂ : boxHornCAD₁ ≠ boxHornCAD₂ := fun h ↦ by
  have ht := congrArg AdaptedCAD.tree h
  rw [boxHornCAD₁_tree_eq, boxHornCAD₂_tree_eq] at ht
  cases ht

/-- **Example (`main.tex:495`, closed bounded `ℬ`)**: the closed bounded semialgebraic set
`ℬ ⊆ ℝ³` admits no minimum adapted CAD. -/
theorem not_exists_minimumCAD_boxHorn :
    ¬ ∃ ℳ : AdaptedCAD boxHorn, IsMinimumCAD ℳ := by
  rw [← existsUnique_minimalCAD_iff_exists_minimumCAD]
  rintro ⟨ℳ, _, huniq⟩
  exact boxHornCAD₁_ne_boxHornCAD₂
    ((huniq boxHornCAD₁ isMinimalCAD_boxHornCAD₁).trans
      (huniq boxHornCAD₂ isMinimalCAD_boxHornCAD₂).symm)

/-- Higher-dimensional cylinder extension of the closed bounded example `ℬ` (`main.tex:494`):
for every `n ≥ 3`, `projFirst 3 hn ⁻¹' boxHorn` admits no minimum adapted CAD. -/
theorem not_exists_minimumCAD_boxHornN (n : ℕ) (hn : 3 ≤ n) :
    ¬ ∃ ℳ : AdaptedCAD (projFirst 3 hn ⁻¹' boxHorn), IsMinimumCAD ℳ :=
  not_exists_minimumCAD_preimage_projFirst
    ⟨boxHornCAD₁, boxHornCAD₂, isMinimalCAD_boxHornCAD₁, isMinimalCAD_boxHornCAD₂,
      boxHornCAD₁_ne_boxHornCAD₂⟩ n hn

end Papers.arxiv_2411_13218
