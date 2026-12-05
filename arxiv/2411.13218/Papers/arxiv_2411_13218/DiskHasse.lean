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

public import Papers.arxiv_2411_13218.DiskExample
import Papers.arxiv_2411_13218.Minimal
import Papers.arxiv_2411_13218.Restrict
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Example `\ref{ex:hasseDisk}`: The Unit Disk CAD `𝒞''` and Reduction `Φ₄₆`

This module formalizes Example `\ref{ex:hasseDisk}` of *On Minimal and Minimum Cylindrical
Algebraic Decompositions* (`arXiv:2411.13218`, `main.tex:634–645`): starting from `𝒞'`
(`diskCAD'`), adding the semialgebraic section `f(x) = 1 - (2(x² - 1))⁻¹` over `(-1, 0)`, `{0}`,
and `(0, 1)` yields `𝒞''` (`diskCAD''`, 29 cells), whose tree reduction rules are
`{Ψ₄, Ψ₃₆, Ψ₄₆, Ψ₅₆}` and for which `Φ₄₆` lifts to a CAD reduction removing the section point
`f(0) = 3/2` over `{0}` (`diskCAD''_red`, 27 cells).

## Main definitions

* `Papers.arxiv_2411_13218.diskCAD''`: the 29-cell adapted CAD `𝒞''` of `unitDisk`.
* `Papers.arxiv_2411_13218.diskCAD''_red`: the 27-cell `Φ₄₆`-reduct of `𝒞''`.

## Main results

* `Papers.arxiv_2411_13218.isTreeRedRule_diskCAD''_iff`:
  `Red(Tree(𝒞'')) = {Ψ₄, Ψ₃₆, Ψ₄₆, Ψ₅₆}`.
* `Papers.arxiv_2411_13218.cadRedRule_diskCAD''_46`: `CADRedRule diskCAD'' [4, 6] diskCAD''_red`.
-/

open Set Function

public section

namespace Papers.arxiv_2411_13218

/-! ### Extra section `f(x) = 1 - (2(x² - 1))⁻¹` and 3-section stack over `C ⊆ (-1, 1)` -/

private noncomputable def diskExtra {C : Set (Fin 1 → ℝ)} (p : C) : ℝ :=
  1 - (2 * (p.1 0 ^ 2 - 1))⁻¹

private theorem circleUpper_lt_diskExtra {x : ℝ} (h : -1 < x ∧ x < 1) :
    Real.sqrt (1 - x ^ 2) < 1 - (2 * (x ^ 2 - 1))⁻¹ := by
  have hsq : Real.sqrt (1 - x ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith
  have hneg : 2 * (x ^ 2 - 1) < 0 := by nlinarith
  have hinv : (2 * (x ^ 2 - 1))⁻¹ < 0 := inv_lt_zero.2 hneg
  linarith

private theorem circleTriple_semialgebraic {C : Set (Fin 1 → ℝ)}
    (hC : TauCeti.IsSemialgebraic C) (hsub : C ⊆ xOpenM11) :
    IsSnocSemialgebraicStack C (![circleLower, circleUpper, diskExtra] : Fin 3 → C → ℝ) := by
  have hpair := circlePair_semialgebraic hC hsub
  have hopen : ∀ {p : Fin 2 → ℝ}, Fin.init p ∈ C → -1 < p 0 ∧ p 0 < 1 :=
    fun {p} hpC ↦ mem_xOpenM11.1 (hsub hpC)
  let P : MvPolynomial (Fin 2) ℝ :=
    2 * (1 - MvPolynomial.X 0 ^ 2) * (MvPolynomial.X 1 - 1) - 1
  have hP_eval : ∀ p : Fin 2 → ℝ,
      MvPolynomial.eval p P = 2 * (1 - p 0 ^ 2) * (p 1 - 1) - 1 := fun p ↦ by
    simp [P]
  have hP_eq : TauCeti.IsSemialgebraic {p : Fin 2 → ℝ | 2 * (1 - p 0 ^ 2) * (p 1 - 1) - 1 = 0} := by
    simpa [hP_eval] using TauCeti.isSemialgebraic_eval_eq_zero P
  have hP_lt : TauCeti.IsSemialgebraic {p : Fin 2 → ℝ | 2 * (1 - p 0 ^ 2) * (p 1 - 1) - 1 < 0} := by
    simpa [hP_eval] using TauCeti.isSemialgebraic_eval_neg P
  have hP_gt : TauCeti.IsSemialgebraic {p : Fin 2 → ℝ | 0 < 2 * (1 - p 0 ^ 2) * (p 1 - 1) - 1} := by
    simpa [hP_eval] using TauCeti.isSemialgebraic_eval_pos P
  let Q : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
  have hQ : ∀ p : Fin 2 → ℝ, MvPolynomial.eval p Q = p 0 ^ 2 + p 1 ^ 2 := fun p ↦ by simp [Q]
  have hC_gt : TauCeti.IsSemialgebraic {p : Fin 2 → ℝ | 1 < p 0 ^ 2 + p 1 ^ 2} := by
    simpa [hQ] using TauCeti.isSemialgebraic_eval_lt 1 Q
  have hEx_iff : ∀ {x y : ℝ}, -1 < x ∧ x < 1 →
      (1 - (2 * (x ^ 2 - 1))⁻¹ = y ↔ 2 * (1 - x ^ 2) * (y - 1) - 1 = 0) ∧
      (y < 1 - (2 * (x ^ 2 - 1))⁻¹ ↔ 2 * (1 - x ^ 2) * (y - 1) - 1 < 0) ∧
      (1 - (2 * (x ^ 2 - 1))⁻¹ < y ↔ 0 < 2 * (1 - x ^ 2) * (y - 1) - 1) := by
    intro x y hx
    have hpos : 0 < 2 * (1 - x ^ 2) := by nlinarith
    have hne : 2 * (1 - x ^ 2) ≠ 0 := ne_of_gt hpos
    have hrew : 1 - (2 * (x ^ 2 - 1))⁻¹ = 1 + (2 * (1 - x ^ 2))⁻¹ := by
      have : 2 * (x ^ 2 - 1) = -(2 * (1 - x ^ 2)) := by ring
      rw [this, inv_neg]; ring
    rw [hrew]
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h
        have h1 : (2 * (1 - x ^ 2))⁻¹ = y - 1 := by linarith
        have := congrArg (fun t ↦ 2 * (1 - x ^ 2) * t) h1
        rw [mul_inv_cancel₀ hne] at this; linarith
      · intro h
        have h1 : 2 * (1 - x ^ 2) * (y - 1) = 1 := by linarith
        have := congrArg (fun t ↦ (2 * (1 - x ^ 2))⁻¹ * t) h1
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul, mul_one] at this; linarith
    · constructor
      · intro h
        have h1 : y - 1 < (2 * (1 - x ^ 2))⁻¹ := by linarith
        have := mul_lt_mul_of_pos_left h1 hpos
        rw [mul_inv_cancel₀ hne] at this; linarith
      · intro h
        have h1 : 2 * (1 - x ^ 2) * (y - 1) < 1 := by linarith
        have hinv : 0 < (2 * (1 - x ^ 2))⁻¹ := inv_pos.2 hpos
        have := mul_lt_mul_of_pos_left h1 hinv
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul, mul_one] at this; linarith
    · constructor
      · intro h
        have h1 : (2 * (1 - x ^ 2))⁻¹ < y - 1 := by linarith
        have := mul_lt_mul_of_pos_left h1 hpos
        rw [mul_inv_cancel₀ hne] at this; linarith
      · intro h
        have h1 : 1 < 2 * (1 - x ^ 2) * (y - 1) := by linarith
        have hinv : 0 < (2 * (1 - x ^ 2))⁻¹ := inv_pos.2 hpos
        have := mul_lt_mul_of_pos_left h1 hinv
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul, mul_one] at this; linarith
  refine ⟨fun i ↦ ?_, fun x i j hij ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    · exact hpair.continuous 0
    · exact hpair.continuous 1
    · refine continuous_const.sub (Continuous.inv₀
        (continuous_const.mul ((((continuous_apply 0).comp continuous_subtype_val).pow 2).sub
          continuous_const)) fun x ↦ ?_)
      have hx := mem_xOpenM11.1 (hsub x.2); nlinarith
  · fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact hpair.strictMono x (by decide : (0 : Fin 2) < 1)
    · exact lt_trans (hpair.strictMono x (by decide : (0 : Fin 2) < 1))
        (by simpa [circleUpper_eq, diskExtra] using
          circleUpper_lt_diskExtra (mem_xOpenM11.1 (hsub x.2)))
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · simpa [circleUpper_eq, diskExtra] using
        circleUpper_lt_diskExtra (mem_xOpenM11.1 (hsub x.2))
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
  · fin_cases i
    · change TauCeti.IsSemialgebraic
        (snocSection C (![circleLower, circleUpper, diskExtra] : Fin 3 → C → ℝ) 0)
      have heq : snocSection C (![circleLower, circleUpper, diskExtra] : Fin 3 → C → ℝ) 0 =
          snocSection C (![circleLower, circleUpper] : Fin 2 → C → ℝ) 0 := by
        ext p; simp [mem_snocSection]
      rw [heq]; exact hpair.isSemialgebraic_section 0
    · change TauCeti.IsSemialgebraic
        (snocSection C (![circleLower, circleUpper, diskExtra] : Fin 3 → C → ℝ) 1)
      have heq : snocSection C (![circleLower, circleUpper, diskExtra] : Fin 3 → C → ℝ) 1 =
          snocSection C (![circleLower, circleUpper] : Fin 2 → C → ℝ) 1 := by
        ext p; simp [mem_snocSection]
      rw [heq]; exact hpair.isSemialgebraic_section 1
    · change TauCeti.IsSemialgebraic
        (snocSection C (![circleLower, circleUpper, diskExtra] : Fin 3 → C → ℝ) 2)
      have heq : snocSection C (![circleLower, circleUpper, diskExtra] : Fin 3 → C → ℝ) 2 =
          Fin.init ⁻¹' C ∩ {p | 2 * (1 - p 0 ^ 2) * (p 1 - 1) - 1 = 0} := by
        ext p
        simp only [mem_snocSection, mem_inter_iff, mem_preimage, mem_ofPred_eq, Matrix.cons_val_two]
        change (∃ _ : Fin.init p ∈ C, 1 - (2 * (p 0 ^ 2 - 1))⁻¹ = p 1) ↔ _
        exact ⟨fun ⟨hpC, h⟩ ↦ ⟨hpC, (hEx_iff (hopen hpC)).1.1 h⟩,
          fun ⟨hpC, h⟩ ↦ ⟨hpC, (hEx_iff (hopen hpC)).1.2 h⟩⟩
      rw [heq]
      exact (isSemialgebraic_preimage_init hC).inter hP_eq
  · fin_cases j
    · change TauCeti.IsSemialgebraic
        (snocSector C (![circleLower, circleUpper, diskExtra] : Fin 3 → C → ℝ) 0)
      have heq : snocSector C (![circleLower, circleUpper, diskExtra] : Fin 3 → C → ℝ) 0 =
          snocSector C (![circleLower, circleUpper] : Fin 2 → C → ℝ) 0 := by
        ext p; simp only [mem_snocSector]
        constructor
        · rintro ⟨hpC, -, h2⟩
          refine ⟨hpC, fun i hi ↦ by exfalso; fin_cases i <;> simp at hi, fun i _ ↦ ?_⟩
          fin_cases i
          · exact h2 0 (by decide)
          · exact h2 1 (by decide)
        · rintro ⟨hpC, -, h2⟩
          refine ⟨hpC, fun i hi ↦ by exfalso; fin_cases i <;> simp at hi, fun i _ ↦ ?_⟩
          fin_cases i
          · exact h2 0 (by decide)
          · exact h2 1 (by decide)
          · exact lt_trans (h2 1 (by decide))
              (by simpa [circleUpper_eq, diskExtra] using
                circleUpper_lt_diskExtra (mem_xOpenM11.1 (hsub hpC)))
      rw [heq]; exact hpair.isSemialgebraic_sector 0
    · change TauCeti.IsSemialgebraic
        (snocSector C (![circleLower, circleUpper, diskExtra] : Fin 3 → C → ℝ) 1)
      have heq : snocSector C (![circleLower, circleUpper, diskExtra] : Fin 3 → C → ℝ) 1 =
          snocSector C (![circleLower, circleUpper] : Fin 2 → C → ℝ) 1 := by
        ext p; simp only [mem_snocSector]
        constructor
        · rintro ⟨hpC, h1, h2⟩
          refine ⟨hpC, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
          · fin_cases i
            · exact h1 0 (by decide)
            · simp at hi
          · fin_cases i
            · simp at hi
            · exact h2 1 (by decide)
        · rintro ⟨hpC, h1, h2⟩
          refine ⟨hpC, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
          · fin_cases i
            · exact h1 0 (by decide)
            · simp at hi
            · simp at hi
          · fin_cases i
            · simp at hi
            · exact h2 1 (by decide)
            · exact lt_trans (h2 1 (by decide))
                (by simpa [circleUpper_eq, diskExtra] using
                  circleUpper_lt_diskExtra (mem_xOpenM11.1 (hsub hpC)))
      rw [heq]; exact hpair.isSemialgebraic_sector 1
    · change TauCeti.IsSemialgebraic
        (snocSector C (![circleLower, circleUpper, diskExtra] : Fin 3 → C → ℝ) 2)
      have heq : snocSector C (![circleLower, circleUpper, diskExtra] : Fin 3 → C → ℝ) 2 =
          Fin.init ⁻¹' C ∩ {p | 0 < p 1} ∩ {p | 1 < p 0 ^ 2 + p 1 ^ 2} ∩
            {p | 2 * (1 - p 0 ^ 2) * (p 1 - 1) - 1 < 0} := by
        ext p
        simp only [mem_snocSector, mem_inter_iff, mem_preimage, mem_ofPred_eq]
        constructor
        · rintro ⟨hpC, h1, h2⟩
          have hp0 := hopen hpC
          have hgt : Real.sqrt (1 - p 0 ^ 2) < p 1 := by
            simpa [circleUpper_eq, Fin.init] using h1 1 (by decide)
          have hlt : p 1 < 1 - (2 * (p 0 ^ 2 - 1))⁻¹ := by
            simpa [diskExtra, Fin.init] using h2 2 (by decide)
          have hnn : 0 ≤ 1 - p 0 ^ 2 := by nlinarith
          have hpos : 0 < Real.sqrt (1 - p 0 ^ 2) := sqrt_pos_of_openM11 hp0
          have hsq : Real.sqrt (1 - p 0 ^ 2) ^ 2 < p 1 ^ 2 := by nlinarith
          rw [Real.sq_sqrt hnn] at hsq
          exact ⟨⟨⟨hpC, by linarith⟩, by nlinarith⟩, (hEx_iff hp0).2.1.1 hlt⟩
        · rintro ⟨⟨⟨hpC, h1⟩, hgt⟩, hex⟩
          have hp0 := hopen hpC
          have hnn : 0 ≤ 1 - p 0 ^ 2 := by nlinarith
          have hgt' : Real.sqrt (1 - p 0 ^ 2) < p 1 := by
            have hsq : Real.sqrt (1 - p 0 ^ 2) ^ 2 < p 1 ^ 2 := by
              rw [Real.sq_sqrt hnn]; nlinarith
            nlinarith [Real.sqrt_nonneg (1 - p 0 ^ 2)]
          have hlt' : p 1 < 1 - (2 * (p 0 ^ 2 - 1))⁻¹ := (hEx_iff hp0).2.1.2 hex
          refine ⟨hpC, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
          · fin_cases i
            · have hpos := sqrt_pos_of_openM11 hp0
              simpa [circleLower_eq, Fin.init] using lt_trans (by linarith) hgt'
            · simpa [circleUpper_eq, Fin.init] using hgt'
            · simp at hi
          · fin_cases i
            · simp at hi
            · simp at hi
            · simpa [diskExtra, Fin.init] using hlt'
      rw [heq]
      exact (((isSemialgebraic_preimage_init hC).inter (isSemialgebraic_coord_gt 1 0)).inter
        hC_gt).inter hP_lt
    · change TauCeti.IsSemialgebraic
        (snocSector C (![circleLower, circleUpper, diskExtra] : Fin 3 → C → ℝ) 3)
      have heq : snocSector C (![circleLower, circleUpper, diskExtra] : Fin 3 → C → ℝ) 3 =
          Fin.init ⁻¹' C ∩ {p | 0 < 2 * (1 - p 0 ^ 2) * (p 1 - 1) - 1} := by
        ext p
        simp only [mem_snocSector, mem_inter_iff, mem_preimage, mem_ofPred_eq]
        constructor
        · rintro ⟨hpC, h1, -⟩
          have hp0 := hopen hpC
          have hgt : 1 - (2 * (p 0 ^ 2 - 1))⁻¹ < p 1 := by
            simpa [diskExtra, Fin.init] using h1 2 (by decide)
          exact ⟨hpC, (hEx_iff hp0).2.2.1 hgt⟩
        · rintro ⟨hpC, hex⟩
          have hp0 := hopen hpC
          have hgt : 1 - (2 * (p 0 ^ 2 - 1))⁻¹ < p 1 := (hEx_iff hp0).2.2.2 hex
          have hup := circleUpper_lt_diskExtra hp0
          have hpos := sqrt_pos_of_openM11 hp0
          refine ⟨hpC, fun i _ ↦ ?_, fun i hi ↦ by exfalso; fin_cases i <;> simp at hi⟩
          fin_cases i
          · simpa [circleLower_eq, Fin.init] using (by linarith : -Real.sqrt (1 - p 0 ^ 2) < p 1)
          · simpa [circleUpper_eq, Fin.init] using lt_trans hup hgt
          · simpa [diskExtra, Fin.init] using hgt
      rw [heq]
      exact (isSemialgebraic_preimage_init hC).inter hP_gt

private theorem disk_triple_cell_rel {C : Set (Fin 1 → ℝ)} (hsub : C ⊆ xOpenM11) :
    let θ : Fin 3 → C → ℝ := ![circleLower, circleUpper, diskExtra]
    Disjoint (snocStackCell C θ 0) unitDisk ∧
    snocStackCell C θ 1 ⊆ unitDisk ∧
    snocStackCell C θ 2 ⊆ unitDisk ∧
    snocStackCell C θ 3 ⊆ unitDisk ∧
    Disjoint (snocStackCell C θ 4) unitDisk ∧
    Disjoint (snocStackCell C θ 5) unitDisk ∧
    Disjoint (snocStackCell C θ 6) unitDisk := by
  dsimp only
  have hopen : ∀ {p : Fin 2 → ℝ}, Fin.init p ∈ C → -1 < p 0 ∧ p 0 < 1 :=
    fun {p} hpC ↦ mem_xOpenM11.1 (hsub hpC)
  obtain ⟨hd0, hs1, hs2, hs3, -⟩ := disk_pair_cell_rel hsub
  refine ⟨?_, ?_, ?_, ?_, disjoint_left.2 fun p hp1 hp2 ↦ ?_,
    disjoint_left.2 fun p hp1 hp2 ↦ ?_, disjoint_left.2 fun p hp1 hp2 ↦ ?_⟩
  · refine disjoint_left.2 fun p hp1 hp2 ↦ disjoint_left.1 hd0 ?_ hp2
    rw [snocStackCell_of_even _ _ 0 (by decide), mem_snocSector] at hp1 ⊢
    refine ⟨hp1.1, fun i hi ↦ by exfalso; fin_cases i <;> simp at hi, fun i _ ↦ ?_⟩
    fin_cases i
    · exact hp1.2.2 0 (by decide)
    · exact hp1.2.2 1 (by decide)
  · intro p hp; apply hs1
    rw [snocStackCell_of_odd _ _ 1 (by decide), mem_snocSection] at hp ⊢; exact hp
  · intro p hp; apply hs2
    rw [snocStackCell_of_even _ _ 2 (by decide), mem_snocSector] at hp ⊢
    refine ⟨hp.1, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases i
      · exact hp.2.1 0 (by decide)
      · simp at hi
    · fin_cases i
      · simp at hi
      · exact hp.2.2 1 (by decide)
  · intro p hp; apply hs3
    rw [snocStackCell_of_odd _ _ 3 (by decide), mem_snocSection] at hp ⊢; exact hp
  · rw [snocStackCell_of_even _ _ 4 (by decide), mem_snocSector] at hp1
    have hp0 := hopen hp1.1
    have hgt : Real.sqrt (1 - p 0 ^ 2) < p 1 := by
      simpa [circleUpper_eq, Fin.init] using hp1.2.1 1 (by decide)
    have hnn : 0 ≤ 1 - p 0 ^ 2 := by nlinarith
    have hsq : Real.sqrt (1 - p 0 ^ 2) ^ 2 < p 1 ^ 2 := by
      nlinarith [Real.sqrt_nonneg (1 - p 0 ^ 2)]
    rw [Real.sq_sqrt hnn] at hsq
    have hd : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := mem_unitDisk.1 hp2; nlinarith
  · rw [snocStackCell_of_odd _ _ 5 (by decide), mem_snocSection] at hp1
    have hp0 := hopen hp1.1
    have h1 : 1 - (2 * (p 0 ^ 2 - 1))⁻¹ = p 1 := by simpa [diskExtra, Fin.init] using hp1.2
    have hgt : Real.sqrt (1 - p 0 ^ 2) < p 1 := h1 ▸ circleUpper_lt_diskExtra hp0
    have hnn : 0 ≤ 1 - p 0 ^ 2 := by nlinarith
    have hsq : Real.sqrt (1 - p 0 ^ 2) ^ 2 < p 1 ^ 2 := by
      nlinarith [Real.sqrt_nonneg (1 - p 0 ^ 2)]
    rw [Real.sq_sqrt hnn] at hsq
    have hd : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := mem_unitDisk.1 hp2; nlinarith
  · rw [snocStackCell_of_even _ _ 6 (by decide), mem_snocSector] at hp1
    have hp0 := hopen hp1.1
    have hgt1 : 1 - (2 * (p 0 ^ 2 - 1))⁻¹ < p 1 := by
      simpa [diskExtra, Fin.init] using hp1.2.1 2 (by decide)
    have hgt : Real.sqrt (1 - p 0 ^ 2) < p 1 :=
      lt_trans (circleUpper_lt_diskExtra hp0) hgt1
    have hnn : 0 ≤ 1 - p 0 ^ 2 := by nlinarith
    have hsq : Real.sqrt (1 - p 0 ^ 2) ^ 2 < p 1 ^ 2 := by
      nlinarith [Real.sqrt_nonneg (1 - p 0 ^ 2)]
    rw [Real.sq_sqrt hnn] at hsq
    have hd : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := mem_unitDisk.1 hp2; nlinarith

/-! ### Construction of `diskCAD''` (`𝒞''`) and `diskCAD''_red` (`Φ₄₆(𝒞'')`) -/

private noncomputable def diskCount'' (withMid : Bool) (C : Set (Fin 1 → ℝ)) : ℕ :=
  @ite _ (C = xEqM1 ∨ C = xEq1) (Classical.propDecidable _) 1
    (@ite _ (C ⊆ xOpenM11) (Classical.propDecidable _)
      (@ite _ (withMid = false ∧ C = xEq0) (Classical.propDecidable _) 2 3) 0)

private theorem diskCount''_eq_two {withMid : Bool} {C : Set (Fin 1 → ℝ)}
    (h1 : ¬ (C = xEqM1 ∨ C = xEq1)) (h2 : C ⊆ xOpenM11) (h3 : withMid = false ∧ C = xEq0) :
    diskCount'' withMid C = 2 := by
  simp only [diskCount'', h1, h2, ↓reduceIte]; simp only [h3, and_self, ↓reduceIte]

private theorem diskCount''_eq_three {withMid : Bool} {C : Set (Fin 1 → ℝ)}
    (h1 : ¬ (C = xEqM1 ∨ C = xEq1)) (h2 : C ⊆ xOpenM11) (h3 : ¬ (withMid = false ∧ C = xEq0)) :
    diskCount'' withMid C = 3 := by
  simp only [diskCount'', h1, h2, h3, ↓reduceIte]

private noncomputable def diskTheta'' (withMid : Bool) (C : Set (Fin 1 → ℝ)) :
    Fin (diskCount'' withMid C) → C → ℝ :=
  @dite _ (C = xEqM1 ∨ C = xEq1) (Classical.propDecidable _)
    (fun _ ↦ fun _ _ ↦ 0)
    (fun h1 ↦
      @dite _ (C ⊆ xOpenM11) (Classical.propDecidable _)
        (fun h2 ↦
          @dite _ (withMid = false ∧ C = xEq0) (Classical.propDecidable _)
            (fun h3 ↦ fun i ↦ (![circleLower, circleUpper] : Fin 2 → C → ℝ)
              (i.cast (diskCount''_eq_two h1 h2 h3)))
            (fun h3 ↦ fun i ↦ (![circleLower, circleUpper, diskExtra] : Fin 3 → C → ℝ)
              (i.cast (diskCount''_eq_three h1 h2 h3))))
        (fun h2 ↦ fun i ↦ Fin.elim0 (i.cast (by simp [diskCount'', h1, h2]))))

private theorem diskTheta''_eq_two {withMid : Bool} {C : Set (Fin 1 → ℝ)}
    (h1 : ¬ (C = xEqM1 ∨ C = xEq1)) (h2 : C ⊆ xOpenM11) (h3 : withMid = false ∧ C = xEq0)
    (i : Fin (diskCount'' withMid C)) (x : C) :
    diskTheta'' withMid C i x =
      (![circleLower, circleUpper] : Fin 2 → C → ℝ) (i.cast (diskCount''_eq_two h1 h2 h3)) x := by
  simp only [diskTheta'', h1, h2, ↓reduceDIte]; simp only [h3, and_self, ↓reduceDIte]

private theorem diskTheta''_eq_three {withMid : Bool} {C : Set (Fin 1 → ℝ)}
    (h1 : ¬ (C = xEqM1 ∨ C = xEq1)) (h2 : C ⊆ xOpenM11) (h3 : ¬ (withMid = false ∧ C = xEq0))
    (i : Fin (diskCount'' withMid C)) (x : C) :
    diskTheta'' withMid C i x =
      (![circleLower, circleUpper, diskExtra] : Fin 3 → C → ℝ)
        (i.cast (diskCount''_eq_three h1 h2 h3)) x := by
  simp only [diskTheta'', h1, h2, h3, ↓reduceDIte]

private theorem diskStack''_ok (withMid : Bool) {C : Set (Fin 1 → ℝ)}
    (hC : TauCeti.IsSemialgebraic C) :
    IsSnocSemialgebraicStack C (diskTheta'' withMid C) := by
  by_cases h1 : C = xEqM1 ∨ C = xEq1
  · have hst := isSnocSemialgebraicStack_const hC (fun _ : Fin 1 ↦ 0)
      (fun a b hab ↦ absurd hab (by omega))
    have heq : diskTheta'' withMid C = fun i ↦ (fun (_ : Fin 1) (_ : C) ↦ (0 : ℝ))
        (i.cast (by simp [diskCount'', h1])) := by
      funext i x; simp [diskTheta'', h1]
    rw [heq]; exact hst.cast (by simp [diskCount'', h1])
  · by_cases h2 : C ⊆ xOpenM11
    · by_cases h3 : withMid = false ∧ C = xEq0
      · have hst := circlePair_semialgebraic hC h2
        have heq : diskTheta'' withMid C =
            fun i ↦ (![circleLower, circleUpper] : Fin 2 → C → ℝ)
              (i.cast (diskCount''_eq_two h1 h2 h3)) := by
          funext i x; exact diskTheta''_eq_two h1 h2 h3 i x
        rw [heq]; exact hst.cast (diskCount''_eq_two h1 h2 h3).symm
      · have hst := circleTriple_semialgebraic hC h2
        have heq : diskTheta'' withMid C =
            fun i ↦ (![circleLower, circleUpper, diskExtra] : Fin 3 → C → ℝ)
              (i.cast (diskCount''_eq_three h1 h2 h3)) := by
          funext i x; exact diskTheta''_eq_three h1 h2 h3 i x
        rw [heq]; exact hst.cast (diskCount''_eq_three h1 h2 h3).symm
    · have hst := isSnocSemialgebraicStack_empty hC
      have heq : diskTheta'' withMid C =
          fun i ↦ Fin.elim0 (i.cast (by simp [diskCount'', h1, h2])) := by
        funext i x; simp [diskTheta'', h1, h2]
      rw [heq]; exact hst.cast (by simp [diskCount'', h1, h2])

private theorem diskStack''_adapted (withMid : Bool) {C : Set (Fin 1 → ℝ)}
    (hC : C ∈ cutM101CAD.cells) (idx : Fin (2 * diskCount'' withMid C + 1)) :
    snocStackCell C (diskTheta'' withMid C) idx ⊆ unitDisk ∨
      Disjoint (snocStackCell C (diskTheta'' withMid C) idx) unitDisk := by
  by_cases h1 : C = xEqM1 ∨ C = xEq1
  · have hq : ∀ q ∈ C, q 0 ^ 2 = 1 := by
      intro q hq
      rcases h1 with rfl | rfl
      · rw [mem_xEqM1.1 hq]; norm_num
      · rw [mem_xEq1.1 hq]; norm_num
    have hcnt : diskCount'' withMid C = 1 := by simp [diskCount'', h1]
    have hEq := snocStackCell_eq_of_stackFun_eq (C := C) (θ₁ := diskTheta'' withMid C)
      (θ₂ := fun (_ : Fin 1) (_ : C) ↦ (0 : ℝ)) hcnt
      (fun i x ↦ by simp [diskTheta'', h1]) idx
    rw [hEq]
    obtain ⟨hd0, hs1, hd2⟩ := disk_const0_cell_rel hq
    have h3 : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 := by omega
    rcases h3 with h | h | h
    · exact Or.inr (by rw [show idx.cast (by omega) = (0 : Fin 3) from Fin.ext h]; exact hd0)
    · exact Or.inl (by rw [show idx.cast (by omega) = (1 : Fin 3) from Fin.ext h]; exact hs1)
    · exact Or.inr (by rw [show idx.cast (by omega) = (2 : Fin 3) from Fin.ext h]; exact hd2)
  · by_cases h2 : C ⊆ xOpenM11
    · by_cases h3 : withMid = false ∧ C = xEq0
      · have hcnt := diskCount''_eq_two h1 h2 h3
        have hEq := snocStackCell_eq_of_stackFun_eq (C := C) (θ₁ := diskTheta'' withMid C)
          (θ₂ := (![circleLower, circleUpper] : Fin 2 → C → ℝ)) hcnt
          (diskTheta''_eq_two h1 h2 h3) idx
        rw [hEq]
        obtain ⟨hd0, hs1, hs2, hs3, hd4⟩ := disk_pair_cell_rel h2
        have h5 : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 ∨ idx.val = 3 ∨ idx.val = 4 := by omega
        rcases h5 with h | h | h | h | h
        · exact Or.inr (by rw [show idx.cast (by omega) = (0 : Fin 5) from Fin.ext h]; exact hd0)
        · exact Or.inl (by rw [show idx.cast (by omega) = (1 : Fin 5) from Fin.ext h]; exact hs1)
        · exact Or.inl (by rw [show idx.cast (by omega) = (2 : Fin 5) from Fin.ext h]; exact hs2)
        · exact Or.inl (by rw [show idx.cast (by omega) = (3 : Fin 5) from Fin.ext h]; exact hs3)
        · exact Or.inr (by rw [show idx.cast (by omega) = (4 : Fin 5) from Fin.ext h]; exact hd4)
      · have hcnt := diskCount''_eq_three h1 h2 h3
        have hEq := snocStackCell_eq_of_stackFun_eq (C := C) (θ₁ := diskTheta'' withMid C)
          (θ₂ := (![circleLower, circleUpper, diskExtra] : Fin 3 → C → ℝ)) hcnt
          (diskTheta''_eq_three h1 h2 h3) idx
        rw [hEq]
        obtain ⟨hd0, hs1, hs2, hs3, hd4, hd5, hd6⟩ := disk_triple_cell_rel h2
        have h7 : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 ∨ idx.val = 3 ∨
            idx.val = 4 ∨ idx.val = 5 ∨ idx.val = 6 := by omega
        rcases h7 with h | h | h | h | h | h | h
        · exact Or.inr (by rw [show idx.cast (by omega) = (0 : Fin 7) from Fin.ext h]; exact hd0)
        · exact Or.inl (by rw [show idx.cast (by omega) = (1 : Fin 7) from Fin.ext h]; exact hs1)
        · exact Or.inl (by rw [show idx.cast (by omega) = (2 : Fin 7) from Fin.ext h]; exact hs2)
        · exact Or.inl (by rw [show idx.cast (by omega) = (3 : Fin 7) from Fin.ext h]; exact hs3)
        · exact Or.inr (by rw [show idx.cast (by omega) = (4 : Fin 7) from Fin.ext h]; exact hd4)
        · exact Or.inr (by rw [show idx.cast (by omega) = (5 : Fin 7) from Fin.ext h]; exact hd5)
        · exact Or.inr (by rw [show idx.cast (by omega) = (6 : Fin 7) from Fin.ext h]; exact hd6)
    · have hq : ∀ q ∈ C, 1 < q 0 ^ 2 := by
        rcases mem_cutM101CAD_cells.1 hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · intro q hq; simp at hq; nlinarith
        · exact absurd (Or.inl rfl) h1
        · exact absurd xOpenM10_subset_xOpenM11 h2
        · exact absurd xEq0_subset_xOpenM11 h2
        · exact absurd xOpen01_subset_xOpenM11 h2
        · exact absurd (Or.inr rfl) h1
        · intro q hq; simp at hq; nlinarith
      have hcnt : diskCount'' withMid C = 0 := by simp [diskCount'', h1, h2]
      have hEq := snocStackCell_eq_of_stackFun_eq (C := C) (θ₁ := diskTheta'' withMid C)
        (θ₂ := (Fin.elim0 : Fin 0 → C → ℝ)) hcnt (fun i _ ↦ Fin.elim0 (i.cast hcnt)) idx
      rw [hEq, show idx.cast (by omega) = (0 : Fin 1) from Fin.ext (by omega)]
      exact Or.inr (disk_empty_cell_rel hq)

/-- **Example `\ref{ex:hasseDisk}` (`main.tex:636`)**: the CAD `𝒞''` obtained from `𝒞'` by adding
the section `f(x) = 1 - (2(x² - 1))⁻¹` over `(-1, 0), {0}, (0, 1)` (29 cells). -/
noncomputable def diskCAD'' : AdaptedCAD unitDisk where
  toCAD := CAD.ofStacks cutM101CAD (diskCount'' true) (diskTheta'' true)
    (fun C hC ↦ diskStack''_ok true (cutM101CAD.isCAD.isSemialgebraic hC))
  adapted := by
    rw [CAD.isAdapted_iff_subset_or_disjoint]
    intro E hE
    simp only [CAD.ofStacks_cells, mem_iUnion₂] at hE
    obtain ⟨C, hC, hEst⟩ := hE
    rw [← range_snocStackCell] at hEst
    obtain ⟨idx, rfl⟩ := hEst
    exact diskStack''_adapted true hC idx

/-- **Example `\ref{ex:hasseDisk}` (`main.tex:638`)**: the `Φ₄₆`-reduct of `𝒞''`, which removes
the 3rd section `f(0) = 3/2` over `{0}` (27 cells). -/
noncomputable def diskCAD''_red : AdaptedCAD unitDisk where
  toCAD := CAD.ofStacks cutM101CAD (diskCount'' false) (diskTheta'' false)
    (fun C hC ↦ diskStack''_ok false (cutM101CAD.isCAD.isSemialgebraic hC))
  adapted := by
    rw [CAD.isAdapted_iff_subset_or_disjoint]
    intro E hE
    simp only [CAD.ofStacks_cells, mem_iUnion₂] at hE
    obtain ⟨C, hC, hEst⟩ := hE
    rw [← range_snocStackCell] at hEst
    obtain ⟨idx, rfl⟩ := hEst
    exact diskStack''_adapted false hC idx

private theorem diskCAD''_subtree_eq (withMid : Bool) {𝒞 : AdaptedCAD unitDisk}
    (h𝒞 : 𝒞.toCAD = CAD.ofStacks cutM101CAD (diskCount'' withMid) (diskTheta'' withMid)
      (fun _ hC ↦ diskStack''_ok withMid (cutM101CAD.isCAD.isSemialgebraic hC)))
    {C : Set (Fin 1 → ℝ)} (hC : C ∈ cutM101CAD.cells) :
    𝒞.subtreeFrom (k := 1) (d := 1) rfl C =
      @ite _ (C = xEqM1 ∨ C = xEq1) (Classical.propDecidable _) ftfTree
        (@ite _ (C ⊆ xOpenM11) (Classical.propDecidable _)
          (@ite _ (withMid = false ∧ C = xEq0) (Classical.propDecidable _) ft3fTree ft3ffTree)
          fTree) := by
  have hproj : 𝒞.toCAD.project = cutM101CAD := by rw [h𝒞, CAD.project_ofStacks]
  rw [AdaptedCAD.subtreeFrom_succ, CAD.level_self]
  obtain ⟨hcnt, hcell⟩ := CAD.stackCount_and_cell_of_eq_ofStacks h𝒞 hC
  by_cases h1 : C = xEqM1 ∨ C = xEq1
  · simp only [h1, ↓reduceIte]
    have hcnt' : 𝒞.toCAD.stackCount C = 1 := by rw [hcnt]; simp [diskCount'', h1]
    have hq : ∀ q ∈ C, q 0 ^ 2 = 1 := by
      intro q hq
      rcases h1 with rfl | rfl
      · rw [mem_xEqM1.1 hq]; norm_num
      · rw [mem_xEq1.1 hq]; norm_num
    obtain ⟨hd0, hs1, hd2⟩ := disk_const0_cell_rel hq
    rw [ftfTree_eq]
    refine CADTree.node_eq_of_eq hcnt' fun j ↦ ?_
    rw [AdaptedCAD.subtreeFrom_zero]
    have hmem := 𝒞.toCAD.stackCell_mem (by rw [hproj]; exact hC) j
    have hne := 𝒞.toCAD.isCAD.nonempty_of_mem hmem
    have hsc : 𝒞.toCAD.stackCell C j =
        snocStackCell C (fun (_ : Fin 1) _ ↦ (0 : ℝ)) (j.cast (by omega)) := by
      rw [hcell j]
      exact snocStackCell_eq_of_stackFun_eq (by simp [diskCount'', h1])
        (fun i x ↦ by simp [diskTheta'', h1]) (j.cast (by omega))
    have hj3 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases hj3 with hj | hj | hj
    · have hjc : j.cast (by omega) = (0 : Fin 3) := Fin.ext hj
      have hnot : ¬ (𝒞.toCAD.stackCell C j ⊆ unitDisk) := fun hs ↦ by
        obtain ⟨p, hp⟩ := hne; exact disjoint_left.1 hd0 (hjc ▸ hsc ▸ hp) (hs hp)
      rw [hjc]; simpa [decide_eq_false_iff_not] using hnot
    · have hjc : j.cast (by omega) = (1 : Fin 3) := Fin.ext hj
      have hs : 𝒞.toCAD.stackCell C j ⊆ unitDisk := by rw [hsc, hjc]; exact hs1
      rw [hjc]; simpa [decide_eq_true_eq] using hs
    · have hjc : j.cast (by omega) = (2 : Fin 3) := Fin.ext hj
      have hnot : ¬ (𝒞.toCAD.stackCell C j ⊆ unitDisk) := fun hs ↦ by
        obtain ⟨p, hp⟩ := hne; exact disjoint_left.1 hd2 (hjc ▸ hsc ▸ hp) (hs hp)
      rw [hjc]; simpa [decide_eq_false_iff_not] using hnot
  · simp only [h1, ↓reduceIte]
    by_cases h2 : C ⊆ xOpenM11
    · simp only [h2, ↓reduceIte]
      by_cases h3 : withMid = false ∧ C = xEq0
      · simp only [h3, and_self, ↓reduceIte]
        have hcnt' : 𝒞.toCAD.stackCount C = 2 := by
          rw [hcnt]; exact diskCount''_eq_two h1 h2 h3
        obtain ⟨hd0, hs1, hs2, hs3, hd4⟩ := disk_pair_cell_rel h2
        rw [ft3fTree_eq]
        refine CADTree.node_eq_of_eq hcnt' fun j ↦ ?_
        rw [AdaptedCAD.subtreeFrom_zero]
        have hmem := 𝒞.toCAD.stackCell_mem (by rw [hproj]; exact hC) j
        have hne := 𝒞.toCAD.isCAD.nonempty_of_mem hmem
        have hsc : 𝒞.toCAD.stackCell C j =
            snocStackCell C (![circleLower, circleUpper] : Fin 2 → C → ℝ) (j.cast (by omega)) := by
          rw [hcell j]
          exact snocStackCell_eq_of_stackFun_eq (C := C) (θ₁ := diskTheta'' withMid C)
            (θ₂ := (![circleLower, circleUpper] : Fin 2 → C → ℝ)) (diskCount''_eq_two h1 h2 h3)
            (diskTheta''_eq_two h1 h2 h3) (j.cast (by omega))
        have hj5 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by omega
        rcases hj5 with hj | hj | hj | hj | hj
        · have hjc : j.cast (by omega) = (0 : Fin 5) := Fin.ext hj
          have hnot : ¬ (𝒞.toCAD.stackCell C j ⊆ unitDisk) := fun hs ↦ by
            obtain ⟨p, hp⟩ := hne; exact disjoint_left.1 hd0 (hjc ▸ hsc ▸ hp) (hs hp)
          rw [hjc]; simpa [decide_eq_false_iff_not] using hnot
        · have hjc : j.cast (by omega) = (1 : Fin 5) := Fin.ext hj
          have hs : 𝒞.toCAD.stackCell C j ⊆ unitDisk := by rw [hsc, hjc]; exact hs1
          rw [hjc]; simpa [decide_eq_true_eq] using hs
        · have hjc : j.cast (by omega) = (2 : Fin 5) := Fin.ext hj
          have hs : 𝒞.toCAD.stackCell C j ⊆ unitDisk := by rw [hsc, hjc]; exact hs2
          rw [hjc]; simpa [decide_eq_true_eq] using hs
        · have hjc : j.cast (by omega) = (3 : Fin 5) := Fin.ext hj
          have hs : 𝒞.toCAD.stackCell C j ⊆ unitDisk := by rw [hsc, hjc]; exact hs3
          rw [hjc]; simpa [decide_eq_true_eq] using hs
        · have hjc : j.cast (by omega) = (4 : Fin 5) := Fin.ext hj
          have hnot : ¬ (𝒞.toCAD.stackCell C j ⊆ unitDisk) := fun hs ↦ by
            obtain ⟨p, hp⟩ := hne; exact disjoint_left.1 hd4 (hjc ▸ hsc ▸ hp) (hs hp)
          rw [hjc]; simpa [decide_eq_false_iff_not] using hnot
      · simp only [h3, ↓reduceIte]
        have hcnt' : 𝒞.toCAD.stackCount C = 3 := by rw [hcnt]; simp [diskCount'', h1, h2, h3]
        obtain ⟨hd0, hs1, hs2, hs3, hd4, hd5, hd6⟩ := disk_triple_cell_rel h2
        rw [ft3ffTree_eq]
        refine CADTree.node_eq_of_eq hcnt' fun j ↦ ?_
        rw [AdaptedCAD.subtreeFrom_zero]
        have hmem := 𝒞.toCAD.stackCell_mem (by rw [hproj]; exact hC) j
        have hne := 𝒞.toCAD.isCAD.nonempty_of_mem hmem
        have hsc : 𝒞.toCAD.stackCell C j =
            snocStackCell C (![circleLower, circleUpper, diskExtra] : Fin 3 → C → ℝ)
              (j.cast (by omega)) := by
          rw [hcell j]
          exact snocStackCell_eq_of_stackFun_eq (by simp [diskCount'', h1, h2, h3])
            (fun i x ↦ by simp [diskTheta'', h1, h2, h3]) (j.cast (by omega))
        have hj7 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨
            j.val = 4 ∨ j.val = 5 ∨ j.val = 6 := by omega
        rcases hj7 with hj | hj | hj | hj | hj | hj | hj
        · have hjc : j.cast (by omega) = (0 : Fin 7) := Fin.ext hj
          have hnot : ¬ (𝒞.toCAD.stackCell C j ⊆ unitDisk) := fun hs ↦ by
            obtain ⟨p, hp⟩ := hne; exact disjoint_left.1 hd0 (hjc ▸ hsc ▸ hp) (hs hp)
          rw [hjc]; simpa [decide_eq_false_iff_not] using hnot
        · have hjc : j.cast (by omega) = (1 : Fin 7) := Fin.ext hj
          have hs : 𝒞.toCAD.stackCell C j ⊆ unitDisk := by rw [hsc, hjc]; exact hs1
          rw [hjc]; simpa [decide_eq_true_eq] using hs
        · have hjc : j.cast (by omega) = (2 : Fin 7) := Fin.ext hj
          have hs : 𝒞.toCAD.stackCell C j ⊆ unitDisk := by rw [hsc, hjc]; exact hs2
          rw [hjc]; simpa [decide_eq_true_eq] using hs
        · have hjc : j.cast (by omega) = (3 : Fin 7) := Fin.ext hj
          have hs : 𝒞.toCAD.stackCell C j ⊆ unitDisk := by rw [hsc, hjc]; exact hs3
          rw [hjc]; simpa [decide_eq_true_eq] using hs
        · have hjc : j.cast (by omega) = (4 : Fin 7) := Fin.ext hj
          have hnot : ¬ (𝒞.toCAD.stackCell C j ⊆ unitDisk) := fun hs ↦ by
            obtain ⟨p, hp⟩ := hne; exact disjoint_left.1 hd4 (hjc ▸ hsc ▸ hp) (hs hp)
          rw [hjc]; simpa [decide_eq_false_iff_not] using hnot
        · have hjc : j.cast (by omega) = (5 : Fin 7) := Fin.ext hj
          have hnot : ¬ (𝒞.toCAD.stackCell C j ⊆ unitDisk) := fun hs ↦ by
            obtain ⟨p, hp⟩ := hne; exact disjoint_left.1 hd5 (hjc ▸ hsc ▸ hp) (hs hp)
          rw [hjc]; simpa [decide_eq_false_iff_not] using hnot
        · have hjc : j.cast (by omega) = (6 : Fin 7) := Fin.ext hj
          have hnot : ¬ (𝒞.toCAD.stackCell C j ⊆ unitDisk) := fun hs ↦ by
            obtain ⟨p, hp⟩ := hne; exact disjoint_left.1 hd6 (hjc ▸ hsc ▸ hp) (hs hp)
          rw [hjc]; simpa [decide_eq_false_iff_not] using hnot
    · simp only [h2, ↓reduceIte]
      have hcnt' : 𝒞.toCAD.stackCount C = 0 := by rw [hcnt]; simp [diskCount'', h1, h2]
      have hq : ∀ q ∈ C, 1 < q 0 ^ 2 := by
        rcases mem_cutM101CAD_cells.1 hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · intro q hq; simp at hq; nlinarith
        · exact absurd (Or.inl rfl) h1
        · exact absurd xOpenM10_subset_xOpenM11 h2
        · exact absurd xEq0_subset_xOpenM11 h2
        · exact absurd xOpen01_subset_xOpenM11 h2
        · exact absurd (Or.inr rfl) h1
        · intro q hq; simp at hq; nlinarith
      have hd0 := disk_empty_cell_rel hq
      rw [fTree_eq]
      refine CADTree.node_eq_of_eq hcnt' fun j ↦ ?_
      rw [AdaptedCAD.subtreeFrom_zero]
      have hmem := 𝒞.toCAD.stackCell_mem (by rw [hproj]; exact hC) j
      have hne := 𝒞.toCAD.isCAD.nonempty_of_mem hmem
      have hsc : 𝒞.toCAD.stackCell C j =
          snocStackCell C (Fin.elim0 : Fin 0 → C → ℝ) (j.cast (by omega)) := by
        rw [hcell j]
        exact snocStackCell_eq_of_stackFun_eq (by simp [diskCount'', h1, h2])
          (fun i _ ↦ Fin.elim0 (i.cast (by simp [diskCount'', h1, h2]))) (j.cast (by omega))
      have hjc : j.cast (by omega) = (0 : Fin 1) := Fin.ext (by omega)
      have hnot : ¬ (𝒞.toCAD.stackCell C j ⊆ unitDisk) := fun hs ↦ by
        obtain ⟨p, hp⟩ := hne; exact disjoint_left.1 hd0 (hjc ▸ hsc ▸ hp) (hs hp)
      rw [hjc]; simpa [decide_eq_false_iff_not] using hnot

private theorem diskCAD''_tree_eq :
    diskCAD''.tree =
      .node 3 ![fTree, ftfTree, ft3ffTree, ft3ffTree, ft3ffTree, ftfTree, fTree] := by
  have hl1 : diskCAD''.toCAD.level (0 + 1) (by omega) = cutM101CAD := by
    rw [CAD.level_project diskCAD''.toCAD 1 le_rfl]
    change (CAD.ofStacks cutM101CAD _ _ _).project.level 1 le_rfl = cutM101CAD
    rw [CAD.project_ofStacks, CAD.level_self]
  rw [AdaptedCAD.tree_eq_subtreeFrom, AdaptedCAD.subtreeFrom_succ]
  have hl1' := hl1.trans cutM101CAD_eq_ofStacks
  obtain ⟨hcnt1, hcell1⟩ := CAD.stackCount_and_cell_of_eq_ofStacks hl1'
    (by rw [CAD.trivial_cells]; exact rfl)
  refine CADTree.node_eq_of_eq hcnt1 fun j ↦ ?_
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := cutM101CAD_stackCells
  have hj7 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 6 := by
    omega
  rcases hj7 with hj | hj | hj | hj | hj | hj | hj
  · have hjc : j.cast (by omega) = (0 : Fin 7) := Fin.ext hj
    rw [hcell1 j, hjc, h0, diskCAD''_subtree_eq true rfl (mem_cutM101CAD_cells.2 (Or.inl rfl))]
    simp [xLtM1_not_eq_or_sub.1, xLtM1_not_eq_or_sub.2]
  · have hjc : j.cast (by omega) = (1 : Fin 7) := Fin.ext hj
    rw [hcell1 j, hjc, h1,
      diskCAD''_subtree_eq true rfl (mem_cutM101CAD_cells.2 (Or.inr (Or.inl rfl)))]
    simp
  · have hjc : j.cast (by omega) = (2 : Fin 7) := Fin.ext hj
    rw [hcell1 j, hjc, h2,
      diskCAD''_subtree_eq true rfl (mem_cutM101CAD_cells.2 (Or.inr (Or.inr (Or.inl rfl))))]
    have hne : xOpenM10.Nonempty :=
      ⟨![-1 / 2], by simp only [mem_xOpenM10, Matrix.cons_val_zero]; norm_num⟩
    simp [not_eq_m1_or_1_of_sub_open xOpenM10_subset_xOpenM11 hne, xOpenM10_subset_xOpenM11]
  · have hjc : j.cast (by omega) = (3 : Fin 7) := Fin.ext hj
    rw [hcell1 j, hjc, h3, diskCAD''_subtree_eq true rfl
      (mem_cutM101CAD_cells.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]
    simp [not_eq_m1_or_1_of_sub_open xEq0_subset_xOpenM11 ⟨![0], by simp⟩, xEq0_subset_xOpenM11]
  · have hjc : j.cast (by omega) = (4 : Fin 7) := Fin.ext hj
    rw [hcell1 j, hjc, h4, diskCAD''_subtree_eq true rfl
      (mem_cutM101CAD_cells.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))]
    have hne : xOpen01.Nonempty :=
      ⟨![1 / 2], by simp only [mem_xOpen01, Matrix.cons_val_zero]; norm_num⟩
    simp [not_eq_m1_or_1_of_sub_open xOpen01_subset_xOpenM11 hne, xOpen01_subset_xOpenM11]
  · have hjc : j.cast (by omega) = (5 : Fin 7) := Fin.ext hj
    rw [hcell1 j, hjc, h5, diskCAD''_subtree_eq true rfl
      (mem_cutM101CAD_cells.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))]
    simp
  · have hjc : j.cast (by omega) = (6 : Fin 7) := Fin.ext hj
    rw [hcell1 j, hjc, h6, diskCAD''_subtree_eq true rfl
      (mem_cutM101CAD_cells.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))]
    simp [xGt1_not_eq_or_sub.1, xGt1_not_eq_or_sub.2]

private theorem diskCAD''_red_tree_eq :
    diskCAD''_red.tree =
      .node 3 ![fTree, ftfTree, ft3ffTree, ft3fTree, ft3ffTree, ftfTree, fTree] := by
  have hl1 : diskCAD''_red.toCAD.level (0 + 1) (by omega) = cutM101CAD := by
    rw [CAD.level_project diskCAD''_red.toCAD 1 le_rfl]
    change (CAD.ofStacks cutM101CAD _ _ _).project.level 1 le_rfl = cutM101CAD
    rw [CAD.project_ofStacks, CAD.level_self]
  rw [AdaptedCAD.tree_eq_subtreeFrom, AdaptedCAD.subtreeFrom_succ]
  have hl1' := hl1.trans cutM101CAD_eq_ofStacks
  obtain ⟨hcnt1, hcell1⟩ := CAD.stackCount_and_cell_of_eq_ofStacks hl1'
    (by rw [CAD.trivial_cells]; exact rfl)
  refine CADTree.node_eq_of_eq hcnt1 fun j ↦ ?_
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := cutM101CAD_stackCells
  have hj7 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 6 := by
    omega
  rcases hj7 with hj | hj | hj | hj | hj | hj | hj
  · have hjc : j.cast (by omega) = (0 : Fin 7) := Fin.ext hj
    rw [hcell1 j, hjc, h0, diskCAD''_subtree_eq false rfl (mem_cutM101CAD_cells.2 (Or.inl rfl))]
    simp [xLtM1_not_eq_or_sub.1, xLtM1_not_eq_or_sub.2]
  · have hjc : j.cast (by omega) = (1 : Fin 7) := Fin.ext hj
    rw [hcell1 j, hjc, h1,
      diskCAD''_subtree_eq false rfl (mem_cutM101CAD_cells.2 (Or.inr (Or.inl rfl)))]
    simp
  · have hjc : j.cast (by omega) = (2 : Fin 7) := Fin.ext hj
    rw [hcell1 j, hjc, h2,
      diskCAD''_subtree_eq false rfl (mem_cutM101CAD_cells.2 (Or.inr (Or.inr (Or.inl rfl))))]
    have hm : (![-1 / 2] : Fin 1 → ℝ) ∈ xOpenM10 := by
      simp only [mem_xOpenM10, Matrix.cons_val_zero]; norm_num
    have hne0 : xOpenM10 ≠ xEq0 := fun h ↦ by
      have : (![-1 / 2] : Fin 1 → ℝ) ∈ xEq0 := h ▸ hm
      simp only [mem_xEq0, Matrix.cons_val_zero] at this; norm_num at this
    simp [not_eq_m1_or_1_of_sub_open xOpenM10_subset_xOpenM11 ⟨_, hm⟩,
      xOpenM10_subset_xOpenM11, hne0]
  · have hjc : j.cast (by omega) = (3 : Fin 7) := Fin.ext hj
    rw [hcell1 j, hjc, h3, diskCAD''_subtree_eq false rfl
      (mem_cutM101CAD_cells.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]
    simp [not_eq_m1_or_1_of_sub_open xEq0_subset_xOpenM11 ⟨![0], by simp⟩, xEq0_subset_xOpenM11]
  · have hjc : j.cast (by omega) = (4 : Fin 7) := Fin.ext hj
    rw [hcell1 j, hjc, h4, diskCAD''_subtree_eq false rfl
      (mem_cutM101CAD_cells.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))]
    have hp : (![1 / 2] : Fin 1 → ℝ) ∈ xOpen01 := by
      simp only [mem_xOpen01, Matrix.cons_val_zero]; norm_num
    have hne0 : xOpen01 ≠ xEq0 := fun h ↦ by
      have : (![1 / 2] : Fin 1 → ℝ) ∈ xEq0 := h ▸ hp
      simp only [mem_xEq0, Matrix.cons_val_zero] at this; norm_num at this
    simp [not_eq_m1_or_1_of_sub_open xOpen01_subset_xOpenM11 ⟨_, hp⟩, xOpen01_subset_xOpenM11, hne0]
  · have hjc : j.cast (by omega) = (5 : Fin 7) := Fin.ext hj
    rw [hcell1 j, hjc, h5, diskCAD''_subtree_eq false rfl
      (mem_cutM101CAD_cells.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))]
    simp
  · have hjc : j.cast (by omega) = (6 : Fin 7) := Fin.ext hj
    rw [hcell1 j, hjc, h6, diskCAD''_subtree_eq false rfl
      (mem_cutM101CAD_cells.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))]
    simp [xGt1_not_eq_or_sub.1, xGt1_not_eq_or_sub.2]

/-- Classification of `Red(Tree(𝒞''))` in Example `\ref{ex:hasseDisk}`: `{Ψ₄, Ψ₃₆, Ψ₄₆, Ψ₅₆}`. -/
theorem isTreeRedRule_diskCAD''_iff (A : List ℕ) :
    IsTreeRedRule diskCAD''.tree A ↔ A = [4] ∨ A = [3, 6] ∨ A = [4, 6] ∨ A = [5, 6] := by
  rw [diskCAD''_tree_eq]
  cases A with
  | nil =>
    exact ⟨fun h ↦ (not_isTreeRedRule_nil _ h).elim,
      fun h ↦ by rcases h with h | h | h | h <;> cases h⟩
  | cons a rest =>
    cases rest with
    | nil =>
      rw [isTreeRedRule_singleton_iff]
      constructor
      · rintro ⟨ha, h1, h2⟩
        have ha246 : a = 2 ∨ a = 4 ∨ a = 6 := by omega
        rcases ha246 with rfl | rfl | rfl
        · exact absurd (by simpa using h1) fTree_ne_ftfTree
        · exact Or.inl rfl
        · exact absurd (by simpa using h2.symm) fTree_ne_ftfTree
      · rintro (h | h | h | h)
        · rcases List.cons.inj h with ⟨rfl, _⟩; exact ⟨by omega, rfl, rfl⟩
        · cases h
        · cases h
        · cases h
    | cons b rest' =>
      rw [isTreeRedRule_cons_cons_iff]
      constructor
      · rintro ⟨ha, hb⟩
        have ha7 : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
        rcases ha7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (not_isTreeRedRule_fTree _ hb).elim
        · exact (not_isTreeRedRule_ftfTree _ hb).elim
        · have hb6 : b :: rest' = [6] := (isTreeRedRule_ft3ffTree_iff _).1 hb
          rw [hb6]; exact Or.inr (Or.inl rfl)
        · have hb6 : b :: rest' = [6] := (isTreeRedRule_ft3ffTree_iff _).1 hb
          rw [hb6]; exact Or.inr (Or.inr (Or.inl rfl))
        · have hb6 : b :: rest' = [6] := (isTreeRedRule_ft3ffTree_iff _).1 hb
          rw [hb6]; exact Or.inr (Or.inr (Or.inr rfl))
        · exact (not_isTreeRedRule_ftfTree _ hb).elim
        · exact (not_isTreeRedRule_fTree _ hb).elim
      · rintro (h | h | h | h)
        · cases h
        · rcases List.cons.inj h with ⟨rfl, h2⟩
          rw [h2]; exact ⟨by omega, by simpa using (isTreeRedRule_ft3ffTree_iff [6]).2 rfl⟩
        · rcases List.cons.inj h with ⟨rfl, h2⟩
          rw [h2]; exact ⟨by omega, by simpa using (isTreeRedRule_ft3ffTree_iff [6]).2 rfl⟩
        · rcases List.cons.inj h with ⟨rfl, h2⟩
          rw [h2]; exact ⟨by omega, by simpa using (isTreeRedRule_ft3ffTree_iff [6]).2 rfl⟩

private theorem diskCAD''_red_le_diskCAD'' : diskCAD''_red ≤ diskCAD'' := by
  rw [AdaptedCAD.le_iff, CAD.le_iff_forall_exists_subset]
  intro E hE
  change E ∈ (CAD.ofStacks cutM101CAD (diskCount'' true) (diskTheta'' true) _).cells at hE
  simp only [CAD.ofStacks_cells, mem_iUnion₂] at hE
  obtain ⟨C, hC, hEst⟩ := hE
  rw [← range_snocStackCell] at hEst
  obtain ⟨idx, rfl⟩ := hEst
  by_cases h0 : C = xEq0
  · subst h0
    have hsub0 : xEq0 ⊆ xOpenM11 := xEq0_subset_xOpenM11
    have h1' : ¬ (xEq0 = xEqM1 ∨ xEq0 = xEq1) := not_eq_m1_or_1_of_sub_open hsub0 ⟨![0], by simp⟩
    have hcntT : diskCount'' true xEq0 = 3 := by simp [diskCount'', h1', hsub0]
    have hcntF : diskCount'' false xEq0 = 2 := by simp [diskCount'', h1', hsub0]
    have hscT : snocStackCell xEq0 (diskTheta'' true xEq0) idx =
        snocStackCell xEq0 (![circleLower, circleUpper, diskExtra] : Fin 3 → xEq0 → ℝ)
          (idx.cast (by omega)) :=
      snocStackCell_eq_of_stackFun_eq (C := xEq0) (θ₁ := diskTheta'' true xEq0)
        (θ₂ := (![circleLower, circleUpper, diskExtra] : Fin 3 → xEq0 → ℝ)) hcntT
        (fun i x ↦ by simp [diskTheta'', h1', hsub0]) idx
    have hidx7 : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 ∨ idx.val = 3 ∨
        idx.val = 4 ∨ idx.val = 5 ∨ idx.val = 6 := by omega
    have hmemF : ∀ j : Fin 5,
        snocStackCell xEq0 (![circleLower, circleUpper] : Fin 2 → xEq0 → ℝ) j ∈
          diskCAD''_red.toCAD.cells := fun j ↦ by
      change _ ∈ (CAD.ofStacks cutM101CAD (diskCount'' false) (diskTheta'' false) _).cells
      rw [CAD.ofStacks_cells, mem_iUnion₂]
      refine ⟨xEq0, hC, ?_⟩
      rw [← range_snocStackCell]
      refine ⟨j.cast (by omega), ?_⟩
      exact (snocStackCell_eq_of_stackFun_eq hcntF
        (fun i x ↦ by simp [diskTheta'', h1', hsub0]) (j.cast (by omega)))
    rw [hscT]
    rcases hidx7 with h | h | h | h | h | h | h
    · refine ⟨_, hmemF 0, fun p hp ↦ ?_⟩
      rw [show idx.cast (by omega) = (0 : Fin 7) from Fin.ext h,
        snocStackCell_of_even _ _ 0 (by decide), mem_snocSector] at hp
      rw [snocStackCell_of_even _ _ 0 (by decide), mem_snocSector]
      refine ⟨hp.1, fun i hi ↦ by exfalso; fin_cases i <;> simp at hi, fun i _ ↦ ?_⟩
      fin_cases i
      · exact hp.2.2 0 (by decide)
      · exact hp.2.2 1 (by decide)
    · refine ⟨_, hmemF 1, fun p hp ↦ ?_⟩
      rw [show idx.cast (by omega) = (1 : Fin 7) from Fin.ext h,
        snocStackCell_of_odd _ _ 1 (by decide), mem_snocSection] at hp
      rw [snocStackCell_of_odd _ _ 1 (by decide), mem_snocSection]; exact hp
    · refine ⟨_, hmemF 2, fun p hp ↦ ?_⟩
      rw [show idx.cast (by omega) = (2 : Fin 7) from Fin.ext h,
        snocStackCell_of_even _ _ 2 (by decide), mem_snocSector] at hp
      rw [snocStackCell_of_even _ _ 2 (by decide), mem_snocSector]
      refine ⟨hp.1, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · fin_cases i
        · exact hp.2.1 0 (by decide)
        · simp at hi
      · fin_cases i
        · simp at hi
        · exact hp.2.2 1 (by decide)
    · refine ⟨_, hmemF 3, fun p hp ↦ ?_⟩
      rw [show idx.cast (by omega) = (3 : Fin 7) from Fin.ext h,
        snocStackCell_of_odd _ _ 3 (by decide), mem_snocSection] at hp
      rw [snocStackCell_of_odd _ _ 3 (by decide), mem_snocSection]; exact hp
    · refine ⟨_, hmemF 4, fun p hp ↦ ?_⟩
      rw [show idx.cast (by omega) = (4 : Fin 7) from Fin.ext h,
        snocStackCell_of_even _ _ 4 (by decide), mem_snocSector] at hp
      rw [snocStackCell_of_even _ _ 4 (by decide), mem_snocSector]
      refine ⟨hp.1, fun i _ ↦ ?_, fun i hi ↦ by exfalso; fin_cases i <;> simp at hi⟩
      fin_cases i
      · exact hp.2.1 0 (by decide)
      · exact hp.2.1 1 (by decide)
    · refine ⟨_, hmemF 4, fun p hp ↦ ?_⟩
      rw [show idx.cast (by omega) = (5 : Fin 7) from Fin.ext h,
        snocStackCell_of_odd _ _ 5 (by decide), mem_snocSection] at hp
      rw [snocStackCell_of_even _ _ 4 (by decide), mem_snocSector]
      have hup : Real.sqrt (1 - p 0 ^ 2) < 1 - (2 * (p 0 ^ 2 - 1))⁻¹ :=
        circleUpper_lt_diskExtra (mem_xOpenM11.1 (hsub0 hp.1))
      have hpos : 0 < Real.sqrt (1 - p 0 ^ 2) :=
        sqrt_pos_of_openM11 (mem_xOpenM11.1 (hsub0 hp.1))
      have h1 : 1 - (2 * (p 0 ^ 2 - 1))⁻¹ = p 1 := by simpa [diskExtra, Fin.init] using hp.2
      refine ⟨hp.1, fun i _ ↦ ?_, fun i hi ↦ by exfalso; fin_cases i <;> simp at hi⟩
      fin_cases i
      · simpa [circleLower_eq, Fin.init] using (by linarith : -Real.sqrt (1 - p 0 ^ 2) < p 1)
      · simpa [circleUpper_eq, Fin.init] using (h1 ▸ hup)
    · refine ⟨_, hmemF 4, fun p hp ↦ ?_⟩
      rw [show idx.cast (by omega) = (6 : Fin 7) from Fin.ext h,
        snocStackCell_of_even _ _ 6 (by decide), mem_snocSector] at hp
      rw [snocStackCell_of_even _ _ 4 (by decide), mem_snocSector]
      refine ⟨hp.1, fun i _ ↦ ?_, fun i hi ↦ by exfalso; fin_cases i <;> simp at hi⟩
      fin_cases i
      · exact hp.2.1 0 (by decide)
      · exact hp.2.1 1 (by decide)
  · have hcntEq : diskCount'' true C = diskCount'' false C := by
      simp [diskCount'', h0]
    refine ⟨snocStackCell C (diskTheta'' false C) (idx.cast (by omega)), ?_, ?_⟩
    · change _ ∈ (CAD.ofStacks cutM101CAD (diskCount'' false) (diskTheta'' false) _).cells
      rw [CAD.ofStacks_cells, mem_iUnion₂]
      exact ⟨C, hC, by rw [← range_snocStackCell]; exact ⟨idx.cast (by omega), rfl⟩⟩
    · have hEq := snocStackCell_eq_of_stackFun_eq (C := C) (θ₁ := diskTheta'' true C)
        (θ₂ := diskTheta'' false C) hcntEq (fun i x ↦ by
          by_cases h1 : C = xEqM1 ∨ C = xEq1
          · simp [diskTheta'', h1]
          · by_cases h2 : C ⊆ xOpenM11
            · rw [diskTheta''_eq_three h1 h2 (by simp),
                diskTheta''_eq_three h1 h2 (by simp [h0])]
              rfl
            · simp [diskTheta'', h1, h2]) idx
      exact hEq.subset

private theorem diskCAD''_cellAt_open {i₁ : ℕ} {C : Set (Fin 1 → ℝ)}
    (hi₁ : (i₁ = 3 ∧ C = xOpenM10) ∨ (i₁ = 5 ∧ C = xOpen01))
    (j : Fin 7) :
    diskCAD''.toCAD.cellAt [i₁, j.val + 1] =
      some (snocStackCell C (![circleLower, circleUpper, diskExtra] : Fin 3 → C → ℝ) j) := by
  have hl1 : diskCAD''.toCAD.level (0 + 1) (by omega) = cutM101CAD := by
    rw [CAD.level_project diskCAD''.toCAD 1 le_rfl]
    change (CAD.ofStacks cutM101CAD _ _ _).project.level 1 le_rfl = cutM101CAD
    rw [CAD.project_ofStacks, CAD.level_self]
  have hl1' := hl1.trans cutM101CAD_eq_ofStacks
  obtain ⟨hcnt1, hcell1⟩ := CAD.stackCount_and_cell_of_eq_ofStacks hl1'
    (by rw [CAD.trivial_cells]; exact rfl)
  have h1bound : 1 ≤ i₁ ∧
      i₁ ≤ 2 * (diskCAD''.toCAD.level (0 + 1) (by omega)).stackCount univ + 1 := by
    rcases hi₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have h1cell :
      (diskCAD''.toCAD.level (0 + 1) (by omega)).stackCell univ ⟨i₁ - 1, by omega⟩ = C := by
    rw [hcell1 ⟨i₁ - 1, by omega⟩]
    obtain ⟨_, _, h2, _, h4, _, _⟩ := cutM101CAD_stackCells
    rcases hi₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using h2
    · simpa using h4
  have hCmem : C ∈ cutM101CAD.cells := by
    rcases hi₁ with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact mem_cutM101CAD_cells.2 (Or.inr (Or.inr (Or.inl rfl)))
    · exact mem_cutM101CAD_cells.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hsub : C ⊆ xOpenM11 := by
    rcases hi₁ with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact xOpenM10_subset_xOpenM11
    · exact xOpen01_subset_xOpenM11
  have h1' : ¬ (C = xEqM1 ∨ C = xEq1) := by
    rcases hi₁ with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact not_eq_m1_or_1_of_sub_open hsub
        ⟨![-1 / 2], by simp only [mem_xOpenM10, Matrix.cons_val_zero]; norm_num⟩
    · exact not_eq_m1_or_1_of_sub_open hsub
        ⟨![1 / 2], by simp only [mem_xOpen01, Matrix.cons_val_zero]; norm_num⟩
  have hl2 : diskCAD''.toCAD.level (0 + 1 + 1) le_rfl =
      CAD.ofStacks cutM101CAD (diskCount'' true) (diskTheta'' true)
        (fun D hD ↦ diskStack''_ok true (cutM101CAD.isCAD.isSemialgebraic hD)) := by
    rw [CAD.level_self]; rfl
  obtain ⟨hcnt2, hcell2⟩ := CAD.stackCount_and_cell_of_eq_ofStacks hl2 hCmem
  have hcnt2' : (diskCAD''.toCAD.level (0 + 1 + 1) le_rfl).stackCount C = 3 := by
    rw [hcnt2]; simp [diskCount'', h1', hsub]
  have h2bound : 1 ≤ j.val + 1 ∧
      j.val + 1 ≤ 2 * (diskCAD''.toCAD.level (0 + 1 + 1) le_rfl).stackCount C + 1 := by omega
  rw [CAD.cellAt_eq_cellFrom, CAD.cellFrom_succ_cons]
  simp only [h1bound, and_self, ↓reduceDIte, h1cell]
  rw [CAD.cellFrom_succ_cons]
  simp only [h2bound, and_self, ↓reduceDIte]
  rw [CAD.cellFrom_zero_nil]
  congr 1
  rw [hcell2 ⟨j.val + 1 - 1, by omega⟩]
  have hcnt3 : diskCount'' true C = 3 := diskCount''_eq_three h1' hsub (by simp)
  have hEq := snocStackCell_eq_of_stackFun_eq (C := C) (θ₁ := diskTheta'' true C)
    (θ₂ := (![circleLower, circleUpper, diskExtra] : Fin 3 → C → ℝ)) hcnt3
    (diskTheta''_eq_three h1' hsub (by simp))
    ((⟨j.val + 1 - 1, by omega⟩ :
      Fin (2 * (diskCAD''.toCAD.level (0 + 1 + 1) le_rfl).stackCount C + 1)).cast (by omega))
  have hcast :
      (((⟨j.val + 1 - 1, by omega⟩ :
        Fin (2 * (diskCAD''.toCAD.level (0 + 1 + 1) le_rfl).stackCount C + 1)).cast
        (by omega)).cast (by omega : 2 * diskCount'' true C + 1 = 2 * 3 + 1) : Fin 7) = j :=
    Fin.ext (by simp)
  simpa [hcast] using hEq

private theorem not_cadRedRule_diskCAD''_open {i₁ : ℕ} {C : Set (Fin 1 → ℝ)}
    (hi₁ : (i₁ = 3 ∧ C = xOpenM10) ∨ (i₁ = 5 ∧ C = xOpen01))
    {𝒟 : AdaptedCAD unitDisk} (hrule : CADRedRule diskCAD'' [i₁, 6] 𝒟)
    (h𝒟_ge : diskCAD''_red ≤ 𝒟) : False := by
  obtain ⟨hr, hcells⟩ := cadRedRule_iff.1 hrule
  have hleaf : [i₁, 5] ∈ (diskCAD''.tree.reduce [i₁, 6]).leaves := by
    rw [CADTree.mem_leaves_iff, CADTree.memNodes_reduce_iff hr]
    refine ⟨⟨[i₁, 5], ?_, by simp [psiMap_cons_cons, psiMap_singleton_cons]⟩, rfl⟩
    rw [diskCAD''_tree_eq, CADTree.memNodes_iff]
    rcases hi₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      simp [CADTree.subtree?_node_cons, CADTree.subtree?_nil, ft3ffTree_eq]
  let E' : Set (Fin 2 → ℝ) :=
    ⋃₀ {E | ∃ I ∈ diskCAD''.tree.leaves, psiMap [i₁, 6] I = [i₁, 5] ∧
      diskCAD''.toCAD.cellAt I = some E}
  have hE'_mem : E' ∈ 𝒟.toCAD.cells := by
    rw [hcells, mem_mergedCellsOfRule]; exact ⟨[i₁, 5], hleaf, rfl⟩
  obtain ⟨D, hD_mem, hE'_sub⟩ := (CAD.le_iff_forall_exists_subset.1 h𝒟_ge) E' hE'_mem
  have h5 := diskCAD''_cellAt_open hi₁ 5
  have h6 := diskCAD''_cellAt_open hi₁ 6
  have hsub : C ⊆ xOpenM11 := by
    rcases hi₁ with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact xOpenM10_subset_xOpenM11
    · exact xOpen01_subset_xOpenM11
  have hCmem : C ∈ cutM101CAD.cells := by
    rcases hi₁ with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact mem_cutM101CAD_cells.2 (Or.inr (Or.inr (Or.inl rfl)))
    · exact mem_cutM101CAD_cells.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  obtain ⟨q, hq, hq_ne0⟩ : ∃ q ∈ C, q 0 ≠ 0 := by
    rcases hi₁ with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨![-1 / 2], by simp only [mem_xOpenM10, Matrix.cons_val_zero]; norm_num,
        by simp only [Matrix.cons_val_zero]; norm_num⟩
    · exact ⟨![1 / 2], by simp only [mem_xOpen01, Matrix.cons_val_zero]; norm_num,
        by simp only [Matrix.cons_val_zero]; norm_num⟩
  let y₀ : ℝ := diskExtra ⟨q, hq⟩
  let p₁ : Fin 2 → ℝ := Fin.snoc q y₀
  let p₂ : Fin 2 → ℝ := Fin.snoc q (y₀ + 1)
  have hp₁_E' : p₁ ∈ E' := by
    refine mem_sUnion.2 ⟨_, ⟨[i₁, 6], (diskCAD''.mem_tree_leaves_iff _).2
      (by rw [show (6 : ℕ) = (5 : Fin 7).val + 1 from rfl, h5]; rfl),
      by simp [psiMap_cons_cons, psiMap_singleton_cons], h5⟩, ?_⟩
    rw [snocStackCell_of_odd _ _ 5 (by decide), mem_snocSection]
    exact ⟨by simpa [p₁] using hq, by simp [p₁, y₀, snoc1_one]⟩
  have hp₂_E' : p₂ ∈ E' := by
    refine mem_sUnion.2 ⟨_, ⟨[i₁, 7], (diskCAD''.mem_tree_leaves_iff _).2
      (by rw [show (7 : ℕ) = (6 : Fin 7).val + 1 from rfl, h6]; rfl),
      by simp [psiMap_cons_cons, psiMap_singleton_cons], h6⟩, ?_⟩
    rw [snocStackCell_of_even _ _ 6 (by decide), mem_snocSector]
    refine ⟨by simpa [p₂] using hq, fun i _ ↦ ?_,
      fun i hi ↦ by exfalso; fin_cases i <;> simp at hi⟩
    have hup : Real.sqrt (1 - q 0 ^ 2) < y₀ :=
      circleUpper_lt_diskExtra (mem_xOpenM11.1 (hsub hq))
    have hpos := sqrt_pos_of_openM11 (mem_xOpenM11.1 (hsub hq))
    fin_cases i
    · change circleLower ⟨Fin.init p₂, _⟩ < p₂ 1
      simp only [p₂, circleLower_eq, Fin.init_snoc, snoc1_one]; linarith
    · change circleUpper ⟨Fin.init p₂, _⟩ < p₂ 1
      simp only [p₂, circleUpper_eq, Fin.init_snoc, snoc1_one]; linarith
    · change diskExtra ⟨Fin.init p₂, _⟩ < p₂ 1
      simp only [p₂, Fin.init_snoc, snoc1_one]; change y₀ < y₀ + 1; linarith
  have h1' : ¬ (C = xEqM1 ∨ C = xEq1) := not_eq_m1_or_1_of_sub_open hsub ⟨q, hq⟩
  have hne0 : C ≠ xEq0 := fun h ↦ hq_ne0 (mem_xEq0.1 (h ▸ hq))
  have hD_sec_mem :
      snocStackCell C (![circleLower, circleUpper, diskExtra] : Fin 3 → C → ℝ) 5 ∈
        diskCAD''_red.toCAD.cells := by
    change _ ∈ (CAD.ofStacks cutM101CAD (diskCount'' false) (diskTheta'' false) _).cells
    rw [CAD.ofStacks_cells, mem_iUnion₂]
    refine ⟨C, hCmem, ?_⟩
    rw [← range_snocStackCell]
    have hcnt3 : diskCount'' false C = 3 := diskCount''_eq_three h1' hsub (by simp [hne0])
    refine ⟨⟨5, by omega⟩, ?_⟩
    exact snocStackCell_eq_of_stackFun_eq (C := C) (θ₁ := diskTheta'' false C)
      (θ₂ := (![circleLower, circleUpper, diskExtra] : Fin 3 → C → ℝ)) hcnt3
      (diskTheta''_eq_three h1' hsub (by simp [hne0])) _
  have hp₁_sec : p₁ ∈
      snocStackCell C (![circleLower, circleUpper, diskExtra] : Fin 3 → C → ℝ) 5 := by
    rw [snocStackCell_of_odd _ _ 5 (by decide), mem_snocSection]
    exact ⟨by simpa [p₁] using hq, by simp [p₁, y₀, snoc1_one]⟩
  have hD_eq : D = snocStackCell C (![circleLower, circleUpper, diskExtra] : Fin 3 → C → ℝ) 5 :=
    diskCAD''_red.toCAD.isCAD.isPartition.pairwiseDisjoint.elim hD_mem hD_sec_mem
      (not_disjoint_iff.2 ⟨p₁, hE'_sub hp₁_E', hp₁_sec⟩)
  have hp₂_sec := hD_eq ▸ hE'_sub hp₂_E'
  rw [snocStackCell_of_odd _ _ 5 (by decide), mem_snocSection] at hp₂_sec
  have hcontra : y₀ = y₀ + 1 := by simpa [p₂, y₀, snoc1_one] using hp₂_sec.2
  linarith

/-- **Example `\ref{ex:hasseDisk}` (`main.tex:638`)**: the CAD reduction rule `Φ₄₆` applies to
`diskCAD''` and yields `diskCAD''_red`. -/
theorem cadRedRule_diskCAD''_46 : CADRedRule diskCAD'' [4, 6] diskCAD''_red := by
  have hle : diskCAD''_red ≤ diskCAD'' := diskCAD''_red_le_diskCAD''
  have hne : diskCAD'' ≠ diskCAD''_red := fun h ↦ by
    have ht := congrArg AdaptedCAD.tree h
    rw [diskCAD''_tree_eq, diskCAD''_red_tree_eq] at ht
    have hch := congrFun (eq_of_heq (CADTree.node.inj ht).2) 3
    exact ft3fTree_ne_ft3ffTree (by simpa using hch.symm)
  have hrt : Relation.ReflTransGen (CADRed unitDisk) diskCAD'' diskCAD''_red :=
    reflTransGen_cadRed_iff_le.2 hle
  rcases Relation.ReflTransGen.cases_head hrt with hEq | ⟨𝒟, hstep, hrest⟩
  · exact absurd hEq hne
  · obtain ⟨A, hrule⟩ := cadRed_iff.1 hstep
    have h𝒟_ge : diskCAD''_red ≤ 𝒟 := reflTransGen_cadRed_iff_le.1 hrest
    have hA_cases := (isTreeRedRule_diskCAD''_iff A).1 (cadRedRule_iff.1 hrule).1
    rcases hA_cases with rfl | rfl | rfl | rfl
    · exfalso
      have hcard_red : diskCAD''_red.toCAD.cells.ncard = 27 := by
        rw [diskCAD''_red.ncard_cells_eq_leafCount, diskCAD''_red_tree_eq]
        simp [Fin.sum_univ_succ]
      have hcard_𝒟 : 𝒟.toCAD.cells.ncard ≤ 15 := by
        calc 𝒟.toCAD.cells.ncard
            ≤ (diskCAD''.tree.reduce [4]).leafCount := hrule.ncard_cells_le
          _ = 15 := by
              rw [diskCAD''_tree_eq, CADTree.reduce_singleton _ (by omega)]
              simp [Fin.sum_univ_succ]
      have hle_card : diskCAD''_red.toCAD.cells.ncard ≤ 𝒟.toCAD.cells.ncard := by
        rcases eq_or_lt_of_le h𝒟_ge with rfl | hlt
        · exact le_rfl
        · exact (CAD.ncard_lt_of_lt hlt).le
      omega
    · exact (not_cadRedRule_diskCAD''_open (Or.inl ⟨rfl, rfl⟩) hrule h𝒟_ge).elim
    · have hred_eq : diskCAD''.tree.reduce [4, 6] = diskCAD''_red.tree := by
        rw [diskCAD''_tree_eq, diskCAD''_red_tree_eq, CADTree.reduce_cons_cons _ (by omega)]
        refine CADTree.node_eq_of_eq rfl fun j ↦ ?_
        fin_cases j <;> simp [Function.update, reduce_ft3ffTree_six]
      have hcard_le : 𝒟.toCAD.cells.ncard ≤ diskCAD''_red.toCAD.cells.ncard := by
        calc 𝒟.toCAD.cells.ncard
            ≤ (diskCAD''.tree.reduce [4, 6]).leafCount := hrule.ncard_cells_le
          _ = diskCAD''_red.tree.leafCount := by rw [hred_eq]
          _ = diskCAD''_red.toCAD.cells.ncard := diskCAD''_red.ncard_cells_eq_leafCount.symm
      have hEq𝒟 : diskCAD''_red = 𝒟 := by
        by_contra hne'
        have hlt : diskCAD''_red.toCAD < 𝒟.toCAD :=
          lt_of_le_of_ne h𝒟_ge (fun h ↦ hne' (AdaptedCAD.ext h))
        exact not_lt_of_ge hcard_le (CAD.ncard_lt_of_lt hlt)
      exact hEq𝒟 ▸ hrule
    · exact (not_cadRedRule_diskCAD''_open (Or.inr ⟨rfl, rfl⟩) hrule h𝒟_ge).elim

end Papers.arxiv_2411_13218
