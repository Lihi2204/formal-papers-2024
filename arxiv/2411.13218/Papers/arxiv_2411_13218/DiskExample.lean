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
import Papers.arxiv_2411_13218.Minimal
import Papers.arxiv_2411_13218.Minimum
import Papers.arxiv_2411_13218.Restrict
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

/-!
# The Unit Disk Example (`𝒞` and `𝒞'`)

This module formalizes Examples `\ref{ex:diskMotiv}` and `main.tex:603` of *On Minimal and Minimum
Cylindrical Algebraic Decompositions* (`arXiv:2411.13218`, `main.tex:543–557, 603–606`), together
with a concrete 1D witness for Remark `main.tex:409`.

## Main definitions

* `Papers.arxiv_2411_13218.unitDisk`: closed unit disk `S = {(x, y) | x² + y² ≤ 1}` in `ℝ²`.
* `Papers.arxiv_2411_13218.circleLower`, `circleUpper`: lower and upper semicircle section
  functions `±√(1 - x²)`.
* `Papers.arxiv_2411_13218.diskCAD`, `diskCAD'`: the minimum adapted CAD `𝒞` (13 cells) and
  the refined adapted CAD `𝒞'` split at `x = 0` (23 cells).

## Main results

* `Papers.arxiv_2411_13218.isMinimumCAD_diskCAD`: `diskCAD` is the unique minimum CAD of `S`.
* `Papers.arxiv_2411_13218.isTreeRedRule_diskCAD'_iff`, `cadRedRule_diskCAD'_diskCAD`: **Example
  `main.tex:603`**, `Red(Tree(𝒞')) = {Ψ₄}` and `Ψ₄` lifts to `Φ₄ : 𝒞' → 𝒞`.
* `Papers.arxiv_2411_13218.exists_minimumCAD_unitInterval1D`: concrete 1D minimum CAD witness.
* `Papers.arxiv_2411_13218.sqrt_pos_of_openM11`: positivity of `√(1 - x²)` on `(-1, 1)` shared
  with `DiskHasse`.
-/

open Set Function

public section

namespace Papers.arxiv_2411_13218

/-! ### The Unit Disk `S` and semicircle stacks -/

/-- **Example `\ref{ex:diskMotiv}` (`main.tex:544`)**: the closed unit disk `S ⊆ ℝ²`. -/
def unitDisk : Set (Fin 2 → ℝ) :=
  {p | p 0 ^ 2 + p 1 ^ 2 ≤ 1}

/-- Membership characterization of `unitDisk`. -/
theorem mem_unitDisk {p : Fin 2 → ℝ} : p ∈ unitDisk ↔ p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by
  rfl

/-- The closed unit disk `S` is semialgebraic. -/
theorem isSemialgebraic_unitDisk : TauCeti.IsSemialgebraic unitDisk := by
  have heq : unitDisk =
      {p : Fin 2 → ℝ | MvPolynomial.eval p (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) ≤
        MvPolynomial.eval p 1} := by
    ext p; simp [unitDisk]
  rw [heq]
  exact TauCeti.isSemialgebraic_eval_le _ _

/-- Lower semicircle section `-√(1 - x²)` over a 1D base cell `C`. -/
noncomputable def circleLower {C : Set (Fin 1 → ℝ)} (p : C) : ℝ :=
  -Real.sqrt (1 - p.1 0 ^ 2)

/-- Formula for `circleLower`. -/
theorem circleLower_eq {C : Set (Fin 1 → ℝ)} (p : C) :
    circleLower p = -Real.sqrt (1 - p.1 0 ^ 2) := by
  rfl

/-- Upper semicircle section `√(1 - x²)` over a 1D base cell `C`. -/
noncomputable def circleUpper {C : Set (Fin 1 → ℝ)} (p : C) : ℝ :=
  Real.sqrt (1 - p.1 0 ^ 2)

/-- Formula for `circleUpper`. -/
theorem circleUpper_eq {C : Set (Fin 1 → ℝ)} (p : C) :
    circleUpper p = Real.sqrt (1 - p.1 0 ^ 2) := by
  rfl

/-- Positivity of `√(1 - x²)` on `(-1, 1)`. -/
theorem sqrt_pos_of_openM11 {x : ℝ} (h : -1 < x ∧ x < 1) : 0 < Real.sqrt (1 - x ^ 2) :=
  Real.sqrt_pos.2 (by nlinarith)

/-- The two semicircle sections `(-√(1 - x²), √(1 - x²))` form a semialgebraic stack over any
semialgebraic `C ⊆ (-1, 1)`. -/
theorem circlePair_semialgebraic {C : Set (Fin 1 → ℝ)}
    (hC : TauCeti.IsSemialgebraic C) (hsub : C ⊆ xOpenM11) :
    IsSnocSemialgebraicStack C (![circleLower, circleUpper] : Fin 2 → C → ℝ) := by
  let Q : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
  have hQ : ∀ p : Fin 2 → ℝ, MvPolynomial.eval p Q = p 0 ^ 2 + p 1 ^ 2 := fun p ↦ by simp [Q]
  have hP_eq : TauCeti.IsSemialgebraic {p : Fin 2 → ℝ | p 0 ^ 2 + p 1 ^ 2 = 1} := by
    simpa [hQ] using TauCeti.isSemialgebraic_eval_eq Q 1
  have hP_lt : TauCeti.IsSemialgebraic {p : Fin 2 → ℝ | p 0 ^ 2 + p 1 ^ 2 < 1} := by
    simpa [hQ] using TauCeti.isSemialgebraic_eval_lt Q 1
  have hP_gt : TauCeti.IsSemialgebraic {p : Fin 2 → ℝ | 1 < p 0 ^ 2 + p 1 ^ 2} := by
    simpa [hQ] using TauCeti.isSemialgebraic_eval_lt 1 Q
  have hopen : ∀ {p : Fin 2 → ℝ}, Fin.init p ∈ C → -1 < p 0 ∧ p 0 < 1 :=
    fun {p} hpC ↦ mem_xOpenM11.1 (hsub hpC)
  refine ⟨fun i ↦ ?_, fun x i j hij ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    · exact ((continuous_const.sub
        (((continuous_apply 0).comp continuous_subtype_val).pow 2)).sqrt).neg
    · exact (continuous_const.sub (((continuous_apply 0).comp continuous_subtype_val).pow 2)).sqrt
  · fin_cases i <;> fin_cases j <;> simp_all
    have hpos := sqrt_pos_of_openM11 (mem_xOpenM11.1 (hsub x.2))
    dsimp [circleLower, circleUpper]; linarith
  · fin_cases i
    · change TauCeti.IsSemialgebraic (snocSection C (![circleLower, circleUpper] : Fin 2 → C → ℝ) 0)
      have heq : snocSection C (![circleLower, circleUpper] : Fin 2 → C → ℝ) 0 =
          Fin.init ⁻¹' C ∩ {p | p 1 ≤ 0} ∩ {p | p 0 ^ 2 + p 1 ^ 2 = 1} := by
        ext p
        simp only [mem_snocSection, mem_inter_iff, mem_preimage, mem_ofPred_eq,
          Matrix.cons_val_zero, circleLower]
        change (∃ _ : Fin.init p ∈ C, -Real.sqrt (1 - p 0 ^ 2) = p 1) ↔ _
        constructor
        · rintro ⟨hpC, hval⟩
          have hp0 := hopen hpC
          have hnn : 0 ≤ 1 - p 0 ^ 2 := by nlinarith
          refine ⟨⟨hpC, by linarith [Real.sqrt_nonneg (1 - p 0 ^ 2)]⟩, ?_⟩
          have hsq : p 1 ^ 2 = 1 - p 0 ^ 2 := by
            rw [← hval, neg_sq, Real.sq_sqrt hnn]
          linarith
        · rintro ⟨⟨hpC, h1⟩, hsq⟩
          refine ⟨hpC, ?_⟩
          have h1' : p 1 ^ 2 = 1 - p 0 ^ 2 := by linarith
          have hsq' : Real.sqrt (1 - p 0 ^ 2) = -p 1 := by
            rw [← h1', Real.sqrt_sq_eq_abs, abs_of_nonpos h1]
          linarith
      rw [heq]
      exact ((isSemialgebraic_preimage_init hC).inter (isSemialgebraic_coord_le 1 0)).inter hP_eq
    · change TauCeti.IsSemialgebraic (snocSection C (![circleLower, circleUpper] : Fin 2 → C → ℝ) 1)
      have heq : snocSection C (![circleLower, circleUpper] : Fin 2 → C → ℝ) 1 =
          Fin.init ⁻¹' C ∩ {p | 0 ≤ p 1} ∩ {p | p 0 ^ 2 + p 1 ^ 2 = 1} := by
        ext p
        simp only [mem_snocSection, mem_inter_iff, mem_preimage, mem_ofPred_eq, Matrix.cons_val_one]
        change (∃ _ : Fin.init p ∈ C, Real.sqrt (1 - p 0 ^ 2) = p 1) ↔ _
        constructor
        · rintro ⟨hpC, hval⟩
          have hp0 := hopen hpC
          have hnn : 0 ≤ 1 - p 0 ^ 2 := by nlinarith
          refine ⟨⟨hpC, hval ▸ Real.sqrt_nonneg _⟩, ?_⟩
          have hsq : p 1 ^ 2 = 1 - p 0 ^ 2 := by rw [← hval, Real.sq_sqrt hnn]
          linarith
        · rintro ⟨⟨hpC, h1⟩, hsq⟩
          refine ⟨hpC, ?_⟩
          have h1' : p 1 ^ 2 = 1 - p 0 ^ 2 := by linarith
          rw [← h1', Real.sqrt_sq h1]
      rw [heq]
      exact ((isSemialgebraic_preimage_init hC).inter (isSemialgebraic_coord_ge 1 0)).inter hP_eq
  · fin_cases j
    · change TauCeti.IsSemialgebraic (snocSector C (![circleLower, circleUpper] : Fin 2 → C → ℝ) 0)
      have heq : snocSector C (![circleLower, circleUpper] : Fin 2 → C → ℝ) 0 =
          Fin.init ⁻¹' C ∩ {p | p 1 < 0} ∩ {p | 1 < p 0 ^ 2 + p 1 ^ 2} := by
        ext p
        simp only [mem_snocSector, mem_inter_iff, mem_preimage, mem_ofPred_eq]
        constructor
        · rintro ⟨hpC, -, h2⟩
          have hp0 := hopen hpC
          have hlt : p 1 < -Real.sqrt (1 - p 0 ^ 2) := by
            simpa [circleLower, Fin.init] using h2 0 (by decide)
          have hnn : 0 ≤ 1 - p 0 ^ 2 := by nlinarith
          have hpos : 0 < Real.sqrt (1 - p 0 ^ 2) := sqrt_pos_of_openM11 hp0
          refine ⟨⟨hpC, by linarith⟩, ?_⟩
          have hsq : Real.sqrt (1 - p 0 ^ 2) ^ 2 < (-p 1) ^ 2 := by nlinarith
          rw [Real.sq_sqrt hnn] at hsq
          nlinarith
        · rintro ⟨⟨hpC, h1⟩, hgt⟩
          have hp0 := hopen hpC
          have hnn : 0 ≤ 1 - p 0 ^ 2 := by nlinarith
          have hlt : p 1 < -Real.sqrt (1 - p 0 ^ 2) := by
            have hsq : Real.sqrt (1 - p 0 ^ 2) ^ 2 < (-p 1) ^ 2 := by
              rw [Real.sq_sqrt hnn]; nlinarith
            nlinarith [Real.sqrt_nonneg (1 - p 0 ^ 2)]
          refine ⟨hpC, fun i hi ↦ by exfalso; fin_cases i <;> simp at hi, fun i _ ↦ ?_⟩
          fin_cases i
          · simpa [circleLower, Fin.init] using hlt
          · have hpos := sqrt_pos_of_openM11 hp0
            simpa [circleUpper, Fin.init] using lt_trans hlt (by linarith)
      rw [heq]
      exact ((isSemialgebraic_preimage_init hC).inter (isSemialgebraic_coord_lt 1 0)).inter hP_gt
    · change TauCeti.IsSemialgebraic (snocSector C (![circleLower, circleUpper] : Fin 2 → C → ℝ) 1)
      have heq : snocSector C (![circleLower, circleUpper] : Fin 2 → C → ℝ) 1 =
          Fin.init ⁻¹' C ∩ {p | p 0 ^ 2 + p 1 ^ 2 < 1} := by
        ext p
        simp only [mem_snocSector, mem_inter_iff, mem_preimage, mem_ofPred_eq]
        constructor
        · rintro ⟨hpC, h1, h2⟩
          have hp0 := hopen hpC
          have hlo : -Real.sqrt (1 - p 0 ^ 2) < p 1 := by
            simpa [circleLower, Fin.init] using h1 0 (by decide)
          have hhi : p 1 < Real.sqrt (1 - p 0 ^ 2) := by
            simpa [circleUpper, Fin.init] using h2 1 (by decide)
          have hnn : 0 ≤ 1 - p 0 ^ 2 := by nlinarith
          have hsq : p 1 ^ 2 < Real.sqrt (1 - p 0 ^ 2) ^ 2 := by nlinarith
          rw [Real.sq_sqrt hnn] at hsq
          exact ⟨hpC, by linarith⟩
        · rintro ⟨hpC, hlt⟩
          have hp0 := hopen hpC
          have hnn : 0 ≤ 1 - p 0 ^ 2 := by nlinarith
          have hsq : p 1 ^ 2 < Real.sqrt (1 - p 0 ^ 2) ^ 2 := by rw [Real.sq_sqrt hnn]; linarith
          have hlo : -Real.sqrt (1 - p 0 ^ 2) < p 1 := by nlinarith [Real.sqrt_nonneg (1 - p 0 ^ 2)]
          have hhi : p 1 < Real.sqrt (1 - p 0 ^ 2) := by nlinarith [Real.sqrt_nonneg (1 - p 0 ^ 2)]
          refine ⟨hpC, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
          · fin_cases i
            · simpa [circleLower, Fin.init] using hlo
            · simp at hi
          · fin_cases i
            · simp at hi
            · simpa [circleUpper, Fin.init] using hhi
      rw [heq]
      exact (isSemialgebraic_preimage_init hC).inter hP_lt
    · change TauCeti.IsSemialgebraic (snocSector C (![circleLower, circleUpper] : Fin 2 → C → ℝ) 2)
      have heq : snocSector C (![circleLower, circleUpper] : Fin 2 → C → ℝ) 2 =
          Fin.init ⁻¹' C ∩ {p | 0 < p 1} ∩ {p | 1 < p 0 ^ 2 + p 1 ^ 2} := by
        ext p
        simp only [mem_snocSector, mem_inter_iff, mem_preimage, mem_ofPred_eq]
        constructor
        · rintro ⟨hpC, h1, -⟩
          have hp0 := hopen hpC
          have hgt : Real.sqrt (1 - p 0 ^ 2) < p 1 := by
            simpa [circleUpper, Fin.init] using h1 1 (by decide)
          have hnn : 0 ≤ 1 - p 0 ^ 2 := by nlinarith
          have hpos : 0 < Real.sqrt (1 - p 0 ^ 2) := sqrt_pos_of_openM11 hp0
          refine ⟨⟨hpC, by linarith⟩, ?_⟩
          have hsq : Real.sqrt (1 - p 0 ^ 2) ^ 2 < p 1 ^ 2 := by nlinarith
          rw [Real.sq_sqrt hnn] at hsq
          nlinarith
        · rintro ⟨⟨hpC, h1⟩, hgt⟩
          have hp0 := hopen hpC
          have hnn : 0 ≤ 1 - p 0 ^ 2 := by nlinarith
          have hgt' : Real.sqrt (1 - p 0 ^ 2) < p 1 := by
            have hsq : Real.sqrt (1 - p 0 ^ 2) ^ 2 < p 1 ^ 2 := by
              rw [Real.sq_sqrt hnn]; nlinarith
            nlinarith [Real.sqrt_nonneg (1 - p 0 ^ 2)]
          refine ⟨hpC, fun i _ ↦ ?_, fun i hi ↦ by exfalso; fin_cases i <;> simp at hi⟩
          fin_cases i
          · have hpos := sqrt_pos_of_openM11 hp0
            simpa [circleLower, Fin.init] using lt_trans (by linarith) hgt'
          · simpa [circleUpper, Fin.init] using hgt'
      rw [heq]
      exact ((isSemialgebraic_preimage_init hC).inter (isSemialgebraic_coord_gt 1 0)).inter hP_gt

/-! ### Generic adaptedness helpers for unit-disk stacks -/

/-- Cell-inclusion/disjointness relations for the constant `0` stack over `{±1}` relative to
`unitDisk`. -/
theorem disk_const0_cell_rel {C : Set (Fin 1 → ℝ)} (hsub : ∀ q ∈ C, q 0 ^ 2 = 1) :
    Disjoint (snocStackCell C (fun (_ : Fin 1) _ ↦ (0 : ℝ)) 0) unitDisk ∧
    snocStackCell C (fun (_ : Fin 1) _ ↦ (0 : ℝ)) 1 ⊆ unitDisk ∧
    Disjoint (snocStackCell C (fun (_ : Fin 1) _ ↦ (0 : ℝ)) 2) unitDisk := by
  refine ⟨disjoint_left.2 fun p hp1 hp2 ↦ ?_, fun p hp ↦ ?_, disjoint_left.2 fun p hp1 hp2 ↦ ?_⟩
  · rw [snocStackCell_single_zero, mem_snocSector] at hp1
    obtain ⟨hpC, -, hlt⟩ := hp1
    have h0 : p 0 ^ 2 = 1 := hsub _ hpC
    have h1 : p 1 < 0 := by simpa using hlt 0 le_rfl
    have hd : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := hp2
    nlinarith
  · rw [snocStackCell_single_one, mem_snocSection] at hp
    obtain ⟨hpC, hval⟩ := hp
    have h0 : p 0 ^ 2 = 1 := hsub _ hpC
    have h1 : p 1 = 0 := by simpa using hval.symm
    change p 0 ^ 2 + p 1 ^ 2 ≤ 1; nlinarith
  · rw [snocStackCell_single_two, mem_snocSector] at hp1
    obtain ⟨hpC, hgt, -⟩ := hp1
    have h0 : p 0 ^ 2 = 1 := hsub _ hpC
    have h1 : 0 < p 1 := by simpa using hgt 0 (by decide)
    have hd : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := hp2
    nlinarith

/-- Disjointness of the empty stack over `{|x| > 1}` from `unitDisk`. -/
theorem disk_empty_cell_rel {C : Set (Fin 1 → ℝ)} (hsub : ∀ q ∈ C, 1 < q 0 ^ 2) :
    Disjoint (snocStackCell C (Fin.elim0 : Fin 0 → C → ℝ) 0) unitDisk := by
  rw [snocStackCell_of_even _ _ 0 (by decide), disjoint_left]
  intro p hp1 hp2
  rw [mem_snocSector] at hp1
  have h0 : 1 < p 0 ^ 2 := hsub _ hp1.1
  have hd : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := hp2
  nlinarith

/-- Cell-inclusion/disjointness relations for the semicircle-pair stack over `C ⊆ (-1, 1)` relative
to `unitDisk`. -/
theorem disk_pair_cell_rel {C : Set (Fin 1 → ℝ)} (hsub : C ⊆ xOpenM11) :
    let θ : Fin 2 → C → ℝ := ![circleLower, circleUpper]
    Disjoint (snocStackCell C θ 0) unitDisk ∧
    snocStackCell C θ 1 ⊆ unitDisk ∧
    snocStackCell C θ 2 ⊆ unitDisk ∧
    snocStackCell C θ 3 ⊆ unitDisk ∧
    Disjoint (snocStackCell C θ 4) unitDisk := by
  dsimp only
  have hopen : ∀ {p : Fin 2 → ℝ}, Fin.init p ∈ C → -1 < p 0 ∧ p 0 < 1 :=
    fun {p} hpC ↦ mem_xOpenM11.1 (hsub hpC)
  refine ⟨disjoint_left.2 fun p hp1 hp2 ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_,
    disjoint_left.2 fun p hp1 hp2 ↦ ?_⟩
  · rw [snocStackCell_of_even _ _ 0 (by decide), mem_snocSector] at hp1
    obtain ⟨hpC, -, h2⟩ := hp1
    have hp0 := hopen hpC
    have hlt : p 1 < -Real.sqrt (1 - p 0 ^ 2) := by
      simpa [circleLower, Fin.init] using h2 0 (by decide)
    have hnn : 0 ≤ 1 - p 0 ^ 2 := by nlinarith
    have hsq : Real.sqrt (1 - p 0 ^ 2) ^ 2 < (-p 1) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (1 - p 0 ^ 2)]
    rw [Real.sq_sqrt hnn] at hsq
    have hd : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := hp2
    nlinarith
  · rw [snocStackCell_of_odd _ _ 1 (by decide), mem_snocSection] at hp
    obtain ⟨hpC, hval⟩ := hp
    have hp0 := hopen hpC
    have h1 : -Real.sqrt (1 - p 0 ^ 2) = p 1 := by simpa [circleLower, Fin.init] using hval
    have hnn : 0 ≤ 1 - p 0 ^ 2 := by nlinarith
    change p 0 ^ 2 + p 1 ^ 2 ≤ 1
    rw [← h1, neg_sq, Real.sq_sqrt hnn]; linarith
  · rw [snocStackCell_of_even _ _ 2 (by decide), mem_snocSector] at hp
    obtain ⟨hpC, h1, h2⟩ := hp
    have hp0 := hopen hpC
    have hlo : -Real.sqrt (1 - p 0 ^ 2) < p 1 := by
      simpa [circleLower, Fin.init] using h1 0 (by decide)
    have hhi : p 1 < Real.sqrt (1 - p 0 ^ 2) := by
      simpa [circleUpper, Fin.init] using h2 1 (by decide)
    have hnn : 0 ≤ 1 - p 0 ^ 2 := by nlinarith
    have hsq : p 1 ^ 2 < Real.sqrt (1 - p 0 ^ 2) ^ 2 := by nlinarith
    rw [Real.sq_sqrt hnn] at hsq
    change p 0 ^ 2 + p 1 ^ 2 ≤ 1; linarith
  · rw [snocStackCell_of_odd _ _ 3 (by decide), mem_snocSection] at hp
    obtain ⟨hpC, hval⟩ := hp
    have hp0 := hopen hpC
    have h1 : Real.sqrt (1 - p 0 ^ 2) = p 1 := by simpa [circleUpper, Fin.init] using hval
    have hnn : 0 ≤ 1 - p 0 ^ 2 := by nlinarith
    change p 0 ^ 2 + p 1 ^ 2 ≤ 1
    rw [← h1, Real.sq_sqrt hnn]; linarith
  · rw [snocStackCell_of_even _ _ 4 (by decide), mem_snocSector] at hp1
    obtain ⟨hpC, h1, -⟩ := hp1
    have hp0 := hopen hpC
    have hgt : Real.sqrt (1 - p 0 ^ 2) < p 1 := by
      simpa [circleUpper, Fin.init] using h1 1 (by decide)
    have hnn : 0 ≤ 1 - p 0 ^ 2 := by nlinarith
    have hsq : Real.sqrt (1 - p 0 ^ 2) ^ 2 < p 1 ^ 2 := by
      nlinarith [Real.sqrt_nonneg (1 - p 0 ^ 2)]
    rw [Real.sq_sqrt hnn] at hsq
    have hd : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := hp2
    nlinarith

/-! ### Construction of `diskCAD` (`𝒞`) and `diskCAD'` (`𝒞'`) -/

private noncomputable def diskCount (C : Set (Fin 1 → ℝ)) : ℕ :=
  @ite _ (C = xEqM1 ∨ C = xEq1) (Classical.propDecidable _) 1
    (@ite _ (C ⊆ xOpenM11) (Classical.propDecidable _) 2 0)

private noncomputable def diskTheta (C : Set (Fin 1 → ℝ)) : Fin (diskCount C) → C → ℝ :=
  @dite _ (C = xEqM1 ∨ C = xEq1) (Classical.propDecidable _)
    (fun _ ↦ fun _ _ ↦ 0)
    (fun h1 ↦
      @dite _ (C ⊆ xOpenM11) (Classical.propDecidable _)
        (fun h2 ↦ fun i ↦ (![circleLower, circleUpper] : Fin 2 → C → ℝ)
          (i.cast (by simp [diskCount, h1, h2])))
        (fun h2 ↦ fun i ↦ Fin.elim0 (i.cast (by simp [diskCount, h1, h2]))))

private theorem diskStack_ok {C : Set (Fin 1 → ℝ)} (hC : TauCeti.IsSemialgebraic C) :
    IsSnocSemialgebraicStack C (diskTheta C) := by
  by_cases h1 : C = xEqM1 ∨ C = xEq1
  · have hst := isSnocSemialgebraicStack_const hC (fun _ : Fin 1 ↦ 0)
      (fun a b hab ↦ absurd hab (by omega))
    have heq : diskTheta C = fun i ↦ (fun (_ : Fin 1) (_ : C) ↦ (0 : ℝ))
        (i.cast (by simp [diskCount, h1])) := by
      funext i x; simp [diskTheta, h1]
    rw [heq]; exact hst.cast (by simp [diskCount, h1])
  · by_cases h2 : C ⊆ xOpenM11
    · have hst := circlePair_semialgebraic hC h2
      have heq : diskTheta C = fun i ↦ (![circleLower, circleUpper] : Fin 2 → C → ℝ)
          (i.cast (by simp [diskCount, h1, h2])) := by
        funext i x; simp [diskTheta, h1, h2]
      rw [heq]; exact hst.cast (by simp [diskCount, h1, h2])
    · have hst := isSnocSemialgebraicStack_empty hC
      have heq : diskTheta C = fun i ↦ Fin.elim0 (i.cast (by simp [diskCount, h1, h2])) := by
        funext i x; simp [diskTheta, h1, h2]
      rw [heq]; exact hst.cast (by simp [diskCount, h1, h2])

/-- `xLtM1` is neither `{±1}` nor a subset of `(-1, 1)`. -/
theorem xLtM1_not_eq_or_sub : ¬ (xLtM1 = xEqM1 ∨ xLtM1 = xEq1) ∧ ¬ (xLtM1 ⊆ xOpenM11) := by
  have hm2 : (![-2] : Fin 1 → ℝ) ∈ xLtM1 := by
    simp only [mem_xLtM1, Matrix.cons_val_zero]; norm_num
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro (h | h)
    · have : (![-2] : Fin 1 → ℝ) ∈ xEqM1 := h ▸ hm2
      simp only [mem_xEqM1, Matrix.cons_val_zero] at this; norm_num at this
    · have : (![-2] : Fin 1 → ℝ) ∈ xEq1 := h ▸ hm2
      simp only [mem_xEq1, Matrix.cons_val_zero] at this; norm_num at this
  · have hmem := h hm2
    simp only [mem_xOpenM11, Matrix.cons_val_zero] at hmem; norm_num at hmem

/-- `xGt1` is neither `{±1}` nor a subset of `(-1, 1)`. -/
theorem xGt1_not_eq_or_sub : ¬ (xGt1 = xEqM1 ∨ xGt1 = xEq1) ∧ ¬ (xGt1 ⊆ xOpenM11) := by
  have hp2 : (![2] : Fin 1 → ℝ) ∈ xGt1 := by
    simp only [mem_xGt1, Matrix.cons_val_zero]; norm_num
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro (h | h)
    · have : (![2] : Fin 1 → ℝ) ∈ xEqM1 := h ▸ hp2
      simp only [mem_xEqM1, Matrix.cons_val_zero] at this; norm_num at this
    · have : (![2] : Fin 1 → ℝ) ∈ xEq1 := h ▸ hp2
      simp only [mem_xEq1, Matrix.cons_val_zero] at this; norm_num at this
  · have hmem := h hp2
    simp only [mem_xOpenM11, Matrix.cons_val_zero] at hmem; norm_num at hmem

/-- Any nonempty `C ⊆ (-1, 1)` is distinct from `{-1}` and `{1}`. -/
theorem not_eq_m1_or_1_of_sub_open {C : Set (Fin 1 → ℝ)} (hsub : C ⊆ xOpenM11)
    (hne : C.Nonempty) : ¬ (C = xEqM1 ∨ C = xEq1) := by
  obtain ⟨q, hq⟩ := hne
  have hq' := mem_xOpenM11.1 (hsub hq)
  rintro (rfl | rfl)
  · have := mem_xEqM1.1 hq; linarith
  · have := mem_xEq1.1 hq; linarith

private theorem diskStack_adapted_cell {C : Set (Fin 1 → ℝ)}
    (hcase : C = xLtM1 ∨ C = xEqM1 ∨ C ⊆ xOpenM11 ∨ C = xEq1 ∨ C = xGt1)
    (idx : Fin (2 * diskCount C + 1)) :
    snocStackCell C (diskTheta C) idx ⊆ unitDisk ∨
      Disjoint (snocStackCell C (diskTheta C) idx) unitDisk := by
  by_cases h1 : C = xEqM1 ∨ C = xEq1
  · have hq : ∀ q ∈ C, q 0 ^ 2 = 1 := by
      intro q hq
      rcases h1 with rfl | rfl
      · rw [mem_xEqM1.1 hq]; norm_num
      · rw [mem_xEq1.1 hq]; norm_num
    have hcnt : diskCount C = 1 := by simp [diskCount, h1]
    have hEq := snocStackCell_eq_of_stackFun_eq (C := C) (θ₁ := diskTheta C)
      (θ₂ := fun (_ : Fin 1) (_ : C) ↦ (0 : ℝ)) hcnt
      (fun i x ↦ by simp [diskTheta, h1]) idx
    rw [hEq]
    obtain ⟨hd0, hs1, hd2⟩ := disk_const0_cell_rel hq
    have h3 : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 := by omega
    rcases h3 with h | h | h
    · exact Or.inr (by rw [show idx.cast (by omega) = (0 : Fin 3) from Fin.ext h]; exact hd0)
    · exact Or.inl (by rw [show idx.cast (by omega) = (1 : Fin 3) from Fin.ext h]; exact hs1)
    · exact Or.inr (by rw [show idx.cast (by omega) = (2 : Fin 3) from Fin.ext h]; exact hd2)
  · by_cases h2 : C ⊆ xOpenM11
    · have hcnt : diskCount C = 2 := by simp [diskCount, h1, h2]
      have hEq := snocStackCell_eq_of_stackFun_eq (C := C) (θ₁ := diskTheta C)
        (θ₂ := (![circleLower, circleUpper] : Fin 2 → C → ℝ)) hcnt
        (fun i x ↦ by simp [diskTheta, h1, h2]) idx
      rw [hEq]
      obtain ⟨hd0, hs1, hs2, hs3, hd4⟩ := disk_pair_cell_rel h2
      have h5 : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 ∨ idx.val = 3 ∨ idx.val = 4 := by omega
      rcases h5 with h | h | h | h | h
      · exact Or.inr (by rw [show idx.cast (by omega) = (0 : Fin 5) from Fin.ext h]; exact hd0)
      · exact Or.inl (by rw [show idx.cast (by omega) = (1 : Fin 5) from Fin.ext h]; exact hs1)
      · exact Or.inl (by rw [show idx.cast (by omega) = (2 : Fin 5) from Fin.ext h]; exact hs2)
      · exact Or.inl (by rw [show idx.cast (by omega) = (3 : Fin 5) from Fin.ext h]; exact hs3)
      · exact Or.inr (by rw [show idx.cast (by omega) = (4 : Fin 5) from Fin.ext h]; exact hd4)
    · have hq : ∀ q ∈ C, 1 < q 0 ^ 2 := by
        rcases hcase with rfl | rfl | h | rfl | rfl
        · intro q hq; simp at hq; nlinarith
        · exact absurd (Or.inl rfl) h1
        · exact absurd h h2
        · exact absurd (Or.inr rfl) h1
        · intro q hq; simp at hq; nlinarith
      have hcnt : diskCount C = 0 := by simp [diskCount, h1, h2]
      have hEq := snocStackCell_eq_of_stackFun_eq (C := C) (θ₁ := diskTheta C)
        (θ₂ := (Fin.elim0 : Fin 0 → C → ℝ)) hcnt
        (fun i _ ↦ Fin.elim0 (i.cast hcnt)) idx
      rw [hEq, show idx.cast (by omega) = (0 : Fin 1) from Fin.ext (by omega)]
      exact Or.inr (disk_empty_cell_rel hq)

private theorem disk_subtreeFrom_eq {𝒞 : AdaptedCAD unitDisk} {ℬ : CAD 1}
    (h𝒞 : 𝒞.toCAD = CAD.ofStacks ℬ diskCount diskTheta
      (fun _ hC ↦ diskStack_ok (ℬ.isCAD.isSemialgebraic hC)))
    {C : Set (Fin 1 → ℝ)} (hC : C ∈ ℬ.cells)
    (hcase : C = xLtM1 ∨ C = xEqM1 ∨ C ⊆ xOpenM11 ∨ C = xEq1 ∨ C = xGt1) :
    𝒞.subtreeFrom (k := 1) (d := 1) rfl C =
      @ite _ (C = xEqM1 ∨ C = xEq1) (Classical.propDecidable _) ftfTree
        (@ite _ (C ⊆ xOpenM11) (Classical.propDecidable _) ft3fTree fTree) := by
  have hproj : 𝒞.toCAD.project = ℬ := by rw [h𝒞, CAD.project_ofStacks]
  rw [AdaptedCAD.subtreeFrom_succ, CAD.level_self]
  obtain ⟨hcnt, hcell⟩ := CAD.stackCount_and_cell_of_eq_ofStacks h𝒞 hC
  by_cases h1 : C = xEqM1 ∨ C = xEq1
  · simp only [h1, ↓reduceIte]
    have hcnt' : 𝒞.toCAD.stackCount C = 1 := by rw [hcnt]; simp [diskCount, h1]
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
      exact snocStackCell_eq_of_stackFun_eq (by simp [diskCount, h1])
        (fun i x ↦ by simp [diskTheta, h1]) (j.cast (by omega))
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
      have hcnt' : 𝒞.toCAD.stackCount C = 2 := by rw [hcnt]; simp [diskCount, h1, h2]
      obtain ⟨hd0, hs1, hs2, hs3, hd4⟩ := disk_pair_cell_rel h2
      rw [ft3fTree_eq]
      refine CADTree.node_eq_of_eq hcnt' fun j ↦ ?_
      rw [AdaptedCAD.subtreeFrom_zero]
      have hmem := 𝒞.toCAD.stackCell_mem (by rw [hproj]; exact hC) j
      have hne := 𝒞.toCAD.isCAD.nonempty_of_mem hmem
      have hsc : 𝒞.toCAD.stackCell C j =
          snocStackCell C (![circleLower, circleUpper] : Fin 2 → C → ℝ) (j.cast (by omega)) := by
        rw [hcell j]
        exact snocStackCell_eq_of_stackFun_eq (by simp [diskCount, h1, h2])
          (fun i x ↦ by simp [diskTheta, h1, h2]) (j.cast (by omega))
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
    · simp only [h2, ↓reduceIte]
      have hcnt' : 𝒞.toCAD.stackCount C = 0 := by rw [hcnt]; simp [diskCount, h1, h2]
      have hq : ∀ q ∈ C, 1 < q 0 ^ 2 := by
        rcases hcase with rfl | rfl | h | rfl | rfl
        · intro q hq; simp at hq; nlinarith
        · exact absurd (Or.inl rfl) h1
        · exact absurd h h2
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
        exact snocStackCell_eq_of_stackFun_eq (by simp [diskCount, h1, h2])
          (fun i _ ↦ Fin.elim0 (i.cast (by simp [diskCount, h1, h2]))) (j.cast (by omega))
      have hjc : j.cast (by omega) = (0 : Fin 1) := Fin.ext (by omega)
      have hnot : ¬ (𝒞.toCAD.stackCell C j ⊆ unitDisk) := fun hs ↦ by
        obtain ⟨p, hp⟩ := hne; exact disjoint_left.1 hd0 (hjc ▸ hsc ▸ hp) (hs hp)
      rw [hjc]; simpa [decide_eq_false_iff_not] using hnot

/-- **Example `\ref{ex:diskMotiv}` (`main.tex:545`)**: the minimum CAD `𝒞` adapted to `unitDisk`
(13 cells). -/
noncomputable def diskCAD : AdaptedCAD unitDisk where
  toCAD := CAD.ofStacks cutM11CAD diskCount diskTheta
    (fun C hC ↦ diskStack_ok (cutM11CAD.isCAD.isSemialgebraic hC))
  adapted := by
    rw [CAD.isAdapted_iff_subset_or_disjoint]
    intro E hE
    simp only [CAD.ofStacks_cells, mem_iUnion₂] at hE
    obtain ⟨C, hC, hEst⟩ := hE
    rw [← range_snocStackCell] at hEst
    obtain ⟨idx, rfl⟩ := hEst
    refine diskStack_adapted_cell ?_ idx
    rcases mem_cutM11CAD_cells.1 hC with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl Subset.rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- **Example `\ref{ex:diskMotiv}` (`main.tex:546`)**: the refined CAD `𝒞'` adapted to `unitDisk`
obtained by splitting `(-1, 1)` at `x = 0` (23 cells). -/
noncomputable def diskCAD' : AdaptedCAD unitDisk where
  toCAD := CAD.ofStacks cutM101CAD diskCount diskTheta
    (fun C hC ↦ diskStack_ok (cutM101CAD.isCAD.isSemialgebraic hC))
  adapted := by
    rw [CAD.isAdapted_iff_subset_or_disjoint]
    intro E hE
    simp only [CAD.ofStacks_cells, mem_iUnion₂] at hE
    obtain ⟨C, hC, hEst⟩ := hE
    rw [← range_snocStackCell] at hEst
    obtain ⟨idx, rfl⟩ := hEst
    refine diskStack_adapted_cell ?_ idx
    rcases mem_cutM101CAD_cells.1 hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl xOpenM10_subset_xOpenM11))
    · exact Or.inr (Or.inr (Or.inl xEq0_subset_xOpenM11))
    · exact Or.inr (Or.inr (Or.inl xOpen01_subset_xOpenM11))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private theorem diskCAD_tree_eq :
    diskCAD.tree = .node 2 ![fTree, ftfTree, ft3fTree, ftfTree, fTree] := by
  have hl1 : diskCAD.toCAD.level (0 + 1) (by omega) = cutM11CAD := by
    rw [CAD.level_project diskCAD.toCAD 1 le_rfl]
    change (CAD.ofStacks cutM11CAD _ _ _).project.level 1 le_rfl = cutM11CAD
    rw [CAD.project_ofStacks, CAD.level_self]
  rw [AdaptedCAD.tree_eq_subtreeFrom, AdaptedCAD.subtreeFrom_succ]
  have hl1' := hl1.trans cutM11CAD_eq_ofStacks
  obtain ⟨hcnt1, hcell1⟩ := CAD.stackCount_and_cell_of_eq_ofStacks hl1'
    (by rw [CAD.trivial_cells]; exact rfl)
  refine CADTree.node_eq_of_eq hcnt1 fun j ↦ ?_
  obtain ⟨h0, h1, h2, h3, h4⟩ := cutM11CAD_stackCells
  have hj5 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by omega
  rcases hj5 with hj | hj | hj | hj | hj
  · have hjc : j.cast (by omega) = (0 : Fin 5) := Fin.ext hj
    rw [hcell1 j, hjc, h0]
    have hs := disk_subtreeFrom_eq (𝒞 := diskCAD) rfl
      (mem_cutM11CAD_cells.2 (Or.inl rfl)) (Or.inl rfl)
    rw [hs]; simp [xLtM1_not_eq_or_sub.1, xLtM1_not_eq_or_sub.2]
  · have hjc : j.cast (by omega) = (1 : Fin 5) := Fin.ext hj
    rw [hcell1 j, hjc, h1]
    have hs := disk_subtreeFrom_eq (𝒞 := diskCAD) rfl
      (mem_cutM11CAD_cells.2 (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl))
    rw [hs]; simp
  · have hjc : j.cast (by omega) = (2 : Fin 5) := Fin.ext hj
    rw [hcell1 j, hjc, h2]
    have hs := disk_subtreeFrom_eq (𝒞 := diskCAD) rfl
      (mem_cutM11CAD_cells.2 (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inl Subset.rfl)))
    have hne : xOpenM11.Nonempty :=
      ⟨![0], by simp only [mem_xOpenM11, Matrix.cons_val_zero]; norm_num⟩
    rw [hs]; simp [not_eq_m1_or_1_of_sub_open Subset.rfl hne]
  · have hjc : j.cast (by omega) = (3 : Fin 5) := Fin.ext hj
    rw [hcell1 j, hjc, h3]
    have hs := disk_subtreeFrom_eq (𝒞 := diskCAD) rfl
      (mem_cutM11CAD_cells.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    rw [hs]; simp
  · have hjc : j.cast (by omega) = (4 : Fin 5) := Fin.ext hj
    rw [hcell1 j, hjc, h4]
    have hs := disk_subtreeFrom_eq (𝒞 := diskCAD) rfl
      (mem_cutM11CAD_cells.2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    rw [hs]; simp [xGt1_not_eq_or_sub.1, xGt1_not_eq_or_sub.2]

private theorem diskCAD'_tree_eq :
    diskCAD'.tree = .node 3 ![fTree, ftfTree, ft3fTree, ft3fTree, ft3fTree, ftfTree, fTree] := by
  have hl1 : diskCAD'.toCAD.level (0 + 1) (by omega) = cutM101CAD := by
    rw [CAD.level_project diskCAD'.toCAD 1 le_rfl]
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
    rw [hcell1 j, hjc, h0]
    have hs := disk_subtreeFrom_eq (𝒞 := diskCAD') rfl
      (mem_cutM101CAD_cells.2 (Or.inl rfl)) (Or.inl rfl)
    rw [hs]; simp [xLtM1_not_eq_or_sub.1, xLtM1_not_eq_or_sub.2]
  · have hjc : j.cast (by omega) = (1 : Fin 7) := Fin.ext hj
    rw [hcell1 j, hjc, h1]
    have hs := disk_subtreeFrom_eq (𝒞 := diskCAD') rfl
      (mem_cutM101CAD_cells.2 (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl))
    rw [hs]; simp
  · have hjc : j.cast (by omega) = (2 : Fin 7) := Fin.ext hj
    rw [hcell1 j, hjc, h2]
    have hs := disk_subtreeFrom_eq (𝒞 := diskCAD') rfl
      (mem_cutM101CAD_cells.2 (Or.inr (Or.inr (Or.inl rfl))))
      (Or.inr (Or.inr (Or.inl xOpenM10_subset_xOpenM11)))
    have hne : xOpenM10.Nonempty :=
      ⟨![-1 / 2], by simp only [mem_xOpenM10, Matrix.cons_val_zero]; norm_num⟩
    rw [hs]
    simp [not_eq_m1_or_1_of_sub_open xOpenM10_subset_xOpenM11 hne, xOpenM10_subset_xOpenM11]
  · have hjc : j.cast (by omega) = (3 : Fin 7) := Fin.ext hj
    rw [hcell1 j, hjc, h3]
    have hs := disk_subtreeFrom_eq (𝒞 := diskCAD') rfl
      (mem_cutM101CAD_cells.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr (Or.inl xEq0_subset_xOpenM11)))
    have hne : xEq0.Nonempty := ⟨![0], by simp⟩
    rw [hs]; simp [not_eq_m1_or_1_of_sub_open xEq0_subset_xOpenM11 hne, xEq0_subset_xOpenM11]
  · have hjc : j.cast (by omega) = (4 : Fin 7) := Fin.ext hj
    rw [hcell1 j, hjc, h4]
    have hs := disk_subtreeFrom_eq (𝒞 := diskCAD') rfl
      (mem_cutM101CAD_cells.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      (Or.inr (Or.inr (Or.inl xOpen01_subset_xOpenM11)))
    have hne : xOpen01.Nonempty :=
      ⟨![1 / 2], by simp only [mem_xOpen01, Matrix.cons_val_zero]; norm_num⟩
    rw [hs]; simp [not_eq_m1_or_1_of_sub_open xOpen01_subset_xOpenM11 hne, xOpen01_subset_xOpenM11]
  · have hjc : j.cast (by omega) = (5 : Fin 7) := Fin.ext hj
    rw [hcell1 j, hjc, h5]
    have hs := disk_subtreeFrom_eq (𝒞 := diskCAD') rfl
      (mem_cutM101CAD_cells.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    rw [hs]; simp
  · have hjc : j.cast (by omega) = (6 : Fin 7) := Fin.ext hj
    rw [hcell1 j, hjc, h6]
    have hs := disk_subtreeFrom_eq (𝒞 := diskCAD') rfl
      (mem_cutM101CAD_cells.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
      (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    rw [hs]; simp [xGt1_not_eq_or_sub.1, xGt1_not_eq_or_sub.2]

/-- **Example `\ref{ex:diskMotiv}` (`main.tex:545`)**: `diskCAD` is the unique minimum CAD adapted
to `unitDisk`. -/
theorem isMinimumCAD_diskCAD : IsMinimumCAD diskCAD := by
  have hmin : IsMinimalCAD diskCAD := by
    rw [isMinimalCAD_iff_normal]
    rintro ⟨𝒟, hred⟩
    obtain ⟨A, hrule⟩ := cadRed_iff.1 hred
    have hr := (cadRedRule_iff.1 hrule).1
    rw [diskCAD_tree_eq] at hr
    cases A with
    | nil => exact not_isTreeRedRule_nil _ hr
    | cons a rest =>
      cases rest with
      | nil =>
        rw [isTreeRedRule_singleton_iff] at hr
        obtain ⟨ha, h1, h2⟩ := hr
        have ha24 : a = 2 ∨ a = 4 := by omega
        rcases ha24 with rfl | rfl
        · exact fTree_ne_ftfTree (by simpa using h1)
        · exact fTree_ne_ftfTree (by simpa using h2.symm)
      | cons b rest' =>
        rw [isTreeRedRule_cons_cons_iff] at hr
        obtain ⟨ha, hb⟩ := hr
        have ha5 : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
        rcases ha5 with rfl | rfl | rfl | rfl | rfl
        · exact not_isTreeRedRule_fTree _ hb
        · exact not_isTreeRedRule_ftfTree _ hb
        · exact not_isTreeRedRule_ft3fTree _ hb
        · exact not_isTreeRedRule_ftfTree _ hb
        · exact not_isTreeRedRule_fTree _ hb
  obtain ⟨ℳ, hℳ⟩ := exists_minimumCAD_dim2 isSemialgebraic_unitDisk
  have hEq : ℳ = diskCAD :=
    (isMinimalCAD_iff.1 hmin) ℳ ((isMinimumCAD_iff.1 hℳ) diskCAD)
  exact hEq ▸ hℳ

/-- **Example (`main.tex:603`)**: `Red(Tree(𝒞')) = {Ψ₄}`. -/
theorem isTreeRedRule_diskCAD'_iff (A : List ℕ) :
    IsTreeRedRule diskCAD'.tree A ↔ A = [4] := by
  rw [diskCAD'_tree_eq]
  cases A with
  | nil => exact ⟨fun h ↦ (not_isTreeRedRule_nil _ h).elim, fun h ↦ by cases h⟩
  | cons a rest =>
    cases rest with
    | nil =>
      rw [isTreeRedRule_singleton_iff]
      constructor
      · rintro ⟨ha, h1, h2⟩
        have ha246 : a = 2 ∨ a = 4 ∨ a = 6 := by omega
        rcases ha246 with rfl | rfl | rfl
        · exact absurd (by simpa using h1) fTree_ne_ftfTree
        · rfl
        · exact absurd (by simpa using h2.symm) fTree_ne_ftfTree
      · intro h; rcases List.cons.inj h with ⟨rfl, _⟩; exact ⟨by omega, rfl, rfl⟩
    | cons b rest' =>
      rw [isTreeRedRule_cons_cons_iff]
      constructor
      · rintro ⟨ha, hb⟩
        have ha7 : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
        rcases ha7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (not_isTreeRedRule_fTree _ hb).elim
        · exact (not_isTreeRedRule_ftfTree _ hb).elim
        · exact (not_isTreeRedRule_ft3fTree _ hb).elim
        · exact (not_isTreeRedRule_ft3fTree _ hb).elim
        · exact (not_isTreeRedRule_ft3fTree _ hb).elim
        · exact (not_isTreeRedRule_ftfTree _ hb).elim
        · exact (not_isTreeRedRule_fTree _ hb).elim
      · intro h; cases h

/-- **Example (`main.tex:603`)**: the tree reduction rule `Ψ₄` lifts to the CAD reduction rule
`Φ₄ : 𝒞' → 𝒞` from `diskCAD'` to `diskCAD`. -/
theorem cadRedRule_diskCAD'_diskCAD : CADRedRule diskCAD' [4] diskCAD := by
  have hle : diskCAD ≤ diskCAD' := (isMinimumCAD_iff.1 isMinimumCAD_diskCAD) diskCAD'
  have hne : diskCAD' ≠ diskCAD := fun h ↦ by
    have ht := congrArg AdaptedCAD.tree h
    rw [diskCAD'_tree_eq, diskCAD_tree_eq] at ht
    cases ht
  have hrt : Relation.ReflTransGen (CADRed unitDisk) diskCAD' diskCAD :=
    reflTransGen_cadRed_iff_le.2 hle
  rcases Relation.ReflTransGen.cases_head hrt with hEq | ⟨𝒟, hstep, hrest⟩
  · exact absurd hEq hne
  · obtain ⟨A, hrule⟩ := cadRed_iff.1 hstep
    have hA : A = [4] := (isTreeRedRule_diskCAD'_iff A).1 (cadRedRule_iff.1 hrule).1
    subst hA
    have h𝒟_ge : diskCAD ≤ 𝒟 := reflTransGen_cadRed_iff_le.1 hrest
    have hred_eq : diskCAD'.tree.reduce [4] = diskCAD.tree := by
      rw [diskCAD'_tree_eq, diskCAD_tree_eq, CADTree.reduce_singleton _ (by omega)]
      refine CADTree.node_eq_of_eq rfl fun j ↦ ?_
      fin_cases j <;> rfl
    have hcard_le : 𝒟.toCAD.cells.ncard ≤ diskCAD.toCAD.cells.ncard := by
      calc 𝒟.toCAD.cells.ncard
          ≤ (diskCAD'.tree.reduce [4]).leafCount := hrule.ncard_cells_le
        _ = diskCAD.tree.leafCount := by rw [hred_eq]
        _ = diskCAD.toCAD.cells.ncard := diskCAD.ncard_cells_eq_leafCount.symm
    have hEq𝒟 : diskCAD = 𝒟 := by
      by_contra hne'
      have hlt : diskCAD < 𝒟 := lt_of_le_of_ne h𝒟_ge hne'
      exact not_lt_of_ge hcard_le (CAD.ncard_lt_of_lt hlt)
    exact hEq𝒟 ▸ hrule

/-- Non-degenerate 1D witness: the closed interval `[0, 1] ⊆ ℝ¹` is semialgebraic and admits a
minimum adapted CAD whose sections coincide with its boundary `{0, 1}`
(Remark `main.tex:409`). -/
theorem exists_minimumCAD_unitInterval1D :
    ∃ ℳ : AdaptedCAD {p : Fin 1 → ℝ | 0 ≤ p 0 ∧ p 0 ≤ 1}, IsMinimumCAD ℳ :=
  exists_minimumCAD_dim1 ((isSemialgebraic_coord_ge 0 0).inter (isSemialgebraic_coord_le 0 1))

end Papers.arxiv_2411_13218
