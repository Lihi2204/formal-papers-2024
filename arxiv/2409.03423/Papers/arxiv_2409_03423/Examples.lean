module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najib Khachiaa, "Discrete Zak Transform and
   Multi-window Gabor Systems on Discrete Periodic Sets", arXiv:2409.03423,
   https://arxiv.org/abs/2409.03423. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Papers.arxiv_2409_03423.BasisAdmissibility
public import Papers.arxiv_2409_03423.Defs
public import Papers.arxiv_2409_03423.FrameCharacterization
public import Papers.arxiv_2409_03423.ZakTransform

/-!
# Worked Example and Non-Vacuity Witnesses (Section 4)

Formalization of the concluding example from Section 4 of Najib Khachiaa,
*"Discrete Zak Transform and Multi-window Gabor Systems on Discrete Periodic Sets"*
(`arXiv:2409.03423v1`), together with an orthonormal-basis non-vacuity witness:

- `examplePeriodicSet`: `𝕊 = {0, 1, 2, 4} + 5ℤ` with `M = 3, N = 5` (`p = 5, q = 3, M / q = 1`),
  showing `𝒦_0 = {0, 2, 3, 4}` (`card(𝒦_0) = 4 > 3`), non-existence of any single-window (`L = 1`)
  Gabor frame, admissibility for every `L ≥ 2`, and the explicit `2`-window Gabor frame
  `g₀ = χ_{-1, 0, 1}`, `g₁ = χ_{-4, 4, 12}` with frame bounds `A = 3` and `B = 6`.
- `exampleOnbSet`: `𝕊' = {0, 1, 2} + 5ℤ` with `M = 3, N = 5, L = 1`, witnessing that
  Theorem 5 (`exists_orthonormalBasis_gaborSystem_iff`) is non-vacuously inhabited on a nontrivial
  proper periodic subset of `ℤ`.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate Matrix lp

namespace Papers.arxiv_2409_03423

/-! ### Section 4 Example: `M = 3, N = 5, 𝕊 = {0, 1, 2, 4} + 5ℤ` -/

/-- The `5ℤ`-periodic set `𝕊 = {0, 1, 2, 4} + 5ℤ` from Section 4 of `khachiaa.tex`. -/
def examplePeriodicSet : Set ℤ :=
  {n : ℤ | n.natMod 5 ∈ ({0, 1, 2, 4} : Finset ℕ)}

theorem mem_examplePeriodicSet_iff (n : ℤ) :
    n ∈ examplePeriodicSet ↔ n.natMod 5 ∈ ({0, 1, 2, 4} : Finset ℕ) := Iff.rfl

theorem isPeriodicSet_examplePeriodicSet : IsPeriodicSet 5 examplePeriodicSet := by
  refine ⟨⟨0, by rw [mem_examplePeriodicSet_iff]; decide⟩, fun j hj n ↦ ?_⟩
  rw [mem_examplePeriodicSet_iff] at hj ⊢
  have hmod : (j + n * (5 : ℕ)).natMod 5 = j.natMod 5 := by
    simp only [Int.natMod, Nat.cast_ofNat, Int.add_mul_emod_self_right]
  rwa [hmod]

/-- For `M = 3, N = 5, p = 5`, `𝒦_0 = {0, 2, 3, 4}` has cardinality `4`. -/
theorem indexSetK_examplePeriodicSet :
    indexSetK examplePeriodicSet 3 5 0 = {0, 2, 3, 4} := by
  ext k
  fin_cases k <;> simp only [mem_indexSetK_iff, mem_examplePeriodicSet_iff] <;> decide

theorem card_indexSetK_examplePeriodicSet :
    (indexSetK examplePeriodicSet 3 5 0).card = 4 := by
  rw [indexSetK_examplePeriodicSet]
  decide

/-- Because `card(𝒦_0) = 4 > 3 = q * 1`, `ℓ²(𝕊)` admits no single-window (`L = 1`) Gabor frame. -/
theorem not_exists_single_window_gaborFrame_example :
    ¬ ∃ g : Fin 1 → l2Subspace examplePeriodicSet, ∃ A B : ℝ,
      InnerProductSpace.IsHilbertFrame ℂ
        (gaborSystem g 3 5 isPeriodicSet_examplePeriodicSet) A B := by
  rintro ⟨g, A, B, hf⟩
  have hle := ((exists_isParsevalFrame_gaborSystem_iff
    (by decide : 0 < 3) (by decide : 0 < 5) (by decide : 0 < 5) (by decide : 0 < 3)
    (by decide : Nat.Coprime 5 3) (by decide : 5 * 3 = 5 * 3)
    isPeriodicSet_examplePeriodicSet).2.mp ⟨g, A, B, hf⟩).1 ⟨0, by decide⟩
  simp only [Nat.cast_zero, card_indexSetK_examplePeriodicSet] at hle
  omega

/-- Because `card(𝒦_0) = 4 ≤ 3 * L` for every `L ≥ 2`, `ℓ²(𝕊)` admits an `L`-window Gabor frame for
every `L ≥ 2`. -/
theorem exists_multi_window_gaborFrame_example (L : ℕ) (hL : 2 ≤ L) :
    ∃ g : Fin L → l2Subspace examplePeriodicSet, ∃ A B : ℝ,
      InnerProductSpace.IsHilbertFrame ℂ
        (gaborSystem g 3 5 isPeriodicSet_examplePeriodicSet) A B := by
  refine (exists_isParsevalFrame_gaborSystem_iff
    (by decide : 0 < 3) (by decide : 0 < 5) (by decide : 0 < 5) (by decide : 0 < 3)
    (by decide : Nat.Coprime 5 3) (by decide : 5 * 3 = 5 * 3)
    isPeriodicSet_examplePeriodicSet).2.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases j
    simp only [Nat.cast_zero, card_indexSetK_examplePeriodicSet]
    omega
  · have hper := (forall_card_indexSetK_iff_fin
      (by decide : 0 < 3) (by decide : 0 < 5) (by decide : 0 < 3)
      (by decide : Nat.Coprime 5 3) (by decide : 5 * 3 = 5 * 3)
      isPeriodicSet_examplePeriodicSet (fun n ↦ n ≤ 3 * L)).mpr
    refine hper (fun j₀ ↦ ?_) j
    fin_cases j₀
    simp only [Nat.cast_zero, card_indexSetK_examplePeriodicSet]
    omega

/-- First explicit window `g₀ = χ_{-1, 0, 1} ∈ ℓ²(𝕊)`. -/
def exampleWindow0 : l2Subspace examplePeriodicSet :=
  ⟨finsetToLp ({-1, 0, 1} : Finset ℤ) 1,
    finsetToLp_mem_l2Subspace (by
      intro j hj
      fin_cases hj <;> rw [mem_examplePeriodicSet_iff] <;> decide) 1⟩

/-- Second explicit window `g₁ = χ_{-4, 4, 12} ∈ ℓ²(𝕊)`. -/
def exampleWindow1 : l2Subspace examplePeriodicSet :=
  ⟨finsetToLp ({-4, 4, 12} : Finset ℤ) 1,
    finsetToLp_mem_l2Subspace (by
      intro j hj
      fin_cases hj <;> rw [mem_examplePeriodicSet_iff] <;> decide) 1⟩

private theorem zakFun15_finsetToLp_eq_sum {s : Finset ℤ}
    (hs : ∀ x ∈ s, (-14 : ℤ) ≤ x ∧ x ≤ 14) {j : ℤ} (hj : (-14 : ℤ) ≤ j ∧ j ≤ 14) (θ : ℝ) :
    zakFun 15 (by decide : 0 < 15) (finsetToLp s 1) j θ =
      ∑ m ∈ ({-1, 0, 1} : Finset ℤ),
        (if j + m * 15 ∈ s then (1 : ℂ) else 0) * unitExp ((m : ℝ) * θ) := by
  have hsum : Summable (fun m : ℤ ↦ finsetToLp s 1 (j + m * (15 : ℕ))) := by
    refine summable_of_ne_finset_zero (s := ({-1, 0, 1} : Finset ℤ)) fun m hm ↦ ?_
    have hm_not : m ≠ -1 ∧ m ≠ 0 ∧ m ≠ 1 := by simpa using hm
    have hnot_s : j + m * 15 ∉ s := by
      intro hmem
      have hxb := hs _ hmem
      omega
    simp [finsetToLp_apply, hnot_s]
  rw [zakFun_eq_tsum_of_summable 15 (by decide : 0 < 15) (finsetToLp s 1) j hsum θ,
    tsum_eq_sum (s := ({-1, 0, 1} : Finset ℤ))]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [finsetToLp_apply]
  · intro m hm
    have hm_not : m ≠ -1 ∧ m ≠ 0 ∧ m ≠ 1 := by simpa using hm
    have hnot_s : j + m * 15 ∉ s := by
      intro hmem
      have hxb := hs _ hmem
      omega
    simp [finsetToLp_apply, hnot_s]

/-- Zak matrix `Z_{g₀}(0, θ)` for every `θ : ℝ`. -/
theorem zakMatrixF_exampleWindow0 (θ : ℝ) (r : Fin 3) (k : Fin 5) :
    zakMatrixF 3 5 5 3 (by decide : 0 < 3) (by decide : 0 < 5) exampleWindow0.1 0 θ r k =
      if (r, k) = (0, 0) ∨ (r, k) = (1, 2) ∨ (r, k) = (2, 3) then 1 else 0 := by
  change zakMatrixF 3 5 5 3 (by decide : 0 < 3) (by decide : 0 < 5)
    (finsetToLp ({-1, 0, 1} : Finset ℤ) 1) 0 θ r k = _
  rw [zakMatrixF_apply]
  have h0 : (0 : ℤ) + (k : ℤ) * (3 : ℕ) - (r : ℤ) * (5 : ℕ) =
      (k : ℤ) * 3 - (r : ℤ) * 5 := by norm_num
  rw [h0]
  have hb : (-14 : ℤ) ≤ (k : ℤ) * 3 - (r : ℤ) * 5 ∧ (k : ℤ) * 3 - (r : ℤ) * 5 ≤ 14 := by
    fin_cases r <;> fin_cases k <;> omega
  rw [zakFun15_finsetToLp_eq_sum (by decide) hb θ]
  fin_cases r <;> fin_cases k <;> simp [Finset.mem_insert, Finset.mem_singleton]

/-- Zak matrix `Z_{g₁}(0, θ)` for every `θ : ℝ`. -/
theorem zakMatrixF_exampleWindow1 (θ : ℝ) (r : Fin 3) (k : Fin 5) :
    zakMatrixF 3 5 5 3 (by decide : 0 < 3) (by decide : 0 < 5) exampleWindow1.1 0 θ r k =
      if (r, k) = (0, 4) ∨ (r, k) = (1, 3) ∨ (r, k) = (2, 2) then 1 else 0 := by
  change zakMatrixF 3 5 5 3 (by decide : 0 < 3) (by decide : 0 < 5)
    (finsetToLp ({-4, 4, 12} : Finset ℤ) 1) 0 θ r k = _
  rw [zakMatrixF_apply]
  have h0 : (0 : ℤ) + (k : ℤ) * (3 : ℕ) - (r : ℤ) * (5 : ℕ) =
      (k : ℤ) * 3 - (r : ℤ) * 5 := by norm_num
  rw [h0]
  have hb : (-14 : ℤ) ≤ (k : ℤ) * 3 - (r : ℤ) * 5 ∧ (k : ℤ) * 3 - (r : ℤ) * 5 ≤ 14 := by
    fin_cases r <;> fin_cases k <;> omega
  rw [zakFun15_finsetToLp_eq_sum (by decide) hb θ]
  fin_cases r <;> fin_cases k <;> simp [Finset.mem_insert, Finset.mem_singleton]

/-- The `2`-window Gabor system `𝒢({g₀, g₁}, 2, 3, 5)` is a frame for `ℓ²(𝕊)` with frame bounds
`A = 3` and `B = 6`. -/
theorem isHilbertFrame_exampleWindows :
    InnerProductSpace.IsHilbertFrame ℂ
      (gaborSystem (![exampleWindow0, exampleWindow1] : Fin 2 → l2Subspace examplePeriodicSet)
        3 5 isPeriodicSet_examplePeriodicSet) 3 6 := by
  have hfin_div : ∀ j : Fin (3 / 3),
      ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
        ∀ x : Fin 5 → ℂ,
          (3 / (3 : ℝ)) * (star x ⬝ᵥ (projMatrixK examplePeriodicSet 3 5 (j : ℤ)).mulVec x).re ≤
            ∑ l : Fin 2, ∑ r : Fin 3,
              ‖(zakMatrixF 3 5 5 3 (by decide : 0 < 3) (by decide : 0 < 5)
                ((![exampleWindow0, exampleWindow1] : Fin 2 → l2Subspace examplePeriodicSet) l).1
                (j : ℤ) θ).mulVec x r‖ ^ 2 ∧
          ∑ l : Fin 2, ∑ r : Fin 3,
            ‖(zakMatrixF 3 5 5 3 (by decide : 0 < 3) (by decide : 0 < 5)
              ((![exampleWindow0, exampleWindow1] : Fin 2 → l2Subspace examplePeriodicSet) l).1
              (j : ℤ) θ).mulVec x r‖ ^ 2 ≤
            (6 / (3 : ℝ)) *
              (star x ⬝ᵥ (projMatrixK examplePeriodicSet 3 5 (j : ℤ)).mulVec x).re := by
    intro j
    fin_cases j
    refine ae_of_all _ fun θ x ↦ ?_
    have hK : (star x ⬝ᵥ (projMatrixK examplePeriodicSet 3 5 0).mulVec x).re =
        ‖x 0‖ ^ 2 + ‖x 2‖ ^ 2 + ‖x 3‖ ^ 2 + ‖x 4‖ ^ 2 := by
      rw [re_dotProduct_star_projMatrixK_self, indexSetK_examplePeriodicSet]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.isValue,
        Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
      ring
    have hZ0 : (∑ r : Fin 3,
        ‖(zakMatrixF 3 5 5 3 (by decide) (by decide) exampleWindow0.1 0 θ).mulVec x r‖ ^ 2) =
        ‖x 0‖ ^ 2 + ‖x 2‖ ^ 2 + ‖x 3‖ ^ 2 := by
      simp only [Fin.sum_univ_three, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        zakMatrixF_exampleWindow0]
      norm_num
    have hZ1 : (∑ r : Fin 3,
        ‖(zakMatrixF 3 5 5 3 (by decide) (by decide) exampleWindow1.1 0 θ).mulVec x r‖ ^ 2) =
        ‖x 2‖ ^ 2 + ‖x 3‖ ^ 2 + ‖x 4‖ ^ 2 := by
      simp only [Fin.sum_univ_three, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        zakMatrixF_exampleWindow1]
      norm_num
      ring
    have hsum : (∑ l : Fin 2, ∑ r : Fin 3,
        ‖(zakMatrixF 3 5 5 3 (by decide) (by decide)
          ((![exampleWindow0, exampleWindow1] : Fin 2 → l2Subspace examplePeriodicSet) l).1
          0 θ).mulVec x r‖ ^ 2) =
        ‖x 0‖ ^ 2 + 2 * ‖x 2‖ ^ 2 + 2 * ‖x 3‖ ^ 2 + ‖x 4‖ ^ 2 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hZ0, hZ1]
      ring
    simp only [Nat.cast_zero]
    rw [hK, hsum]
    constructor <;> nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 2‖, sq_nonneg ‖x 3‖, sq_nonneg ‖x 4‖]
  have hfin_M := (zakGramian_sandwich_fin_div_iff_fin
    (by decide : 0 < 3) (by decide : 0 < 5) (by decide : 0 < 3)
    (by decide : Nat.Coprime 5 3) (by decide : 5 * 3 = 5 * 3)
    isPeriodicSet_examplePeriodicSet
    (fun l ↦ ((![exampleWindow0, exampleWindow1] : Fin 2 → l2Subspace examplePeriodicSet) l).1)
    3 6).mp hfin_div
  exact (isHilbertFrame_gaborSystem_iff
    (by decide : 0 < 3) (by decide : 0 < 5) (by decide : 0 < 3)
    (by decide : Nat.Coprime 5 3) (by decide : 5 * 3 = 5 * 3)
    isPeriodicSet_examplePeriodicSet ![exampleWindow0, exampleWindow1] 3 6).mpr
    ⟨⟨by norm_num, by norm_num, hfin_div⟩, ⟨by norm_num, by norm_num, hfin_M⟩⟩

/-! ### Non-vacuity witness for Theorem 5: Gabor orthonormal basis on `𝕊' = {0, 1, 2} + 5ℤ` -/

/-- The `5ℤ`-periodic set `𝕊' = {0, 1, 2} + 5ℤ` with `card(𝒦_0) = 3 = q * 1`. -/
def exampleOnbSet : Set ℤ :=
  {n : ℤ | n.natMod 5 ∈ ({0, 1, 2} : Finset ℕ)}

theorem mem_exampleOnbSet_iff (n : ℤ) :
    n ∈ exampleOnbSet ↔ n.natMod 5 ∈ ({0, 1, 2} : Finset ℕ) := Iff.rfl

theorem isPeriodicSet_exampleOnbSet : IsPeriodicSet 5 exampleOnbSet := by
  refine ⟨⟨0, by rw [mem_exampleOnbSet_iff]; decide⟩, fun j hj n ↦ ?_⟩
  change (j + n * (5 : ℕ)).natMod 5 ∈ ({0, 1, 2} : Finset ℕ)
  have hmod : (j + n * (5 : ℕ)).natMod 5 = j.natMod 5 := by
    simp only [Int.natMod, Nat.cast_ofNat, Int.add_mul_emod_self_right]
  rw [hmod]
  exact hj

/-- For `𝕊' = {0, 1, 2} + 5ℤ`, `M = 3, N = 5, L = 1`, `card(𝒦_0) = 3 = q * L`, so `ℓ²(𝕊')` admits
a single-window Gabor orthonormal basis by Theorem 5. -/
theorem exists_orthonormalBasis_exampleOnbSet :
    ∃ g : Fin 1 → l2Subspace exampleOnbSet,
      Orthonormal ℂ (gaborSystem g 3 5 isPeriodicSet_exampleOnbSet) ∧
        Dense (Submodule.span ℂ
          (Set.range (gaborSystem g 3 5 isPeriodicSet_exampleOnbSet)) :
          Set (l2Subspace exampleOnbSet)) := by
  have hK : indexSetK exampleOnbSet 3 5 0 = {0, 2, 4} := by
    ext k
    fin_cases k <;> simp only [mem_indexSetK_iff, mem_exampleOnbSet_iff] <;> decide
  have hcard : (indexSetK exampleOnbSet 3 5 0).card = 3 * 1 := by
    rw [hK]; decide
  have hfin : ∀ j : Fin (3 / 3), (indexSetK exampleOnbSet 3 5 (j : ℤ)).card = 3 * 1 := by
    intro j
    fin_cases j
    exact hcard
  have hint := (forall_card_indexSetK_iff_fin
    (by decide : 0 < 3) (by decide : 0 < 5) (by decide : 0 < 3)
    (by decide : Nat.Coprime 5 3) (by decide : 5 * 3 = 5 * 3)
    isPeriodicSet_exampleOnbSet (fun n ↦ n = 3 * 1)).mpr hfin
  convert ((exists_orthonormalBasis_gaborSystem_iff
    (by decide : 0 < 3) (by decide : 0 < 5) (by decide : 0 < 5) (by decide : 0 < 3)
    (by decide : Nat.Coprime 5 3) (by decide : 5 * 3 = 5 * 3)
    isPeriodicSet_exampleOnbSet).1.mpr
      ((exists_orthonormalBasis_gaborSystem_iff
        (by decide : 0 < 3) (by decide : 0 < 5) (by decide : 0 < 5) (by decide : 0 < 3)
        (by decide : Nat.Coprime 5 3) (by decide : 5 * 3 = 5 * 3)
        isPeriodicSet_exampleOnbSet).2.mpr ⟨hfin, hint⟩))

end Papers.arxiv_2409_03423
