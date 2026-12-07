module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Emelianenko, Guy B. Oldaker IV, "On the
   Optimality of CVOD-based Column Selection", arXiv:2403.00121v2,
   https://arxiv.org/abs/2403.00121v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00121.Algorithms
public import Papers.arxiv_2403_00121.ErrorBounds

/-!
# Error Bounds for Tolerance-Terminated `CVOD` and `adaptCVOD`

Specializations of Theorems 3, 4, and 5 (`csspError`, `energyError`, `cvodCsspError`) to the
`\varepsilon`-tolerance while-loop terminated algorithms `cvod` (`\mathsf{CVOD}`) and `adaptCvod`
(`\mathsf{adaptCVOD}`) of Section 3 (`main.tex` lines 169–183, 248, 322–355).
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2403_00121

section ToleranceBounds

open scoped Matrix.Norms.Frobenius

/-- Tolerance-terminated specialization of `csspError` to `\mathsf{CVOD+CSSP}` using `cvod`. -/
theorem csspError_cvod_tol {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hk_pos : 0 < k)
    (part₀ : Fin n → Fin k) {d : Fin k → ℕ} (hd : ∀ i, d i ≤ m)
    {ε : ℝ} (hε : 0 < ε)
    (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols (cvod hk_pos A hd part₀ hε) i))
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (hcssp : IsValidCSSPSelector cssp)
    (hrank_cond : ∀ s : Fin k,
      let part := cvod hk_pos A hd part₀ hε
      let U := updateCentroidsFixed A part hd
      d (sortClusterPerm U s) ≤
        (partitionedCSSPProjectedBlock A part d (sortClusterPerm U) cssp
          hd_card s.1 s.2).rank) :
    let part := cvod hk_pos A hd part₀ hε
    let U := updateCentroidsFixed A part hd
    let C := partitionedCSSP A part d hd_card U cssp
    let ζ := csspConditionNumber hk_pos A part d hd_card U cssp
    ‖(1 - C * C.pinv) * A‖ ≤ ζ * Real.sqrt (cvodEnergy A part d U) :=
  csspError_cvod A hk_pos part₀ hd (cvodStopIter hk_pos A hd part₀ hε) hd_card cssp hcssp
    hrank_cond

/-- Tolerance-terminated specialization of `csspError` to `\mathsf{adaptCVOD+CSSP}` using
`adaptCvod`. -/
theorem csspError_adaptCvod_tol {m n r k₀ : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hr_pos : 0 < r) (hrA : r ≤ A.rank)
    (part₀ : Fin n → Fin k₀) {ε : ℝ} (hε : 0 < ε)
    (hd_card : ∀ s : Fin (adaptCvod A hr_pos hrA part₀ hε).1,
      (adaptCvod A hr_pos hrA part₀ hε).2.2 s ≤
        Fintype.card (BlockCols (adaptCvod A hr_pos hrA part₀ hε).2.1 s))
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (hcssp : IsValidCSSPSelector cssp)
    (hrank_cond : ∀ s : Fin (adaptCvod A hr_pos hrA part₀ hε).1,
      let res := adaptCvod A hr_pos hrA part₀ hε
      let hd : ∀ i, res.2.2 i ≤ m :=
        adaptCvodResult_dim_le A hr_pos hrA part₀ (adaptCvodStopIter A hr_pos hrA part₀ hε - 1)
      let U := updateCentroidsFixed A res.2.1 hd
      res.2.2 (sortClusterPerm U s) ≤
        (partitionedCSSPProjectedBlock A res.2.1 res.2.2
          (sortClusterPerm U) cssp hd_card s.1 s.2).rank) :
    let res := adaptCvod A hr_pos hrA part₀ hε
    let hk_pos : 0 < res.1 :=
      adaptCvodResult_pos A hr_pos hrA part₀ (adaptCvodStopIter A hr_pos hrA part₀ hε - 1)
    let hd : ∀ i, res.2.2 i ≤ m :=
      adaptCvodResult_dim_le A hr_pos hrA part₀ (adaptCvodStopIter A hr_pos hrA part₀ hε - 1)
    let U := updateCentroidsFixed A res.2.1 hd
    let C := partitionedCSSP A res.2.1 res.2.2 hd_card U cssp
    let ζ := csspConditionNumber hk_pos A res.2.1 res.2.2 hd_card U cssp
    ‖(1 - C * C.pinv) * A‖ ≤ ζ * Real.sqrt (cvodEnergy A res.2.1 res.2.2 U) :=
  csspError_adaptCvodIter A hr_pos hrA part₀ (adaptCvodStopIter A hr_pos hrA part₀ hε - 1)
    hd_card cssp hcssp hrank_cond

/-- Tolerance-terminated specialization of `energyError` to `\mathsf{CVOD}` using `cvod`. -/
theorem energyError_cvod_tol {m n ρ r k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hArank : A.rank = ρ) (hr_pos : 0 < r) (hr : r < ρ)
    (hk_pos : 0 < k) (part₀ : Fin n → Fin k) {d : Fin k → ℕ}
    (hd_pos : ∀ i : Fin k, 0 < d i) (hd_le : ∀ i : Fin k, d i ≤ m)
    {ε : ℝ} (hε : 0 < ε) :
    let part := cvod hk_pos A hd_le part₀ hε
    let U := updateCentroidsFixed A part hd_le
    let L_star : ℕ := Finset.univ.sup' ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
      (fun i : Fin k ↦ Nat.ceil ((r : ℝ) / (d i : ℝ)))
    cvodEnergy A part d U ≤
      ‖A - A.truncatedSVD r‖ ^ 2 + (1 - 1 / (L_star : ℝ)) * ‖A.truncatedSVD r‖ ^ 2 :=
  energyError_cvod A hArank hr_pos hr hk_pos part₀ hd_pos hd_le
    (cvodStopIter hk_pos A hd_le part₀ hε)

/-- Tolerance-terminated specialization of `energyError` to `\mathsf{adaptCVOD}` using
`adaptCvod`. -/
theorem energyError_adaptCvod_tol {m n ρ r k₀ : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hArank : A.rank = ρ) (hr_pos : 0 < r) (hr_lt : r < ρ)
    (part₀ : Fin n → Fin k₀) {ε : ℝ} (hε : 0 < ε) :
    let res := adaptCvod A hr_pos (hArank ▸ hr_lt.le) part₀ hε
    let hk_pos : 0 < res.1 := adaptCvodResult_pos A hr_pos (hArank ▸ hr_lt.le) part₀
      (adaptCvodStopIter A hr_pos (hArank ▸ hr_lt.le) part₀ hε - 1)
    let hd_le : ∀ s : Fin res.1, res.2.2 s ≤ m := adaptCvodResult_dim_le A hr_pos
      (hArank ▸ hr_lt.le) part₀ (adaptCvodStopIter A hr_pos (hArank ▸ hr_lt.le) part₀ hε - 1)
    let U_reopt := updateCentroidsFixed A res.2.1 hd_le
    let L_star : ℕ := Finset.univ.sup' ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
      (fun s : Fin res.1 ↦ Nat.ceil ((r : ℝ) / (res.2.2 s : ℝ)))
    cvodEnergy A res.2.1 res.2.2 U_reopt ≤
      ‖A - A.truncatedSVD r‖ ^ 2 + (1 - 1 / (L_star : ℝ)) * ‖A.truncatedSVD r‖ ^ 2 :=
  energyError_adaptCvodIter A hArank hr_pos hr_lt part₀
    (adaptCvodStopIter A hr_pos (hArank ▸ hr_lt.le) part₀ hε - 1)

/-- Tolerance-terminated specialization of `cvodCsspError` to `\mathsf{CVOD+CSSP}` using `cvod`. -/
theorem cvodCsspError_cvod_tol {m n ρ r k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hArank : A.rank = ρ) (hr_pos : 0 < r) (hr : r < ρ)
    (hk_pos : 0 < k) (part₀ : Fin n → Fin k) {d : Fin k → ℕ}
    (hd_pos : ∀ i : Fin k, 0 < d i) (hd_le : ∀ i : Fin k, d i ≤ m)
    {ε : ℝ} (hε : 0 < ε)
    (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols (cvod hk_pos A hd_le part₀ hε) i))
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (hcssp : IsValidCSSPSelector cssp)
    (hrank_cond : ∀ s : Fin k,
      let part := cvod hk_pos A hd_le part₀ hε
      let U := updateCentroidsFixed A part hd_le
      d (sortClusterPerm U s) ≤
        (partitionedCSSPProjectedBlock A part d (sortClusterPerm U) cssp
          hd_card s.1 s.2).rank) :
    let part := cvod hk_pos A hd_le part₀ hε
    let U := updateCentroidsFixed A part hd_le
    let C := partitionedCSSP A part d hd_card U cssp
    let ζ := csspConditionNumber hk_pos A part d hd_card U cssp
    let L_star : ℕ := Finset.univ.sup' ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
      (fun i : Fin k ↦ Nat.ceil ((r : ℝ) / (d i : ℝ)))
    ‖(1 - C * C.pinv) * A‖ ≤
      ζ * Real.sqrt
        (‖A - A.truncatedSVD r‖ ^ 2 + (1 - 1 / (L_star : ℝ)) * ‖A.truncatedSVD r‖ ^ 2) :=
  cvodCsspError_cvod A hArank hr_pos hr hk_pos part₀ hd_pos hd_le
    (cvodStopIter hk_pos A hd_le part₀ hε) hd_card cssp hcssp hrank_cond

/-- Tolerance-terminated specialization of `cvodCsspError` to `\mathsf{adaptCVOD+CSSP}` using
`adaptCvod`. -/
theorem cvodCsspError_adaptCvod_tol {m n ρ r k₀ : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hArank : A.rank = ρ) (hr_pos : 0 < r) (hr_lt : r < ρ)
    (part₀ : Fin n → Fin k₀) {ε : ℝ} (hε : 0 < ε)
    (hd_card : ∀ s : Fin (adaptCvod A hr_pos (hArank ▸ hr_lt.le) part₀ hε).1,
      (adaptCvod A hr_pos (hArank ▸ hr_lt.le) part₀ hε).2.2 s ≤
        Fintype.card
          (BlockCols (adaptCvod A hr_pos (hArank ▸ hr_lt.le) part₀ hε).2.1 s))
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (hcssp : IsValidCSSPSelector cssp)
    (hrank_cond : ∀ s : Fin (adaptCvod A hr_pos (hArank ▸ hr_lt.le) part₀ hε).1,
      let res := adaptCvod A hr_pos (hArank ▸ hr_lt.le) part₀ hε
      let hd : ∀ i, res.2.2 i ≤ m := adaptCvodResult_dim_le A hr_pos
        (hArank ▸ hr_lt.le) part₀ (adaptCvodStopIter A hr_pos (hArank ▸ hr_lt.le) part₀ hε - 1)
      let U := updateCentroidsFixed A res.2.1 hd
      res.2.2 (sortClusterPerm U s) ≤
        (partitionedCSSPProjectedBlock A res.2.1 res.2.2
          (sortClusterPerm U) cssp hd_card s.1 s.2).rank) :
    let res := adaptCvod A hr_pos (hArank ▸ hr_lt.le) part₀ hε
    let hk_pos : 0 < res.1 := adaptCvodResult_pos A hr_pos (hArank ▸ hr_lt.le) part₀
      (adaptCvodStopIter A hr_pos (hArank ▸ hr_lt.le) part₀ hε - 1)
    let hd : ∀ i, res.2.2 i ≤ m := adaptCvodResult_dim_le A hr_pos
      (hArank ▸ hr_lt.le) part₀ (adaptCvodStopIter A hr_pos (hArank ▸ hr_lt.le) part₀ hε - 1)
    let U := updateCentroidsFixed A res.2.1 hd
    let C := partitionedCSSP A res.2.1 res.2.2 hd_card U cssp
    let ζ := csspConditionNumber hk_pos A res.2.1 res.2.2 hd_card U cssp
    let L_star : ℕ := Finset.univ.sup' ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
      (fun s : Fin res.1 ↦ Nat.ceil ((r : ℝ) / (res.2.2 s : ℝ)))
    ‖(1 - C * C.pinv) * A‖ ≤
      ζ * Real.sqrt
        (‖A - A.truncatedSVD r‖ ^ 2 + (1 - 1 / (L_star : ℝ)) * ‖A.truncatedSVD r‖ ^ 2) :=
  cvodCsspError_adaptCvodIter A hArank hr_pos hr_lt part₀
    (adaptCvodStopIter A hr_pos (hArank ▸ hr_lt.le) part₀ hε - 1) hd_card cssp hcssp hrank_cond

end ToleranceBounds

end Papers.arxiv_2403_00121
