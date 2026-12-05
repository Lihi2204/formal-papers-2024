module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian-Xiao He, Roksana Słowik, "Total
   Positivity of Quasi-Riordan Arrays", arXiv:2406.07120 (v1), https://arxiv.org/abs/2406.07120.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07120.Basic

/-!
# Total Positivity of Quasi-Riordan Arrays: Section 2 Special Cases

This module formalizes Section 2 of Tian-Xiao He and Roksana Słowik,
*Total Positivity of Quasi-Riordan Arrays* (`arXiv:2406.07120v1`), establishing the Toeplitz
quasi-Riordan equivalences and Lagrange forward implication (together with the Catalan
counterexample refuting the Lagrange converse), the exact bidiagonal characterization for
`[1 + g₁ t, f₁ t + f₂ t²]`, and the necessary Pólya-frequency condition on `f` for totally
nonnegative quasi-Riordan arrays, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_07120.quasiRiordanMatrix_one_eq_blockOne_appell`
- `Papers.arxiv_2406_07120.toeplitz_case_tfae`
- `Papers.arxiv_2406_07120.isTotallyNonneg_lagrange_of_polyaFreq`
- `Papers.arxiv_2406_07120.exists_lagrange_isTotallyNonneg_not_polyaFreq`
- `Papers.arxiv_2406_07120.isTotallyNonneg_linear_quadratic_iff`
- `Papers.arxiv_2406_07120.isPolyaFreq_of_isTotallyNonneg_quasiRiordanMatrix`
- `Papers.arxiv_2406_07120.isPolyaFreq_f_of_isTotallyNonneg`
- `Papers.arxiv_2406_07120.coeff_g_nonneg_of_isTotallyNonneg_quasiRiordanMatrix`

## Source correspondence

- `\eqref{2.0}` and `\label{pro:Toeplitz_case}` (`TP_of_quasi-Riordan_arrays.tex`, L260–281):
  `quasiRiordanMatrix_one_eq_blockOne_appell`, `toeplitz_case_tfae`,
  `isTotallyNonneg_lagrange_of_polyaFreq`,
  `exists_lagrange_isTotallyNonneg_not_polyaFreq`.
- Unnumbered Corollary 2.2 (`TP_of_quasi-Riordan_arrays.tex`, L291–293):
  `isTotallyNonneg_linear_quadratic_iff`.
- `\label{pro:necces_cond}` (`TP_of_quasi-Riordan_arrays.tex`, L297–303):
  `isPolyaFreq_of_isTotallyNonneg_quasiRiordanMatrix`,
  `isPolyaFreq_f_of_isTotallyNonneg`,
  `coeff_g_nonneg_of_isTotallyNonneg_quasiRiordanMatrix`.

## Formalization Notes

In `\label{pro:Toeplitz_case}` (`TP_of_quasi-Riordan_arrays.tex`, L267–277), condition (4)
writes `[1, f(t)/t]` for `[1, f(t)]` (both forms are equivalent to `f` being Pólya frequency
and formalized in `toeplitz_case_tfae`), while the converse implication `(3) → (1)` from total
nonnegativity of the Lagrange Riordan array `(1, f)` to the Pólya frequency property of `f`
does not hold in general: for the Catalan multiplier series `f(t) = t C(t) = t + t² + 2t³ + ⋯`,
`(1, f)` is totally nonnegative whereas `f` is not Pólya frequency
(`exists_lagrange_isTotallyNonneg_not_polyaFreq`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_07120

open PaperLib Combinatorics
open scoped PowerSeries Matrix BigOperators

/-- When `g = 1` and `f ∈ R⟦X⟧` satisfies `f(0) = 0` and `[X¹] f ∈ Rˣ`, the quasi-Riordan matrix
`[1, f]` decomposes as `[1] ⊕ (shift f, X)`. -/
theorem quasiRiordanMatrix_one_eq_blockOne_appell {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) :
    quasiRiordanMatrix 1 f =
      blockOneMatrix
        (RiordanArray.appellOf (PowerSeries.shift f)
          (PowerSeries.isUnit_iff_constantCoeff.mp
            ((PowerSeries.isUnit_shift_iff f).mpr hf1))).toMatrix := by
  ext i j
  cases i with
  | zero =>
    cases j with
    | zero => simp
    | succ k => rw [quasiRiordanMatrix_zero_succ 1 hf0 k, blockOneMatrix_zero_succ]
  | succ m =>
    cases j with
    | zero => simp
    | succ k =>
      rw [blockOneMatrix_succ_succ, RiordanArray.toMatrix_apply,
        quasiRiordanMatrix_succ_succ_appellOf 1 hf0]

private theorem isTotallyNonneg_blockOneMatrix_iff {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] (M : Matrix ℕ ℕ R) :
    (blockOneMatrix M).IsTotallyNonneg ↔ M.IsTotallyNonneg := by
  constructor
  · intro hB
    have hsub : M = (blockOneMatrix M).submatrix (fun i ↦ i + 1) (fun j ↦ j + 1) := by
      ext i j
      simp
    rw [hsub]
    exact hB.submatrix (fun _ _ h ↦ Nat.add_lt_add_right h 1)
      (fun _ _ h ↦ Nat.add_lt_add_right h 1)
  · intro hM
    rw [Matrix.isTotallyNonneg_iff_forall_leadPrincipal] at hM ⊢
    intro n
    cases n with
    | zero =>
      have h0 : (blockOneMatrix M).leadPrincipal 0 = 1 := by
        ext i j
        fin_cases i; fin_cases j
        simp [Matrix.leadPrincipal_apply]
      rw [h0]
      exact Matrix.IsTotallyNonneg.one
    | succ m =>
      rw [leadPrincipal_blockOneMatrix_succ, finBlockOneMatrix_eq_blockOne]
      exact (hM m).blockOne

private theorem isTotallyNonneg_quasiRiordanMatrix_one_shift_iff (g : ℝ⟦X⟧) :
    (quasiRiordanMatrix 1 g).IsTotallyNonneg ↔
      (Matrix.of fun i j : ℕ ↦
        if j ≤ i then PowerSeries.coeff (i - j) g else 0).IsTotallyNonneg := by
  let T : Matrix ℕ ℕ ℝ :=
    Matrix.of fun i j ↦ if j ≤ i then PowerSeries.coeff (i - j) g else 0
  have hcol : ∀ i k : ℕ, quasiRiordanMatrix 1 g i (k + 1) = T i k := fun i k ↦ by
    simp [T, quasiRiordanMatrix_apply_succ, PowerSeries.coeff_X_pow_mul']
  change (quasiRiordanMatrix 1 g).IsTotallyNonneg ↔ T.IsTotallyNonneg
  constructor
  · intro hQ
    have hsub : T = (quasiRiordanMatrix 1 g).submatrix id (fun k ↦ k + 1) := by
      ext i k
      exact (hcol i k).symm
    rw [hsub]
    exact hQ.submatrix strictMono_id (fun _ _ h ↦ Nat.add_lt_add_right h 1)
  · intro hT r rows cols hr hc
    cases r with
    | zero => simp
    | succ m =>
      by_cases hc0 : cols 0 = 0
      · by_cases hr0 : rows 0 = 0
        · let S := (quasiRiordanMatrix 1 g).submatrix rows cols
          change 0 ≤ S.det
          rw [Matrix.det_succ_column S 0, Finset.sum_eq_single 0]
          · have hS00 : S 0 0 = 1 := by
              simp [S, hr0, hc0]
            have hcpos : ∀ b : Fin m, 0 < cols b.succ := fun b ↦ by
              have hlt := hc (Fin.succ_pos b)
              rwa [hc0] at hlt
            let cols' : Fin m → ℕ := fun b ↦ cols b.succ - 1
            have hc' : StrictMono cols' := fun a b hab ↦ by
              dsimp only [cols']
              have hlt := hc (Fin.succ_lt_succ_iff.mpr hab)
              have := hcpos a
              omega
            have hsub : S.submatrix (0 : Fin (m + 1)).succAbove (0 : Fin (m + 1)).succAbove =
                T.submatrix (rows ∘ Fin.succ) cols' := by
              ext a b
              dsimp only [S, cols', Matrix.submatrix_apply, Function.comp_apply]
              rw [Fin.succAbove_zero]
              have hb : cols b.succ = (cols b.succ - 1) + 1 :=
                (Nat.sub_add_cancel (hcpos b)).symm
              conv_lhs => rw [hb, hcol]
            rw [Fin.val_zero, add_zero, pow_zero, one_mul, hS00, one_mul, hsub]
            exact hT (hr.comp Fin.strictMono_succ) hc'
          · intro i _ hi
            have hipos : 0 < rows i := by
              have hlt := hr (Fin.pos_iff_ne_zero.mpr hi)
              rwa [hr0] at hlt
            have hSi0 : S i 0 = 0 := by
              simp [S, hc0, PowerSeries.coeff_one, Nat.ne_of_gt hipos]
            rw [hSi0, mul_zero, zero_mul]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ 0))
        · have hzero : ((quasiRiordanMatrix 1 g).submatrix rows cols).det = 0 := by
            refine Matrix.det_eq_zero_of_column_eq_zero 0 fun a ↦ ?_
            have hapos : 0 < rows a :=
              lt_of_lt_of_le (Nat.pos_of_ne_zero hr0) (hr.monotone (Fin.zero_le a))
            simp [hc0, PowerSeries.coeff_one, Nat.ne_of_gt hapos]
          rw [hzero]
      · have hcpos : ∀ b : Fin (m + 1), 0 < cols b := fun b ↦
          lt_of_lt_of_le (Nat.pos_of_ne_zero hc0) (hc.monotone (Fin.zero_le b))
        let cols' : Fin (m + 1) → ℕ := fun b ↦ cols b - 1
        have hc' : StrictMono cols' := fun a b hab ↦ by
          dsimp only [cols']
          have hlt := hc hab
          have := hcpos a
          omega
        have hsub : (quasiRiordanMatrix 1 g).submatrix rows cols = T.submatrix rows cols' := by
          ext a b
          dsimp only [cols', Matrix.submatrix_apply]
          have hb : cols b = (cols b - 1) + 1 := (Nat.sub_add_cancel (hcpos b)).symm
          conv_lhs => rw [hb, hcol]
        rw [hsub]
        exact hT hr hc'

/-- **Toeplitz quasi-Riordan equivalences.** For any formal power series `f ∈ ℝ⟦X⟧` of order `1`
(`f(0) = 0` and `[X¹] f ≠ 0`), the following are equivalent:
1. `f` has a Pólya frequency coefficient sequence;
2. the shifted Appell Riordan array `(shift f, X)` is totally nonnegative;
3. the proper quasi-Riordan array `[1, f]` is totally nonnegative;
4. the unshifted matrix `quasiRiordanMatrix 1 (shift f)` is totally nonnegative. -/
theorem toeplitz_case_tfae {f : ℝ⟦X⟧}
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : PowerSeries.coeff 1 f ≠ 0) :
    List.TFAE
      [IsPolyaFreq (fun n ↦ PowerSeries.coeff n f),
       (RiordanArray.appellOf (PowerSeries.shift f)
         (PowerSeries.isUnit_iff_constantCoeff.mp
           ((PowerSeries.isUnit_shift_iff f).mpr
             (isUnit_iff_ne_zero.mpr hf1)))).toMatrix.IsTotallyNonneg,
       (quasiRiordanMatrix 1 f).IsTotallyNonneg,
       (quasiRiordanMatrix 1 (PowerSeries.shift f)).IsTotallyNonneg] := by
  have hu : IsUnit (PowerSeries.coeff 1 f) := isUnit_iff_ne_zero.mpr hf1
  have h12 : IsPolyaFreq (fun n ↦ PowerSeries.coeff n f) ↔
      (RiordanArray.appellOf (PowerSeries.shift f)
        (PowerSeries.isUnit_iff_constantCoeff.mp
          ((PowerSeries.isUnit_shift_iff f).mpr hu))).toMatrix.IsTotallyNonneg :=
    (RiordanArray.isTotallyNonneg_appellOf_shift_iff hf0 hu).symm
  have h23 :
      (RiordanArray.appellOf (PowerSeries.shift f)
        (PowerSeries.isUnit_iff_constantCoeff.mp
          ((PowerSeries.isUnit_shift_iff f).mpr hu))).toMatrix.IsTotallyNonneg ↔
      (quasiRiordanMatrix 1 f).IsTotallyNonneg := by
    rw [quasiRiordanMatrix_one_eq_blockOne_appell hf0 hu, isTotallyNonneg_blockOneMatrix_iff]
  have h24 :
      (RiordanArray.appellOf (PowerSeries.shift f)
        (PowerSeries.isUnit_iff_constantCoeff.mp
          ((PowerSeries.isUnit_shift_iff f).mpr hu))).toMatrix.IsTotallyNonneg ↔
      (quasiRiordanMatrix 1 (PowerSeries.shift f)).IsTotallyNonneg := by
    rw [isTotallyNonneg_quasiRiordanMatrix_one_shift_iff]
    have hmat :
        (RiordanArray.appellOf (PowerSeries.shift f)
          (PowerSeries.isUnit_iff_constantCoeff.mp
            ((PowerSeries.isUnit_shift_iff f).mpr hu))).toMatrix =
        Matrix.of fun i j : ℕ ↦
          if j ≤ i then PowerSeries.coeff (i - j) (PowerSeries.shift f) else 0 := by
      ext i j
      simp [RiordanArray.toMatrix_apply]
    rw [hmat]
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 2 ↔ 4 := h24
  tfae_finish

/-- Valid forward implication `(1) → (3)` of the Toeplitz/Lagrange proposition: if `f` has order
`1` and a Pólya frequency coefficient sequence, then the Lagrange Riordan array `(1, f)` is
totally nonnegative. -/
theorem isTotallyNonneg_lagrange_of_polyaFreq {f : ℝ⟦X⟧}
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : PowerSeries.coeff 1 f ≠ 0)
    (hf : IsPolyaFreq (fun n ↦ PowerSeries.coeff n f)) :
    (RiordanArray.lagrangeOf f hf0 (isUnit_iff_ne_zero.mpr hf1)).toMatrix.IsTotallyNonneg :=
  RiordanArray.isTotallyNonneg_lagrangeOf_of_isPolyaFreq hf0 (isUnit_iff_ne_zero.mpr hf1) hf

/-- Counterexample refuting the converse `(3) → (1)` in `\label{pro:Toeplitz_case}`: the Catalan
multiplier series `f(t) = t C(t) ∈ ℝ⟦X⟧` satisfies `f(0) = 0` and `[X¹] f = 1 ≠ 0`, and its
Lagrange Riordan array `(1, f)` is totally nonnegative, yet `f` is not a Pólya frequency sequence
and `[1, f]` is not totally nonnegative. -/
theorem exists_lagrange_isTotallyNonneg_not_polyaFreq :
    ∃ (f : ℝ⟦X⟧) (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : PowerSeries.coeff 1 f ≠ 0),
      (RiordanArray.lagrangeOf f hf0 (isUnit_iff_ne_zero.mpr hf1)).toMatrix.IsTotallyNonneg ∧
        ¬ IsPolyaFreq (fun n ↦ PowerSeries.coeff n f) ∧
        ¬ (quasiRiordanMatrix 1 f).IsTotallyNonneg := by
  let L := (RiordanArray.catalan ℝ).lagrangePart
  have hf0 : PowerSeries.constantCoeff L.f = 0 := L.constantCoeff_f
  have hf1 : PowerSeries.coeff 1 L.f ≠ 0 := isUnit_iff_ne_zero.mp L.isUnit_coeff_one_f
  refine ⟨L.f, hf0, hf1, ?_, RiordanArray.not_isPolyaFreq_coeff_f_catalan_lagrangePart, ?_⟩
  · have hL : RiordanArray.lagrangeOf L.f hf0 (isUnit_iff_ne_zero.mpr hf1) = L :=
      RiordanArray.ext
        ((RiordanArray.lagrangeOf_g L.f hf0 _).trans
          (RiordanArray.lagrangePart_g (RiordanArray.catalan ℝ)).symm)
        (RiordanArray.lagrangeOf_f L.f hf0 _)
    rw [hL]
    exact RiordanArray.isTotallyNonneg_catalan_lagrangePart
  · intro hQ
    have hpf := ((toeplitz_case_tfae hf0 hf1).out 3 1).mp hQ
    exact RiordanArray.not_isPolyaFreq_coeff_f_catalan_lagrangePart hpf

private lemma isTotallyNonneg_of_lowerBidiagonal {B : Matrix ℕ ℕ ℝ}
    (hnn : ∀ i j : ℕ, 0 ≤ B i j)
    (hzero : ∀ i j : ℕ, (i < j ∨ j + 1 < i) → B i j = 0) :
    B.IsTotallyNonneg := by
  intro k
  induction k with
  | zero =>
    intro rows cols _ _
    simp
  | succ m ih =>
    intro rows cols hr hc
    let S := B.submatrix rows cols
    change 0 ≤ S.det
    by_cases hlt : rows 0 < cols 0
    · have hz : S.det = 0 := by
        refine Matrix.det_eq_zero_of_row_eq_zero 0 fun b ↦ ?_
        exact hzero _ _ (Or.inl (lt_of_lt_of_le hlt (hc.monotone (Fin.zero_le b))))
      rw [hz]
    · by_cases heq : rows 0 = cols 0
      · rw [Matrix.det_succ_row_zero S, Finset.sum_eq_single 0]
        · have hsub : S.submatrix Fin.succ ((0 : Fin (m + 1)).succAbove) =
              B.submatrix (rows ∘ Fin.succ) (cols ∘ Fin.succ) := by
            ext a b
            simp [S]
          rw [Fin.val_zero, pow_zero, one_mul, hsub]
          exact mul_nonneg (hnn _ _)
            (ih (hr.comp Fin.strictMono_succ) (hc.comp Fin.strictMono_succ))
        · intro j _ hj
          have hcj : rows 0 < cols j := by
            rw [heq]
            exact hc (Fin.pos_iff_ne_zero.mpr hj)
          simp [S, hzero _ _ (Or.inl hcj)]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ 0))
      · have hgt : cols 0 + 1 ≤ rows 0 := by omega
        rw [Matrix.det_succ_column S 0, Finset.sum_eq_single 0]
        · have hsub : S.submatrix (0 : Fin (m + 1)).succAbove (0 : Fin (m + 1)).succAbove =
              B.submatrix (rows ∘ Fin.succ) (cols ∘ Fin.succ) := by
            ext a b
            simp [S]
          rw [Fin.val_zero, add_zero, pow_zero, one_mul, hsub]
          exact mul_nonneg (hnn _ _)
            (ih (hr.comp Fin.strictMono_succ) (hc.comp Fin.strictMono_succ))
        · intro i _ hi
          have hri : cols 0 + 1 < rows i :=
            lt_of_le_of_lt hgt (hr (Fin.pos_iff_ne_zero.mpr hi))
          simp [S, hzero _ _ (Or.inr hri)]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ 0))

/-- **Bidiagonal quasi-Riordan criterion.** For all `g₁, f₁, f₂ ∈ ℝ`, the quasi-Riordan matrix
`[1 + g₁ t, f₁ t + f₂ t²]` is totally nonnegative if and only if `0 ≤ g₁`, `0 ≤ f₁`, and
`0 ≤ f₂`. -/
theorem isTotallyNonneg_linear_quadratic_iff (g₁ f₁ f₂ : ℝ) :
    (quasiRiordanMatrix (1 + g₁ • (PowerSeries.X : ℝ⟦X⟧))
      (f₁ • (PowerSeries.X : ℝ⟦X⟧) + f₂ • (PowerSeries.X : ℝ⟦X⟧) ^ 2)).IsTotallyNonneg ↔
      0 ≤ g₁ ∧ 0 ≤ f₁ ∧ 0 ≤ f₂ := by
  let g : ℝ⟦X⟧ := 1 + g₁ • PowerSeries.X
  let f : ℝ⟦X⟧ := f₁ • PowerSeries.X + f₂ • PowerSeries.X ^ 2
  change (quasiRiordanMatrix g f).IsTotallyNonneg ↔ 0 ≤ g₁ ∧ 0 ≤ f₁ ∧ 0 ≤ f₂
  have hcf : ∀ m : ℕ, PowerSeries.coeff m f =
      if m = 1 then f₁ else if m = 2 then f₂ else 0 := fun m ↦ by
    rcases m with _ | _ | _ | m'
    · simp [f]
    · simp [f, PowerSeries.coeff_X]
    · have hX : PowerSeries.coeff 2 (PowerSeries.X : ℝ⟦X⟧) = 0 := by simp [PowerSeries.coeff_X]
      simp [f, hX]
    · have hX1 : PowerSeries.coeff (m' + 3) (PowerSeries.X : ℝ⟦X⟧) = 0 := by
        rw [PowerSeries.coeff_X]; simp
      have hX2 : PowerSeries.coeff (m' + 3) (PowerSeries.X ^ 2 : ℝ⟦X⟧) = 0 := by
        rw [PowerSeries.coeff_X_pow]; simp
      simp [f, hX1, hX2]
  have hg1 : quasiRiordanMatrix g f 1 0 = g₁ := by simp [g, PowerSeries.coeff_X]
  have hf1 : quasiRiordanMatrix g f 1 1 = f₁ := by simp [hcf]
  have hf2 : quasiRiordanMatrix g f 2 1 = f₂ := by simp [hcf]
  constructor
  · intro hQ
    exact ⟨hg1 ▸ entry_nonneg_of_isTotallyNonneg hQ 1 0,
      hf1 ▸ entry_nonneg_of_isTotallyNonneg hQ 1 1,
      hf2 ▸ entry_nonneg_of_isTotallyNonneg hQ 2 1⟩
  · rintro ⟨hg₁, hf₁, hf₂⟩
    refine isTotallyNonneg_of_lowerBidiagonal (fun i j ↦ ?_) (fun i j hij ↦ ?_)
    · cases j with
      | zero =>
        rcases i with _ | _ | m
        · simp [g]
        · rw [hg1]; exact hg₁
        · simp [g, PowerSeries.coeff_X]
      | succ k =>
        rw [quasiRiordanMatrix_apply_succ, PowerSeries.coeff_X_pow_mul']
        split_ifs with hki
        · rw [hcf]
          split_ifs <;> linarith
        · exact le_rfl
    · have hf0 : PowerSeries.constantCoeff f = 0 := by simp [f]
      rcases hij with hlt | hgt
      · exact quasiRiordanMatrix_eq_zero_of_lt hf0 hlt
      · cases j with
        | zero =>
          rcases i with _ | _ | m
          · omega
          · omega
          · simp [g, PowerSeries.coeff_X]
        | succ k =>
          rw [quasiRiordanMatrix_apply_succ, PowerSeries.coeff_X_pow_mul']
          have hki : k ≤ i := by omega
          have hne1 : i - k ≠ 1 := by omega
          have hne2 : i - k ≠ 2 := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hki h, hcf,
            ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
            ite_eq_right_iff.mpr fun h ↦ absurd h hne2]

/-- **Necessary condition for total positivity of a quasi-Riordan matrix.** If `f ∈ ℝ⟦X⟧`
satisfies `f(0) = 0` and `quasiRiordanMatrix g f` is totally nonnegative, then the coefficient
sequence of `f` is a Pólya frequency sequence. -/
theorem isPolyaFreq_of_isTotallyNonneg_quasiRiordanMatrix {g f : ℝ⟦X⟧}
    (hf0 : PowerSeries.constantCoeff f = 0)
    (hQ : (quasiRiordanMatrix g f).IsTotallyNonneg) :
    IsPolyaFreq (fun n ↦ PowerSeries.coeff n f) := by
  have hsub : (Matrix.of fun i j : ℕ ↦
      if j ≤ i then PowerSeries.coeff (i - j) (PowerSeries.shift f) else 0) =
      (quasiRiordanMatrix g f).submatrix (fun i ↦ i + 1) (fun j ↦ j + 1) := by
    ext i j
    rw [Matrix.of_apply, Matrix.submatrix_apply, quasiRiordanMatrix_succ_succ g hf0 i j,
      mul_comm, PowerSeries.coeff_X_pow_mul']
  have hsf : IsPolyaFreq (fun n ↦ PowerSeries.coeff n (PowerSeries.shift f)) := by
    rw [isPolyaFreq_iff_isTotallyNonneg_lowerToeplitz, hsub]
    exact hQ.submatrix (fun _ _ h ↦ Nat.add_lt_add_right h 1)
      (fun _ _ h ↦ Nat.add_lt_add_right h 1)
  have hshift := hsf.shift 1
  convert hshift using 1
  ext n
  cases n with
  | zero => simp [hf0]
  | succ m => simp

/-- Necessary Pólya-frequency condition stated on `QuasiRiordanArray ℝ`: if `Q.toMatrix` is
totally nonnegative, then `Q.f` is a Pólya frequency formal power series. -/
theorem isPolyaFreq_f_of_isTotallyNonneg (Q : QuasiRiordanArray ℝ)
    (hQ : Q.toMatrix.IsTotallyNonneg) :
    IsPolyaFreq (fun n ↦ PowerSeries.coeff n Q.f) := by
  rw [QuasiRiordanArray.toMatrix_def] at hQ
  exact isPolyaFreq_of_isTotallyNonneg_quasiRiordanMatrix Q.constantCoeff_f hQ

/-- Necessary nonnegativity of column `0`: if `quasiRiordanMatrix g f` is totally nonnegative,
then every coefficient `[Xⁿ] g` is nonnegative. -/
theorem coeff_g_nonneg_of_isTotallyNonneg_quasiRiordanMatrix {g f : ℝ⟦X⟧}
    (hQ : (quasiRiordanMatrix g f).IsTotallyNonneg) (n : ℕ) :
    0 ≤ PowerSeries.coeff n g := by
  simpa using entry_nonneg_of_isTotallyNonneg hQ n 0

end Papers.arxiv_2406_07120
