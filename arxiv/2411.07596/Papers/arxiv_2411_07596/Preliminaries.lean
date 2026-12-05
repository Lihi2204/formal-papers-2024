module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingjun Sheng, Yisheng Song, "The analytic
   criterion of strict copositivity for a 4th-order 3-dimensional tensor", arXiv:2411.07596,
   https://arxiv.org/abs/2411.07596. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07596.LowDimDefs
public import Papers.arxiv_2411_07596.BinaryQuartic

/-!
# Analytic Copositivity of Binary Cubic and Trinary-Unit Quartic Tensors

Formalization under standard Lean axioms of the analytic copositivity criteria for 3rd-order
2-dimensional symmetric tensors and copositivity/strict copositivity criteria for trinary and
unit-entry 4th-order 2-dimensional symmetric tensors from Section 2 of Mingjun Sheng and Yisheng
Song, *The analytic criterion of strict copositivity for a 4th-order 3-dimensional tensor*
(`arXiv:2411.07596` (`v1`)). Together with `LowDimDefs` and `BinaryQuartic` (re-exported via
`public import`), this module provides all declarations of Section 2.

## Main declarations

* Analytic copositivity of 3rd-order 2-dimensional symmetric tensors:
  `Papers.arxiv_2411_07596.cubicBinaryDiscriminant`,
  `Papers.arxiv_2411_07596.not_isCopositive_three_two_paper_counterexample`,
  `Papers.arxiv_2411_07596.isCopositive_three_two_of_diag_pos_iff`, and
  `Papers.arxiv_2411_07596.isCopositive_three_two_iff`.
* Copositivity and strict copositivity of trinary and unit-entry binary quartic tensors:
  `Papers.arxiv_2411_07596.quarticBinaryDiscriminant_unit_diag_sign_cases`,
  `Papers.arxiv_2411_07596.not_isCopositive_four_two_trinary_paper_false_pos`,
  `Papers.arxiv_2411_07596.isCopositive_four_two_trinary_paper_false_neg`,
  `Papers.arxiv_2411_07596.isCopositive_four_two_trinary_iff`,
  `Papers.arxiv_2411_07596.isStrictlyCopositive_four_two_trinary_iff`, and
  `Papers.arxiv_2411_07596.isStrictlyCopositive_four_two_unit_iff`.

## Source correspondence

* `arXiv:2411.07596` (`v1`), Section 2:
  - `\label{lem:24}` -> `cubicBinaryDiscriminant`,
    `not_isCopositive_three_two_paper_counterexample`, `isCopositive_three_two_of_diag_pos_iff`,
    `isCopositive_three_two_iff`
  - `\label{lem:25}` -> `quarticBinaryDiscriminant_unit_diag_sign_cases`,
    `not_isCopositive_four_two_trinary_paper_false_pos`,
    `isCopositive_four_two_trinary_paper_false_neg`, `isCopositive_four_two_trinary_iff`,
    `isStrictlyCopositive_four_two_trinary_iff`
  - `\label{lem:26}` -> `isStrictlyCopositive_four_two_unit_iff`

## Formalization Notes

* In `\label{lem:24}`, when one diagonal entry vanishes (for instance $t_{111} = 0$,
  $t_{112} = 0$, $t_{122} = -1$, $t_{222} = 1$), the unamended condition
  $\max\{t_{111}, t_{222}\} > 0$ with nonnegative cubic discriminant holds even though
  $\mathcal{T} x^3 = x_2^2 (-3 x_1 + x_2) < 0$ at $x = (1, 1)^\top$
  (`not_isCopositive_three_two_paper_counterexample`). Requiring positivity of both
  $\max\{t_{111}, t_{112}\} $ and $\max\{t_{122}, t_{222}\} $ yields the exact
  boundary characterization (`isCopositive_three_two_iff`), while the original condition holds
  verbatim whenever both diagonal entries are strictly positive
  (`isCopositive_three_two_of_diag_pos_iff`).
* In `\label{lem:25}`, in the proof of Case 1 ($t_{1111} = 0$, $t_{2222} = 1$) at
  $t_{1112} = 1$, omitting the factor $t_{1222}$ from the cross term
  $-108 t_{1122} t_{1222}$ produced a false-positive branch at $(0, 1, -1, 0, 1)$
  (`not_isCopositive_four_two_trinary_paper_false_pos`) and omitted the copositive tensor
  $(0, 1, 1, -1, 1)$ (`isCopositive_four_two_trinary_paper_false_neg`), with symmetric
  counterparts in Case 2 ($t_{1111} = 1$, $t_{2222} = 0$). Both the repaired copositivity
  classification (`isCopositive_four_two_trinary_iff`) and the verbatim strict copositivity
  classification (`isStrictlyCopositive_four_two_trinary_iff`) are proved in Lean with standard
  axioms.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2411_07596

/-! ### Section 5: Analytic copositivity of 3rd-order 2-dimensional symmetric tensors -/

/-- The cubic discriminant invariant of a 3rd-order 2-dimensional real tensor `T`. -/
def cubicBinaryDiscriminant (T : CubicTensor 3 2 ℝ) : ℝ :=
  4 * T ![0, 0, 0] * T ![0, 1, 1] ^ 3 + 4 * T ![0, 0, 1] ^ 3 * T ![1, 1, 1] +
    T ![0, 0, 0] ^ 2 * T ![1, 1, 1] ^ 2 -
    6 * T ![0, 0, 0] * T ![0, 0, 1] * T ![0, 1, 1] * T ![1, 1, 1] -
    3 * T ![0, 0, 1] ^ 2 * T ![0, 1, 1] ^ 2

/-- Definitional unfolding of `cubicBinaryDiscriminant`. -/
theorem cubicBinaryDiscriminant_def (T : CubicTensor 3 2 ℝ) :
    cubicBinaryDiscriminant T =
      4 * T ![0, 0, 0] * T ![0, 1, 1] ^ 3 + 4 * T ![0, 0, 1] ^ 3 * T ![1, 1, 1] +
        T ![0, 0, 0] ^ 2 * T ![1, 1, 1] ^ 2 -
        6 * T ![0, 0, 0] * T ![0, 0, 1] * T ![0, 1, 1] * T ![1, 1, 1] -
        3 * T ![0, 0, 1] ^ 2 * T ![0, 1, 1] ^ 2 := by
  rfl

/-- Evaluation of `cubicBinaryDiscriminant` on `mkSymmThreeTwo`. -/
@[simp, grind =]
theorem cubicBinaryDiscriminant_mkSymmThreeTwo (a b c d : ℝ) :
    cubicBinaryDiscriminant (mkSymmThreeTwo a b c d) =
      4 * a * c ^ 3 + 4 * b ^ 3 * d + a ^ 2 * d ^ 2 - 6 * a * b * c * d - 3 * b ^ 2 * c ^ 2 := by
  simp [cubicBinaryDiscriminant_def]

/-- Boundary counterexample when one diagonal entry vanishes: `mkSymmThreeTwo 0 0 (-1) 1` is
symmetric, has nonnegative diagonal entries with `0 < max (T ![0, 0, 0]) (T ![1, 1, 1])` and
`0 ≤ cubicBinaryDiscriminant T`, yet is not copositive because `T.homogForm ![1, 1] = -2 < 0`. -/
theorem not_isCopositive_three_two_paper_counterexample :
    let T := mkSymmThreeTwo 0 0 (-1) 1
    T.IsSymmetric ∧ 0 ≤ T ![0, 0, 0] ∧ 0 ≤ T ![1, 1, 1] ∧
      0 < max (T ![0, 0, 0]) (T ![1, 1, 1]) ∧ 0 ≤ cubicBinaryDiscriminant T ∧
      ¬ T.IsCopositive := by
  dsimp only
  have hSymm := isSymmetric_mkSymmThreeTwo 0 0 (-1) 1
  refine ⟨hSymm, by simp, by simp, by simp, by simp, fun hCopos ↦ ?_⟩
  have hv := (CubicTensor.isCopositive_iff _).mp hCopos ![1, 1]
    (fun i ↦ by fin_cases i <;> norm_num)
  rw [homogForm_three_two_of_isSymmetric hSymm] at hv
  simp at hv

private lemma monic_cubic_pos_const_nonneg_iff {B C D : ℝ} (hD : 0 < D) :
    (∀ t : ℝ, 0 ≤ t → 0 ≤ t ^ 3 + 3 * B * t ^ 2 + 3 * C * t + D) ↔
      (0 ≤ B ∧ 0 ≤ C) ∨
        0 ≤ 4 * C ^ 3 + 4 * B ^ 3 * D + D ^ 2 - 6 * B * C * D - 3 * B ^ 2 * C ^ 2 := by
  by_cases hBC : 0 ≤ B ∧ 0 ≤ C
  · refine ⟨fun _ ↦ Or.inl hBC, fun _ t ht ↦ ?_⟩
    rcases hBC with ⟨hB, hC⟩
    positivity
  · by_cases hCB : B ^ 2 ≤ C
    · set δ : ℝ := C - B ^ 2
      have hδ : 0 ≤ δ := sub_nonneg.mpr hCB
      have hC_eq : C = B ^ 2 + δ := by dsimp only [δ]; ring
      have hΔ : 4 * C ^ 3 + 4 * B ^ 3 * D + D ^ 2 - 6 * B * C * D - 3 * B ^ 2 * C ^ 2 =
          (D - B ^ 3 - 3 * B * δ) ^ 2 + 4 * δ ^ 3 := by rw [hC_eq]; ring
      have hΔ_nn : 0 ≤ 4 * C ^ 3 + 4 * B ^ 3 * D + D ^ 2 - 6 * B * C * D - 3 * B ^ 2 * C ^ 2 := by
        rw [hΔ]; positivity
      refine ⟨fun _ ↦ Or.inr hΔ_nn, fun _ t ht ↦ ?_⟩
      have hpoly : t ^ 3 + 3 * B * t ^ 2 + 3 * C * t + D =
          t * ((t + 3 * B / 2) ^ 2 + 3 * B ^ 2 / 4 + 3 * δ) + D := by rw [hC_eq]; ring
      rw [hpoly]; positivity
    · push Not at hCB
      set s : ℝ := Real.sqrt (B ^ 2 - C)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
      have hs2 : s ^ 2 = B ^ 2 - C := Real.sq_sqrt (by linarith)
      have hC_eq : C = B ^ 2 - s ^ 2 := by linarith
      have hr1_pos : 0 < -B + s := by
        rcases le_or_gt B 0 with hB | hB
        · linarith
        · have hC_neg : C < 0 := by
            by_contra hC0
            exact hBC ⟨hB.le, not_lt.mp hC0⟩
          have habs : |B| < |s| := sq_lt_sq.mp (by linarith : B ^ 2 < s ^ 2)
          rw [abs_of_pos hB, abs_of_pos hs_pos] at habs
          linarith
      have h2sB_pos : 0 < 2 * s - B := by linarith
      set v₁ : ℝ := D - B ^ 3 + 3 * B * s ^ 2 - 2 * s ^ 3
      set v₂ : ℝ := D - B ^ 3 + 3 * B * s ^ 2 + 2 * s ^ 3
      have hΔ_eq : 4 * C ^ 3 + 4 * B ^ 3 * D + D ^ 2 - 6 * B * C * D - 3 * B ^ 2 * C ^ 2 =
          v₁ * v₂ := by rw [hC_eq]; dsimp only [v₁, v₂]; ring
      have hv2_pos : 0 < v₂ := by
        have hid : v₂ = D + (B + s) ^ 2 * (2 * s - B) := by dsimp only [v₂]; ring
        rw [hid]; positivity
      have hpoly1 : ∀ t : ℝ, t ^ 3 + 3 * B * t ^ 2 + 3 * C * t + D =
          v₁ + (t + B - s) ^ 2 * (t + B + 2 * s) := fun t ↦ by
        rw [hC_eq]; dsimp only [v₁]; ring
      constructor
      · intro hnn
        have hv1_nn : 0 ≤ v₁ := by
          have h := hnn (-B + s) hr1_pos.le
          rw [hpoly1] at h
          simpa using h
        exact Or.inr (by rw [hΔ_eq]; exact mul_nonneg hv1_nn hv2_pos.le)
      · rintro (hBC' | hΔ_nn)
        · exact absurd hBC' hBC
        · have hv1_nn : 0 ≤ v₁ := nonneg_of_mul_nonneg_left (hΔ_eq ▸ hΔ_nn) hv2_pos
          intro t ht
          by_cases hlin : 0 ≤ t + B + 2 * s
          · rw [hpoly1]
            exact add_nonneg hv1_nn (mul_nonneg (sq_nonneg _) hlin)
          · push Not at hlin
            set k : ℝ := -B - 2 * s - t
            have hk : 0 < k := by dsimp only [k]; linarith
            have hB_eq : B = -t - 2 * s - k := by dsimp only [k]; ring
            have hid : t ^ 3 + 3 * B * t ^ 2 + 3 * C * t + D =
                D + t * (t ^ 2 + 6 * s * t + 3 * k * t + 9 * s ^ 2 + 3 * k ^ 2 + 12 * s * k) := by
              rw [hC_eq, hB_eq]; ring
            rw [hid]; positivity

/-- Analytic copositivity criterion for a symmetric 3rd-order 2-dimensional real tensor `T` with
strictly positive diagonal entries `0 < T ![0, 0, 0]` and `0 < T ![1, 1, 1]`. -/
theorem isCopositive_three_two_of_diag_pos_iff {T : CubicTensor 3 2 ℝ} (hSymm : T.IsSymmetric)
    (ht0 : 0 < T ![0, 0, 0]) (ht1 : 0 < T ![1, 1, 1]) :
    T.IsCopositive ↔
      (0 ≤ T ![0, 0, 1] ∧ 0 ≤ T ![0, 1, 1]) ∨ 0 ≤ cubicBinaryDiscriminant T := by
  set a := T ![0, 0, 0]
  set b := T ![0, 0, 1]
  set c := T ![0, 1, 1]
  set d := T ![1, 1, 1]
  set B : ℝ := b / a
  set C : ℝ := c / a
  set D : ℝ := d / a
  have hD : 0 < D := div_pos ht1 ht0
  have hcopos_iff : T.IsCopositive ↔
      ∀ t : ℝ, 0 ≤ t → 0 ≤ t ^ 3 + 3 * B * t ^ 2 + 3 * C * t + D := by
    rw [CubicTensor.isCopositive_iff]
    constructor
    · intro h t ht
      have hv := h ![t, 1] (fun i ↦ by fin_cases i <;> simp [ht])
      rw [homogForm_three_two_of_isSymmetric hSymm] at hv
      change 0 ≤ a * t ^ 3 + 3 * b * t ^ 2 * 1 + 3 * c * t * 1 ^ 2 + d * 1 ^ 3 at hv
      have hid : a * t ^ 3 + 3 * b * t ^ 2 * 1 + 3 * c * t * 1 ^ 2 + d * 1 ^ 3 =
          a * (t ^ 3 + 3 * B * t ^ 2 + 3 * C * t + D) := by
        dsimp only [B, C, D]; field_simp [ht0.ne']
      exact nonneg_of_mul_nonneg_right (hid ▸ hv) ht0
    · intro h x hx
      rw [homogForm_three_two_of_isSymmetric hSymm]
      change 0 ≤ a * x 0 ^ 3 + 3 * b * x 0 ^ 2 * x 1 + 3 * c * x 0 * x 1 ^ 2 + d * x 1 ^ 3
      rcases (hx 1).eq_or_lt with hx1_0 | hx1_pos
      · rw [← hx1_0]; simp only [mul_zero, zero_pow (by decide : 3 ≠ 0),
          zero_pow (by decide : 2 ≠ 0), add_zero]
        exact mul_nonneg ht0.le (pow_nonneg (hx 0) 3)
      · have hpoly := h (x 0 / x 1) (div_nonneg (hx 0) hx1_pos.le)
        have hid : a * x 0 ^ 3 + 3 * b * x 0 ^ 2 * x 1 + 3 * c * x 0 * x 1 ^ 2 + d * x 1 ^ 3 =
            a * x 1 ^ 3 * ((x 0 / x 1) ^ 3 + 3 * B * (x 0 / x 1) ^ 2 +
              3 * C * (x 0 / x 1) + D) := by
          dsimp only [B, C, D]; field_simp [ht0.ne', hx1_pos.ne']
        rw [hid]
        exact mul_nonneg (mul_nonneg ht0.le (pow_nonneg hx1_pos.le 3)) hpoly
  have hdisc_scale : cubicBinaryDiscriminant T =
      a ^ 4 * (4 * C ^ 3 + 4 * B ^ 3 * D + D ^ 2 - 6 * B * C * D - 3 * B ^ 2 * C ^ 2) := by
    rw [cubicBinaryDiscriminant_def]
    change 4 * a * c ^ 3 + 4 * b ^ 3 * d + a ^ 2 * d ^ 2 - 6 * a * b * c * d -
        3 * b ^ 2 * c ^ 2 = _
    dsimp only [B, C, D]
    field_simp [ht0.ne']
  rw [hcopos_iff, monic_cubic_pos_const_nonneg_iff hD]
  have hb_iff : 0 ≤ B ↔ 0 ≤ b :=
    ⟨fun h ↦ by have := mul_nonneg h ht0.le; rwa [div_mul_cancel₀ _ ht0.ne'] at this,
      fun h ↦ div_nonneg h ht0.le⟩
  have hc_iff : 0 ≤ C ↔ 0 ≤ c :=
    ⟨fun h ↦ by have := mul_nonneg h ht0.le; rwa [div_mul_cancel₀ _ ht0.ne'] at this,
      fun h ↦ div_nonneg h ht0.le⟩
  have hΔ_iff : 0 ≤ 4 * C ^ 3 + 4 * B ^ 3 * D + D ^ 2 - 6 * B * C * D - 3 * B ^ 2 * C ^ 2 ↔
      0 ≤ cubicBinaryDiscriminant T := by
    rw [hdisc_scale]
    exact (mul_nonneg_iff_of_pos_left (pow_pos ht0 4)).symm
  simp only [hb_iff, hc_iff, hΔ_iff]

private lemma zero_left_cubic_copos_iff {b c d : ℝ} (hd : 0 < d) :
    (mkSymmThreeTwo 0 b c d).IsCopositive ↔
      (0 ≤ b ∧ 0 ≤ c) ∨ (0 < b ∧ 0 ≤ 4 * b ^ 3 * d - 3 * b ^ 2 * c ^ 2) := by
  have hSymm := isSymmetric_mkSymmThreeTwo 0 b c d
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![3 * b, 3 * c / 2; 3 * c / 2, d]
  have hMSymm : M.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hquad_iff : (mkSymmThreeTwo 0 b c d).IsCopositive ↔ M.IsCopositive := by
    constructor
    · intro hCopos
      have hb_nn : 0 ≤ b := by
        have h000 : (fun _ : Fin 3 ↦ (0 : Fin 2)) = ![0, 0, 0] := by
          funext k; fin_cases k <;> rfl
        have hadj := adj_diag_nonneg_of_isCopositive hSymm hCopos (i := 0)
          (by rw [h000, mkSymmThreeTwo_000]) 1 2
        have hupd : Function.update (fun _ : Fin 3 ↦ (0 : Fin 2)) 2 1 = ![0, 0, 1] := by
          funext k; fin_cases k <;> rfl
        rw [hupd, mkSymmThreeTwo_001] at hadj
        exact hadj
      rw [PaperLib.Matrix.isCopositive_iff]
      intro x hx
      have hMx : x ⬝ᵥ (M *ᵥ x) = 3 * b * x 0 ^ 2 + 3 * c * x 0 * x 1 + d * x 1 ^ 2 := by
        simp only [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hMx]
      rcases (hx 1).eq_or_lt with hx1_0 | hx1_pos
      · rw [← hx1_0]; nlinarith [sq_nonneg (x 0)]
      · have hv := (CubicTensor.isCopositive_iff _).mp hCopos x hx
        rw [homogForm_three_two_of_isSymmetric hSymm] at hv
        simp only [mkSymmThreeTwo_000, mkSymmThreeTwo_001, mkSymmThreeTwo_011,
          mkSymmThreeTwo_111] at hv
        have hid : 0 * x 0 ^ 3 + 3 * b * x 0 ^ 2 * x 1 + 3 * c * x 0 * x 1 ^ 2 + d * x 1 ^ 3 =
            x 1 * (3 * b * x 0 ^ 2 + 3 * c * x 0 * x 1 + d * x 1 ^ 2) := by ring
        exact nonneg_of_mul_nonneg_right (hid ▸ hv) hx1_pos
    · intro hM
      rw [CubicTensor.isCopositive_iff]
      intro x hx
      rw [homogForm_three_two_of_isSymmetric hSymm]
      simp only [mkSymmThreeTwo_000, mkSymmThreeTwo_001, mkSymmThreeTwo_011, mkSymmThreeTwo_111]
      have hv := PaperLib.Matrix.isCopositive_iff.mp hM x hx
      have hMx : x ⬝ᵥ (M *ᵥ x) = 3 * b * x 0 ^ 2 + 3 * c * x 0 * x 1 + d * x 1 ^ 2 := by
        simp only [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hMx] at hv
      have hid : 0 * x 0 ^ 3 + 3 * b * x 0 ^ 2 * x 1 + 3 * c * x 0 * x 1 ^ 2 + d * x 1 ^ 3 =
          x 1 * (3 * b * x 0 ^ 2 + 3 * c * x 0 * x 1 + d * x 1 ^ 2) := by ring
      rw [hid]
      exact mul_nonneg (hx 1) hv
  rw [hquad_iff, isCopositive_matrix_fin_two_iff hMSymm]
  simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨hb3, _, hα⟩
    have hb : 0 ≤ b := by linarith
    by_cases hc : 0 ≤ c
    · exact Or.inl ⟨hb, hc⟩
    · push Not at hc
      rcases hb.eq_or_lt with rfl | hb_pos
      · simp only [mul_zero, zero_mul, Real.sqrt_zero, add_zero] at hα
        linarith
      · right
        refine ⟨hb_pos, ?_⟩
        have hle : -(3 * c / 2) ≤ Real.sqrt (3 * b * d) := by linarith
        have hsq : (-(3 * c / 2)) ^ 2 ≤ Real.sqrt (3 * b * d) ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_pos (by linarith), abs_of_nonneg (Real.sqrt_nonneg _)]
            exact hle)
        rw [Real.sq_sqrt (by positivity)] at hsq
        have h4bd : 0 ≤ 4 * b * d - 3 * c ^ 2 := by linarith
        have hmul : 0 ≤ b ^ 2 * (4 * b * d - 3 * c ^ 2) := mul_nonneg (sq_nonneg b) h4bd
        linarith [show b ^ 2 * (4 * b * d - 3 * c ^ 2) = 4 * b ^ 3 * d - 3 * b ^ 2 * c ^ 2 by ring]
  · rintro (⟨hb, hc⟩ | ⟨hb_pos, hdisc⟩)
    · exact ⟨by linarith, hd.le, add_nonneg (by linarith) (Real.sqrt_nonneg _)⟩
    · refine ⟨by linarith, hd.le, ?_⟩
      by_cases hc : 0 ≤ c
      · exact add_nonneg (by linarith) (Real.sqrt_nonneg _)
      · push Not at hc
        have h4bd : 0 ≤ 4 * b * d - 3 * c ^ 2 :=
          nonneg_of_mul_nonneg_right
            (by linarith [show b ^ 2 * (4 * b * d - 3 * c ^ 2) =
                4 * b ^ 3 * d - 3 * b ^ 2 * c ^ 2 by ring] :
              0 ≤ b ^ 2 * (4 * b * d - 3 * c ^ 2))
            (sq_pos_of_pos hb_pos)
        have hsq : (-(3 * c / 2)) ^ 2 ≤ 3 * b * d := by linarith
        have hsqrt := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq (by linarith)] at hsqrt
        linarith

/-- Complete boundary-exact analytic copositivity criterion for a symmetric 3rd-order
2-dimensional real tensor `T`. -/
theorem isCopositive_three_two_iff {T : CubicTensor 3 2 ℝ} (hSymm : T.IsSymmetric) :
    T.IsCopositive ↔
      0 ≤ T ![0, 0, 0] ∧ 0 ≤ T ![1, 1, 1] ∧
        ((0 ≤ T ![0, 0, 1] ∧ 0 ≤ T ![0, 1, 1]) ∨
          (0 < max (T ![0, 0, 0]) (T ![0, 0, 1]) ∧
            0 < max (T ![0, 1, 1]) (T ![1, 1, 1]) ∧
            0 ≤ cubicBinaryDiscriminant T)) := by
  set a := T ![0, 0, 0]
  set b := T ![0, 0, 1]
  set c := T ![0, 1, 1]
  set d := T ![1, 1, 1]
  have hT_eq : ∀ x, T.homogForm x = (mkSymmThreeTwo a b c d).homogForm x := fun x ↦ by
    rw [homogForm_three_two_of_isSymmetric hSymm,
      homogForm_three_two_of_isSymmetric (isSymmetric_mkSymmThreeTwo a b c d)]
    simp [a, b, c, d]
  have hCopos_eq : T.IsCopositive ↔ (mkSymmThreeTwo a b c d).IsCopositive := by
    simp only [CubicTensor.isCopositive_iff, hT_eq]
  constructor
  · intro hCopos
    have ha : 0 ≤ a := by
      have hv := (CubicTensor.isCopositive_iff T).mp hCopos ![1, 0]
        (fun i ↦ by fin_cases i <;> norm_num)
      rw [homogForm_three_two_of_isSymmetric hSymm] at hv
      norm_num at hv; exact hv
    have hd : 0 ≤ d := by
      have hv := (CubicTensor.isCopositive_iff T).mp hCopos ![0, 1]
        (fun i ↦ by fin_cases i <;> norm_num)
      rw [homogForm_three_two_of_isSymmetric hSymm] at hv
      norm_num at hv; exact hv
    refine ⟨ha, hd, ?_⟩
    rcases ha.eq_or_lt with ha0 | ha_pos
    · rcases hd.eq_or_lt with hd0 | hd_pos
      · left
        have hb : 0 ≤ b := by
          by_contra hb_neg; push Not at hb_neg
          let t : ℝ := (|c| + 1) / (-b)
          have ht : 0 < t := div_pos (by positivity) (by linarith)
          have hv := (CubicTensor.isCopositive_iff T).mp hCopos ![t, 1]
            (fun i ↦ by fin_cases i <;> simp [ht.le])
          rw [homogForm_three_two_of_isSymmetric hSymm] at hv
          change 0 ≤ a * t ^ 3 + 3 * b * t ^ 2 * 1 + 3 * c * t * 1 ^ 2 + d * 1 ^ 3 at hv
          rw [← ha0, ← hd0] at hv
          have hbt : b * t = -(|c| + 1) := by dsimp only [t]; field_simp [hb_neg.ne]
          have hc_le : c ≤ |c| := le_abs_self c
          have hneg : 3 * t * (b * t + c) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
          linarith [show 0 * t ^ 3 + 3 * b * t ^ 2 * 1 + 3 * c * t * 1 ^ 2 + 0 * 1 ^ 3 =
            3 * t * (b * t + c) by ring]
        have hc : 0 ≤ c := by
          by_contra hc_neg; push Not at hc_neg
          let t : ℝ := (|b| + 1) / (-c)
          have ht : 0 < t := div_pos (by positivity) (by linarith)
          have hv := (CubicTensor.isCopositive_iff T).mp hCopos ![1, t]
            (fun i ↦ by fin_cases i <;> simp [ht.le])
          rw [homogForm_three_two_of_isSymmetric hSymm] at hv
          change 0 ≤ a * 1 ^ 3 + 3 * b * 1 ^ 2 * t + 3 * c * 1 * t ^ 2 + d * t ^ 3 at hv
          rw [← ha0, ← hd0] at hv
          have hct : c * t = -(|b| + 1) := by dsimp only [t]; field_simp [hc_neg.ne]
          have hb_le : b ≤ |b| := le_abs_self b
          have hneg : 3 * t * (b + c * t) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
          linarith [show 0 * 1 ^ 3 + 3 * b * 1 ^ 2 * t + 3 * c * 1 * t ^ 2 + 0 * t ^ 3 =
            3 * t * (b + c * t) by ring]
        exact ⟨hb, hc⟩
      · have hCopos' : (mkSymmThreeTwo 0 b c d).IsCopositive := by
          have heq := hCopos_eq
          rw [← ha0] at heq
          exact heq.mp hCopos
        rcases (zero_left_cubic_copos_iff hd_pos).mp hCopos' with ⟨hb, hc⟩ | ⟨hb_pos, hdisc⟩
        · exact Or.inl ⟨hb, hc⟩
        · right
          refine ⟨lt_max_of_lt_right hb_pos, lt_max_of_lt_right hd_pos, ?_⟩
          rw [cubicBinaryDiscriminant_def]
          change 0 ≤ 4 * a * c ^ 3 + 4 * b ^ 3 * d + a ^ 2 * d ^ 2 - 6 * a * b * c * d -
              3 * b ^ 2 * c ^ 2
          rw [← ha0]
          linarith
    · rcases hd.eq_or_lt with hd0 | hd_pos
      · have hCopos_flip : (mkSymmThreeTwo 0 c b a).IsCopositive := by
          rw [CubicTensor.isCopositive_iff]
          intro x hx
          have hv := (CubicTensor.isCopositive_iff T).mp hCopos ![x 1, x 0]
            (fun i ↦ by fin_cases i <;> simp [hx 0, hx 1])
          rw [homogForm_three_two_of_isSymmetric hSymm] at hv
          rw [homogForm_three_two_of_isSymmetric (isSymmetric_mkSymmThreeTwo 0 c b a)]
          simp only [mkSymmThreeTwo_000, mkSymmThreeTwo_001, mkSymmThreeTwo_011,
            mkSymmThreeTwo_111]
          change 0 ≤ a * (![x 1, x 0] : Fin 2 → ℝ) 0 ^ 3 +
            3 * b * (![x 1, x 0] : Fin 2 → ℝ) 0 ^ 2 * (![x 1, x 0] : Fin 2 → ℝ) 1 +
            3 * c * (![x 1, x 0] : Fin 2 → ℝ) 0 * (![x 1, x 0] : Fin 2 → ℝ) 1 ^ 2 +
            d * (![x 1, x 0] : Fin 2 → ℝ) 1 ^ 3 at hv
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← hd0] at hv
          linarith
        rcases (zero_left_cubic_copos_iff ha_pos).mp hCopos_flip with ⟨hc, hb⟩ | ⟨hc_pos, hdisc⟩
        · exact Or.inl ⟨hb, hc⟩
        · right
          refine ⟨lt_max_of_lt_left ha_pos, lt_max_of_lt_left hc_pos, ?_⟩
          rw [cubicBinaryDiscriminant_def]
          change 0 ≤ 4 * a * c ^ 3 + 4 * b ^ 3 * d + a ^ 2 * d ^ 2 - 6 * a * b * c * d -
              3 * b ^ 2 * c ^ 2
          rw [← hd0]
          linarith
      · rcases (isCopositive_three_two_of_diag_pos_iff hSymm ha_pos hd_pos).mp hCopos with
            hbc | hdisc
        · exact Or.inl hbc
        · exact Or.inr ⟨lt_max_of_lt_left ha_pos, lt_max_of_lt_right hd_pos, hdisc⟩
  · rintro ⟨ha, hd, ⟨hb, hc⟩ | ⟨hmax1, hmax2, hdisc⟩⟩
    · rw [CubicTensor.isCopositive_iff]
      intro x hx
      rw [homogForm_three_two_of_isSymmetric hSymm]
      change 0 ≤ a * x 0 ^ 3 + 3 * b * x 0 ^ 2 * x 1 + 3 * c * x 0 * x 1 ^ 2 + d * x 1 ^ 3
      have := hx 0; have := hx 1
      positivity
    · rcases ha.eq_or_lt with ha0 | ha_pos
      · rcases hd.eq_or_lt with hd0 | hd_pos
        · have hb : 0 < b := by rcases lt_max_iff.mp hmax1 with h | h <;> linarith
          have hc : 0 < c := by rcases lt_max_iff.mp hmax2 with h | h <;> linarith
          rw [CubicTensor.isCopositive_iff]
          intro x hx
          rw [homogForm_three_two_of_isSymmetric hSymm]
          change 0 ≤ a * x 0 ^ 3 + 3 * b * x 0 ^ 2 * x 1 + 3 * c * x 0 * x 1 ^ 2 + d * x 1 ^ 3
          rw [← ha0, ← hd0]
          have := hx 0; have := hx 1
          positivity
        · have hb_pos : 0 < b := by rcases lt_max_iff.mp hmax1 with h | h <;> linarith
          have hdisc0 : 0 ≤ 4 * b ^ 3 * d - 3 * b ^ 2 * c ^ 2 := by
            rw [cubicBinaryDiscriminant_def] at hdisc
            change 0 ≤ 4 * a * c ^ 3 + 4 * b ^ 3 * d + a ^ 2 * d ^ 2 - 6 * a * b * c * d -
                3 * b ^ 2 * c ^ 2 at hdisc
            rw [← ha0] at hdisc
            linarith
          have h0 := (zero_left_cubic_copos_iff hd_pos).mpr (Or.inr ⟨hb_pos, hdisc0⟩)
          have heq := hCopos_eq
          rw [← ha0] at heq
          exact heq.mpr h0
      · rcases hd.eq_or_lt with hd0 | hd_pos
        · have hc_pos : 0 < c := by rcases lt_max_iff.mp hmax2 with h | h <;> linarith
          have hdisc0 : 0 ≤ 4 * c ^ 3 * a - 3 * c ^ 2 * b ^ 2 := by
            rw [cubicBinaryDiscriminant_def] at hdisc
            change 0 ≤ 4 * a * c ^ 3 + 4 * b ^ 3 * d + a ^ 2 * d ^ 2 - 6 * a * b * c * d -
                3 * b ^ 2 * c ^ 2 at hdisc
            rw [← hd0] at hdisc
            linarith
          have hflip := (zero_left_cubic_copos_iff ha_pos).mpr (Or.inr ⟨hc_pos, hdisc0⟩)
          rw [CubicTensor.isCopositive_iff]
          intro x hx
          have hv := (CubicTensor.isCopositive_iff _).mp hflip ![x 1, x 0]
            (fun i ↦ by fin_cases i <;> simp [hx 0, hx 1])
          rw [homogForm_three_two_of_isSymmetric (isSymmetric_mkSymmThreeTwo 0 c b a)] at hv
          simp only [mkSymmThreeTwo_000, mkSymmThreeTwo_001, mkSymmThreeTwo_011,
            mkSymmThreeTwo_111, Matrix.cons_val_zero, Matrix.cons_val_one] at hv
          rw [homogForm_three_two_of_isSymmetric hSymm]
          change 0 ≤ a * x 0 ^ 3 + 3 * b * x 0 ^ 2 * x 1 + 3 * c * x 0 * x 1 ^ 2 + d * x 1 ^ 3
          rw [← hd0]
          linarith
        · exact (isCopositive_three_two_of_diag_pos_iff hSymm ha_pos hd_pos).mpr (Or.inr hdisc)

/-! ### Section 6: Trinary and unit-entry 4th-order 2-dimensional symmetric tensors -/

/-- Counterexample showing a false-positive branch in the displayed trinary classification when
$(t_{1111}, t_{1112}, t_{1122}, t_{1222}, t_{2222}) = (0, 1, -1, 0, 1)$: the tensor is symmetric
with entries in $\{-1, 0, 1\}$, yet `T.homogForm ![1, 1] = -1 < 0`. -/
theorem not_isCopositive_four_two_trinary_paper_false_pos :
    let T := mkSymmFourTwo 0 1 (-1) 0 1
    T.IsSymmetric ∧ (∀ idx, T idx ∈ ({-1, 0, 1} : Set ℝ)) ∧
      T ![0, 0, 0, 0] = 0 ∧ T ![1, 1, 1, 1] = 1 ∧
      T ![0, 0, 0, 1] = 1 ∧ T ![0, 0, 1, 1] = -1 ∧ T ![0, 1, 1, 1] ∈ ({0, 1} : Set ℝ) ∧
      ¬ T.IsCopositive := by
  dsimp only
  have hSymm := isSymmetric_mkSymmFourTwo 0 1 (-1) 0 1
  refine ⟨hSymm, fun idx ↦ ?_, by simp, by simp, by simp, by simp, by simp, fun hCopos ↦ ?_⟩
  · exact mkSymmFourTwo_mem_of_mem (by simp) (by simp) (by simp) (by simp) (by simp) idx
  · have hv := (CubicTensor.isCopositive_iff _).mp hCopos ![1, 1]
      (fun i ↦ by fin_cases i <;> norm_num)
    rw [homogForm_four_two_of_isSymmetric hSymm] at hv
    simp at hv
    linarith

/-- Counterexample showing an omitted copositive trinary tensor when
$(t_{1111}, t_{1112}, t_{1122}, t_{1222}, t_{2222}) = (0, 1, 1, -1, 1)$: the tensor is symmetric
with entries in $\{-1, 0, 1\}$ and is copositive despite failing all three sub-branches of the
displayed $t_{1111} = 0, t_{2222} = 1$ condition. -/
theorem isCopositive_four_two_trinary_paper_false_neg :
    let T := mkSymmFourTwo 0 1 1 (-1) 1
    T.IsSymmetric ∧ (∀ idx, T idx ∈ ({-1, 0, 1} : Set ℝ)) ∧
      T ![0, 0, 0, 0] = 0 ∧ T ![1, 1, 1, 1] = 1 ∧
      ¬ ((T ![0, 0, 0, 1] ∈ ({0, 1} : Set ℝ) ∧ T ![0, 0, 1, 1] ∈ ({0, 1} : Set ℝ) ∧
          T ![0, 1, 1, 1] ∈ ({0, 1} : Set ℝ)) ∨
        (T ![0, 0, 0, 1] = 0 ∧ T ![0, 0, 1, 1] = 1 ∧ T ![0, 1, 1, 1] = -1) ∨
        (T ![0, 0, 0, 1] = 1 ∧ T ![0, 0, 1, 1] = -1 ∧ T ![0, 1, 1, 1] ∈ ({0, 1} : Set ℝ))) ∧
      T.IsCopositive := by
  dsimp only
  have hSymm := isSymmetric_mkSymmFourTwo 0 1 1 (-1) 1
  refine ⟨hSymm, fun idx ↦ ?_, by simp, by simp, by simp; norm_num, ?_⟩
  · exact mkSymmFourTwo_mem_of_mem (by simp) (by simp) (by simp) (by simp) (by simp) idx
  · rw [CubicTensor.isCopositive_iff]
    intro x hx
    rw [homogForm_four_two_of_isSymmetric hSymm]
    simp only [mkSymmFourTwo_0000, mkSymmFourTwo_0001, mkSymmFourTwo_0011, mkSymmFourTwo_0111,
      mkSymmFourTwo_1111]
    have hid : 0 * x 0 ^ 4 + 4 * 1 * x 0 ^ 3 * x 1 + 6 * 1 * x 0 ^ 2 * x 1 ^ 2 +
        4 * (-1) * x 0 * x 1 ^ 3 + 1 * x 1 ^ 4 =
        x 1 * (4 * x 0 ^ 3 + 2 * x 0 ^ 2 * x 1 + (2 * x 0 - x 1) ^ 2 * x 1) := by ring
    rw [hid]
    have := hx 0; have := hx 1
    positivity

private lemma trinary_cases {r : ℝ} (hr : r ∈ ({-1, 0, 1} : Set ℝ)) :
    r = -1 ∨ r = 0 ∨ r = 1 := by
  simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hr

private lemma not_copos_of_eval_neg {T : CubicTensor 4 2 ℝ} (hSymm : T.IsSymmetric)
    (hCopos : T.IsCopositive) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hneg : T ![0, 0, 0, 0] * u ^ 4 + 4 * T ![0, 0, 0, 1] * u ^ 3 * v +
      6 * T ![0, 0, 1, 1] * u ^ 2 * v ^ 2 + 4 * T ![0, 1, 1, 1] * u * v ^ 3 +
      T ![1, 1, 1, 1] * v ^ 4 < 0) : False := by
  have hnn := (CubicTensor.isCopositive_iff T).mp hCopos ![u, v]
    (fun i ↦ by fin_cases i <;> assumption)
  rw [homogForm_four_two_of_isSymmetric hSymm] at hnn
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hnn
  linarith

private lemma nonneg_quartic_trinary_aux {a b c d e x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hcond :
      (a = 1 ∧ e = 0 ∧
        ((b ∈ ({0, 1} : Set ℝ) ∧ c ∈ ({0, 1} : Set ℝ) ∧ d ∈ ({0, 1} : Set ℝ)) ∨
          (b = -1 ∧ c = 1 ∧ d ∈ ({0, 1} : Set ℝ)) ∨
          (b = 1 ∧ c = -1 ∧ d = 1))) ∨
      (a = 0 ∧ e = 1 ∧
        ((b ∈ ({0, 1} : Set ℝ) ∧ c ∈ ({0, 1} : Set ℝ) ∧ d ∈ ({0, 1} : Set ℝ)) ∨
          (b ∈ ({0, 1} : Set ℝ) ∧ c = 1 ∧ d = -1) ∨
          (b = 1 ∧ c = -1 ∧ d = 1))) ∨
      (a = 0 ∧ e = 0 ∧
        ((b ∈ ({0, 1} : Set ℝ) ∧ c ∈ ({0, 1} : Set ℝ) ∧ d ∈ ({0, 1} : Set ℝ)) ∨
          (b = 1 ∧ c = -1 ∧ d = 1))) ∨
      (a = 1 ∧ e = 1 ∧
        ((c = 0 ∧ b ∈ ({0, 1} : Set ℝ) ∧ d ∈ ({0, 1} : Set ℝ)) ∨
          (c = 1 ∧ -1 ≤ b ∧ -1 ≤ d) ∨
          (b = 1 ∧ d = 1 ∧ -1 ≤ c)))) :
    0 ≤ a * x ^ 4 + 4 * b * x ^ 3 * y + 6 * c * x ^ 2 * y ^ 2 + 4 * d * x * y ^ 3 + e * y ^ 4 := by
  have hmem_nn : ∀ {r : ℝ}, r ∈ ({0, 1} : Set ℝ) → 0 ≤ r := by
    rintro r (rfl | rfl) <;> norm_num
  rcases hcond with ⟨rfl, rfl, ⟨hb, hc, hd⟩ | ⟨rfl, rfl, hd⟩ | ⟨rfl, rfl, rfl⟩⟩ |
      ⟨rfl, rfl, ⟨hb, hc, hd⟩ | ⟨hb, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ |
      ⟨rfl, rfl, ⟨hb, hc, hd⟩ | ⟨rfl, rfl, rfl⟩⟩ |
      ⟨rfl, rfl, ⟨rfl, hb, hd⟩ | ⟨rfl, hb, hd⟩ | ⟨rfl, rfl, hc⟩⟩
  · have := hmem_nn hb; have := hmem_nn hc; have := hmem_nn hd; positivity
  · have hd0 := hmem_nn hd
    have hid : 1 * x ^ 4 + 4 * (-1) * x ^ 3 * y + 6 * 1 * x ^ 2 * y ^ 2 +
        4 * d * x * y ^ 3 + 0 * y ^ 4 =
        x ^ 2 * ((x - 2 * y) ^ 2 + 2 * y ^ 2) + 4 * d * x * y ^ 3 := by ring
    rw [hid]; positivity
  · have hid : 1 * x ^ 4 + 4 * 1 * x ^ 3 * y + 6 * (-1) * x ^ 2 * y ^ 2 +
        4 * 1 * x * y ^ 3 + 0 * y ^ 4 =
        x * (x ^ 3 + y * (2 * y - 3 * x / 2) ^ 2 + 7 * x ^ 2 * y / 4) := by ring
    rw [hid]; positivity
  · have := hmem_nn hb; have := hmem_nn hc; have := hmem_nn hd; positivity
  · have hb0 := hmem_nn hb
    have hid : 0 * x ^ 4 + 4 * b * x ^ 3 * y + 6 * 1 * x ^ 2 * y ^ 2 +
        4 * (-1) * x * y ^ 3 + 1 * y ^ 4 =
        4 * b * x ^ 3 * y + y ^ 2 * (2 * x ^ 2 + (2 * x - y) ^ 2) := by ring
    rw [hid]; positivity
  · have hid : 0 * x ^ 4 + 4 * 1 * x ^ 3 * y + 6 * (-1) * x ^ 2 * y ^ 2 +
        4 * 1 * x * y ^ 3 + 1 * y ^ 4 =
        y * (x * (2 * x - 3 * y / 2) ^ 2 + 7 * x * y ^ 2 / 4 + y ^ 3) := by ring
    rw [hid]; positivity
  · have := hmem_nn hb; have := hmem_nn hc; have := hmem_nn hd; positivity
  · have hid : 0 * x ^ 4 + 4 * 1 * x ^ 3 * y + 6 * (-1) * x ^ 2 * y ^ 2 +
        4 * 1 * x * y ^ 3 + 0 * y ^ 4 =
        x * y * (4 * (x - 3 * y / 4) ^ 2 + 7 * y ^ 2 / 4) := by ring
    rw [hid]; positivity
  · have := hmem_nn hb; have := hmem_nn hd; positivity
  · have hid : 1 * x ^ 4 + 4 * b * x ^ 3 * y + 6 * 1 * x ^ 2 * y ^ 2 +
        4 * d * x * y ^ 3 + 1 * y ^ 4 =
        (x - y) ^ 4 + 4 * (b + 1) * x ^ 3 * y + 4 * (d + 1) * x * y ^ 3 := by ring
    rw [hid]
    exact add_nonneg (add_nonneg (Even.pow_nonneg (by decide) (x - y))
      (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hx 3)) hy))
      (mul_nonneg (mul_nonneg (by linarith) hx) (pow_nonneg hy 3))
  · have hid : 1 * x ^ 4 + 4 * 1 * x ^ 3 * y + 6 * c * x ^ 2 * y ^ 2 +
        4 * 1 * x * y ^ 3 + 1 * y ^ 4 =
        (x ^ 2 - y ^ 2) ^ 2 + 4 * x * y * ((x - y / 2) ^ 2 + 3 * y ^ 2 / 4) +
          6 * (c + 1) * x ^ 2 * y ^ 2 := by ring
    rw [hid]
    have h1 : 0 ≤ (x ^ 2 - y ^ 2) ^ 2 + 4 * x * y * ((x - y / 2) ^ 2 + 3 * y ^ 2 / 4) := by
      positivity
    have h2 : 0 ≤ 6 * (c + 1) * x ^ 2 * y ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (sq_nonneg x)) (sq_nonneg y)
    linarith

/-- Exact analytic copositivity criterion for a symmetric 4th-order 2-dimensional tensor `T` with
entries in `{-1, 0, 1}`. -/
theorem isCopositive_four_two_trinary_iff {T : CubicTensor 4 2 ℝ} (hSymm : T.IsSymmetric)
    (hMem : ∀ idx, T idx ∈ ({-1, 0, 1} : Set ℝ)) :
    T.IsCopositive ↔
      (T ![0, 0, 0, 0] = 1 ∧ T ![1, 1, 1, 1] = 0 ∧
        ((T ![0, 0, 0, 1] ∈ ({0, 1} : Set ℝ) ∧ T ![0, 0, 1, 1] ∈ ({0, 1} : Set ℝ) ∧
            T ![0, 1, 1, 1] ∈ ({0, 1} : Set ℝ)) ∨
          (T ![0, 0, 0, 1] = -1 ∧ T ![0, 0, 1, 1] = 1 ∧ T ![0, 1, 1, 1] ∈ ({0, 1} : Set ℝ)) ∨
          (T ![0, 0, 0, 1] = 1 ∧ T ![0, 0, 1, 1] = -1 ∧ T ![0, 1, 1, 1] = 1))) ∨
      (T ![0, 0, 0, 0] = 0 ∧ T ![1, 1, 1, 1] = 1 ∧
        ((T ![0, 0, 0, 1] ∈ ({0, 1} : Set ℝ) ∧ T ![0, 0, 1, 1] ∈ ({0, 1} : Set ℝ) ∧
            T ![0, 1, 1, 1] ∈ ({0, 1} : Set ℝ)) ∨
          (T ![0, 0, 0, 1] ∈ ({0, 1} : Set ℝ) ∧ T ![0, 0, 1, 1] = 1 ∧ T ![0, 1, 1, 1] = -1) ∨
          (T ![0, 0, 0, 1] = 1 ∧ T ![0, 0, 1, 1] = -1 ∧ T ![0, 1, 1, 1] = 1))) ∨
      (T ![0, 0, 0, 0] = 0 ∧ T ![1, 1, 1, 1] = 0 ∧
        ((T ![0, 0, 0, 1] ∈ ({0, 1} : Set ℝ) ∧ T ![0, 0, 1, 1] ∈ ({0, 1} : Set ℝ) ∧
            T ![0, 1, 1, 1] ∈ ({0, 1} : Set ℝ)) ∨
          (T ![0, 0, 0, 1] = 1 ∧ T ![0, 0, 1, 1] = -1 ∧ T ![0, 1, 1, 1] = 1))) ∨
      (T ![0, 0, 0, 0] = 1 ∧ T ![1, 1, 1, 1] = 1 ∧
        ((T ![0, 0, 1, 1] = 0 ∧ T ![0, 0, 0, 1] ∈ ({0, 1} : Set ℝ) ∧
            T ![0, 1, 1, 1] ∈ ({0, 1} : Set ℝ)) ∨
          T ![0, 0, 1, 1] = 1 ∨
          (T ![0, 0, 0, 1] = 1 ∧ T ![0, 1, 1, 1] = 1))) := by
  have ha := trinary_cases (hMem ![0, 0, 0, 0])
  have hb := trinary_cases (hMem ![0, 0, 0, 1])
  have hc := trinary_cases (hMem ![0, 0, 1, 1])
  have hd := trinary_cases (hMem ![0, 1, 1, 1])
  have he := trinary_cases (hMem ![1, 1, 1, 1])
  constructor
  · intro hCopos
    rcases ha with ha | ha | ha
    · exfalso; exact not_copos_of_eval_neg hSymm hCopos 1 0 zero_le_one le_rfl
        (by rw [ha]; norm_num)
    · rcases he with he | he | he
      · exfalso; exact not_copos_of_eval_neg hSymm hCopos 0 1 le_rfl zero_le_one
          (by rw [he]; norm_num)
      · rcases hb with hb | hb | hb <;> rcases hc with hc | hc | hc <;>
          rcases hd with hd | hd | hd <;>
          solve
          | (rw [ha, hb, hc, hd, he]; simp)
          | (exfalso; apply not_copos_of_eval_neg hSymm hCopos 3 1 (by norm_num) zero_le_one;
              rw [ha, hb, hc, hd, he]; norm_num)
          | (exfalso; apply not_copos_of_eval_neg hSymm hCopos 1 3 zero_le_one (by norm_num);
              rw [ha, hb, hc, hd, he]; norm_num)
      · rcases hb with hb | hb | hb <;> rcases hc with hc | hc | hc <;>
          rcases hd with hd | hd | hd <;>
          solve
          | (rw [ha, hb, hc, hd, he]; simp)
          | (exfalso; apply not_copos_of_eval_neg hSymm hCopos 3 1 (by norm_num) zero_le_one;
              rw [ha, hb, hc, hd, he]; norm_num)
          | (exfalso; apply not_copos_of_eval_neg hSymm hCopos 1 1 zero_le_one zero_le_one;
              rw [ha, hb, hc, hd, he]; norm_num)
          | (exfalso; apply not_copos_of_eval_neg hSymm hCopos 1 2 zero_le_one (by norm_num);
              rw [ha, hb, hc, hd, he]; norm_num)
    · rcases he with he | he | he
      · exfalso; exact not_copos_of_eval_neg hSymm hCopos 0 1 le_rfl zero_le_one
          (by rw [he]; norm_num)
      · rcases hb with hb | hb | hb <;> rcases hc with hc | hc | hc <;>
          rcases hd with hd | hd | hd <;>
          solve
          | (rw [ha, hb, hc, hd, he]; simp)
          | (exfalso; apply not_copos_of_eval_neg hSymm hCopos 1 3 zero_le_one (by norm_num);
              rw [ha, hb, hc, hd, he]; norm_num)
          | (exfalso; apply not_copos_of_eval_neg hSymm hCopos 1 1 zero_le_one zero_le_one;
              rw [ha, hb, hc, hd, he]; norm_num)
          | (exfalso; apply not_copos_of_eval_neg hSymm hCopos 2 1 (by norm_num) zero_le_one;
              rw [ha, hb, hc, hd, he]; norm_num)
      · rcases hb with hb | hb | hb <;> rcases hc with hc | hc | hc <;>
          rcases hd with hd | hd | hd <;>
          solve
          | (rw [ha, hb, hc, hd, he]; simp)
          | (exfalso; apply not_copos_of_eval_neg hSymm hCopos 2 1 (by norm_num) zero_le_one;
              rw [ha, hb, hc, hd, he]; norm_num)
          | (exfalso; apply not_copos_of_eval_neg hSymm hCopos 1 2 zero_le_one (by norm_num);
              rw [ha, hb, hc, hd, he]; norm_num)
          | (exfalso; apply not_copos_of_eval_neg hSymm hCopos 1 1 zero_le_one zero_le_one;
              rw [ha, hb, hc, hd, he]; norm_num)
          | (exfalso; apply not_copos_of_eval_neg hSymm hCopos 2 3 (by norm_num) (by norm_num);
              rw [ha, hb, hc, hd, he]; norm_num)
          | (exfalso; apply not_copos_of_eval_neg hSymm hCopos 3 2 (by norm_num) (by norm_num);
              rw [ha, hb, hc, hd, he]; norm_num)
  · intro hcond
    rw [CubicTensor.isCopositive_iff]
    intro x hx
    rw [homogForm_four_two_of_isSymmetric hSymm]
    have hb_ge : -1 ≤ T ![0, 0, 0, 1] := by rcases hb with h | h | h <;> linarith
    have hc_ge : -1 ≤ T ![0, 0, 1, 1] := by rcases hc with h | h | h <;> linarith
    have hd_ge : -1 ≤ T ![0, 1, 1, 1] := by rcases hd with h | h | h <;> linarith
    refine nonneg_quartic_trinary_aux (hx 0) (hx 1) ?_
    rcases hcond with h1 | h2 | h3 | ⟨ha1, he1, hsub⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · refine Or.inr (Or.inr (Or.inr ⟨ha1, he1, ?_⟩))
      rcases hsub with h0 | hc1 | hbd1
      · exact Or.inl h0
      · exact Or.inr (Or.inl ⟨hc1, hb_ge, hd_ge⟩)
      · exact Or.inr (Or.inr ⟨hbd1.1, hbd1.2, hc_ge⟩)

/-- Exact analytic strict copositivity criterion for a symmetric 4th-order 2-dimensional tensor
`T` with entries in `{-1, 0, 1}`. -/
theorem isStrictlyCopositive_four_two_trinary_iff {T : CubicTensor 4 2 ℝ} (hSymm : T.IsSymmetric)
    (hMem : ∀ idx, T idx ∈ ({-1, 0, 1} : Set ℝ)) :
    T.IsStrictlyCopositive ↔
      T ![0, 0, 0, 0] = 1 ∧ T ![1, 1, 1, 1] = 1 ∧
        ((T ![0, 0, 1, 1] = 0 ∧ T ![0, 0, 0, 1] ∈ ({0, 1} : Set ℝ) ∧
            T ![0, 1, 1, 1] ∈ ({0, 1} : Set ℝ)) ∨
          (T ![0, 0, 0, 1] = 1 ∧ T ![0, 1, 1, 1] = 1) ∨
          (T ![0, 0, 0, 1] * T ![0, 1, 1, 1] ∈ ({0, -1} : Set ℝ) ∧ T ![0, 0, 1, 1] = 1)) := by
  have ha := trinary_cases (hMem ![0, 0, 0, 0])
  have hb := trinary_cases (hMem ![0, 0, 0, 1])
  have hc := trinary_cases (hMem ![0, 0, 1, 1])
  have hd := trinary_cases (hMem ![0, 1, 1, 1])
  have he := trinary_cases (hMem ![1, 1, 1, 1])
  constructor
  · intro hSC
    have hCopos : T.IsCopositive := hSC.isCopositive (by decide)
    have hSC_def := (CubicTensor.isStrictlyCopositive_iff T).mp hSC
    have ht0_pos : 0 < T ![0, 0, 0, 0] := by
      have hv := hSC_def ![1, 0] (fun i ↦ by fin_cases i <;> norm_num)
        (fun h ↦ by have := congrFun h 0; norm_num at this)
      rw [homogForm_four_two_of_isSymmetric hSymm] at hv
      norm_num at hv; exact hv
    have ht4_pos : 0 < T ![1, 1, 1, 1] := by
      have hv := hSC_def ![0, 1] (fun i ↦ by fin_cases i <;> norm_num)
        (fun h ↦ by have := congrFun h 1; norm_num at this)
      rw [homogForm_four_two_of_isSymmetric hSymm] at hv
      norm_num at hv; exact hv
    have ha1 : T ![0, 0, 0, 0] = 1 := by rcases ha with h | h | h <;> linarith
    have he1 : T ![1, 1, 1, 1] = 1 := by rcases he with h | h | h <;> linarith
    have h11 : 0 < T.homogForm ![1, 1] := hSC_def ![1, 1]
      (fun i ↦ by fin_cases i <;> norm_num)
      (fun h ↦ by have := congrFun h 0; norm_num at this)
    rw [homogForm_four_two_of_isSymmetric hSymm] at h11
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h11
    have htr := (isCopositive_four_two_trinary_iff hSymm hMem).mp hCopos
    refine ⟨ha1, he1, ?_⟩
    rcases htr with ⟨_, h0, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, _, hsub⟩
    · linarith
    · linarith
    · linarith
    · rcases hsub with h0 | hc1 | hbd1
      · exact Or.inl h0
      · rcases hb with hb' | hb' | hb' <;> rcases hd with hd' | hd' | hd'
        · exfalso; rw [ha1, he1, hc1, hb', hd'] at h11; norm_num at h11
        · exact Or.inr (Or.inr ⟨by rw [hb', hd']; simp, hc1⟩)
        · exact Or.inr (Or.inr ⟨by rw [hb', hd']; simp, hc1⟩)
        · exact Or.inr (Or.inr ⟨by rw [hb', hd']; simp, hc1⟩)
        · exact Or.inr (Or.inr ⟨by rw [hb', hd']; simp, hc1⟩)
        · exact Or.inr (Or.inr ⟨by rw [hb', hd']; simp, hc1⟩)
        · exact Or.inr (Or.inr ⟨by rw [hb', hd']; simp, hc1⟩)
        · exact Or.inr (Or.inr ⟨by rw [hb', hd']; simp, hc1⟩)
        · exact Or.inr (Or.inl ⟨hb', hd'⟩)
      · exact Or.inr (Or.inl hbd1)
  · rintro ⟨ha1, he1, hsub⟩
    rw [CubicTensor.isStrictlyCopositive_iff]
    intro x hx hne
    rw [homogForm_four_two_of_isSymmetric hSymm, ha1, he1]
    have hx0 := hx 0
    have hx1 := hx 1
    have hsum_pos : 0 < x 0 ^ 4 + x 1 ^ 4 := by
      by_cases hx0_z : x 0 = 0
      · have hx1_nz : x 1 ≠ 0 := fun h1 ↦ hne (funext fun i ↦ by fin_cases i <;> assumption)
        have hx1_p : 0 < x 1 := lt_of_le_of_ne hx1 hx1_nz.symm
        positivity
      · have hx0_p : 0 < x 0 := lt_of_le_of_ne hx0 (Ne.symm hx0_z)
        positivity
    have hmem_nn : ∀ {r : ℝ}, r ∈ ({0, 1} : Set ℝ) → 0 ≤ r := by
      rintro r (rfl | rfl) <;> norm_num
    have hb_ge : -1 ≤ T ![0, 0, 0, 1] := by rcases hb with h | h | h <;> linarith
    have hc_ge : -1 ≤ T ![0, 0, 1, 1] := by rcases hc with h | h | h <;> linarith
    have hd_ge : -1 ≤ T ![0, 1, 1, 1] := by rcases hd with h | h | h <;> linarith
    rcases hsub with ⟨hc0, hb01, hd01⟩ | ⟨hb1, hd1⟩ | ⟨hprod, hc1⟩
    · rw [hc0]
      have hb_nn := hmem_nn hb01
      have hd_nn := hmem_nn hd01
      have hmid : 0 ≤ 4 * T ![0, 0, 0, 1] * x 0 ^ 3 * x 1 +
          4 * T ![0, 1, 1, 1] * x 0 * x 1 ^ 3 := by positivity
      linarith
    · rw [hb1, hd1]
      have hid : 1 * x 0 ^ 4 + 4 * 1 * x 0 ^ 3 * x 1 + 6 * T ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 +
          4 * 1 * x 0 * x 1 ^ 3 + 1 * x 1 ^ 4 =
          (x 0 ^ 2 - x 1 ^ 2) ^ 2 + 4 * x 0 * x 1 * ((x 0 - x 1 / 2) ^ 2 + 3 * x 1 ^ 2 / 4) +
            6 * (T ![0, 0, 1, 1] + 1) * x 0 ^ 2 * x 1 ^ 2 := by ring
      rw [hid]
      have hc_term : 0 ≤ 6 * (T ![0, 0, 1, 1] + 1) * x 0 ^ 2 * x 1 ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)
      by_cases hx1_z : x 1 = 0
      · rw [hx1_z] at hsum_pos ⊢; linarith
      · have hx1_p : 0 < x 1 := lt_of_le_of_ne hx1 (Ne.symm hx1_z)
        by_cases hx0_z : x 0 = 0
        · rw [hx0_z] at hsum_pos ⊢; linarith
        · have hx0_p : 0 < x 0 := lt_of_le_of_ne hx0 (Ne.symm hx0_z)
          have hmid_pos : 0 < 4 * x 0 * x 1 * ((x 0 - x 1 / 2) ^ 2 + 3 * x 1 ^ 2 / 4) := by
            positivity
          linarith [sq_nonneg (x 0 ^ 2 - x 1 ^ 2)]
    · rw [hc1]
      have hnot_both_neg : 0 ≤ T ![0, 0, 0, 1] ∨ 0 ≤ T ![0, 1, 1, 1] := by
        rcases hb with hb' | hb' | hb' <;> rcases hd with hd' | hd' | hd' <;>
          first
          | exact Or.inl (by linarith)
          | exact Or.inr (by linarith)
          | (exfalso; rw [hb', hd'] at hprod; simp at hprod; norm_num at hprod)
      have hid : 1 * x 0 ^ 4 + 4 * T ![0, 0, 0, 1] * x 0 ^ 3 * x 1 +
          6 * 1 * x 0 ^ 2 * x 1 ^ 2 + 4 * T ![0, 1, 1, 1] * x 0 * x 1 ^ 3 + 1 * x 1 ^ 4 =
          (x 0 - x 1) ^ 4 + 4 * (T ![0, 0, 0, 1] + 1) * x 0 ^ 3 * x 1 +
            4 * (T ![0, 1, 1, 1] + 1) * x 0 * x 1 ^ 3 := by ring
      rw [hid]
      rcases hnot_both_neg with hb_nn | hd_nn
      · by_cases hxeq : x 0 = x 1
        · have hx0_p : 0 < x 0 := by
            by_contra h0; push Not at h0
            have hz : x 0 = 0 := le_antisymm h0 hx0
            exact hne (funext fun i ↦ by fin_cases i <;> [exact hz; exact hxeq.symm.trans hz])
          rw [← hxeq, sub_self]
          have hd_term : 0 ≤ 4 * (T ![0, 1, 1, 1] + 1) * x 0 * x 0 ^ 3 :=
            mul_nonneg (mul_nonneg (by linarith) hx0) (pow_nonneg hx0 3)
          have hb_term : 0 < 4 * (T ![0, 0, 0, 1] + 1) * x 0 ^ 3 * x 0 :=
            mul_pos (mul_pos (by linarith) (pow_pos hx0_p 3)) hx0_p
          have hz4 : (0 : ℝ) ^ 4 = 0 := by norm_num
          linarith
        · have hdiff_pos : 0 < (x 0 - x 1) ^ 4 :=
            Even.pow_pos (by decide) (sub_ne_zero.mpr hxeq)
          have hb_term : 0 ≤ 4 * (T ![0, 0, 0, 1] + 1) * x 0 ^ 3 * x 1 :=
            mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hx0 3)) hx1
          have hd_term : 0 ≤ 4 * (T ![0, 1, 1, 1] + 1) * x 0 * x 1 ^ 3 :=
            mul_nonneg (mul_nonneg (by linarith) hx0) (pow_nonneg hx1 3)
          linarith
      · by_cases hxeq : x 0 = x 1
        · have hx0_p : 0 < x 0 := by
            by_contra h0; push Not at h0
            have hz : x 0 = 0 := le_antisymm h0 hx0
            exact hne (funext fun i ↦ by fin_cases i <;> [exact hz; exact hxeq.symm.trans hz])
          rw [← hxeq, sub_self]
          have hd_term : 0 < 4 * (T ![0, 1, 1, 1] + 1) * x 0 * x 0 ^ 3 :=
            mul_pos (mul_pos (by linarith) hx0_p) (pow_pos hx0_p 3)
          have hb_term : 0 ≤ 4 * (T ![0, 0, 0, 1] + 1) * x 0 ^ 3 * x 0 :=
            mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hx0 3)) hx0
          have hz4 : (0 : ℝ) ^ 4 = 0 := by norm_num
          linarith
        · have hdiff_pos : 0 < (x 0 - x 1) ^ 4 :=
            Even.pow_pos (by decide) (sub_ne_zero.mpr hxeq)
          have hb_term : 0 ≤ 4 * (T ![0, 0, 0, 1] + 1) * x 0 ^ 3 * x 1 :=
            mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hx0 3)) hx1
          have hd_term : 0 ≤ 4 * (T ![0, 1, 1, 1] + 1) * x 0 * x 1 ^ 3 :=
            mul_nonneg (mul_nonneg (by linarith) hx0) (pow_nonneg hx1 3)
          linarith

/-- Exact analytic strict copositivity criterion for a symmetric 4th-order 2-dimensional tensor
`T` with unit-magnitude entries `|T idx| = 1`. -/
theorem isStrictlyCopositive_four_two_unit_iff {T : CubicTensor 4 2 ℝ} (hSymm : T.IsSymmetric)
    (hUnit : ∀ idx, |T idx| = 1) :
    T.IsStrictlyCopositive ↔
      T ![0, 0, 0, 0] = 1 ∧ T ![1, 1, 1, 1] = 1 ∧
        ((T ![0, 0, 0, 1] = 1 ∧ T ![0, 1, 1, 1] = 1) ∨
          (T ![0, 0, 0, 1] * T ![0, 1, 1, 1] = -1 ∧ T ![0, 0, 1, 1] = 1)) := by
  have hpm : ∀ idx, T idx = 1 ∨ T idx = -1 := fun idx ↦
    (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).mp (hUnit idx)
  have hMem : ∀ idx, T idx ∈ ({-1, 0, 1} : Set ℝ) := fun idx ↦ by
    rcases hpm idx with h | h <;> simp [h]
  rw [isStrictlyCopositive_four_two_trinary_iff hSymm hMem]
  have hc_ne0 : T ![0, 0, 1, 1] ≠ 0 := by rcases hpm ![0, 0, 1, 1] with h | h <;> linarith
  have hbd_ne0 : T ![0, 0, 0, 1] * T ![0, 1, 1, 1] ≠ 0 :=
    mul_ne_zero (by rcases hpm ![0, 0, 0, 1] with h | h <;> linarith)
      (by rcases hpm ![0, 1, 1, 1] with h | h <;> linarith)
  simp [hc_ne0, hbd_ne0]

/-- Discriminant sign table on trinary `(4, 2)` tensors with unit diagonal entries and
`t_{0001} = t_{0111} = 1`: `quarticBinaryDiscriminant` vanishes at `t_{0011} = 1` and is strictly
negative at `t_{0011} ∈ {-1, 0}`. -/
theorem quarticBinaryDiscriminant_unit_diag_sign_cases :
    quarticBinaryDiscriminant (mkSymmFourTwo 1 1 1 1 1) = 0 ∧
      quarticBinaryDiscriminant (mkSymmFourTwo 1 1 0 1 1) < 0 ∧
      quarticBinaryDiscriminant (mkSymmFourTwo 1 1 (-1) 1 1) < 0 := by
  refine ⟨by simp; norm_num, by simp; norm_num, by simp; norm_num⟩

end Papers.arxiv_2411_07596
