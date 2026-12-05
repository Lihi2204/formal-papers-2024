module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Li, Yisheng Song, "Strict Copositivity
   for a Class of 3rd Order Symmetric Tensors", arXiv:2410.08750,
   https://arxiv.org/abs/2410.08750. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08750.Preliminaries

/-!
# Strict Copositivity of Third-Order Three-Dimensional Symmetric Tensors in $\{-1, 0, 1\}$

Lean 4 formalization of Theorems 3.1, 3.2, 3.3 and Corollary 3.4 of Min Li and Yisheng Song,
"Strict Copositivity for a Class of 3rd Order Symmetric Tensors" (`arXiv:2410.08750`).

## Main declarations

* `Papers.arxiv_2410_08750.thm31`: analytic necessary and sufficient strict copositivity
  condition when `A ![r, s, s] = A ![r, t, t] = -A ![0, 1, 2] = 1` and entries lie in
  `{-1, 0, 1}`.
* `Papers.arxiv_2410_08750.thm32`: analytic necessary and sufficient strict copositivity
  condition when `A ![r, s, s] = A ![r, t, t] = 1`, `A ![0, 1, 2] = 0`, and entries lie in
  `{-1, 0, 1}`.
* `Papers.arxiv_2410_08750.thm33`: analytic necessary and sufficient strict copositivity
  condition when `∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ A ![i, j, j] = 1 ∧ A ![i, k, k] = 1 ∧
  A ![0, 1, 2] = 1` and entries lie in `{-1, 0, 1}`.
* `Papers.arxiv_2410_08750.cor34`: strict copositivity criterion when entries lie in `{-1, 1}`
  and `A ![r, s, s] = A ![r, t, t] = 1`.

## Source correspondence

* `main.tex`:
  - Theorem 3.1 (`\label{thm:31}`, L139–146) -> `thm31`
  - Theorem 3.2 (`\label{thm:32}`, L253–255) -> `thm32`
  - Theorem 3.3 (`\label{thm:33}`, L283–285) -> `thm33`
  - Corollary 3.4 (`\label{cor:34}`, L300–305) -> `cor34`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_08750

section Helpers

private lemma entry_cases_three {x : ℝ} (hx : x ∈ ({-1, 0, 1} : Set ℝ)) :
    x = -1 ∨ x = 0 ∨ x = 1 := by
  simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hx

private lemma entry_cases_pm_one {x : ℝ} (hx : |x| = 1) : x = -1 ∨ x = 1 :=
  abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.mp hx |>.symm

private lemma split_matrix_tensor_eq {A : CubicTensor 3 3 ℝ} (hA : A.IsSymmetric)
    (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM_eq : M = Matrix.of (fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => A ![0, 0, 0] | 0, 1 => 3 / 2 * A ![0, 0, 1] | 0, 2 => 3 / 2 * A ![0, 0, 2]
      | 1, 0 => 3 / 2 * A ![0, 0, 1] | 1, 1 => 3 * A ![0, 1, 1] | 1, 2 => 3 * A ![0, 1, 2]
      | 2, 0 => 3 / 2 * A ![0, 0, 2] | 2, 1 => 3 * A ![0, 1, 2] | 2, 2 => 3 * A ![0, 2, 2]))
    (A' : CubicTensor 3 2 ℝ)
    (hA'_eq : A' = subtensorTwo A 1 2)
    (x : Fin 3 → ℝ) :
    A.homogForm x = x 0 * dotProduct x (M.mulVec x) + A'.homogForm ![x 1, x 2] := by
  have hA'sym : A'.IsSymmetric := hA'_eq ▸ isSymmetric_subtensorTwo hA 1 2
  have ha0 : A' ![0, 0, 0] = A ![1, 1, 1] := by
    rw [hA'_eq]; simp [subtensorTwo_apply, show (fun k : Fin 3 ↦
      if (![(0 : Fin 2), 0, 0] k) = 0 then (1 : Fin 3) else 2) = ![1, 1, 1] from
      funext fun k ↦ by fin_cases k <;> rfl]
  have ha1 : A' ![0, 0, 1] = A ![1, 1, 2] := by
    rw [hA'_eq]; simp [subtensorTwo_apply, show (fun k : Fin 3 ↦
      if (![(0 : Fin 2), 0, 1] k) = 0 then (1 : Fin 3) else 2) = ![1, 1, 2] from
      funext fun k ↦ by fin_cases k <;> rfl]
  have ha2 : A' ![0, 1, 1] = A ![1, 2, 2] := by
    rw [hA'_eq]; simp [subtensorTwo_apply, show (fun k : Fin 3 ↦
      if (![(0 : Fin 2), 1, 1] k) = 0 then (1 : Fin 3) else 2) = ![1, 2, 2] from
      funext fun k ↦ by fin_cases k <;> rfl]
  have ha3 : A' ![1, 1, 1] = A ![2, 2, 2] := by
    rw [hA'_eq]; simp [subtensorTwo_apply, show (fun k : Fin 3 ↦
      if (![(1 : Fin 2), 1, 1] k) = 0 then (1 : Fin 3) else 2) = ![2, 2, 2] from
      funext fun k ↦ by fin_cases k <;> rfl]
  rw [CubicTensor.homogForm_three_three_eq hA x,
    CubicTensor.homogForm_three_two_eq hA'sym ![x 1, x 2], ha0, ha1, ha2, ha3, hM_eq]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma strict_copos_of_matrix_and_subtensor {A : CubicTensor 3 3 ℝ} (hA : A.IsSymmetric)
    (ha111 : A ![0, 0, 0] = 1) (ha222 : A ![1, 1, 1] = 1) (ha333 : A ![2, 2, 2] = 1)
    (ha223_233 : 0 ≤ A ![1, 1, 2] + A ![1, 2, 2])
    (hvals : ∀ idx : Fin 3 → Fin 3, A idx ∈ ({-1, 0, 1} : Set ℝ))
    (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM_eq : M = Matrix.of (fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => A ![0, 0, 0] | 0, 1 => 3 / 2 * A ![0, 0, 1] | 0, 2 => 3 / 2 * A ![0, 0, 2]
      | 1, 0 => 3 / 2 * A ![0, 0, 1] | 1, 1 => 3 * A ![0, 1, 1] | 1, 2 => 3 * A ![0, 1, 2]
      | 2, 0 => 3 / 2 * A ![0, 0, 2] | 2, 1 => 3 * A ![0, 1, 2] | 2, 2 => 3 * A ![0, 2, 2]))
    (hM_copos : M.IsCopositive) :
    A.IsStrictlyCopositive := by
  intro x hx0 hx
  have hsplit := split_matrix_tensor_eq hA M hM_eq (subtensorTwo A 1 2) rfl x
  rw [hsplit]
  have hsub_cop : (subtensorTwo A 1 2).IsStrictlyCopositive := by
    rw [lem23 (isSymmetric_subtensorTwo hA 1 2)
      (fun idx ↦ by simpa [subtensorTwo_apply] using hvals _)]
    have h000 : subtensorTwo A 1 2 ![0, 0, 0] = A ![1, 1, 1] := by
      simpa [subtensorTwo_apply] using congrArg A (funext fun k ↦ by fin_cases k <;> rfl)
    have h111 : subtensorTwo A 1 2 ![1, 1, 1] = A ![2, 2, 2] := by
      simpa [subtensorTwo_apply] using congrArg A (funext fun k ↦ by fin_cases k <;> rfl)
    have h001 : subtensorTwo A 1 2 ![0, 0, 1] = A ![1, 1, 2] := by
      simpa [subtensorTwo_apply] using congrArg A (funext fun k ↦ by fin_cases k <;> rfl)
    have h011 : subtensorTwo A 1 2 ![0, 1, 1] = A ![1, 2, 2] := by
      simpa [subtensorTwo_apply] using congrArg A (funext fun k ↦ by fin_cases k <;> rfl)
    exact ⟨h000 ▸ ha222, h111 ▸ ha333, by linarith⟩
  have hM_nn : 0 ≤ x 0 * dotProduct x (M.mulVec x) := mul_nonneg (hx0 0) (hM_copos x hx0)
  by_cases hx12 : (![x 1, x 2] : Fin 2 → ℝ) = 0
  · have hx1 : x 1 = 0 := congrFun hx12 0
    have hx2 : x 2 = 0 := congrFun hx12 1
    have hx0_ne : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> simp [h0, hx1, hx2])
    have hx0_pos : 0 < x 0 := lt_of_le_of_ne (hx0 0) hx0_ne.symm
    have hform : A.homogForm x = x 0 ^ 3 := by
      rw [CubicTensor.homogForm_three_three_eq hA x, ha111, hx1, hx2]
      ring
    rw [← hsplit, hform]
    exact pow_pos hx0_pos 3
  · have hsub_pos : 0 < (subtensorTwo A 1 2).homogForm ![x 1, x 2] :=
      hsub_cop ![x 1, x 2] (fun i ↦ by fin_cases i <;> simp [hx0 1, hx0 2]) hx12
    linarith

private lemma matrix_copos_of_canonical_params {A : CubicTensor 3 3 ℝ} (hA : A.IsSymmetric)
    (hvals : ∀ idx : Fin 3 → Fin 3, A idx ∈ ({-1, 0, 1} : Set ℝ))
    (ha111 : A ![0, 0, 0] = 1) (ha222 : A ![1, 1, 1] = 1) (ha333 : A ![2, 2, 2] = 1)
    (h122 : A ![0, 1, 1] = 1) (h133 : A ![0, 2, 2] = 1)
    (ha223_233 : 0 ≤ A ![1, 1, 2] + A ![1, 2, 2])
    (hγ_nonneg : 0 ≤ A ![0, 1, 2] + 1)
    (hδ_cond : 0 ≤ 3 / 2 * Real.sqrt 3 * (A ![0, 0, 1] + A ![0, 0, 2]) +
      3 * (A ![0, 1, 2] + 1) +
      Real.sqrt (2 * (3 / 2 * A ![0, 0, 1] + Real.sqrt 3) *
        (3 / 2 * A ![0, 0, 2] + Real.sqrt 3) * (3 * (A ![0, 1, 2] + 1)))) :
    A.IsStrictlyCopositive := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun i j : Fin 3 ↦ match i, j with
    | 0, 0 => A ![0, 0, 0] | 0, 1 => 3 / 2 * A ![0, 0, 1] | 0, 2 => 3 / 2 * A ![0, 0, 2]
    | 1, 0 => 3 / 2 * A ![0, 0, 1] | 1, 1 => 3 * A ![0, 1, 1] | 1, 2 => 3 * A ![0, 1, 2]
    | 2, 0 => 3 / 2 * A ![0, 0, 2] | 2, 1 => 3 * A ![0, 1, 2] | 2, 2 => 3 * A ![0, 2, 2])
  have hMsym : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hM_cop : M.IsCopositive := by
    have hiff := lem24_nonStrict hMsym
    dsimp only at hiff
    rw [hiff]
    have hm0 : M 0 0 = 1 := by simp [M, ha111]
    have hm1 : M 1 1 = 3 := by simp [M, h122]
    have hm2 : M 2 2 = 3 := by simp [M, h133]
    have hm01 : M 0 1 = 3 / 2 * A ![0, 0, 1] := rfl
    have hm02 : M 0 2 = 3 / 2 * A ![0, 0, 2] := rfl
    have hm12 : M 1 2 = 3 * A ![0, 1, 2] := rfl
    have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hlt_sqrt3 : (3 / 2 : ℝ) < Real.sqrt 3 := by nlinarith
    have hb_mem := entry_cases_three (hvals ![0, 0, 1])
    have hc_mem := entry_cases_three (hvals ![0, 0, 2])
    have hb_ge : -1 ≤ A ![0, 0, 1] := by rcases hb_mem with h | h | h <;> linarith
    have hc_ge : -1 ≤ A ![0, 0, 2] := by rcases hc_mem with h | h | h <;> linarith
    have h13 : Real.sqrt (1 * 3) = Real.sqrt 3 := by simp
    have h33 : Real.sqrt (3 * 3) = 3 := by
      rw [show (3 * 3 : ℝ) = 3 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
    have h133_sq : Real.sqrt (1 * 3 * 3) = 3 := by
      rw [show (1 * 3 * 3 : ℝ) = 3 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
    rw [hm0, hm1, hm2, hm01, hm02, hm12]
    refine ⟨by norm_num, by norm_num, by norm_num, by rw [h13]; nlinarith,
      by rw [h13]; nlinarith, by rw [h33]; nlinarith, ?_⟩
    rw [h13, h33, h133_sq]
    have hring1 : 3 / 2 * A ![0, 0, 1] * Real.sqrt 3 + 3 / 2 * A ![0, 0, 2] * Real.sqrt 3 +
        3 * A ![0, 1, 2] * Real.sqrt 1 + 3 =
        3 / 2 * Real.sqrt 3 * (A ![0, 0, 1] + A ![0, 0, 2]) + 3 * (A ![0, 1, 2] + 1) := by
      simp [Real.sqrt_one]; ring
    have hring2 : 2 * (3 / 2 * A ![0, 0, 1] + Real.sqrt 3) * (3 / 2 * A ![0, 0, 2] + Real.sqrt 3) *
        (3 * A ![0, 1, 2] + 3) =
        2 * (3 / 2 * A ![0, 0, 1] + Real.sqrt 3) * (3 / 2 * A ![0, 0, 2] + Real.sqrt 3) *
          (3 * (A ![0, 1, 2] + 1)) := by ring
    rw [hring1, hring2]
    exact hδ_cond
  exact strict_copos_of_matrix_and_subtensor hA ha111 ha222 ha333 ha223_233 hvals M rfl hM_cop

private lemma strictlyCopos_case2_identity {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hne : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) :
    0 < u ^ 3 + v ^ 3 + w ^ 3 + 3 * u * v ^ 2 - 3 * u ^ 2 * w + 3 * u * w ^ 2 +
      3 * v ^ 2 * w + 3 * v * w ^ 2 - 6 * u * v * w := by
  have hid : 2704 * (u ^ 3 + v ^ 3 + w ^ 3 + 3 * u * v ^ 2 - 3 * u ^ 2 * w + 3 * u * w ^ 2 +
      3 * v ^ 2 * w + 3 * v * w ^ 2 - 6 * u * v * w) =
      (13 * u - 16 * (v + w)) ^ 2 * (13 * u + 8 * (v + w)) +
        656 * (v + w) ^ 3 + 507 * u * (u + 4 * v - 4 * w) ^ 2 := by ring
  have hs : 0 ≤ v + w := add_nonneg hv hw
  have hlin : 0 ≤ 13 * u + 8 * (v + w) := by linarith
  have ht1 : 0 ≤ (13 * u - 16 * (v + w)) ^ 2 * (13 * u + 8 * (v + w)) :=
    mul_nonneg (sq_nonneg _) hlin
  have ht2 : 0 ≤ 656 * (v + w) ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hs 3)
  have ht3 : 0 ≤ 507 * u * (u + 4 * v - 4 * w) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hu) (sq_nonneg _)
  have hge0 : 0 ≤ 2704 * (u ^ 3 + v ^ 3 + w ^ 3 + 3 * u * v ^ 2 - 3 * u ^ 2 * w + 3 * u * w ^ 2 +
      3 * v ^ 2 * w + 3 * v * w ^ 2 - 6 * u * v * w) := by rw [hid]; linarith
  refine pos_of_mul_pos_right (lt_of_le_of_ne hge0 (fun heq ↦ ?_)) (by norm_num : (0 : ℝ) ≤ 2704)
  have hsum0 := heq.symm
  rw [hid] at hsum0
  have hs_pow0 : (v + w) ^ 3 = 0 := by linarith
  have hs0 : v + w = 0 := pow_eq_zero_iff (by norm_num) |>.mp hs_pow0
  have hv0 : v = 0 := by linarith
  have hw0 : w = 0 := by linarith
  have ht1_0 : (13 * u - 16 * (v + w)) ^ 2 * (13 * u + 8 * (v + w)) = 0 := by linarith
  rw [hs0, mul_zero, sub_zero, mul_zero, add_zero] at ht1_0
  have hu3 : u ^ 3 = 0 := by
    nlinarith [sq_nonneg u, show (13 * u) ^ 2 * (13 * u) = 2197 * u ^ 3 by ring]
  have hu0 : u = 0 := (pow_eq_zero_iff (by norm_num)).mp hu3
  rcases hne with h | h | h <;> contradiction

private lemma thm31_canonical {A : CubicTensor 3 3 ℝ} (hA : A.IsSymmetric)
    (hvals : ∀ idx : Fin 3 → Fin 3, A idx ∈ ({-1, 0, 1} : Set ℝ))
    (h122 : A ![0, 1, 1] = 1) (h133 : A ![0, 2, 2] = 1) (h123 : -A ![0, 1, 2] = 1) :
    A.IsStrictlyCopositive ↔
      ((∀ i : Fin 3, A ![i, i, i] = 1) ∧
        ∀ i j : Fin 3, i ≠ j → 0 ≤ A ![i, i, j] + A ![i, j, j]) ∧
      ((0 ≤ A ![0, 0, 1] + A ![0, 0, 2]) ∨
        (A ![1, 2, 2] = 1 ∧ A ![1, 1, 2] = 1 ∧
          ((A ![0, 0, 1] = 0 ∧ A ![0, 0, 2] = -1) ∨
            (A ![0, 0, 1] = -1 ∧ A ![0, 0, 2] = 0)))) := by
  have ha123 : A ![0, 1, 2] = -1 := by linarith
  constructor
  · intro hcop
    have h2d := diag_and_pair_of_strictlyCopositive hA hvals hcop
    refine ⟨h2d, ?_⟩
    have ha111 := h2d.1 0
    have ha222 := h2d.1 1
    have ha333 := h2d.1 2
    have ha223_233 := h2d.2 1 2 (by decide)
    have h112_mem := entry_cases_three (hvals ![0, 0, 1])
    have h113_mem := entry_cases_three (hvals ![0, 0, 2])
    have h223_mem := entry_cases_three (hvals ![1, 1, 2])
    have h233_mem := entry_cases_three (hvals ![1, 2, 2])
    by_contra hbad
    have hsum_neg : A ![0, 0, 1] + A ![0, 0, 2] < 0 := by
      by_contra hge; exact hbad (Or.inl (not_lt.mp hge))
    have eval_211 : A.homogForm ![2, 1, 1] = 3 * (A ![1, 1, 2] + A ![1, 2, 2]) +
        12 * (A ![0, 0, 1] + A ![0, 0, 2]) + 10 := by
      rw [CubicTensor.homogForm_three_three_eq hA, ha111, ha222, ha333, h122, h133, ha123]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; ring
    have eval_3_1_32 : A.homogForm ![3, 1, 3 / 2] =
        33.625 + 27 * A ![0, 0, 1] + 40.5 * A ![0, 0, 2] +
          4.5 * A ![1, 1, 2] + 6.75 * A ![1, 2, 2] := by
      rw [CubicTensor.homogForm_three_three_eq hA, ha111, ha222, ha333, h122, h133, ha123]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; ring
    have eval_3_32_1 : A.homogForm ![3, 3 / 2, 1] =
        33.625 + 40.5 * A ![0, 0, 1] + 27 * A ![0, 0, 2] +
          6.75 * A ![1, 1, 2] + 4.5 * A ![1, 2, 2] := by
      rw [CubicTensor.homogForm_three_three_eq hA, ha111, ha222, ha333, h122, h133, ha123]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; ring
    rcases h112_mem with hb | hb | hb <;> rcases h113_mem with hc | hc | hc
    · have hpos := hcop ![2, 1, 1] (fun i ↦ by fin_cases i <;> norm_num) (fun e ↦ by
        have h0 := congrFun e 0; norm_num at h0)
      rw [eval_211, hb, hc] at hpos
      rcases h223_mem with h223 | h223 | h223 <;> rcases h233_mem with h233 | h233 | h233 <;>
        linarith
    · rcases h223_mem with h223 | h223 | h223 <;> rcases h233_mem with h233 | h233 | h233
      · linarith
      · linarith
      · have hpos := hcop ![2, 1, 1] (fun i ↦ by fin_cases i <;> norm_num) (fun e ↦ by
          have h0 := congrFun e 0; norm_num at h0)
        rw [eval_211, hb, hc, h223, h233] at hpos; norm_num at hpos
      · linarith
      · have hpos := hcop ![3, 3 / 2, 1] (fun i ↦ by fin_cases i <;> norm_num) (fun e ↦ by
          have h0 := congrFun e 0; norm_num at h0)
        rw [eval_3_32_1, hb, hc, h223, h233] at hpos; norm_num at hpos
      · have hpos := hcop ![3, 3 / 2, 1] (fun i ↦ by fin_cases i <;> norm_num) (fun e ↦ by
          have h0 := congrFun e 0; norm_num at h0)
        rw [eval_3_32_1, hb, hc, h223, h233] at hpos; norm_num at hpos
      · have hpos := hcop ![2, 1, 1] (fun i ↦ by fin_cases i <;> norm_num) (fun e ↦ by
          have h0 := congrFun e 0; norm_num at h0)
        rw [eval_211, hb, hc, h223, h233] at hpos; norm_num at hpos
      · have hpos := hcop ![3, 3 / 2, 1] (fun i ↦ by fin_cases i <;> norm_num) (fun e ↦ by
          have h0 := congrFun e 0; norm_num at h0)
        rw [eval_3_32_1, hb, hc, h223, h233] at hpos; norm_num at hpos
      · exact hbad (Or.inr ⟨h233, h223, Or.inr ⟨hb, hc⟩⟩)
    · linarith
    · rcases h223_mem with h223 | h223 | h223 <;> rcases h233_mem with h233 | h233 | h233
      · linarith
      · linarith
      · have hpos := hcop ![2, 1, 1] (fun i ↦ by fin_cases i <;> norm_num) (fun e ↦ by
          have h0 := congrFun e 0; norm_num at h0)
        rw [eval_211, hb, hc, h223, h233] at hpos; norm_num at hpos
      · linarith
      · have hpos := hcop ![3, 1, 3 / 2] (fun i ↦ by fin_cases i <;> norm_num) (fun e ↦ by
          have h0 := congrFun e 0; norm_num at h0)
        rw [eval_3_1_32, hb, hc, h223, h233] at hpos; norm_num at hpos
      · have hpos := hcop ![3, 1, 3 / 2] (fun i ↦ by fin_cases i <;> norm_num) (fun e ↦ by
          have h0 := congrFun e 0; norm_num at h0)
        rw [eval_3_1_32, hb, hc, h223, h233] at hpos; norm_num at hpos
      · have hpos := hcop ![2, 1, 1] (fun i ↦ by fin_cases i <;> norm_num) (fun e ↦ by
          have h0 := congrFun e 0; norm_num at h0)
        rw [eval_211, hb, hc, h223, h233] at hpos; norm_num at hpos
      · have hpos := hcop ![3, 1, 3 / 2] (fun i ↦ by fin_cases i <;> norm_num) (fun e ↦ by
          have h0 := congrFun e 0; norm_num at h0)
        rw [eval_3_1_32, hb, hc, h223, h233] at hpos; norm_num at hpos
      · exact hbad (Or.inr ⟨h233, h223, Or.inl ⟨hb, hc⟩⟩)
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
  · rintro ⟨⟨hdiag, hpair⟩, hrem⟩
    have ha111 := hdiag 0
    have ha222 := hdiag 1
    have ha333 := hdiag 2
    have ha223_233 := hpair 1 2 (by decide)
    rcases hrem with hsum | ⟨h233, h223, ⟨hb0, hc_neg⟩ | ⟨hb_neg, hc0⟩⟩
    · refine matrix_copos_of_canonical_params hA hvals ha111 ha222 ha333 h122 h133 ha223_233
        (by linarith) ?_
      rw [ha123, show (-1 : ℝ) + 1 = 0 by ring, mul_zero, mul_zero, Real.sqrt_zero, add_zero,
        add_zero]
      have hsqrt3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
      nlinarith [mul_nonneg hsum hsqrt3]
    · intro x hx0 hx
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
        by_contra hno; push Not at hno
        exact hx (funext fun i ↦ by fin_cases i <;> simp [hno])
      have hform : A.homogForm x =
          x 0 ^ 3 + x 1 ^ 3 + x 2 ^ 3 + 3 * x 0 * x 1 ^ 2 - 3 * x 0 ^ 2 * x 2 +
            3 * x 0 * x 2 ^ 2 + 3 * x 1 ^ 2 * x 2 + 3 * x 1 * x 2 ^ 2 - 6 * x 0 * x 1 * x 2 := by
        rw [CubicTensor.homogForm_three_three_eq hA x, ha111, ha222, ha333, hb0, hc_neg, h122,
          h133, h223, h233, ha123]
        ring
      rw [hform]
      exact strictlyCopos_case2_identity (hx0 0) (hx0 1) (hx0 2) hne
    · intro x hx0 hx
      have hne : x 0 ≠ 0 ∨ x 2 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra hno; push Not at hno
        exact hx (funext fun i ↦ by fin_cases i <;> simp [hno])
      have hform : A.homogForm x =
          x 0 ^ 3 + x 2 ^ 3 + x 1 ^ 3 + 3 * x 0 * x 2 ^ 2 - 3 * x 0 ^ 2 * x 1 +
            3 * x 0 * x 1 ^ 2 + 3 * x 2 ^ 2 * x 1 + 3 * x 2 * x 1 ^ 2 - 6 * x 0 * x 2 * x 1 := by
        rw [CubicTensor.homogForm_three_three_eq hA x, ha111, ha222, ha333, hb_neg, hc0, h122,
          h133, h223, h233, ha123]
        ring
      rw [hform]
      exact strictlyCopos_case2_identity (hx0 0) (hx0 2) (hx0 1) hne

private lemma thm32_canonical {A : CubicTensor 3 3 ℝ} (hA : A.IsSymmetric)
    (hvals : ∀ idx : Fin 3 → Fin 3, A idx ∈ ({-1, 0, 1} : Set ℝ))
    (h122 : A ![0, 1, 1] = 1) (h133 : A ![0, 2, 2] = 1) (h123 : A ![0, 1, 2] = 0) :
    A.IsStrictlyCopositive ↔
      ((∀ i : Fin 3, A ![i, i, i] = 1) ∧
        ∀ i j : Fin 3, i ≠ j → 0 ≤ A ![i, i, j] + A ![i, j, j]) ∧
      -1 ≤ A ![0, 0, 1] + A ![0, 0, 2] := by
  constructor
  · intro hcop
    have h2d := diag_and_pair_of_strictlyCopositive hA hvals hcop
    refine ⟨h2d, ?_⟩
    have ha111 := h2d.1 0
    have ha222 := h2d.1 1
    have ha333 := h2d.1 2
    have h112_mem := entry_cases_three (hvals ![0, 0, 1])
    have h113_mem := entry_cases_three (hvals ![0, 0, 2])
    by_contra hneg
    push Not at hneg
    have hb : A ![0, 0, 1] = -1 := by
      rcases h112_mem with h | h | h <;> rcases h113_mem with h' | h' | h' <;> linarith
    have hc : A ![0, 0, 2] = -1 := by
      rcases h112_mem with h | h | h <;> rcases h113_mem with h' | h' | h' <;> linarith
    have hpos := hcop ![3, 1, 1] (fun i ↦ by fin_cases i <;> norm_num) (fun e ↦ by
      have h0 := congrFun e 0; norm_num at h0)
    have h223_mem := entry_cases_three (hvals ![1, 1, 2])
    have h233_mem := entry_cases_three (hvals ![1, 2, 2])
    have h223_le : A ![1, 1, 2] ≤ 1 := by rcases h223_mem with h | h | h <;> linarith
    have h233_le : A ![1, 2, 2] ≤ 1 := by rcases h233_mem with h | h | h <;> linarith
    have hx0' : (![(3 : ℝ), 1, 1] : Fin 3 → ℝ) 0 = 3 := rfl
    have hx1' : (![(3 : ℝ), 1, 1] : Fin 3 → ℝ) 1 = 1 := rfl
    have hx2' : (![(3 : ℝ), 1, 1] : Fin 3 → ℝ) 2 = 1 := rfl
    rw [CubicTensor.homogForm_three_three_eq hA, ha111, ha222, ha333, hb, hc, h122, h133, h123,
      hx0', hx1', hx2'] at hpos
    linarith
  · rintro ⟨⟨hdiag, hpair⟩, hsum⟩
    refine matrix_copos_of_canonical_params hA hvals (hdiag 0) (hdiag 1) (hdiag 2) h122 h133
      (hpair 1 2 (by decide)) (by linarith) ?_
    rw [h123, zero_add]
    have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrt3_lt_2 : Real.sqrt 3 < 2 := by nlinarith
    have hsqrt_nonneg : 0 ≤ Real.sqrt (2 * (3 / 2 * A ![0, 0, 1] + Real.sqrt 3) *
        (3 / 2 * A ![0, 0, 2] + Real.sqrt 3) * (3 * 1)) := Real.sqrt_nonneg _
    nlinarith

private lemma thm33_canonical {A : CubicTensor 3 3 ℝ} (hA : A.IsSymmetric)
    (hvals : ∀ idx : Fin 3 → Fin 3, A idx ∈ ({-1, 0, 1} : Set ℝ))
    (h122 : A ![0, 1, 1] = 1) (h133 : A ![0, 2, 2] = 1) (h123 : A ![0, 1, 2] = 1) :
    A.IsStrictlyCopositive ↔
      (∀ i : Fin 3, A ![i, i, i] = 1) ∧
        ∀ i j : Fin 3, i ≠ j → 0 ≤ A ![i, i, j] + A ![i, j, j] := by
  constructor
  · exact diag_and_pair_of_strictlyCopositive hA hvals
  · rintro ⟨hdiag, hpair⟩
    refine matrix_copos_of_canonical_params hA hvals (hdiag 0) (hdiag 1) (hdiag 2) h122 h133
      (hpair 1 2 (by decide)) (by linarith) ?_
    rw [h123]
    have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hlt_sqrt3 : (3 / 2 : ℝ) < Real.sqrt 3 := by nlinarith
    have hb_ge : -1 ≤ A ![0, 0, 1] := by
      rcases entry_cases_three (hvals ![0, 0, 1]) with h | h | h <;> linarith
    have hc_ge : -1 ≤ A ![0, 0, 2] := by
      rcases entry_cases_three (hvals ![0, 0, 2]) with h | h | h <;> linarith
    have hsum_ge : -2 ≤ A ![0, 0, 1] + A ![0, 0, 2] := by linarith
    have hprod_ge : 12 * (Real.sqrt 3 - 3 / 2) ^ 2 ≤
        2 * (3 / 2 * A ![0, 0, 1] + Real.sqrt 3) * (3 / 2 * A ![0, 0, 2] + Real.sqrt 3) *
          (3 * (1 + 1)) := by
      have hα_ge : Real.sqrt 3 - 3 / 2 ≤ 3 / 2 * A ![0, 0, 1] + Real.sqrt 3 := by linarith
      have hβ_ge : Real.sqrt 3 - 3 / 2 ≤ 3 / 2 * A ![0, 0, 2] + Real.sqrt 3 := by linarith
      nlinarith
    have hsqrt_ge : 2 * Real.sqrt 3 * (Real.sqrt 3 - 3 / 2) ≤
        Real.sqrt (2 * (3 / 2 * A ![0, 0, 1] + Real.sqrt 3) *
          (3 / 2 * A ![0, 0, 2] + Real.sqrt 3) * (3 * (1 + 1))) := by
      have h12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
        rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
      have hsq : (Real.sqrt 12 * (Real.sqrt 3 - 3 / 2)) ^ 2 = 12 * (Real.sqrt 3 - 3 / 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have hle := Real.sqrt_le_sqrt hprod_ge
      rw [← hsq, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (by linarith))] at hle
      rwa [h12] at hle
    nlinarith [show 0 ≤ 3 / 2 * Real.sqrt 3 * (A ![0, 0, 1] + A ![0, 0, 2] + 2) by
      nlinarith]

private lemma perm_diag_and_pair_iff {A : CubicTensor 3 3 ℝ} (σ : Equiv.Perm (Fin 3)) :
    ((∀ i : Fin 3, permTensor A σ ![i, i, i] = 1) ∧
      ∀ i j : Fin 3, i ≠ j → 0 ≤ permTensor A σ ![i, i, j] + permTensor A σ ![i, j, j]) ↔
    ((∀ i : Fin 3, A ![i, i, i] = 1) ∧
      ∀ i j : Fin 3, i ≠ j → 0 ≤ A ![i, i, j] + A ![i, j, j]) := by
  have heq1 (i : Fin 3) : permTensor A σ ![i, i, i] = A ![σ i, σ i, σ i] := by
    simp [permTensor_apply, show σ ∘ (![i, i, i] : Fin 3 → Fin 3) = ![σ i, σ i, σ i] from
      funext fun k ↦ by fin_cases k <;> rfl]
  have heq2 (i j : Fin 3) : permTensor A σ ![i, i, j] = A ![σ i, σ i, σ j] := by
    simp [permTensor_apply, show σ ∘ (![i, i, j] : Fin 3 → Fin 3) = ![σ i, σ i, σ j] from
      funext fun k ↦ by fin_cases k <;> rfl]
  have heq3 (i j : Fin 3) : permTensor A σ ![i, j, j] = A ![σ i, σ j, σ j] := by
    simp [permTensor_apply, show σ ∘ (![i, j, j] : Fin 3 → Fin 3) = ![σ i, σ j, σ j] from
      funext fun k ↦ by fin_cases k <;> rfl]
  constructor
  · rintro ⟨hd, hp⟩
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have h := hd (σ.symm i)
      rw [heq1, Equiv.apply_symm_apply] at h; exact h
    · have h := hp (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)
      rw [heq2, heq3, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h; exact h
  · rintro ⟨hd, hp⟩
    exact ⟨fun i ↦ by rw [heq1]; exact hd (σ i), fun i j hij ↦ by
      rw [heq2, heq3]; exact hp (σ i) (σ j) (σ.injective.ne hij)⟩

private lemma perm_canonical_reduction {A : CubicTensor 3 3 ℝ} (hA : A.IsSymmetric)
    (hvals : ∀ idx : Fin 3 → Fin 3, A idx ∈ ({-1, 0, 1} : Set ℝ))
    {r s t : Fin 3} (hrs : r ≠ s) (hst : s ≠ t) (hrt : r ≠ t)
    (hrss : A ![r, s, s] = 1) (hrtt : A ![r, t, t] = 1)
    {P : CubicTensor 3 3 ℝ → Prop} {Pt : Prop}
    (hcanon : ∀ B : CubicTensor 3 3 ℝ, B.IsSymmetric →
      (∀ idx : Fin 3 → Fin 3, B idx ∈ ({-1, 0, 1} : Set ℝ)) →
      B ![0, 1, 1] = 1 → B ![0, 2, 2] = 1 → B ![0, 1, 2] = A ![0, 1, 2] →
      (B.IsStrictlyCopositive ↔
        ((∀ i : Fin 3, B ![i, i, i] = 1) ∧
          ∀ i j : Fin 3, i ≠ j → 0 ≤ B ![i, i, j] + B ![i, j, j]) ∧ P B))
    (hP : ∀ σ : Equiv.Perm (Fin 3), σ 0 = r → σ 1 = s → σ 2 = t →
      (P (permTensor A σ) ↔ Pt)) :
    A.IsStrictlyCopositive ↔
      ((∀ i : Fin 3, A ![i, i, i] = 1) ∧
        ∀ i j : Fin 3, i ≠ j → 0 ≤ A ![i, i, j] + A ![i, j, j]) ∧ Pt := by
  obtain ⟨σ, h0, h1, h2⟩ := exists_perm_fin3_eq r s t hrs hst hrt
  set B := permTensor A σ
  have hB : B.IsSymmetric := isSymmetric_permTensor hA σ
  have hBvals : ∀ idx, B idx ∈ ({-1, 0, 1} : Set ℝ) := fun idx ↦ by
    simpa [B, permTensor_apply] using hvals (σ ∘ idx)
  have hB122 : B ![0, 1, 1] = 1 := by
    simpa [B, permTensor_apply, show σ ∘ (![0, 1, 1] : Fin 3 → Fin 3) = ![r, s, s] from
      funext fun k ↦ by fin_cases k <;> simp [h0, h1]] using hrss
  have hB133 : B ![0, 2, 2] = 1 := by
    simpa [B, permTensor_apply, show σ ∘ (![0, 2, 2] : Fin 3 → Fin 3) = ![r, t, t] from
      funext fun k ↦ by fin_cases k <;> simp [h0, h2]] using hrtt
  have hB123 : B ![0, 1, 2] = A ![0, 1, 2] := permTensor_012_eq hA σ
  have hBiff := hcanon B hB hBvals hB122 hB133 hB123
  rw [← strictlyCopositive_permTensor A σ, hBiff, perm_diag_and_pair_iff σ, hP σ h0 h1 h2]

end Helpers

/-! ### Theorems 3.1, 3.2, 3.3, and Corollary 3.4 -/

/-- Theorem 3.1: for a symmetric tensor `A : CubicTensor 3 3 ℝ` with entries in `{-1, 0, 1}` and
distinct indices `r, s, t : Fin 3` satisfying `A ![r, s, s] = 1`, `A ![r, t, t] = 1`, and
`-A ![0, 1, 2] = 1`, `A` is strictly copositive iff all diagonal entries equal `1`,
`0 ≤ A ![i, i, j] + A ![i, j, j]` for `i ≠ j`, and either `0 ≤ A ![r, r, s] + A ![r, r, t]` or
`A ![s, t, t] = 1 ∧ A ![s, s, t] = 1` with `(A ![r, r, s], A ![r, r, t]) ∈ {(0, -1), (-1, 0)}`. -/
theorem thm31 {A : CubicTensor 3 3 ℝ} (hA : A.IsSymmetric)
    (hvals : ∀ idx : Fin 3 → Fin 3, A idx ∈ ({-1, 0, 1} : Set ℝ))
    {r s t : Fin 3} (hrs : r ≠ s) (hst : s ≠ t) (hrt : r ≠ t)
    (hrss : A ![r, s, s] = 1) (hrtt : A ![r, t, t] = 1) (h123 : -A ![0, 1, 2] = 1) :
    A.IsStrictlyCopositive ↔
      ((∀ i : Fin 3, A ![i, i, i] = 1) ∧
        ∀ i j : Fin 3, i ≠ j → 0 ≤ A ![i, i, j] + A ![i, j, j]) ∧
      ((0 ≤ A ![r, r, s] + A ![r, r, t]) ∨
        (A ![s, t, t] = 1 ∧ A ![s, s, t] = 1 ∧
          ((A ![r, r, s] = 0 ∧ A ![r, r, t] = -1) ∨
            (A ![r, r, s] = -1 ∧ A ![r, r, t] = 0)))) := by
  let Q (B : CubicTensor 3 3 ℝ) : Prop :=
    (0 ≤ B ![0, 0, 1] + B ![0, 0, 2]) ∨
      (B ![1, 2, 2] = 1 ∧ B ![1, 1, 2] = 1 ∧
        ((B ![0, 0, 1] = 0 ∧ B ![0, 0, 2] = -1) ∨
          (B ![0, 0, 1] = -1 ∧ B ![0, 0, 2] = 0)))
  exact perm_canonical_reduction hA hvals hrs hst hrt hrss hrtt (P := Q)
    (fun B hB hBvals h122 h133 hB123 ↦ thm31_canonical hB hBvals h122 h133 (hB123 ▸ h123))
    (fun σ h0 h1 h2 ↦ by
      have h01 : permTensor A σ ![0, 0, 1] = A ![r, r, s] := by
        simpa [permTensor_apply] using congrArg A (funext fun k ↦ by fin_cases k <;> simp [h0, h1])
      have h02 : permTensor A σ ![0, 0, 2] = A ![r, r, t] := by
        simpa [permTensor_apply] using congrArg A (funext fun k ↦ by fin_cases k <;> simp [h0, h2])
      have h12' : permTensor A σ ![1, 2, 2] = A ![s, t, t] := by
        simpa [permTensor_apply] using congrArg A (funext fun k ↦ by fin_cases k <;> simp [h1, h2])
      have h12 : permTensor A σ ![1, 1, 2] = A ![s, s, t] := by
        simpa [permTensor_apply] using congrArg A (funext fun k ↦ by fin_cases k <;> simp [h1, h2])
      simp only [Q, h01, h02, h12', h12])

/-- Theorem 3.2: for a symmetric tensor `A : CubicTensor 3 3 ℝ` with entries in `{-1, 0, 1}` and
distinct indices `r, s, t : Fin 3` satisfying `A ![r, s, s] = 1`, `A ![r, t, t] = 1`, and
`A ![0, 1, 2] = 0`, `A` is strictly copositive iff all diagonal entries equal `1`,
`0 ≤ A ![i, i, j] + A ![i, j, j]` for `i ≠ j`, and `-1 ≤ A ![r, r, s] + A ![r, r, t]`. -/
theorem thm32 {A : CubicTensor 3 3 ℝ} (hA : A.IsSymmetric)
    (hvals : ∀ idx : Fin 3 → Fin 3, A idx ∈ ({-1, 0, 1} : Set ℝ))
    {r s t : Fin 3} (hrs : r ≠ s) (hst : s ≠ t) (hrt : r ≠ t)
    (hrss : A ![r, s, s] = 1) (hrtt : A ![r, t, t] = 1) (h123 : A ![0, 1, 2] = 0) :
    A.IsStrictlyCopositive ↔
      ((∀ i : Fin 3, A ![i, i, i] = 1) ∧
        ∀ i j : Fin 3, i ≠ j → 0 ≤ A ![i, i, j] + A ![i, j, j]) ∧
      -1 ≤ A ![r, r, s] + A ![r, r, t] := by
  let Q (B : CubicTensor 3 3 ℝ) : Prop := -1 ≤ B ![0, 0, 1] + B ![0, 0, 2]
  exact perm_canonical_reduction hA hvals hrs hst hrt hrss hrtt (P := Q)
    (fun B hB hBvals h122 h133 hB123 ↦ thm32_canonical hB hBvals h122 h133 (hB123.trans h123))
    (fun σ h0 h1 h2 ↦ by
      have h01 : permTensor A σ ![0, 0, 1] = A ![r, r, s] := by
        simpa [permTensor_apply] using congrArg A (funext fun k ↦ by fin_cases k <;> simp [h0, h1])
      have h02 : permTensor A σ ![0, 0, 2] = A ![r, r, t] := by
        simpa [permTensor_apply] using congrArg A (funext fun k ↦ by fin_cases k <;> simp [h0, h2])
      simp only [Q, h01, h02])

/-- Theorem 3.3: for a symmetric tensor `A : CubicTensor 3 3 ℝ` with entries in `{-1, 0, 1}`, if
there exist distinct `i, j, k : Fin 3` with `A ![i, j, j] = 1`, `A ![i, k, k] = 1`, and
`A ![0, 1, 2] = 1`, then `A` is strictly copositive iff all diagonal entries equal `1` and
`0 ≤ A ![i, i, j] + A ![i, j, j]` for all `i ≠ j`. -/
theorem thm33 {A : CubicTensor 3 3 ℝ} (hA : A.IsSymmetric)
    (hvals : ∀ idx : Fin 3 → Fin 3, A idx ∈ ({-1, 0, 1} : Set ℝ))
    (hex : ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      A ![i, j, j] = 1 ∧ A ![i, k, k] = 1 ∧ A ![0, 1, 2] = 1) :
    A.IsStrictlyCopositive ↔
      (∀ i : Fin 3, A ![i, i, i] = 1) ∧
        ∀ i j : Fin 3, i ≠ j → 0 ≤ A ![i, i, j] + A ![i, j, j] := by
  rcases hex with ⟨r, s, t, hrs, hst, hrt, hrss, hrtt, h123⟩
  have hred := perm_canonical_reduction hA hvals hrs hst hrt hrss hrtt
    (P := fun _ ↦ True) (Pt := True)
    (fun B hB hBvals h122 h133 hB123 ↦ by
      simpa only [and_true] using thm33_canonical hB hBvals h122 h133 (hB123.trans h123))
    (fun _ _ _ _ ↦ Iff.rfl)
  simpa only [and_true] using hred

/-- Corollary 3.4: for a symmetric tensor `A : CubicTensor 3 3 ℝ` with `|A idx| = 1` for every
`idx`, and distinct `r, s, t : Fin 3` with `A ![r, s, s] = 1` and `A ![r, t, t] = 1`, `A` is
strictly copositive iff all diagonal entries equal `1`, `0 ≤ A ![i, i, j] + A ![i, j, j]` for
`i ≠ j`, and either `A ![0, 1, 2] = 1` or `A ![0, 1, 2] = -1` with
`A ![r, r, s] = 1 ∧ A ![r, r, t] = 1` or `A ![r, r, s] * A ![r, r, t] = -1`. -/
theorem cor34 {A : CubicTensor 3 3 ℝ} (hA : A.IsSymmetric)
    (habs : ∀ idx : Fin 3 → Fin 3, |A idx| = 1)
    {r s t : Fin 3} (hrs : r ≠ s) (hst : s ≠ t) (hrt : r ≠ t)
    (hrss : A ![r, s, s] = 1) (hrtt : A ![r, t, t] = 1) :
    A.IsStrictlyCopositive ↔
      ((∀ i : Fin 3, A ![i, i, i] = 1) ∧
        ∀ i j : Fin 3, i ≠ j → 0 ≤ A ![i, i, j] + A ![i, j, j]) ∧
      (A ![0, 1, 2] = 1 ∨
        (A ![0, 1, 2] = -1 ∧
          ((A ![r, r, s] = 1 ∧ A ![r, r, t] = 1) ∨
            A ![r, r, s] * A ![r, r, t] = -1))) := by
  have hvals : ∀ idx, A idx ∈ ({-1, 0, 1} : Set ℝ) := fun idx ↦ by
    rcases entry_cases_pm_one (habs idx) with h | h <;> simp [h]
  rcases entry_cases_pm_one (habs ![0, 1, 2]) with h123 | h123
  · have h31 := thm31 hA hvals hrs hst hrt hrss hrtt (by linarith)
    rw [h31]
    have hrrs_pm := entry_cases_pm_one (habs ![r, r, s])
    have hrrt_pm := entry_cases_pm_one (habs ![r, r, t])
    constructor
    · rintro ⟨h2d, hrem⟩
      refine ⟨h2d, Or.inr ⟨h123, ?_⟩⟩
      rcases hrem with hsum | ⟨_, _, ⟨h0, _⟩ | ⟨_, h0⟩⟩
      · rcases hrrs_pm with hs1 | hs1 <;> rcases hrrt_pm with ht1 | ht1
        · linarith
        · right; rw [hs1, ht1]; ring
        · right; rw [hs1, ht1]; ring
        · left; exact ⟨hs1, ht1⟩
      · rcases hrrs_pm with h | h <;> linarith
      · rcases hrrt_pm with h | h <;> linarith
    · rintro ⟨h2d, h123_1 | ⟨_, hpair⟩⟩
      · linarith
      · refine ⟨h2d, Or.inl ?_⟩
        rcases hpair with ⟨h1, h2⟩ | hmul
        · linarith
        · rcases hrrs_pm with hs1 | hs1 <;> rcases hrrt_pm with ht1 | ht1
          · rw [hs1, ht1] at hmul; norm_num at hmul
          · linarith
          · linarith
          · rw [hs1, ht1] at hmul; norm_num at hmul
  · rw [thm33 hA hvals ⟨r, s, t, hrs, hst, hrt, hrss, hrtt, h123⟩]
    constructor
    · intro h; exact ⟨h, Or.inl h123⟩
    · rintro ⟨h, _⟩; exact h

end Papers.arxiv_2410_08750
