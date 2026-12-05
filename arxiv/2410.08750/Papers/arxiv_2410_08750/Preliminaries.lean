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

public import PaperLib.LinearAlgebra.StructuredTensor.LowDimCopositivity

/-!
# Preliminaries on Copositive Tensors and Low-Dimensional Criteria

Lean 4 formalization of Section 2 of Min Li and Yisheng Song,
"Strict Copositivity for a Class of 3rd Order Symmetric Tensors" (`arXiv:2410.08750`).

## Main declarations

* `Papers.arxiv_2410_08750.def21_copositive_iff`,
  `Papers.arxiv_2410_08750.def21_strictlyCopositive_iff`: Definition 2.1 characterizations.
* `Papers.arxiv_2410_08750.thm22_strict`,
  `Papers.arxiv_2410_08750.thm22_nonStrict_necessity`,
  `Papers.arxiv_2410_08750.thm22_nonStrict_counterexample`,
  `Papers.arxiv_2410_08750.thm22_nonStrict`: Theorem 2.2 (Schmidt–Heß / Qi–Song–Zhang) strict
  criterion, non-strict necessity, diagonal-zero sufficiency counterexample, and sharp repair.
* `Papers.arxiv_2410_08750.lem23`: Lemma 2.3 characterization of strictly copositive `S_{3,2}`
  tensors with entries in `{-1, 0, 1}`.
* `Papers.arxiv_2410_08750.lem24_nonStrict`, `Papers.arxiv_2410_08750.lem24_strict`: Lemma 2.4
  `3 × 3` symmetric matrix (strict) copositivity criteria.
* `Papers.arxiv_2410_08750.permTensor`, `Papers.arxiv_2410_08750.strictlyCopositive_permTensor`,
  `Papers.arxiv_2410_08750.subtensorTwo`,
  `Papers.arxiv_2410_08750.diag_and_pair_of_strictlyCopositive`: index-permutation and
  principal-subtensor tools for Section 3.

## Source correspondence

* `main.tex`:
  - Definition 2.1 (L66–74) -> `def21_copositive_iff`, `def21_strictlyCopositive_iff`
  - Theorem 2.2 (`\label{thm:22}`, L78–84) -> `thm22_strict`, `thm22_nonStrict_necessity`,
    `thm22_nonStrict_counterexample`, `thm22_nonStrict`
  - Lemma 2.3 (`\label{lem:23}`, L88–90) -> `lem23`
  - Lemma 2.4 (`\label{lem:24}`, L116–122) -> `lem24_nonStrict`, `lem24_strict`

## Formalization Notes

* Theorem 2.2 non-strict sufficiency fails when `a_{111} = 0` or `a_{222} = 0` (witnessed by
  `thm22_nonStrict_counterexample` and repaired in `thm22_nonStrict`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2410_08750

/-! ### Definition 2.1, Theorem 2.2, Lemma 2.3, and Lemma 2.4 -/

/-- Definition 2.1 (copositive tensor): `A : CubicTensor m n ℝ` is copositive iff
`0 ≤ A.homogForm x` for every `x : Fin n → ℝ` with `∀ i, 0 ≤ x i`. -/
theorem def21_copositive_iff {m n : ℕ} (A : CubicTensor m n ℝ) :
    A.IsCopositive ↔ ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ A.homogForm x :=
  CubicTensor.isCopositive_iff A

/-- Definition 2.1 (strictly copositive tensor): `A : CubicTensor m n ℝ` is strictly copositive
iff `0 < A.homogForm x` for every nonzero `x : Fin n → ℝ` with `∀ i, 0 ≤ x i`. -/
theorem def21_strictlyCopositive_iff {m n : ℕ} (A : CubicTensor m n ℝ) :
    A.IsStrictlyCopositive ↔ ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → 0 < A.homogForm x :=
  CubicTensor.isStrictlyCopositive_iff A

/-- Theorem 2.2 (strict case, Qi–Song–Zhang): a symmetric tensor `A : CubicTensor 3 2 ℝ` is
strictly copositive iff `0 < A ![0, 0, 0]`, `0 < A ![1, 1, 1]`, and either
`0 ≤ A ![0, 0, 1] ∧ 0 ≤ A ![0, 1, 1]` or
`0 < CubicTensor.binaryCubicDisc (A ![0, 0, 0]) (A ![0, 0, 1]) (A ![0, 1, 1]) (A ![1, 1, 1])`. -/
theorem thm22_strict {A : CubicTensor 3 2 ℝ} (hA : A.IsSymmetric) :
    A.IsStrictlyCopositive ↔
      0 < A ![0, 0, 0] ∧ 0 < A ![1, 1, 1] ∧
        ((0 ≤ A ![0, 0, 1] ∧ 0 ≤ A ![0, 1, 1]) ∨
          0 < CubicTensor.binaryCubicDisc (A ![0, 0, 0]) (A ![0, 0, 1]) (A ![0, 1, 1])
            (A ![1, 1, 1])) :=
  CubicTensor.isStrictlyCopositive_three_two_iff hA

/-- Theorem 2.2 (non-strict necessity): every copositive symmetric tensor `A : CubicTensor 3 2 ℝ`
satisfies `0 ≤ A ![0, 0, 0]`, `0 ≤ A ![1, 1, 1]`, and either
`0 ≤ A ![0, 0, 1] ∧ 0 ≤ A ![0, 1, 1]` or
`0 ≤ CubicTensor.binaryCubicDisc (A ![0, 0, 0]) (A ![0, 0, 1]) (A ![0, 1, 1]) (A ![1, 1, 1])`. -/
theorem thm22_nonStrict_necessity {A : CubicTensor 3 2 ℝ} (hA : A.IsSymmetric)
    (hcop : A.IsCopositive) :
    0 ≤ A ![0, 0, 0] ∧ 0 ≤ A ![1, 1, 1] ∧
      ((0 ≤ A ![0, 0, 1] ∧ 0 ≤ A ![0, 1, 1]) ∨
        0 ≤ CubicTensor.binaryCubicDisc (A ![0, 0, 0]) (A ![0, 0, 1]) (A ![0, 1, 1])
          (A ![1, 1, 1])) := by
  have hiff := CubicTensor.isCopositive_three_two_iff hA
  dsimp only at hiff
  rcases hiff.mp hcop with ⟨ha, hd, hbc | ⟨_, _, hΔ⟩ | ⟨ha0, _, hbd⟩ | ⟨hd0, _, hac⟩⟩
  · exact ⟨ha, hd, Or.inl hbc⟩
  · exact ⟨ha, hd, Or.inr hΔ⟩
  · refine ⟨ha, hd, Or.inr ?_⟩
    simp only [CubicTensor.binaryCubicDisc_def, ha0]
    have h4 : 0 ≤ 4 * A ![0, 0, 1] * A ![1, 1, 1] - 3 * A ![0, 1, 1] ^ 2 := by linarith
    have hmul : 0 ≤ A ![0, 0, 1] ^ 2 * (4 * A ![0, 0, 1] * A ![1, 1, 1] - 3 * A ![0, 1, 1] ^ 2) :=
      mul_nonneg (sq_nonneg _) h4
    linarith
  · refine ⟨ha, hd, Or.inr ?_⟩
    simp only [CubicTensor.binaryCubicDisc_def, hd0]
    have h4 : 0 ≤ 4 * A ![0, 0, 0] * A ![0, 1, 1] - 3 * A ![0, 0, 1] ^ 2 := by linarith
    have hmul : 0 ≤ A ![0, 1, 1] ^ 2 * (4 * A ![0, 0, 0] * A ![0, 1, 1] - 3 * A ![0, 0, 1] ^ 2) :=
      mul_nonneg (sq_nonneg _) h4
    linarith

/-- Theorem 2.2 (non-strict sufficiency counterexample): `CubicTensor.s32BoundaryNonCoposWitness`
is symmetric, has entries in `{-1, 0, 1}`, satisfies `0 ≤ a₁₁₁`, `0 ≤ a₂₂₂`, and `0 ≤ Δ`, yet
is not copositive. -/
theorem thm22_nonStrict_counterexample :
    ∃ A : CubicTensor 3 2 ℝ, A.IsSymmetric ∧
      0 ≤ A ![0, 0, 0] ∧ 0 ≤ A ![1, 1, 1] ∧
      ((0 ≤ A ![0, 0, 1] ∧ 0 ≤ A ![0, 1, 1]) ∨
        0 ≤ CubicTensor.binaryCubicDisc (A ![0, 0, 0]) (A ![0, 0, 1]) (A ![0, 1, 1])
          (A ![1, 1, 1])) ∧
      ¬ A.IsCopositive :=
  ⟨CubicTensor.s32BoundaryNonCoposWitness,
    CubicTensor.isSymmetric_s32BoundaryNonCoposWitness,
    CubicTensor.s32BoundaryNonCoposWitness_properties.1,
    CubicTensor.s32BoundaryNonCoposWitness_properties.2.1,
    Or.inr CubicTensor.s32BoundaryNonCoposWitness_properties.2.2.1,
    CubicTensor.s32BoundaryNonCoposWitness_properties.2.2.2⟩

/-- Theorem 2.2 (repaired sharp non-strict criterion): `A : CubicTensor 3 2 ℝ` is copositive iff
`0 ≤ A ![0, 0, 0]`, `0 ≤ A ![1, 1, 1]`, and either `0 ≤ A ![0, 0, 1] ∧ 0 ≤ A ![0, 1, 1]`, or
`0 < A ![0, 0, 0] ∧ 0 < A ![1, 1, 1] ∧ 0 ≤ binaryCubicDisc ...`, or the explicit quadratic
boundary branches at `A ![0, 0, 0] = 0` or `A ![1, 1, 1] = 0`. -/
theorem thm22_nonStrict {A : CubicTensor 3 2 ℝ} (hA : A.IsSymmetric) :
    let a := A ![0, 0, 0]
    let b := A ![0, 0, 1]
    let c := A ![0, 1, 1]
    let d := A ![1, 1, 1]
    A.IsCopositive ↔
      0 ≤ a ∧ 0 ≤ d ∧
        ((0 ≤ b ∧ 0 ≤ c) ∨
          (0 < a ∧ 0 < d ∧ 0 ≤ CubicTensor.binaryCubicDisc a b c d) ∨
          (a = 0 ∧ 0 < b ∧ 3 * c ^ 2 ≤ 4 * b * d) ∨
          (d = 0 ∧ 0 < c ∧ 3 * b ^ 2 ≤ 4 * a * c)) :=
  CubicTensor.isCopositive_three_two_iff hA

/-- Lemma 2.3: a symmetric tensor `A : CubicTensor 3 2 ℝ` with entries in `{-1, 0, 1}` is
strictly copositive iff `A ![0, 0, 0] = 1`, `A ![1, 1, 1] = 1`, and
`0 ≤ A ![0, 0, 1] + A ![0, 1, 1]`. -/
theorem lem23 {A : CubicTensor 3 2 ℝ} (hA : A.IsSymmetric)
    (hvals : ∀ idx : Fin 3 → Fin 2, A idx ∈ ({-1, 0, 1} : Set ℝ)) :
    A.IsStrictlyCopositive ↔
      A ![0, 0, 0] = 1 ∧ A ![1, 1, 1] = 1 ∧ 0 ≤ A ![0, 0, 1] + A ![0, 1, 1] := by
  have ha_mem : A ![0, 0, 0] = -1 ∨ A ![0, 0, 0] = 0 ∨ A ![0, 0, 0] = 1 := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hvals ![0, 0, 0]
  have hb_mem : A ![0, 0, 1] = -1 ∨ A ![0, 0, 1] = 0 ∨ A ![0, 0, 1] = 1 := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hvals ![0, 0, 1]
  have hc_mem : A ![0, 1, 1] = -1 ∨ A ![0, 1, 1] = 0 ∨ A ![0, 1, 1] = 1 := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hvals ![0, 1, 1]
  have hd_mem : A ![1, 1, 1] = -1 ∨ A ![1, 1, 1] = 0 ∨ A ![1, 1, 1] = 1 := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hvals ![1, 1, 1]
  rw [thm22_strict hA]
  constructor
  · rintro ⟨ha, hd, hcond⟩
    have ha1 : A ![0, 0, 0] = 1 := by rcases ha_mem with h | h | h <;> linarith
    have hd1 : A ![1, 1, 1] = 1 := by rcases hd_mem with h | h | h <;> linarith
    refine ⟨ha1, hd1, ?_⟩
    rcases hcond with ⟨hb, hc⟩ | hΔ
    · linarith
    · rw [CubicTensor.binaryCubicDisc_def, ha1, hd1] at hΔ
      rcases hb_mem with hb | hb | hb <;> rcases hc_mem with hc | hc | hc
      · norm_num [hb, hc] at hΔ
      · norm_num [hb, hc] at hΔ
      · norm_num [hb, hc]
      · norm_num [hb, hc] at hΔ
      · norm_num [hb, hc]
      · norm_num [hb, hc]
      · norm_num [hb, hc]
      · norm_num [hb, hc]
      · norm_num [hb, hc]
  · rintro ⟨ha1, hd1, _⟩
    refine ⟨by linarith, by linarith, ?_⟩
    rcases hb_mem with hb | hb | hb <;> rcases hc_mem with hc | hc | hc
    · linarith
    · linarith
    · right; norm_num [CubicTensor.binaryCubicDisc_def, ha1, hd1, hb, hc]
    · linarith
    · left; norm_num [hb, hc]
    · left; norm_num [hb, hc]
    · right; norm_num [CubicTensor.binaryCubicDisc_def, ha1, hd1, hb, hc]
    · left; norm_num [hb, hc]
    · left; norm_num [hb, hc]

/-- Lemma 2.4 (non-strict case): a symmetric `3 × 3` matrix `M` is copositive iff
`0 ≤ m_{11}, m_{22}, m_{33}`, `0 ≤ α`, `0 ≤ β`, `0 ≤ γ`, and `0 ≤ δ`. -/
theorem lem24_nonStrict {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) :
    let α := M 0 1 + Real.sqrt (M 0 0 * M 1 1)
    let β := M 0 2 + Real.sqrt (M 0 0 * M 2 2)
    let γ := M 1 2 + Real.sqrt (M 1 1 * M 2 2)
    let δ := M 0 1 * Real.sqrt (M 2 2) + M 0 2 * Real.sqrt (M 1 1) +
      M 1 2 * Real.sqrt (M 0 0) + Real.sqrt (M 0 0 * M 1 1 * M 2 2) +
      Real.sqrt (2 * α * β * γ)
    M.IsCopositive ↔
      0 ≤ M 0 0 ∧ 0 ≤ M 1 1 ∧ 0 ≤ M 2 2 ∧ 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ 0 ≤ δ :=
  Matrix.isCopositive_three_iff hM

/-- Lemma 2.4 (strict case): a symmetric `3 × 3` matrix `M` is strictly copositive iff
`0 < m_{11}, m_{22}, m_{33}`, `0 < α`, `0 < β`, `0 < γ`, and `0 < δ`. -/
theorem lem24_strict {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) :
    let α := M 0 1 + Real.sqrt (M 0 0 * M 1 1)
    let β := M 0 2 + Real.sqrt (M 0 0 * M 2 2)
    let γ := M 1 2 + Real.sqrt (M 1 1 * M 2 2)
    let δ := M 0 1 * Real.sqrt (M 2 2) + M 0 2 * Real.sqrt (M 1 1) +
      M 1 2 * Real.sqrt (M 0 0) + Real.sqrt (M 0 0 * M 1 1 * M 2 2) +
      Real.sqrt (2 * α * β * γ)
    PaperLib.Matrix.IsStrictlyCopositive M ↔
      0 < M 0 0 ∧ 0 < M 1 1 ∧ 0 < M 2 2 ∧ 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ :=
  Matrix.isStrictlyCopositive_three_iff hM

/-! ### Permutation and Principal Subtensor Helpers for Section 3 -/

/-- Relabel the coordinate indices of `A : CubicTensor 3 n ℝ` by `σ : Equiv.Perm (Fin n)`. -/
def permTensor {n : ℕ} (A : CubicTensor 3 n ℝ) (σ : Equiv.Perm (Fin n)) : CubicTensor 3 n ℝ :=
  fun idx ↦ A (σ ∘ idx)

/-- Definitional expansion of `permTensor`. -/
theorem permTensor_def {n : ℕ} (A : CubicTensor 3 n ℝ) (σ : Equiv.Perm (Fin n)) :
    permTensor A σ = fun idx ↦ A (σ ∘ idx) := by rfl

@[simp, grind =] theorem permTensor_apply {n : ℕ} (A : CubicTensor 3 n ℝ) (σ : Equiv.Perm (Fin n))
    (idx : Fin 3 → Fin n) : permTensor A σ idx = A (σ ∘ idx) := by rfl

/-- `permTensor` preserves tensor symmetry. -/
theorem isSymmetric_permTensor {n : ℕ} {A : CubicTensor 3 n ℝ} (hA : A.IsSymmetric)
    (σ : Equiv.Perm (Fin n)) : (permTensor A σ).IsSymmetric := by
  intro π idx
  simpa [permTensor_apply, Function.comp_assoc] using hA π (σ ∘ idx)

/-- `permTensor` preserves `homogForm` after permuting coordinates. -/
theorem homogForm_permTensor {n : ℕ} (A : CubicTensor 3 n ℝ) (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) :
    (permTensor A σ).homogForm x = A.homogForm (x ∘ σ.symm) := by
  simp only [CubicTensor.homogForm_def, permTensor_apply]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ σ) _ _ fun idx ↦ ?_
  have hpi : (Equiv.piCongrRight (fun _ : Fin 3 ↦ σ)) idx = σ ∘ idx := rfl
  rw [hpi]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- `permTensor` preserves strict copositivity. -/
theorem strictlyCopositive_permTensor {n : ℕ} (A : CubicTensor 3 n ℝ) (σ : Equiv.Perm (Fin n)) :
    (permTensor A σ).IsStrictlyCopositive ↔ A.IsStrictlyCopositive := by
  constructor
  · intro hB x hx0 hx
    have hy0 : ∀ i, 0 ≤ (x ∘ σ) i := fun i ↦ hx0 (σ i)
    have hy : x ∘ σ ≠ 0 := fun e ↦ hx (funext fun i ↦ by
      simpa using congrFun e (σ.symm i))
    have hpos := hB (x ∘ σ) hy0 hy
    rwa [homogForm_permTensor, show (x ∘ σ) ∘ σ.symm = x by ext i; simp] at hpos
  · intro hA x hx0 hx
    rw [homogForm_permTensor]
    refine hA (x ∘ σ.symm) (fun i ↦ hx0 (σ.symm i)) fun e ↦ hx (funext fun i ↦ ?_)
    simpa using congrFun e (σ i)

/-- Every distinct triple `(r, s, t)` in `Fin 3` comes from a permutation of `(0, 1, 2)`. -/
theorem exists_perm_fin3_eq (r s t : Fin 3) (hrs : r ≠ s) (hst : s ≠ t) (hrt : r ≠ t) :
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = r ∧ σ 1 = s ∧ σ 2 = t := by
  fin_cases r <;> fin_cases s <;> fin_cases t <;> first
    | exact absurd rfl hrs
    | exact absurd rfl hst
    | exact absurd rfl hrt
    | exact ⟨Equiv.refl _, by decide⟩
    | exact ⟨Equiv.swap 1 2, by decide⟩
    | exact ⟨Equiv.swap 0 1, by decide⟩
    | exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide⟩
    | exact ⟨Equiv.swap 0 2 * Equiv.swap 1 2, by decide⟩
    | exact ⟨Equiv.swap 0 2, by decide⟩

/-- The `(0, 1, 2)` entry of a symmetric `3`-tensor is invariant under index permutations. -/
theorem permTensor_012_eq {A : CubicTensor 3 3 ℝ} (hA : A.IsSymmetric)
    (σ : Equiv.Perm (Fin 3)) : permTensor A σ ![0, 1, 2] = A ![0, 1, 2] := by
  have heq_id : (![0, 1, 2] : Fin 3 → Fin 3) = id := funext fun k ↦ by fin_cases k <;> rfl
  have heq : σ ∘ (![0, 1, 2] : Fin 3 → Fin 3) = (![0, 1, 2] : Fin 3 → Fin 3) ∘ σ := by
    rw [heq_id]; rfl
  rw [permTensor_apply, heq]
  exact hA σ ![0, 1, 2]

/-- Extract the symmetric `S_{3,2}` principal subtensor of `A : CubicTensor 3 3 ℝ` on `(i, j)`. -/
def subtensorTwo (A : CubicTensor 3 3 ℝ) (i j : Fin 3) : CubicTensor 3 2 ℝ :=
  fun idx ↦ A (fun k ↦ if idx k = 0 then i else j)

/-- Definitional expansion of `subtensorTwo`. -/
theorem subtensorTwo_def (A : CubicTensor 3 3 ℝ) (i j : Fin 3) :
    subtensorTwo A i j = fun idx ↦ A (fun k ↦ if idx k = 0 then i else j) := by rfl

@[simp, grind =] theorem subtensorTwo_apply (A : CubicTensor 3 3 ℝ) (i j : Fin 3)
    (idx : Fin 3 → Fin 2) :
    subtensorTwo A i j idx = A (fun k ↦ if idx k = 0 then i else j) := by rfl

/-- `subtensorTwo` preserves tensor symmetry. -/
theorem isSymmetric_subtensorTwo {A : CubicTensor 3 3 ℝ} (hA : A.IsSymmetric)
    (i j : Fin 3) : (subtensorTwo A i j).IsSymmetric := by
  intro π idx
  have hcomp : (fun k ↦ if idx k = 0 then i else j) ∘ π =
      (fun k ↦ if (idx ∘ π) k = 0 then i else j) := rfl
  simpa [subtensorTwo_apply, hcomp] using hA π (fun k ↦ if idx k = 0 then i else j)

/-- Any strictly copositive `S_{3,3}` tensor has strictly copositive `2`-variable principal
subtensors. -/
theorem subtensorTwo_strictlyCopositive {A : CubicTensor 3 3 ℝ} (hcop : A.IsStrictlyCopositive)
    (i j : Fin 3) (hij : i ≠ j) : (subtensorTwo A i j).IsStrictlyCopositive := by
  intro y hy0 hy
  let x : Fin 3 → ℝ := fun p ↦ if p = i then y 0 else if p = j then y 1 else 0
  have hx0 : ∀ p, 0 ≤ x p := fun p ↦ by
    dsimp only [x]; split_ifs <;> simp [hy0 0, hy0 1]
  have hx : x ≠ 0 := fun e ↦ hy (funext fun q ↦ by
    fin_cases q
    · have hi := congrFun e i; simpa [x] using hi
    · have hj := congrFun e j; simpa [x, hij.symm] using hj)
  have hpos := hcop x hx0 hx
  have heq : (subtensorTwo A i j).homogForm y = A.homogForm x := by
    simp only [CubicTensor.homogForm_def, subtensorTwo_apply]
    let f : (Fin 3 → Fin 2) → (Fin 3 → Fin 3) := fun idx k ↦ if idx k = 0 then i else j
    have hf_inj : Function.Injective f := fun idx₁ idx₂ h ↦ funext fun k ↦ by
      have hk := congrFun h k
      dsimp only [f] at hk
      by_cases h1 : idx₁ k = 0 <;> by_cases h2 : idx₂ k = 0
      · exact h1.trans h2.symm
      · simp only [h1, ↓reduceIte, h2] at hk; exact absurd hk hij
      · simp only [h1, ↓reduceIte, h2] at hk; exact absurd hk.symm hij
      · have hi1 : idx₁ k = 1 := Fin.eq_one_of_ne_zero (idx₁ k) h1
        have hi2 : idx₂ k = 1 := Fin.eq_one_of_ne_zero (idx₂ k) h2
        exact hi1.trans hi2.symm
    have hsum_f : ∑ idx : Fin 3 → Fin 2, (A fun k ↦ if idx k = 0 then i else j) *
        ∏ k : Fin 3, y (idx k) =
        ∑ idx : Fin 3 → Fin 2, A (f idx) * ∏ k : Fin 3, x (f idx k) := by
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      by_cases hk : idx k = 0
      · simp [f, x, hk]
      · have hk1 : idx k = 1 := Fin.eq_one_of_ne_zero (idx k) hk
        simp [f, x, hij.symm, hk1]
    rw [hsum_f, ← Finset.sum_image (f := fun jdx ↦ A jdx * ∏ k : Fin 3, x (jdx k))
      (s := Finset.univ) (g := f) (fun _ _ _ _ h ↦ hf_inj h)]
    have himg : Finset.image f Finset.univ =
        (Finset.univ.filter fun jdx : Fin 3 → Fin 3 ↦ ∀ k, jdx k = i ∨ jdx k = j) := by
      ext jdx
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨idx, rfl⟩ k
        by_cases hk : idx k = 0 <;> simp [f, hk]
      · intro hjdx
        refine ⟨fun k ↦ if jdx k = i then 0 else 1, funext fun k ↦ ?_⟩
        rcases hjdx k with hk | hk
        · simp [f, hk]
        · simp [f, hk, hij.symm]
    rw [himg]
    have hsplit : ∑ jdx : Fin 3 → Fin 3, A jdx * ∏ k : Fin 3, x (jdx k) =
        ∑ jdx ∈ Finset.univ.filter (fun jdx : Fin 3 → Fin 3 ↦ ∀ k, jdx k = i ∨ jdx k = j),
          A jdx * ∏ k : Fin 3, x (jdx k) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun jdx : Fin 3 → Fin 3 ↦ ∀ k, jdx k = i ∨ jdx k = j)]
      have hzero : ∑ jdx ∈ Finset.univ.filter (fun jdx : Fin 3 → Fin 3 ↦
          ¬ ∀ k, jdx k = i ∨ jdx k = j), A jdx * ∏ k : Fin 3, x (jdx k) = 0 := by
        refine Finset.sum_eq_zero fun jdx hjdx ↦ ?_
        have hnot : ¬ ∀ k, jdx k = i ∨ jdx k = j := (Finset.mem_filter.mp hjdx).2
        push Not at hnot
        rcases hnot with ⟨k, hki, hkj⟩
        have hxk : x (jdx k) = 0 := by simp [x, hki, hkj]
        rw [Finset.prod_eq_zero (Finset.mem_univ k) hxk, mul_zero]
      rw [hzero, add_zero]
    rw [hsplit]
  rwa [heq]

/-- Two-variable necessary condition for any strictly copositive `S_{3,3}` tensor with entries
in `{-1, 0, 1}`. -/
theorem diag_and_pair_of_strictlyCopositive {A : CubicTensor 3 3 ℝ} (hA : A.IsSymmetric)
    (hvals : ∀ idx : Fin 3 → Fin 3, A idx ∈ ({-1, 0, 1} : Set ℝ))
    (hcop : A.IsStrictlyCopositive) :
    (∀ i : Fin 3, A ![i, i, i] = 1) ∧
      ∀ i j : Fin 3, i ≠ j → 0 ≤ A ![i, i, j] + A ![i, j, j] := by
  constructor
  · intro i
    have hi_mem : A ![i, i, i] = -1 ∨ A ![i, i, i] = 0 ∨ A ![i, i, i] = 1 := by
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hvals ![i, i, i]
    have hpos : 0 < A ![i, i, i] := by
      simpa [show (fun _ : Fin 3 ↦ i) = ![i, i, i] from
        funext fun k ↦ by fin_cases k <;> rfl] using hcop.diag_pos i
    rcases hi_mem with h | h | h <;> linarith
  · intro i j hij
    have hsub := lem23 (isSymmetric_subtensorTwo hA i j) (fun idx ↦ by
      simpa [subtensorTwo_apply] using hvals _)
    have hsub_cop := (hsub.mp (subtensorTwo_strictlyCopositive hcop i j hij)).2.2
    have h001 : subtensorTwo A i j ![0, 0, 1] = A ![i, i, j] := by
      simpa [subtensorTwo_apply] using congrArg A (funext fun k ↦ by fin_cases k <;> rfl)
    have h011 : subtensorTwo A i j ![0, 1, 1] = A ![i, j, j] := by
      simpa [subtensorTwo_apply] using congrArg A (funext fun k ↦ by fin_cases k <;> rfl)
    linarith

end Papers.arxiv_2410_08750
