module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "p-adic Equiangular
   Lines and p-adic van Lint-Seidel Relative Bound", arXiv:2408.00810,
   https://arxiv.org/abs/2408.00810, DOI: https://doi.org/10.4064/ba240825-18-10. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.RelativeBound

/-!
# Real Equiangular Lines, the van Lint–Seidel Relative Bound, and the Repaired Gerzon Bound

Formalization of the real-Euclidean sections of K. Mahesh Krishna,
*"$p$-adic Equiangular Lines and $p$-adic van Lint-Seidel Relative Bound"* (`arXiv:2408.00810`,
`P-ADIC_EQUIANGULAR.tex`): the inline definition of real
$\gamma$-equiangular unit-vector collections in $\mathbb{R}^d$, the polynomial and fractional van
Lint–Seidel relative bounds with explicit totalized square-root and division guards, the
erratum analysis of the real Gerzon universal bound at $\gamma = 1$ together with both the sharp
$\gamma < 1$ repair and the geometric pairwise-distinct-lines repair, and the regular tetrahedron
joint non-vacuity and saturation witness in $\mathbb{R}^3$.

## Main declarations

All declarations live inside `namespace Papers.arxiv_2408_00810`:

- Real $\gamma$-equiangular lines (`EuclideanSpace`):
  `EuclideanSpace.IsEquiangularLines`, `EuclideanSpace.isEquiangularLines_def`,
  `EuclideanSpace.isEquiangularLines_iff`, `EuclideanSpace.IsEquiangularLines.gamma_nonneg`,
  `EuclideanSpace.IsEquiangularLines.gamma_le_one`,
  `EuclideanSpace.IsEquiangularLines.norm_eq_one`,
  `EuclideanSpace.IsEquiangularLines.abs_inner_eq_of_ne`,
  `EuclideanSpace.IsEquiangularLines.isEquiangular_matrix`.
- Van Lint–Seidel relative bound (`EuclideanSpace`):
  `EuclideanSpace.IsEquiangularLines.vanLintSeidel_bound`,
  `EuclideanSpace.IsEquiangularLines.card_le_div_of_lt_inv_sqrt`.
- Gerzon universal bound erratum disproof and sharp repairs (`EuclideanSpace`):
  `EuclideanSpace.antipodalUnitLines`, `EuclideanSpace.antipodalUnitLines_def`,
  `EuclideanSpace.antipodalUnitLines_apply`, `EuclideanSpace.injective_antipodalUnitLines`,
  `EuclideanSpace.isEquiangularLines_antipodalUnitLines`,
  `EuclideanSpace.exists_counterexample_gerzon_at_gamma_one`,
  `EuclideanSpace.IsEquiangularLines.card_le_choose_of_lt_one`,
  `EuclideanSpace.IsEquiangularLines.cast_card_le_choose_of_lt_one`,
  `EuclideanSpace.IsEquiangularLines.pairwise_span_ne_of_lt_one`,
  `EuclideanSpace.IsEquiangularLines.card_le_choose_of_pairwise_span_ne`.
- Regular tetrahedron joint non-vacuity and saturation witness (`EuclideanSpace`):
  `EuclideanSpace.regularTetrahedronUnitLines`, `EuclideanSpace.regularTetrahedronUnitLines_def`,
  `EuclideanSpace.regularTetrahedronUnitLines_apply`,
  `EuclideanSpace.isEquiangularLines_regularTetrahedronUnitLines`.

## Source correspondence

From `P-ADIC_EQUIANGULAR.tex`:

- Section 1, inline definition of $\gamma$-equiangular lines (lines 97–100):
  `EuclideanSpace.IsEquiangularLines`, `EuclideanSpace.isEquiangularLines_def`,
  `EuclideanSpace.isEquiangularLines_iff`, `EuclideanSpace.IsEquiangularLines.gamma_nonneg`,
  `EuclideanSpace.IsEquiangularLines.gamma_le_one`,
  `EuclideanSpace.IsEquiangularLines.norm_eq_one`,
  `EuclideanSpace.IsEquiangularLines.abs_inner_eq_of_ne`,
  `EuclideanSpace.IsEquiangularLines.isEquiangular_matrix`.
- Theorem 1.2 (`\label{VSTHEOREM}`, van Lint–Seidel relative bound, lines 106–120):
  `EuclideanSpace.IsEquiangularLines.vanLintSeidel_bound`,
  `EuclideanSpace.IsEquiangularLines.card_le_div_of_lt_inv_sqrt`,
  `EuclideanSpace.regularTetrahedronUnitLines`,
  `EuclideanSpace.isEquiangularLines_regularTetrahedronUnitLines`.
- Theorem 2.11 (`\label{GBT}`, real Gerzon universal bound, lines 315–322):
  `EuclideanSpace.antipodalUnitLines`, `EuclideanSpace.injective_antipodalUnitLines`,
  `EuclideanSpace.isEquiangularLines_antipodalUnitLines`,
  `EuclideanSpace.exists_counterexample_gerzon_at_gamma_one`,
  `EuclideanSpace.IsEquiangularLines.card_le_choose_of_lt_one`,
  `EuclideanSpace.IsEquiangularLines.cast_card_le_choose_of_lt_one`,
  `EuclideanSpace.IsEquiangularLines.pairwise_span_ne_of_lt_one`,
  `EuclideanSpace.IsEquiangularLines.card_le_choose_of_pairwise_span_ne`,
  `EuclideanSpace.isEquiangularLines_regularTetrahedronUnitLines`.

## Formalization Notes

- **Theorem 2.11 (`\label{GBT}`, `P-ADIC_EQUIANGULAR.tex`, lines 315–322)**:
  1. *Location*: Section 1 (lines 97–100) defines $\gamma$-equiangular lines for any $d \in
     \mathbb{N}$ and $\gamma \in [0, 1]$ (closed interval, permitting $\gamma = 1$) as a collection
     $\{\tau_j\}_{j=1}^n$ of unit vectors in $\mathbb{R}^d$ satisfying
     $|\langle \tau_j, \tau_k \rangle| = \gamma$ for all $j \neq k$. Theorem 2.11 (`\label{GBT}`,
     lines 315–322) then asserts $n \leq d(d + 1)/2$ for every collection of $\gamma$-equiangular
     lines in $\mathbb{R}^d$ without excluding $\gamma = 1$ or requiring distinctness of the spanned
     one-dimensional subspaces.
  2. *Counterexample*: At $d = 1$, $n = 2$, and $\gamma = 1 \in [0, 1]$, the injective antipodal
     pair $\tau_1 = (1)$, $\tau_2 = (-1)$ in $\mathbb{R}^1$ consists of distinct unit vectors with
     $|\langle \tau_1, \tau_2 \rangle| = |-1| = 1$, yet $n = 2 > 1 = 1 \cdot (1 + 1) / 2$. (Compare
     Theorem 2.12 `\label{PGERZON}`, line 329, where the author explicitly imposes $a^2 \neq b$,
     which for unit vectors with $a = 1$ and $b = \gamma^2$ is $\gamma < 1$.)
  3. *Formal disproof*: `EuclideanSpace.antipodalUnitLines`,
     `EuclideanSpace.injective_antipodalUnitLines`,
     `EuclideanSpace.isEquiangularLines_antipodalUnitLines`, and
     `EuclideanSpace.exists_counterexample_gerzon_at_gamma_one`.
  4. *Sharp repaired statements*: `EuclideanSpace.IsEquiangularLines.card_le_choose_of_lt_one` and
     `EuclideanSpace.IsEquiangularLines.cast_card_le_choose_of_lt_one` prove $n \leq d(d + 1)/2$
     under the sharp hypothesis $\gamma < 1$;
     `EuclideanSpace.IsEquiangularLines.card_le_choose_of_pairwise_span_ne` proves
     $n \leq d(d + 1)/2$ unconditionally on $\gamma \in [0, 1]$ whenever the one-dimensional spans
     $\mathbb{R}\tau_j$ are pairwise distinct (covering $n \leq 1$ at $\gamma = 1$ as well).
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2408_00810

namespace EuclideanSpace

/-! ### Real `γ`-equiangular lines and matrix bridge -/

/-- A collection `τ : Fin n → EuclideanSpace ℝ (Fin d)` of vectors in `ℝ^d` forms real
`γ`-equiangular lines if `γ ∈ [0, 1]`, each `τ j` is a unit vector, and `|⟪τ j, τ k⟫_ℝ| = γ` for all
distinct indices `j ≠ k`. -/
def IsEquiangularLines {d n : ℕ} (γ : ℝ) (τ : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ γ ∧ γ ≤ 1 ∧ (∀ j, ‖τ j‖ = 1) ∧ ∀ j k, j ≠ k → |⟪τ j, τ k⟫_ℝ| = γ

/-- Definitional expansion of `EuclideanSpace.IsEquiangularLines`. -/
theorem isEquiangularLines_def {d n : ℕ} (γ : ℝ) (τ : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsEquiangularLines γ τ =
      (0 ≤ γ ∧ γ ≤ 1 ∧ (∀ j, ‖τ j‖ = 1) ∧ ∀ j k, j ≠ k → |⟪τ j, τ k⟫_ℝ| = γ) := rfl

@[simp, grind =]
theorem isEquiangularLines_iff {d n : ℕ} {γ : ℝ} {τ : Fin n → EuclideanSpace ℝ (Fin d)} :
    IsEquiangularLines γ τ ↔
      0 ≤ γ ∧ γ ≤ 1 ∧ (∀ j, ‖τ j‖ = 1) ∧ ∀ j k, j ≠ k → |⟪τ j, τ k⟫_ℝ| = γ := Iff.rfl

/-- The common coherence parameter `γ` of `γ`-equiangular lines is nonnegative. -/
theorem IsEquiangularLines.gamma_nonneg {d n : ℕ} {γ : ℝ}
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hτ : IsEquiangularLines γ τ) : 0 ≤ γ :=
  hτ.1

/-- The common coherence parameter `γ` of `γ`-equiangular lines is at most `1`. -/
theorem IsEquiangularLines.gamma_le_one {d n : ℕ} {γ : ℝ}
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hτ : IsEquiangularLines γ τ) : γ ≤ 1 :=
  hτ.2.1

/-- Every vector in a `γ`-equiangular family has Euclidean norm `1`. -/
theorem IsEquiangularLines.norm_eq_one {d n : ℕ} {γ : ℝ}
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hτ : IsEquiangularLines γ τ) (j : Fin n) :
    ‖τ j‖ = 1 :=
  hτ.2.2.1 j

/-- Every pair of distinct vectors in a `γ`-equiangular family has inner-product absolute value
`γ`. -/
theorem IsEquiangularLines.abs_inner_eq_of_ne {d n : ℕ} {γ : ℝ}
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hτ : IsEquiangularLines γ τ) {j k : Fin n}
    (hjk : j ≠ k) : |⟪τ j, τ k⟫_ℝ| = γ :=
  hτ.2.2.2 j k hjk

/-- The `d × n` synthesis matrix whose columns are `τ j` is `(1, γ)`-equiangular in the sense of
`Matrix.IsEquiangular`. -/
theorem IsEquiangularLines.isEquiangular_matrix {d n : ℕ} {γ : ℝ}
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hτ : IsEquiangularLines γ τ) :
    (Matrix.of fun (i : Fin d) (j : Fin n) ↦ τ j i).IsEquiangular 1 γ := by
  let Φ : Matrix (Fin d) (Fin n) ℝ := Matrix.of fun i j ↦ τ j i
  have hcol (j : Fin n) : Matrix.frameCol Φ j = τ j := by
    ext i
    simp [Φ]
  rw [Matrix.isEquiangular_iff]
  refine ⟨zero_lt_one, hτ.gamma_nonneg, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · rw [hcol j, hτ.norm_eq_one j, one_pow]
  · rw [hcol j, hcol k, Real.norm_eq_abs, hτ.abs_inner_eq_of_ne hjk]

/-! ### Van Lint–Seidel relative bound and totalized-arithmetic guards -/

/-- **Polynomial van Lint–Seidel relative bound**: for any collection `τ` of `n` real
`γ`-equiangular lines in `ℝ^d` (for arbitrary `d, n : ℕ` and `γ ∈ [0, 1]`),
`n * (1 - d * γ ^ 2) ≤ d * (1 - γ ^ 2)`. -/
theorem IsEquiangularLines.vanLintSeidel_bound {d n : ℕ} {γ : ℝ}
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hτ : IsEquiangularLines γ τ) :
    (n : ℝ) * (1 - (d : ℝ) * γ ^ 2) ≤ (d : ℝ) * (1 - γ ^ 2) := by
  simpa only [Fintype.card_fin, one_pow] using
    hτ.isEquiangular_matrix.vanLintSeidel_bound hτ.gamma_le_one

private lemma pos_dim_of_lt_inv_sqrt {d : ℕ} {γ : ℝ} (h0 : 0 ≤ γ) (hγ : γ < 1 / √(d : ℝ)) :
    0 < d := by
  refine Nat.pos_of_ne_zero fun hd ↦ ?_
  subst hd
  simp only [Nat.cast_zero, Real.sqrt_zero, div_zero] at hγ
  linarith

private lemma pos_one_sub_mul_sq_of_lt_inv_sqrt {d : ℕ} {γ : ℝ} (h0 : 0 ≤ γ)
    (hγ : γ < 1 / √(d : ℝ)) : 0 < 1 - (d : ℝ) * γ ^ 2 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (pos_dim_of_lt_inv_sqrt h0 hγ)
  have hsqrt : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd
  have hmul : γ * √(d : ℝ) < 1 := (lt_div_iff₀ hsqrt).mp hγ
  have hsq : (γ * √(d : ℝ)) ^ 2 < 1 ^ 2 :=
    pow_lt_pow_left₀ hmul (mul_nonneg h0 hsqrt.le) two_ne_zero
  rw [mul_pow, Real.sq_sqrt hd.le] at hsq
  linarith

/-- **Fractional van Lint–Seidel relative bound**: if `τ` is a collection of `n` real
`γ`-equiangular lines in `ℝ^d` and `γ < 1 / √(d : ℝ)`, then `0 < d`, `0 < 1 - d * γ ^ 2`, and
`n ≤ d * (1 - γ ^ 2) / (1 - d * γ ^ 2)`. -/
theorem IsEquiangularLines.card_le_div_of_lt_inv_sqrt {d n : ℕ} {γ : ℝ}
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hτ : IsEquiangularLines γ τ)
    (hγ : γ < 1 / √(d : ℝ)) :
    (n : ℝ) ≤ (d : ℝ) * (1 - γ ^ 2) / (1 - (d : ℝ) * γ ^ 2) :=
  (le_div_iff₀ (pos_one_sub_mul_sq_of_lt_inv_sqrt hτ.gamma_nonneg hγ)).mpr hτ.vanLintSeidel_bound

/-! ### Real Gerzon universal bound: erratum disproof at `γ = 1` and sharp repairs -/

/-- The antipodal unit-vector pair `0 ↦ e₀`, `1 ↦ -e₀` in `EuclideanSpace ℝ (Fin 1)`, serving as
the `d = 1, n = 2, γ = 1` counterexample to the unguarded `γ ∈ [0, 1]` Gerzon bound. -/
noncomputable def antipodalUnitLines (j : Fin 2) : EuclideanSpace ℝ (Fin 1) :=
  if j = 0 then _root_.EuclideanSpace.single 0 1 else -_root_.EuclideanSpace.single 0 1

/-- Definitional formula for `EuclideanSpace.antipodalUnitLines`. -/
theorem antipodalUnitLines_def (j : Fin 2) :
    antipodalUnitLines j =
      if j = 0 then _root_.EuclideanSpace.single 0 1 else -_root_.EuclideanSpace.single 0 1 := rfl

@[simp, grind =]
theorem antipodalUnitLines_apply (j : Fin 2) (i : Fin 1) :
    antipodalUnitLines j i = if j = 0 then 1 else -1 := by
  fin_cases j <;> fin_cases i <;> simp [antipodalUnitLines_def]

/-- `EuclideanSpace.antipodalUnitLines` is an injective two-element family of distinct unit vectors
in `ℝ^1`. -/
theorem injective_antipodalUnitLines : Function.Injective antipodalUnitLines := by
  intro j k hjk
  have h0 : (if j = 0 then (1 : ℝ) else -1) = if k = 0 then 1 else -1 := by
    simpa only [antipodalUnitLines_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hjk
  clear hjk
  revert h0
  fin_cases j <;> fin_cases k <;> norm_num

/-- `EuclideanSpace.antipodalUnitLines` satisfies `IsEquiangularLines 1` in `ℝ^1` while violating
both the `ℕ` and `ℝ` Gerzon bounds (`2 > 1 * (1 + 1) / 2`). -/
theorem isEquiangularLines_antipodalUnitLines :
    IsEquiangularLines 1 antipodalUnitLines ∧
    ¬ (Fintype.card (Fin 2) ≤ Fintype.card (Fin 1) * (Fintype.card (Fin 1) + 1) / 2) ∧
    ¬ ((Fintype.card (Fin 2) : ℝ) ≤
      (Fintype.card (Fin 1) : ℝ) * ((Fintype.card (Fin 1) : ℝ) + 1) / 2) := by
  refine ⟨⟨zero_le_one, le_rfl, fun j ↦ ?_, fun j k hjk ↦ ?_⟩, by decide, by norm_num⟩
  · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, EuclideanSpace.norm_sq_eq]
    fin_cases j <;> simp
  · fin_cases j <;> fin_cases k <;> simp_all [PiLp.inner_apply]

/-- **Erratum disproof at `γ = 1`**: there exist `d, n : ℕ`, `γ ∈ [0, 1]`, and an injective family
`τ : Fin n → EuclideanSpace ℝ (Fin d)` of `γ`-equiangular unit vectors violating both
`n ≤ d * (d + 1) / 2` and `(n : ℝ) ≤ (d : ℝ) * ((d : ℝ) + 1) / 2`. -/
theorem exists_counterexample_gerzon_at_gamma_one :
    ∃ (d n : ℕ) (γ : ℝ) (τ : Fin n → EuclideanSpace ℝ (Fin d)),
      Function.Injective τ ∧ IsEquiangularLines γ τ ∧
      ¬ (n ≤ d * (d + 1) / 2) ∧ ¬ ((n : ℝ) ≤ (d : ℝ) * ((d : ℝ) + 1) / 2) :=
  ⟨1, 2, 1, antipodalUnitLines, injective_antipodalUnitLines,
    isEquiangularLines_antipodalUnitLines.1, isEquiangularLines_antipodalUnitLines.2.1,
    isEquiangularLines_antipodalUnitLines.2.2⟩

private lemma cast_mul_add_one_div_two (d : ℕ) :
    ((d * (d + 1) / 2 : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) + 1) / 2 := by
  rw [Nat.cast_div (even_iff_two_dvd.mp (Nat.even_mul_succ_self d)) (by norm_num)]
  push_cast
  rfl

/-- **Sharp repaired real Gerzon universal bound (`γ < 1`, `ℕ` form)**: every collection of `n`
real `γ`-equiangular lines in `ℝ^d` with `γ < 1` satisfies `n ≤ d * (d + 1) / 2`. -/
theorem IsEquiangularLines.card_le_choose_of_lt_one {d n : ℕ} {γ : ℝ}
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hτ : IsEquiangularLines γ τ) (hγ : γ < 1) :
    n ≤ d * (d + 1) / 2 := by
  simpa only [Fintype.card_fin] using hτ.isEquiangular_matrix.card_le_choose_of_lt hγ

/-- **Sharp repaired real Gerzon universal bound (`γ < 1`, `ℝ` form)**: every collection of `n`
real `γ`-equiangular lines in `ℝ^d` with `γ < 1` satisfies `(n : ℝ) ≤ d * (d + 1) / 2`. -/
theorem IsEquiangularLines.cast_card_le_choose_of_lt_one {d n : ℕ} {γ : ℝ}
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hτ : IsEquiangularLines γ τ) (hγ : γ < 1) :
    (n : ℝ) ≤ (d : ℝ) * ((d : ℝ) + 1) / 2 := by
  rw [← cast_mul_add_one_div_two]
  exact Nat.cast_le.mpr (hτ.card_le_choose_of_lt_one hγ)

/-- When `γ < 1`, any `γ`-equiangular family `τ` spans pairwise distinct one-dimensional subspaces
`ℝ ∙ τ j ≠ ℝ ∙ τ k` for `j ≠ k`. -/
theorem IsEquiangularLines.pairwise_span_ne_of_lt_one {d n : ℕ} {γ : ℝ}
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hτ : IsEquiangularLines γ τ) (hγ : γ < 1) :
    Pairwise fun j k ↦ Submodule.span ℝ {τ j} ≠ Submodule.span ℝ {τ k} := by
  intro j k hjk hspan
  have hmem : τ k ∈ Submodule.span ℝ {τ j} := by
    rw [hspan]
    exact Submodule.mem_span_singleton_self (τ k)
  obtain ⟨c, hc_eq⟩ := Submodule.mem_span_singleton.mp hmem
  have hc : |c| = 1 := by
    have hnorm := hτ.norm_eq_one k
    rw [← hc_eq, norm_smul, Real.norm_eq_abs, hτ.norm_eq_one j, mul_one] at hnorm
    exact hnorm
  have hinner := hτ.abs_inner_eq_of_ne hjk
  rw [← hc_eq, inner_smul_right, real_inner_self_eq_norm_sq, hτ.norm_eq_one j, one_pow, mul_one, hc]
    at hinner
  linarith

/-- **Geometric real Gerzon universal bound (pairwise distinct lines)**: if `τ` is a collection of
`n` real `γ`-equiangular unit vectors in `ℝ^d` whose one-dimensional spans `ℝ ∙ τ j` are pairwise
distinct, then `n ≤ d * (d + 1) / 2` unconditionally on `γ ∈ [0, 1]`. -/
theorem IsEquiangularLines.card_le_choose_of_pairwise_span_ne {d n : ℕ} {γ : ℝ}
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hτ : IsEquiangularLines γ τ)
    (hspan : Pairwise fun j k ↦ Submodule.span ℝ {τ j} ≠ Submodule.span ℝ {τ k}) :
    n ≤ d * (d + 1) / 2 := by
  rcases lt_or_eq_of_le hτ.gamma_le_one with hγ | rfl
  · exact hτ.card_le_choose_of_lt_one hγ
  · rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · interval_cases n
      · exact Nat.zero_le _
      · have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by
          subst hd0
          have h0 : τ 0 = 0 := Subsingleton.elim _ _
          have hn := hτ.norm_eq_one 0
          rw [h0, norm_zero] at hn
          norm_num at hn
        exact (Nat.le_div_iff_mul_le zero_lt_two).mpr (by nlinarith)
    · let j₀ : Fin n := ⟨0, by omega⟩
      let j₁ : Fin n := ⟨1, by omega⟩
      have h01 : j₀ ≠ j₁ := by simp [j₀, j₁]
      let c : ℝ := ⟪τ j₀, τ j₁⟫_ℝ
      have habs : |c| = 1 := hτ.abs_inner_eq_of_ne h01
      have hc_sq : c ^ 2 = 1 := by rw [← sq_abs, habs, one_pow]
      have hc_ne : c ≠ 0 := fun hc0 ↦ by simp [hc0] at habs
      have huu : ⟪τ j₀, τ j₀⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, hτ.norm_eq_one j₀, one_pow]
      have hvv : ⟪τ j₁, τ j₁⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, hτ.norm_eq_one j₁, one_pow]
      have hdiff : ⟪τ j₁ - c • τ j₀, τ j₁ - c • τ j₀⟫_ℝ = 0 := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, real_inner_comm (τ j₀) (τ j₁)]
        simp only [RCLike.conj_to_real, huu, hvv]
        change 1 - c * c - (c * c - c * (c * 1)) = 0
        nlinarith [hc_sq]
      have hv_eq : τ j₁ = c • τ j₀ := sub_eq_zero.mp (inner_self_eq_zero.mp hdiff)
      have hu_eq : τ j₀ = c⁻¹ • τ j₁ := by rw [hv_eq, inv_smul_smul₀ hc_ne]
      have hspan_eq : Submodule.span ℝ {τ j₀} = Submodule.span ℝ {τ j₁} := by
        refine le_antisymm ?_ ?_
        · rw [Submodule.span_singleton_le_iff_mem, hu_eq]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
        · rw [Submodule.span_singleton_le_iff_mem, hv_eq]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      exact (hspan h01 hspan_eq).elim

/-! ### Concrete intended-domain joint non-vacuity and saturation witness -/

/-- The four unit vertices of a regular tetrahedron in `ℝ^3`, obtained by scaling the columns of
`Matrix.regularTetrahedronMatrix` by `1 / √3`. -/
noncomputable def regularTetrahedronUnitLines (j : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  (1 / √(3 : ℝ)) • Matrix.frameCol Matrix.regularTetrahedronMatrix j

/-- Definitional formula for `EuclideanSpace.regularTetrahedronUnitLines`. -/
theorem regularTetrahedronUnitLines_def (j : Fin 4) :
    regularTetrahedronUnitLines j =
      (1 / √(3 : ℝ)) • Matrix.frameCol Matrix.regularTetrahedronMatrix j := rfl

@[simp, grind =]
theorem regularTetrahedronUnitLines_apply (j : Fin 4) (i : Fin 3) :
    regularTetrahedronUnitLines j i = (1 / √(3 : ℝ)) * Matrix.regularTetrahedronMatrix i j := by
  simp [regularTetrahedronUnitLines_def]

private lemma one_div_three_lt_inv_sqrt_three : (1 / 3 : ℝ) < 1 / √(3 : ℝ) := by
  have hsqrt_pos : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : √(3 : ℝ) < 3 := by
    have hsq : (√(3 : ℝ)) ^ 2 < 3 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    nlinarith
  exact one_div_lt_one_div_of_lt hsqrt_pos hsqrt_lt

/-- `EuclideanSpace.regularTetrahedronUnitLines` forms `(1 / 3)`-equiangular unit lines in `ℝ^3`
within the fractional regime `1 / 3 < 1 / √3`, saturating the van Lint–Seidel relative bound with
exact equality `4 = 4` and satisfying the repaired real Gerzon bound `4 ≤ 6`. -/
theorem isEquiangularLines_regularTetrahedronUnitLines :
    IsEquiangularLines (1 / 3) regularTetrahedronUnitLines ∧
    (1 / 3 : ℝ) < 1 / √(3 : ℝ) ∧
    (Fintype.card (Fin 4) : ℝ) =
      (Fintype.card (Fin 3) : ℝ) * (1 - (1 / 3 : ℝ) ^ 2) /
        (1 - (Fintype.card (Fin 3) : ℝ) * (1 / 3 : ℝ) ^ 2) ∧
    Fintype.card (Fin 4) ≤ Fintype.card (Fin 3) * (Fintype.card (Fin 3) + 1) / 2 := by
  have hE := Matrix.isETF_regularTetrahedronMatrix.1.isEquiangular
  have hsqrt_pos : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hel : IsEquiangularLines (1 / 3) regularTetrahedronUnitLines := by
    refine ⟨by norm_num, by norm_num, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
    · rw [regularTetrahedronUnitLines_def, norm_smul, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr hsqrt_pos)]
      have hnorm : ‖Matrix.frameCol Matrix.regularTetrahedronMatrix j‖ = √(3 : ℝ) := by
        rw [← Real.sqrt_sq (norm_nonneg _), hE.norm_frameCol_sq j]
      rw [hnorm, one_div_mul_cancel hsqrt_pos.ne']
    · rw [regularTetrahedronUnitLines_def, regularTetrahedronUnitLines_def, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, ← mul_assoc, ← sq, div_pow, one_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      have hinner := hE.norm_inner_frameCol_of_ne hjk
      rw [Real.norm_eq_abs] at hinner
      rw [hinner, mul_one]
  exact ⟨hel, one_div_three_lt_inv_sqrt_three, by norm_num,
    hel.card_le_choose_of_lt_one (by norm_num)⟩

end EuclideanSpace

end Papers.arxiv_2408_00810
