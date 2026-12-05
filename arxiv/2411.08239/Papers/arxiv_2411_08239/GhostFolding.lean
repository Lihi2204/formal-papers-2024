module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanling Deng, "Exact Eigenvalues and
   Eigenvectors for Some n-Dimensional Matrices", arXiv:2411.08239,
   https://arxiv.org/abs/2411.08239. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08239.Matrices

import PaperLib.Analysis.Toeplitz.Basic
import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic

/-!
# Ghost-Folding `mulVec`, Schur Reduction, and Nonvanishing Results

This module completes the matrix-vector action, Schur-complement reduction, and nonvanishing
lemmas for Sets 1–4 (`symmBandedToeplitz`, `hankelSet1`, `antiHankelSet2`, `hankelSetMixed`,
`altTridiag`), supporting Theorem 2.1, Corollary 2.2, Theorem 2.3, Corollary 3.1, and the
Section 2.1 mixed Dirichlet-Neumann remark of Quanling Deng, *Exact Eigenvalues and Eigenvectors
for Some n-Dimensional Matrices* (`arXiv:2411.08239`).

## Main declarations

* `Papers.arxiv_2411_08239.symmBandedToeplitz_sub_antiHankelSet2_mulVec`: Set 2 matrix-vector
  identity via `Fin.rev` permutation from Set 1.
* `Papers.arxiv_2411_08239.symmBandedToeplitz_add_hankelSetMixed_mulVec`: repaired mixed
  Dirichlet-Neumann matrix-vector identity from the Remark in Section 2.1.
* `Papers.arxiv_2411_08239.eigValSet1_denom_ne_zero`,
  `Papers.arxiv_2411_08239.eigValSet2_denom_ne_zero`,
  `Papers.arxiv_2411_08239.eigValSetMixed_denom_ne_zero`: denominator nonvanishing from matrix
  invertibility (`IsUnit`).
* `Papers.arxiv_2411_08239.altTridiagSchurCoeff`,
  `Papers.arxiv_2411_08239.altTridiagSchurCoeff_pos`,
  `Papers.arxiv_2411_08239.altTridiag_mulVec_apply`,
  `Papers.arxiv_2411_08239.altTridiag_mulVec_modeAltEven`,
  `Papers.arxiv_2411_08239.altTridiag_quad_coeff_ne_zero_of_isUnit`: Schur reduction and
  non-degeneracy of the quadratic eigenvalue coefficient for Sets 3 and 4.

## Source correspondence

Corresponds to the proof reductions of Theorem \ref{thm:set1}, Corollary \ref{thm:set2}, Remark
\eqref{eq:h2}/\eqref{eq:set22}, Theorem \ref{thm:set3}, and Corollary \ref{thm:set4} in
`gmevp.tex` (`arXiv:2411.08239`).

## Formalization Notes

See `README.md#formalization-notes` for the repaired formulations underlying `hankelSetMixed`
and the `altTridiag` Schur reduction.
-/

@[expose] public section

namespace Papers.arxiv_2411_08239

/-! ### 1. Set 2 and Mixed Dirichlet-Neumann Ghost-Folding Identities -/

section Set2AndMixed

/-- Permutation identity connecting `symmBandedToeplitz n m ξ - antiHankelSet2 n m ξ` to
`symmBandedToeplitz n m ξ - hankelSet1 n m ξ` via `Fin.rev`. -/
theorem symmBandedToeplitz_sub_antiHankelSet2_apply_rev (n m : ℕ) {R : Type*} [AddCommGroup R]
    (ξ : ℕ → R) (i k : Fin n) :
    (symmBandedToeplitz n m ξ - antiHankelSet2 n m ξ) i k =
      (symmBandedToeplitz n m ξ - hankelSet1 n m ξ) i.rev k.rev := by
  have hi : i.1 < n := i.isLt
  have hk : k.1 < n := k.isLt
  have hrev_sym : (symmBandedToeplitz n m ξ).IsSymm := isSymm_symmBandedToeplitz n m ξ
  have hhank_sym : (hankelSet1 n m ξ).IsSymm := isSymm_hankelSet1 n m ξ
  have hdist : ((i.rev : ℤ) - k.rev).natAbs = ((i : ℤ) - k).natAbs := by
    rw [Fin.val_rev, Fin.val_rev]
    omega
  rw [Matrix.sub_apply, Matrix.sub_apply, symmBandedToeplitz_apply, symmBandedToeplitz_apply,
    hdist, antiHankelSet2_apply]
  have hhank : hankelSet1 n m ξ k.rev i.rev = hankelSet1 n m ξ i.rev k.rev :=
    hhank_sym.apply i.rev k.rev
  rw [hhank]

/-- Core `(T^{(\xi, m)} - G^{(\xi, m)}) *ᵥ (Complex.ofReal ∘ modeSet2 n j)` identity for
Corollary 2.2 (Set 2), valid over `ℂ` for all `m ≤ n` and any `ξ : ℕ → ℂ`. -/
theorem symmBandedToeplitz_sub_antiHankelSet2_mulVec {n m : ℕ} (hm : m ≤ n) (ξ : ℕ → ℂ)
    (j : Fin n) :
    Matrix.mulVec (symmBandedToeplitz n m ξ - antiHankelSet2 n m ξ)
        (Complex.ofReal ∘ modeSet2 n j) =
      (ξ 0 + 2 * ∑ l ∈ Finset.Icc 1 m, ξ l *
        (Real.cos ((l : ℝ) * (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1 / 2))) : ℂ)) •
        (Complex.ofReal ∘ modeSet2 n j) := by
  have h1 := symmBandedToeplitz_sub_hankelSet1_mulVec hm ξ j
  ext i
  have hi := congr_fun h1 i.rev
  dsimp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hi ⊢
  rw [modeSet2_eq_comp_rev]
  simp only [Function.comp_apply]
  have hsum : (∑ k : Fin n, (symmBandedToeplitz n m ξ - antiHankelSet2 n m ξ) i k *
      (modeSet1 n j k.rev : ℂ)) =
      ∑ k : Fin n, (symmBandedToeplitz n m ξ - hankelSet1 n m ξ) i.rev k *
        (modeSet1 n j k : ℂ) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_
    rw [symmBandedToeplitz_sub_antiHankelSet2_apply_rev]
    rfl
  rw [hsum]
  exact hi

/-- Ghost-extended mixed Dirichlet-Neumann mode `g_mix : ℤ → ℝ` satisfying
`g_mix(-1 - r) = -g_mix(r)` and `g_mix(2n - 1 - r) = g_mix(r)`. -/
private noncomputable def ghostMixed (n : ℕ) (j : Fin n) (r : ℤ) : ℝ :=
  Real.sin (((j.1 : ℝ) + 1 / 2) * Real.pi * ((r : ℝ) + 1 / 2) / (n : ℝ))

private lemma ghostMixed_nonneg (n : ℕ) (j : Fin n) {k : ℕ} (hk : k < n) :
    ghostMixed n j (k : ℤ) = modeMixed n j ⟨k, hk⟩ := rfl

private lemma ghostMixed_neg_reflect (n : ℕ) (j : Fin n) (r : ℤ) :
    ghostMixed n j (-1 - r) = -ghostMixed n j r := by
  simp only [ghostMixed]
  rw [← Real.sin_neg]
  congr 1
  push_cast
  ring

private lemma ghostMixed_right_reflect (n : ℕ) (j : Fin n) (hn : 0 < n) (r : ℤ) :
    ghostMixed n j (2 * (n : ℤ) - 1 - r) = ghostMixed n j r := by
  simp only [ghostMixed]
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have harg : ((j.1 : ℝ) + 1 / 2) * Real.pi * (((2 * (n : ℤ) - 1 - r : ℤ) : ℝ) + 1 / 2) /
      (n : ℝ) =
      ((2 * j.1 + 1 : ℕ) : ℝ) * Real.pi -
        ((j.1 : ℝ) + 1 / 2) * Real.pi * ((r : ℝ) + 1 / 2) / (n : ℝ) := by
    push_cast
    field_simp
    ring
  rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  have hodd : (-1 : ℝ) ^ (2 * j.1 + 1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  rw [hodd]
  ring

private lemma ghostMixed_shift_sum (n : ℕ) (j : Fin n) (r : ℤ) (l : ℕ) :
    ghostMixed n j (r - l) + ghostMixed n j (r + l) =
      2 * Real.cos ((l : ℝ) * (((j.1 : ℝ) + 1 / 2) * Real.pi / (n : ℝ))) *
        ghostMixed n j r := by
  simp only [ghostMixed]
  have h1 : ((j.1 : ℝ) + 1 / 2) * Real.pi * (((r - l : ℤ) : ℝ) + 1 / 2) / (n : ℝ) =
      ((j.1 : ℝ) + 1 / 2) * Real.pi * ((r : ℝ) + 1 / 2) / (n : ℝ) -
        (l : ℝ) * (((j.1 : ℝ) + 1 / 2) * Real.pi / (n : ℝ)) := by
    push_cast; ring
  have h2 : ((j.1 : ℝ) + 1 / 2) * Real.pi * (((r + l : ℤ) : ℝ) + 1 / 2) / (n : ℝ) =
      ((j.1 : ℝ) + 1 / 2) * Real.pi * ((r : ℝ) + 1 / 2) / (n : ℝ) +
        (l : ℝ) * (((j.1 : ℝ) + 1 / 2) * Real.pi / (n : ℝ)) := by
    push_cast; ring
  rw [h1, h2, Real.sin_sub, Real.sin_add]
  ring

/-- Core `(T^{(\xi, m)} + H_{mix}^{(\xi, m)}) *ᵥ (Complex.ofReal ∘ modeMixed n j)` identity for
the repaired Section 2.1 Remark (dirichlet-left / neumann-right), valid over `ℂ` for all `m ≤ n`.
Note that the eigenvalue frequency is `(j + 1/2) * π / n` (`j : Fin n`). -/
theorem symmBandedToeplitz_add_hankelSetMixed_mulVec {n m : ℕ} (hm : m ≤ n) (ξ : ℕ → ℂ)
    (j : Fin n) :
    Matrix.mulVec (symmBandedToeplitz n m ξ + hankelSetMixed n m ξ)
        (Complex.ofReal ∘ modeMixed n j) =
      (ξ 0 + 2 * ∑ l ∈ Finset.Icc 1 m, ξ l *
        (Real.cos ((l : ℝ) * (((j.1 : ℝ) + 1 / 2) * Real.pi / (n : ℝ))) : ℂ)) •
        (Complex.ofReal ∘ modeMixed n j) := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt j.isLt
  ext i
  dsimp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  have hsum_split :
      (∑ k : Fin n, (symmBandedToeplitz n m ξ + hankelSetMixed n m ξ) i k *
        (modeMixed n j k : ℂ)) =
      ξ 0 * (modeMixed n j i : ℂ) +
        ∑ l ∈ Finset.Icc 1 m, ξ l *
          ((ghostMixed n j ((i.1 : ℤ) - l) : ℂ) + (ghostMixed n j ((i.1 : ℤ) + l) : ℂ)) := by
    let term : ℕ → Fin n → ℂ := fun l k ↦
      if l = 0 then (if i = k then ξ 0 else 0)
      else
        ξ l * ((if k.1 + l = i.1 then (1 : ℂ) else 0) +
          (if i.1 + l = k.1 then 1 else 0) -
          (if i.1 + k.1 + 1 = l then 1 else 0) +
          (if (n - 1 - i.1) + (n - 1 - k.1) + 1 = l then 1 else 0))
    have hentry : ∀ k : Fin n,
        (symmBandedToeplitz n m ξ + hankelSetMixed n m ξ) i k =
          ∑ l ∈ Finset.range (m + 1), term l k := fun k ↦ by
      rw [Matrix.add_apply, symmBandedToeplitz_apply, hankelSetMixed_apply]
      have hk1 : ∀ l ∈ Finset.range (m + 1),
          (if l = 0 then (if i = k then ξ 0 else 0)
          else ξ l * ((if k.1 + l = i.1 then (1 : ℂ) else 0) +
            (if i.1 + l = k.1 then 1 else 0))) =
          if l = ((i : ℤ) - k).natAbs then ξ ((i : ℤ) - k).natAbs else 0 := fun l _ ↦ by
        by_cases hl0 : l = 0
        · subst hl0
          have heq0 : ((i : ℤ) - k).natAbs = 0 ↔ i = k := by
            rw [Fin.ext_iff]; omega
          by_cases hik : i = k
          · have hnat : ((i : ℤ) - k).natAbs = 0 := heq0.mpr hik
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hik h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hnat.symm h), hnat]
          · have hnat : 0 ≠ ((i : ℤ) - k).natAbs := fun h ↦ hik (heq0.mp h.symm)
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hik),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hnat)]
        · have hdist : k.1 + l = i.1 ∨ i.1 + l = k.1 ↔ l = ((i : ℤ) - k).natAbs := by omega
          by_cases hl : l = ((i : ℤ) - k).natAbs
          · subst hl
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl0)]
            rcases hdist.mpr rfl with hlo | hup
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlo h),
                ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero, mul_one,
                ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
            · rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
                ite_eq_left_iff.mpr (fun h ↦ absurd hup h), zero_add, mul_one,
                ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl0),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hl)]
            have hnot : ¬ (k.1 + l = i.1 ∨ i.1 + l = k.1) := mt hdist.mp hl
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Or.inl h) hnot),
              ite_eq_right_iff.mpr (fun h ↦ absurd (Or.inr h) hnot), add_zero, mul_zero]
      have hexp : (∑ l ∈ Finset.range (m + 1), term l k) =
          (∑ l ∈ Finset.range (m + 1),
            (if l = 0 then (if i = k then ξ 0 else 0)
            else ξ l * ((if k.1 + l = i.1 then (1 : ℂ) else 0) +
              (if i.1 + l = k.1 then 1 else 0)))) +
          (∑ l ∈ Finset.range (m + 1),
            if l = 0 then (0 : ℂ)
            else -(ξ l * (if i.1 + k.1 + 1 = l then 1 else 0))) +
          (∑ l ∈ Finset.range (m + 1),
            if l = 0 then (0 : ℂ)
            else ξ l * (if (n - 1 - i.1) + (n - 1 - k.1) + 1 = l then 1 else 0)) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        dsimp only [term]
        split_ifs <;> ring
      rw [hexp]
      have hs1 : (∑ l ∈ Finset.range (m + 1),
          (if l = 0 then (if i = k then ξ 0 else 0)
          else ξ l * ((if k.1 + l = i.1 then (1 : ℂ) else 0) +
            (if i.1 + l = k.1 then 1 else 0)))) =
          if ((i : ℤ) - k).natAbs ≤ m then ξ ((i : ℤ) - k).natAbs else 0 := by
        rw [Finset.sum_congr rfl hk1]
        simp [Finset.mem_range]
      have hs2 : (∑ l ∈ Finset.range (m + 1),
          (if l = 0 then (0 : ℂ) else -(ξ l * (if i.1 + k.1 + 1 = l then 1 else 0)))) =
          if i.1 + k.1 + 1 ≤ m then -ξ (i.1 + k.1 + 1) else 0 := by
        have hk2 : ∀ l ∈ Finset.range (m + 1),
            (if l = 0 then (0 : ℂ) else -(ξ l * (if i.1 + k.1 + 1 = l then 1 else 0))) =
            if l = i.1 + k.1 + 1 then -ξ (i.1 + k.1 + 1) else 0 := fun l _ ↦ by
          by_cases hl0 : l = 0
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hl0 h),
              ite_eq_right_iff.mpr (fun h ↦ by omega)]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl0)]
            by_cases h : l = i.1 + k.1 + 1
            · subst h; simp
            · have hne : i.1 + k.1 + 1 ≠ l := Ne.symm h
              simp [h, hne]
        rw [Finset.sum_congr rfl hk2]
        simp [Finset.mem_range]
      have hs3 : (∑ l ∈ Finset.range (m + 1),
          (if l = 0 then (0 : ℂ) else
            ξ l * (if (n - 1 - i.1) + (n - 1 - k.1) + 1 = l then 1 else 0))) =
          if (n - 1 - i.1) + (n - 1 - k.1) + 1 ≤ m then
            ξ ((n - 1 - i.1) + (n - 1 - k.1) + 1) else 0 := by
        have hk3 : ∀ l ∈ Finset.range (m + 1),
            (if l = 0 then (0 : ℂ) else
              ξ l * (if (n - 1 - i.1) + (n - 1 - k.1) + 1 = l then 1 else 0)) =
            if l = (n - 1 - i.1) + (n - 1 - k.1) + 1 then
              ξ ((n - 1 - i.1) + (n - 1 - k.1) + 1) else 0 := fun l _ ↦ by
          by_cases hl0 : l = 0
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hl0 h),
              ite_eq_right_iff.mpr (fun h ↦ by omega)]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl0)]
            by_cases h : l = (n - 1 - i.1) + (n - 1 - k.1) + 1
            · subst h; simp
            · have hne : (n - 1 - i.1) + (n - 1 - k.1) + 1 ≠ l := Ne.symm h
              simp [h, hne]
        rw [Finset.sum_congr rfl hk3]
        simp [Finset.mem_range]
      rw [hs1, hs2, hs3]
      ring
    simp_rw [hentry, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
    have hzero : (∑ k : Fin n, term 0 k * (modeMixed n j k : ℂ)) =
        ξ 0 * (modeMixed n j i : ℂ) := by
      have hk0 : ∀ k : Fin n, term 0 k * (modeMixed n j k : ℂ) =
          if k = i then ξ 0 * (modeMixed n j i : ℂ) else 0 := fun k ↦ by
        dsimp only [term]
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki, Ne.symm hki]
      simp_rw [hk0, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hzero]
    congr 1
    rw [show Finset.Ico 1 (m + 1) = Finset.Icc 1 m from rfl]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl_ge : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hl_le : l ≤ m := (Finset.mem_Icc.mp hl).2
    have hl0 : l ≠ 0 := by omega
    have hsplit : (∑ k : Fin n, term l k * (modeMixed n j k : ℂ)) =
        ξ l * ((∑ k : Fin n, ((if k.1 + l = i.1 then (modeMixed n j k : ℂ) else 0) -
          (if i.1 + k.1 + 1 = l then (modeMixed n j k : ℂ) else 0))) +
          (∑ k : Fin n, ((if i.1 + l = k.1 then (modeMixed n j k : ℂ) else 0) +
          (if (n - 1 - i.1) + (n - 1 - k.1) + 1 = l then (modeMixed n j k : ℂ) else 0)))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [term]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl0)]
      split_ifs <;> ring
    rw [hsplit]
    congr 1
    have hL : (∑ k : Fin n, ((if k.1 + l = i.1 then (modeMixed n j k : ℂ) else 0) -
        (if i.1 + k.1 + 1 = l then (modeMixed n j k : ℂ) else 0))) =
        (ghostMixed n j ((i.1 : ℤ) - l) : ℂ) := by
      by_cases hil : l ≤ i.1
      · have hlt : i.1 - l < n := by omega
        have hpos : ∀ k : Fin n, (if k.1 + l = i.1 then (modeMixed n j k : ℂ) else 0) =
            if k = ⟨i.1 - l, hlt⟩ then (modeMixed n j ⟨i.1 - l, hlt⟩ : ℂ) else 0 := fun k ↦ by
          by_cases hk : k = ⟨i.1 - l, hlt⟩
          · subst hk; simp [show (i.1 - l) + l = i.1 by omega]
          · have hkval : k.1 + l ≠ i.1 := fun h ↦ hk (Fin.ext (by dsimp; omega))
            simp [hk, hkval]
        have hneg : ∀ k : Fin n,
            (if i.1 + k.1 + 1 = l then (modeMixed n j k : ℂ) else 0) = 0 :=
          fun k ↦ ite_eq_right_iff.mpr fun h ↦ by omega
        simp_rw [Finset.sum_sub_distrib, hpos, hneg, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Finset.sum_const_zero, sub_zero]
        rw [show ((i.1 : ℤ) - l) = ((i.1 - l : ℕ) : ℤ) by omega, ghostMixed_nonneg n j hlt]
      · have hlt : l - i.1 - 1 < n := by omega
        have hpos : ∀ k : Fin n, (if k.1 + l = i.1 then (modeMixed n j k : ℂ) else 0) = 0 :=
          fun k ↦ ite_eq_right_iff.mpr fun h ↦ by omega
        have hneg : ∀ k : Fin n, (if i.1 + k.1 + 1 = l then (modeMixed n j k : ℂ) else 0) =
            if k = ⟨l - i.1 - 1, hlt⟩ then (modeMixed n j ⟨l - i.1 - 1, hlt⟩ : ℂ) else 0 :=
          fun k ↦ by
            by_cases hk : k = ⟨l - i.1 - 1, hlt⟩
            · subst hk; simp [show i.1 + (l - i.1 - 1) + 1 = l by omega]
            · have hkval : i.1 + k.1 + 1 ≠ l := fun h ↦ hk (Fin.ext (by dsimp; omega))
              simp [hk, hkval]
        simp_rw [Finset.sum_sub_distrib, hpos, hneg, Finset.sum_const_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, zero_sub]
        have hgh : ghostMixed n j ((i.1 : ℤ) - l) = -modeMixed n j ⟨l - i.1 - 1, hlt⟩ := by
          rw [← ghostMixed_nonneg n j hlt,
            ← ghostMixed_neg_reflect n j ((l - i.1 - 1 : ℕ) : ℤ)]
          congr 1
          omega
        rw [hgh, Complex.ofReal_neg]
    have hR : (∑ k : Fin n, ((if i.1 + l = k.1 then (modeMixed n j k : ℂ) else 0) +
        (if (n - 1 - i.1) + (n - 1 - k.1) + 1 = l then (modeMixed n j k : ℂ) else 0))) =
        (ghostMixed n j ((i.1 : ℤ) + l) : ℂ) := by
      have hi : i.1 < n := i.isLt
      by_cases hil : i.1 + l < n
      · have hpos : ∀ k : Fin n, (if i.1 + l = k.1 then (modeMixed n j k : ℂ) else 0) =
            if k = ⟨i.1 + l, hil⟩ then (modeMixed n j ⟨i.1 + l, hil⟩ : ℂ) else 0 := fun k ↦ by
          by_cases hk : k = ⟨i.1 + l, hil⟩
          · subst hk; simp
          · have hkval : i.1 + l ≠ k.1 := fun h ↦ hk (Fin.ext (by dsimp; exact h.symm))
            simp [hk, hkval]
        have hneg : ∀ k : Fin n,
            (if (n - 1 - i.1) + (n - 1 - k.1) + 1 = l then (modeMixed n j k : ℂ) else 0) = 0 :=
          fun k ↦ by
            have hk := k.isLt
            exact ite_eq_right_iff.mpr fun h ↦ by omega
        simp_rw [Finset.sum_add_distrib, hpos, hneg, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Finset.sum_const_zero, add_zero]
        rw [show ((i.1 : ℤ) + l) = ((i.1 + l : ℕ) : ℤ) by omega, ghostMixed_nonneg n j hil]
      · have hlt : 2 * n - 1 - (i.1 + l) < n := by omega
        have hpos : ∀ k : Fin n, (if i.1 + l = k.1 then (modeMixed n j k : ℂ) else 0) = 0 :=
          fun k ↦ by
            have hk := k.isLt
            exact ite_eq_right_iff.mpr fun h ↦ by omega
        have hneg : ∀ k : Fin n,
            (if (n - 1 - i.1) + (n - 1 - k.1) + 1 = l then (modeMixed n j k : ℂ) else 0) =
            if k = ⟨2 * n - 1 - (i.1 + l), hlt⟩ then
              (modeMixed n j ⟨2 * n - 1 - (i.1 + l), hlt⟩ : ℂ) else 0 := fun k ↦ by
          have hklt := k.isLt
          by_cases hk : k = ⟨2 * n - 1 - (i.1 + l), hlt⟩
          · subst hk
            simp [show (n - 1 - i.1) + (n - 1 - (2 * n - 1 - (i.1 + l))) + 1 = l by omega]
          · have hkval : (n - 1 - i.1) + (n - 1 - k.1) + 1 ≠ l :=
              fun h ↦ hk (Fin.ext (by dsimp; omega))
            simp [hk, hkval]
        simp_rw [Finset.sum_add_distrib, hpos, hneg, Finset.sum_const_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, zero_add]
        have hgh : ghostMixed n j ((i.1 : ℤ) + l) =
            modeMixed n j ⟨2 * n - 1 - (i.1 + l), hlt⟩ := by
          rw [← ghostMixed_nonneg n j hlt,
            ← ghostMixed_right_reflect n j hn_pos ((2 * n - 1 - (i.1 + l) : ℕ) : ℤ)]
          congr 1
          omega
        rw [hgh]
    rw [hL, hR]
  rw [hsum_split]
  have hfold : ∀ l ∈ Finset.Icc 1 m,
      ξ l * ((ghostMixed n j ((i.1 : ℤ) - l) : ℂ) + (ghostMixed n j ((i.1 : ℤ) + l) : ℂ)) =
      2 * (ξ l *
        (Real.cos ((l : ℝ) * (((j.1 : ℝ) + 1 / 2) * Real.pi / (n : ℝ))) : ℂ)) *
        (modeMixed n j i : ℂ) := fun l _ ↦ by
    have hr := ghostMixed_shift_sum n j (i.1 : ℤ) l
    have h0 : ghostMixed n j (i.1 : ℤ) = modeMixed n j i := rfl
    rw [h0] at hr
    have hc := congrArg Complex.ofReal hr
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] at hc
    rw [hc]
    ring
  rw [Finset.sum_congr rfl hfold, ← Finset.sum_mul, ← Finset.mul_sum, add_mul]
  ring

/-- Generic eigenvalue denominator helper: if `M *ᵥ v = d • v` with `M` invertible and `v ≠ 0`,
then `d ≠ 0`. -/
theorem eigval_ne_zero_of_isUnit_of_mulVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : IsUnit M) {v : Fin n → ℂ} (hv : v ≠ 0) {d : ℂ} (hMv : Matrix.mulVec M v = d • v) :
    d ≠ 0 := by
  intro hd0
  rw [hd0, zero_smul] at hMv
  rcases hM.exists_left_inv with ⟨M', hM'⟩
  have hv0 : v = 0 := by
    calc
      v = Matrix.mulVec (1 : Matrix (Fin n) (Fin n) ℂ) v := (Matrix.one_mulVec v).symm
      _ = Matrix.mulVec (M' * M) v := by rw [hM']
      _ = Matrix.mulVec M' (Matrix.mulVec M v) := (Matrix.mulVec_mulVec v M' M).symm
      _ = Matrix.mulVec M' 0 := by rw [hMv]
      _ = 0 := Matrix.mulVec_zero M'
  exact hv hv0

/-- Nonvanishing of the Set 1 / Set 2 eigenvalue denominator whenever
`symmBandedToeplitz n m β - hankelSet1 n m β` is invertible (`m ≤ n`). -/
theorem eigValSet1_denom_ne_zero {n m : ℕ} (hm : m ≤ n) {β : ℕ → ℂ}
    (hB : IsUnit (symmBandedToeplitz n m β - hankelSet1 n m β)) (j : Fin n) :
    β 0 + 2 * ∑ l ∈ Finset.Icc 1 m, β l *
      (Real.cos ((l : ℝ) * (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1 / 2))) : ℂ) ≠ 0 :=
  eigval_ne_zero_of_isUnit_of_mulVec hB (ofReal_comp_modeSet1_ne_zero n j)
    (symmBandedToeplitz_sub_hankelSet1_mulVec hm β j)

/-- Nonvanishing of the Set 2 eigenvalue denominator whenever
`symmBandedToeplitz n m β - antiHankelSet2 n m β` is invertible (`m ≤ n`). -/
theorem eigValSet2_denom_ne_zero {n m : ℕ} (hm : m ≤ n) {β : ℕ → ℂ}
    (hB : IsUnit (symmBandedToeplitz n m β - antiHankelSet2 n m β)) (j : Fin n) :
    β 0 + 2 * ∑ l ∈ Finset.Icc 1 m, β l *
      (Real.cos ((l : ℝ) * (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1 / 2))) : ℂ) ≠ 0 :=
  eigval_ne_zero_of_isUnit_of_mulVec hB (ofReal_comp_modeSet2_ne_zero n j)
    (symmBandedToeplitz_sub_antiHankelSet2_mulVec hm β j)

/-- Nonvanishing of the repaired mixed-BC eigenvalue denominator whenever
`symmBandedToeplitz n m β + hankelSetMixed n m β` is invertible (`m ≤ n`). -/
theorem eigValSetMixed_denom_ne_zero {n m : ℕ} (hm : m ≤ n) {β : ℕ → ℂ}
    (hB : IsUnit (symmBandedToeplitz n m β + hankelSetMixed n m β)) (j : Fin n) :
    β 0 + 2 * ∑ l ∈ Finset.Icc 1 m, β l *
      (Real.cos ((l : ℝ) * (((j.1 : ℝ) + 1 / 2) * Real.pi / (n : ℝ))) : ℂ) ≠ 0 :=
  eigval_ne_zero_of_isUnit_of_mulVec hB (ofReal_comp_modeMixed_ne_zero n j)
    (symmBandedToeplitz_add_hankelSetMixed_mulVec hm β j)

end Set2AndMixed

/-! ### 2. Sets 3 & 4 Schur Reduction and Quadratic Eigenvalue Identity -/

section AltTridiagSchur

/-- Coupling eigenvalue factor `c_{m, j} = 2 + 2 cos((j + 1) π / (m + 1/2))` of the `(m × m)`
Schur tridiagonal matrix `J_m` with `1` on off-diagonals and diagonal `(1, 2, …, 2)`. -/
noncomputable def altTridiagSchurCoeff (m : ℕ) (j : Fin m) : ℝ :=
  2 + 2 * Real.cos (((j.1 : ℝ) + 1) * Real.pi / ((m : ℝ) + 1 / 2))

/-- Definitional expansion of `altTridiagSchurCoeff`. -/
theorem altTridiagSchurCoeff_def (m : ℕ) (j : Fin m) :
    altTridiagSchurCoeff m j =
      2 + 2 * Real.cos (((j.1 : ℝ) + 1) * Real.pi / ((m : ℝ) + 1 / 2)) :=
  rfl

/-- Strict positivity of `altTridiagSchurCoeff m j` for all `j : Fin m`. -/
theorem altTridiagSchurCoeff_pos (m : ℕ) (j : Fin m) : 0 < altTridiagSchurCoeff m j := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 / 2 := by positivity
  have hj_pos : 0 < ((j.1 : ℝ) + 1) * Real.pi / ((m : ℝ) + 1 / 2) := by positivity
  have hj_lt : ((j.1 : ℝ) + 1) * Real.pi / ((m : ℝ) + 1 / 2) < Real.pi := by
    rw [div_lt_iff₀ hm_pos]
    have hj : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.isLt
    nlinarith [Real.pi_pos]
  have hcos : -1 < Real.cos (((j.1 : ℝ) + 1) * Real.pi / ((m : ℝ) + 1 / 2)) := by
    by_contra hle
    push Not at hle
    have hge := Real.neg_one_le_cos (((j.1 : ℝ) + 1) * Real.pi / ((m : ℝ) + 1 / 2))
    have hceq : Real.cos (((j.1 : ℝ) + 1) * Real.pi / ((m : ℝ) + 1 / 2)) = -1 :=
      le_antisymm hle hge
    have hsin : Real.sin (((j.1 : ℝ) + 1) * Real.pi / ((m : ℝ) + 1 / 2)) ^ 2 = 0 := by
      have h1 := Real.sin_sq_add_cos_sq (((j.1 : ℝ) + 1) * Real.pi / ((m : ℝ) + 1 / 2))
      rw [hceq] at h1
      linarith
    have hs0 : Real.sin (((j.1 : ℝ) + 1) * Real.pi / ((m : ℝ) + 1 / 2)) = 0 :=
      sq_eq_zero_iff.mp hsin
    exact (Real.sin_pos_of_pos_of_lt_pi hj_pos hj_lt).ne' hs0
  dsimp [altTridiagSchurCoeff]
  linarith

private lemma sum_eq_diag_pred_succ {n : ℕ} (i : Fin n) (g : Fin n → ℂ)
    (hg : ∀ p : Fin n, p ≠ i → p.1 + 1 ≠ i.1 → i.1 + 1 ≠ p.1 → g p = 0) :
    ∑ p : Fin n, g p =
      g i + (if h : 0 < i.1 then g ⟨i.1 - 1, by omega⟩ else 0) +
        (if h : i.1 + 1 < n then g ⟨i.1 + 1, h⟩ else 0) := by
  have hpt : ∀ p : Fin n, g p =
      (if p = i then g i else 0) +
      (if h : 0 < i.1 then
        if p = ⟨i.1 - 1, by omega⟩ then g ⟨i.1 - 1, by omega⟩ else 0
      else 0) +
      (if h : i.1 + 1 < n then
        if p = ⟨i.1 + 1, h⟩ then g ⟨i.1 + 1, h⟩ else 0
      else 0) := fun p ↦ by
    by_cases hpi : p = i
    · subst hpi
      have h1 : ∀ hp0 : 0 < p.1, p ≠ ⟨p.1 - 1, by omega⟩ := fun _ heq ↦ by
        have := congrArg Fin.val heq; dsimp at this; omega
      have h2 : ∀ hp1 : p.1 + 1 < n, p ≠ ⟨p.1 + 1, hp1⟩ := fun _ heq ↦ by
        have := congrArg Fin.val heq; dsimp at this; omega
      rw [ite_eq_left rfl]
      by_cases hp0 : 0 < p.1
      · rw [dite_eq_left hp0, ite_eq_right (h1 hp0)]
        by_cases hp1 : p.1 + 1 < n
        · rw [dite_eq_left hp1, ite_eq_right (h2 hp1), add_zero, add_zero]
        · rw [dite_eq_right hp1, add_zero, add_zero]
      · rw [dite_eq_right hp0]
        by_cases hp1 : p.1 + 1 < n
        · rw [dite_eq_left hp1, ite_eq_right (h2 hp1), add_zero, add_zero]
        · rw [dite_eq_right hp1, add_zero, add_zero]
    · rw [ite_eq_right hpi]
      by_cases hpred : p.1 + 1 = i.1
      · have hi0 : 0 < i.1 := by omega
        have heq1 : p = ⟨i.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have h2 : ∀ hi1 : i.1 + 1 < n, (⟨i.1 - 1, by omega⟩ : Fin n) ≠ ⟨i.1 + 1, hi1⟩ :=
          fun _ h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        rw [dite_eq_left hi0, ite_eq_left heq1, heq1]
        by_cases hi1 : i.1 + 1 < n
        · rw [dite_eq_left hi1, ite_eq_right (h2 hi1), zero_add, add_zero]
        · rw [dite_eq_right hi1, zero_add, add_zero]
      · by_cases hsucc : i.1 + 1 = p.1
        · have hi1 : i.1 + 1 < n := by omega
          have heq2 : p = ⟨i.1 + 1, hi1⟩ := Fin.ext hsucc.symm
          have h1 : ∀ hi0 : 0 < i.1, (⟨i.1 + 1, hi1⟩ : Fin n) ≠ ⟨i.1 - 1, by omega⟩ :=
            fun _ h ↦ by have := congrArg Fin.val h; dsimp at this; omega
          rw [dite_eq_left hi1, ite_eq_left heq2, heq2]
          by_cases hi0 : 0 < i.1
          · rw [dite_eq_left hi0, ite_eq_right (h1 hi0), zero_add, zero_add]
          · rw [dite_eq_right hi0, zero_add, zero_add]
        · rw [hg p hpi hpred hsucc]
          by_cases hi0 : 0 < i.1 <;> by_cases hi1 : i.1 + 1 < n
          · have hne1 : p ≠ ⟨i.1 - 1, by omega⟩ := fun h ↦ hpred (by
              have := congrArg Fin.val h; dsimp at this; omega)
            have hne2 : p ≠ ⟨i.1 + 1, hi1⟩ := fun h ↦ hsucc (by
              have := congrArg Fin.val h; dsimp at this; omega)
            rw [dite_eq_left hi0, ite_eq_right hne1, dite_eq_left hi1, ite_eq_right hne2,
              add_zero, add_zero]
          · have hne1 : p ≠ ⟨i.1 - 1, by omega⟩ := fun h ↦ hpred (by
              have := congrArg Fin.val h; dsimp at this; omega)
            rw [dite_eq_left hi0, ite_eq_right hne1, dite_eq_right hi1, add_zero, add_zero]
          · have hne2 : p ≠ ⟨i.1 + 1, hi1⟩ := fun h ↦ hsucc (by
              have := congrArg Fin.val h; dsimp at this; omega)
            rw [dite_eq_right hi0, dite_eq_left hi1, ite_eq_right hne2, add_zero, add_zero]
          · rw [dite_eq_right hi0, dite_eq_right hi1, add_zero, add_zero]
  rw [Finset.sum_congr rfl (fun p _ ↦ hpt p)]
  simp_rw [Finset.sum_add_distrib]
  have hs0 : (∑ p : Fin n, if p = i then g i else 0) = g i := by simp
  have hs1 : (∑ p : Fin n, if h : 0 < i.1 then
      if p = ⟨i.1 - 1, by omega⟩ then g ⟨i.1 - 1, by omega⟩ else 0 else 0) =
      if h : 0 < i.1 then g ⟨i.1 - 1, by omega⟩ else 0 := by
    by_cases h0 : 0 < i.1 <;> simp [h0]
  have hs2 : (∑ p : Fin n, if h : i.1 + 1 < n then
      if p = ⟨i.1 + 1, h⟩ then g ⟨i.1 + 1, h⟩ else 0 else 0) =
      if h : i.1 + 1 < n then g ⟨i.1 + 1, h⟩ else 0 := by
    by_cases h1 : i.1 + 1 < n <;> simp [h1]
  rw [hs0, hs1, hs2]

/-- Explicit `(m × m)` Schur factor identity on `modeSet1 m j` with `(1, 2, …, 2)` on the main
diagonal and `1` on off-diagonals: equals `(2 + 2 cos((j+1)π/(m+1/2))) • modeSet1 m j`. -/
private lemma schurTridiag_mulVec_modeSet1 {m : ℕ} (j : Fin m) (k : Fin m) :
    (if h : 0 < k.1 then (modeSet1 m j k : ℂ) + (modeSet1 m j ⟨k.1 - 1, by omega⟩ : ℂ) else 0) +
      (modeSet1 m j k + if h : k.1 + 1 < m then (modeSet1 m j ⟨k.1 + 1, h⟩ : ℂ) else 0) =
      (altTridiagSchurCoeff m j : ℂ) * (modeSet1 m j k : ℂ) := by
  have hm : 1 ≤ m := Nat.one_le_of_lt j.isLt
  let ξ : ℕ → ℂ := fun l ↦ if l = 0 then 2 else if l = 1 then 1 else 0
  have h1 := symmBandedToeplitz_sub_hankelSet1_mulVec (n := m) (m := 1) hm ξ j
  have hk := congr_fun h1 k
  dsimp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hk
  have hrow := sum_eq_diag_pred_succ k
    (fun r ↦ (symmBandedToeplitz m 1 ξ - hankelSet1 m 1 ξ) k r * (modeSet1 m j r : ℂ))
    (fun r hne hp hs ↦ by
      have hklt : k.1 < m := k.isLt
      have hrlt : r.1 < m := r.isLt
      have hkval : k.1 ≠ r.1 := fun h ↦ hne (Fin.ext h.symm)
      have hgt : ¬(((k : ℤ) - r).natAbs ≤ 1) := by omega
      have hnot1 : ¬(k.1 + r.1 + 1 ≤ 1) := by omega
      have hnot2 : ¬((m - 1 - k.1) + (m - 1 - r.1) + 2 ≤ 1) := by omega
      rw [Matrix.sub_apply, symmBandedToeplitz_apply, hankelSet1_apply,
        ite_eq_right hgt, ite_eq_right hnot1, ite_eq_right hnot2, add_zero, sub_zero, zero_mul])
  have hdiag : (symmBandedToeplitz m 1 ξ - hankelSet1 m 1 ξ) k k =
      if k.1 = 0 then 1 else 2 := by
    rw [Matrix.sub_apply, symmBandedToeplitz_apply, hankelSet1_apply]
    have h0 : ((k : ℤ) - k).natAbs = 0 := by simp
    have h2 : ¬((m - 1 - k.1) + (m - 1 - k.1) + 2 ≤ 1) := by omega
    rw [h0, ite_eq_left (by omega : 0 ≤ 1), ite_eq_right h2, add_zero]
    by_cases hk0 : k.1 = 0
    · rw [ite_eq_left (by omega : k.1 + k.1 + 1 ≤ 1)]
      simp only [hk0, ↓reduceIte, ξ]
      norm_num
    · rw [ite_eq_right (by omega : ¬(k.1 + k.1 + 1 ≤ 1)), sub_zero]
      simp only [hk0, ↓reduceIte, ξ]
  have hpred : ∀ h : 0 < k.1,
      (symmBandedToeplitz m 1 ξ - hankelSet1 m 1 ξ) k ⟨k.1 - 1, by omega⟩ = 1 := fun h ↦ by
    rw [Matrix.sub_apply, symmBandedToeplitz_apply, hankelSet1_apply]
    have h1d : ((k : ℤ) - (⟨k.1 - 1, by omega⟩ : Fin m)).natAbs = 1 := by
      change ((k.1 : ℤ) - ((k.1 - 1 : ℕ) : ℤ)).natAbs = 1; omega
    have h1a : ¬(k.1 + (k.1 - 1) + 1 ≤ 1) := by omega
    have h2a : ¬((m - 1 - k.1) + (m - 1 - (k.1 - 1)) + 2 ≤ 1) := by omega
    rw [h1d, ite_eq_left (le_refl 1), ite_eq_right h1a, ite_eq_right h2a, add_zero, sub_zero]
    dsimp [ξ]
  have hsucc : ∀ h : k.1 + 1 < m,
      (symmBandedToeplitz m 1 ξ - hankelSet1 m 1 ξ) k ⟨k.1 + 1, h⟩ = 1 := fun h ↦ by
    rw [Matrix.sub_apply, symmBandedToeplitz_apply, hankelSet1_apply]
    have h1d : ((k : ℤ) - (⟨k.1 + 1, h⟩ : Fin m)).natAbs = 1 := by
      change ((k.1 : ℤ) - ((k.1 + 1 : ℕ) : ℤ)).natAbs = 1; omega
    have h1a : ¬(k.1 + (k.1 + 1) + 1 ≤ 1) := by omega
    have h2a : ¬((m - 1 - k.1) + (m - 1 - (k.1 + 1)) + 2 ≤ 1) := by omega
    rw [h1d, ite_eq_left (le_refl 1), ite_eq_right h1a, ite_eq_right h2a, add_zero, sub_zero]
    dsimp [ξ]
  have hlhs : (if h : 0 < k.1 then (modeSet1 m j k : ℂ) + (modeSet1 m j ⟨k.1 - 1, by omega⟩ : ℂ)
      else 0) +
      (modeSet1 m j k + if h : k.1 + 1 < m then (modeSet1 m j ⟨k.1 + 1, h⟩ : ℂ) else 0) =
      ∑ r : Fin m, (symmBandedToeplitz m 1 ξ - hankelSet1 m 1 ξ) k r *
        (modeSet1 m j r : ℂ) := by
    rw [hrow, hdiag]
    have hp_term : (if h : 0 < k.1 then
        (symmBandedToeplitz m 1 ξ - hankelSet1 m 1 ξ) k ⟨k.1 - 1, by omega⟩ *
          (modeSet1 m j ⟨k.1 - 1, by omega⟩ : ℂ)
        else 0) =
        if h : 0 < k.1 then (modeSet1 m j ⟨k.1 - 1, by omega⟩ : ℂ) else 0 := by
      by_cases h0 : 0 < k.1
      · rw [dite_eq_left h0, dite_eq_left h0, hpred h0, one_mul]
      · rw [dite_eq_right h0, dite_eq_right h0]
    have hs_term : (if h : k.1 + 1 < m then
        (symmBandedToeplitz m 1 ξ - hankelSet1 m 1 ξ) k ⟨k.1 + 1, h⟩ *
          (modeSet1 m j ⟨k.1 + 1, h⟩ : ℂ)
        else 0) =
        if h : k.1 + 1 < m then (modeSet1 m j ⟨k.1 + 1, h⟩ : ℂ) else 0 := by
      by_cases h1 : k.1 + 1 < m
      · rw [dite_eq_left h1, dite_eq_left h1, hsucc h1, one_mul]
      · rw [dite_eq_right h1, dite_eq_right h1]
    rw [hp_term, hs_term]
    by_cases hk0 : k.1 = 0
    · have hk0' : ¬(0 < k.1) := by omega
      simp only [hk0, ↓reduceIte, Nat.not_lt_zero, ↓reduceDIte, one_mul, zero_add]
      ring
    · have hk0' : 0 < k.1 := by omega
      simp only [hk0, hk0', ↓reduceIte, ↓reduceDIte]
      ring
  have hrhs : (ξ 0 + 2 * ∑ l ∈ Finset.Icc 1 1, ξ l *
      (Real.cos ((l : ℝ) * (((j.1 : ℝ) + 1) * Real.pi / ((m : ℝ) + 1 / 2))) : ℂ)) =
      (altTridiagSchurCoeff m j : ℂ) := by
    simp [ξ, altTridiagSchurCoeff, Complex.ofReal_add, Complex.ofReal_mul]
  rw [hlhs, hk, hrhs]

/-- Entrywise `mulVec` formula for `altTridiag n ξ` acting on any vector `x : Fin n → ℂ`. -/
theorem altTridiag_mulVec_apply (n : ℕ) (ξ : ℕ → ℂ) (x : Fin n → ℂ) (i : Fin n) :
    Matrix.mulVec (altTridiag n ξ) x i =
      (if i.1 % 2 = 0 then ξ 0 else ξ 2) * x i +
      (if i.1 % 2 = 0 then ξ 1 else ξ 3) *
        ((if h : 0 < i.1 then x ⟨i.1 - 1, by omega⟩ else 0) +
          (if h : i.1 + 1 < n then x ⟨i.1 + 1, h⟩ else 0)) := by
  dsimp only [Matrix.mulVec, dotProduct]
  have hrow := sum_eq_diag_pred_succ i (fun p ↦ altTridiag n ξ i p * x p)
    (fun p hne hp hs ↦ by
      have hip : i ≠ p := Ne.symm hne
      have hnot : ¬(i.1 + 1 = p.1 ∨ p.1 + 1 = i.1) := fun h ↦ h.elim hs hp
      rw [altTridiag_apply, ite_eq_right hip, ite_eq_right hnot, zero_mul])
  rw [hrow, altTridiag_apply, ite_eq_left rfl]
  have hp_term : (if h : 0 < i.1 then altTridiag n ξ i ⟨i.1 - 1, by omega⟩ * x ⟨i.1 - 1, by omega⟩
      else 0) =
      (if i.1 % 2 = 0 then ξ 1 else ξ 3) *
        if h : 0 < i.1 then x ⟨i.1 - 1, by omega⟩ else 0 := by
    by_cases h0 : 0 < i.1
    · have hip : i ≠ ⟨i.1 - 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have hadj : i.1 + 1 = i.1 - 1 ∨ (i.1 - 1) + 1 = i.1 := Or.inr (by omega)
      rw [dite_eq_left h0, dite_eq_left h0, altTridiag_apply, ite_eq_right hip, ite_eq_left hadj]
    · rw [dite_eq_right h0, dite_eq_right h0, mul_zero]
  have hs_term : (if h : i.1 + 1 < n then altTridiag n ξ i ⟨i.1 + 1, h⟩ * x ⟨i.1 + 1, h⟩
      else 0) =
      (if i.1 % 2 = 0 then ξ 1 else ξ 3) *
        if h : i.1 + 1 < n then x ⟨i.1 + 1, h⟩ else 0 := by
    by_cases h1 : i.1 + 1 < n
    · have hip : i ≠ ⟨i.1 + 1, h1⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have hadj : i.1 + 1 = (⟨i.1 + 1, h1⟩ : Fin n).1 ∨
          (⟨i.1 + 1, h1⟩ : Fin n).1 + 1 = i.1 := Or.inl rfl
      rw [dite_eq_left h1, dite_eq_left h1, altTridiag_apply, ite_eq_right hip, ite_eq_left hadj]
    · rw [dite_eq_right h1, dite_eq_right h1, mul_zero]
  rw [hp_term, hs_term]
  ring

/-- `altTridiag (2 * m) ξ *ᵥ modeAltEven m u v y` row-by-row formula when
`y = Complex.ofReal ∘ modeSet1 m j`. -/
theorem altTridiag_mulVec_modeAltEven {m : ℕ} (α : ℕ → ℂ) (u v : ℂ) (j : Fin m) :
    let y : Fin m → ℂ := Complex.ofReal ∘ modeSet1 m j
    let c : ℂ := (altTridiagSchurCoeff m j : ℂ)
    Matrix.mulVec (altTridiag (2 * m) α) (modeAltEven m u v y) =
      fun i ↦
        if i.1 % 2 = 0 then
          (α 0 * u + α 1 * c * v) * y ⟨i.1 / 2, by omega⟩
        else
          (α 3 * u + α 2 * v) *
            (y ⟨i.1 / 2, by omega⟩ +
              if h : i.1 / 2 + 1 < m then y ⟨i.1 / 2 + 1, h⟩ else 0) := by
  intro y c
  ext i
  rw [altTridiag_mulVec_apply]
  have hi : i.1 < 2 * m := i.isLt
  by_cases hev : i.1 % 2 = 0
  · let k : Fin m := ⟨i.1 / 2, by omega⟩
    have hieq : i = ⟨2 * k.1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
    have hsuc : i.1 + 1 < 2 * m := by omega
    have hcur : modeAltEven m u v y i = u * y k := by
      rw [hieq, modeAltEven_apply_even]
    have hpred : (if h : 0 < i.1 then modeAltEven m u v y ⟨i.1 - 1, by omega⟩ else 0) =
        if h : 0 < k.1 then v * (y ⟨k.1 - 1, by omega⟩ + y k) else 0 := by
      by_cases hk0 : 0 < k.1
      · have hi0 : 0 < i.1 := by dsimp [k] at hk0; omega
        have heq_p : (⟨i.1 - 1, by omega⟩ : Fin (2 * m)) =
            ⟨2 * (⟨k.1 - 1, by omega⟩ : Fin m).1 + 1, by omega⟩ :=
          Fin.ext (by dsimp [k]; omega)
        rw [dite_eq_left hi0, dite_eq_left hk0, heq_p, modeAltEven_apply_odd]
        have hlt_k : k.1 - 1 + 1 < m := by dsimp [k]; omega
        rw [dite_eq_left hlt_k]
        have heq_k : (⟨k.1 - 1 + 1, hlt_k⟩ : Fin m) = k := Fin.ext (by dsimp [k]; omega)
        rw [heq_k, add_comm]
      · have hi0 : ¬(0 < i.1) := by dsimp [k] at hk0; omega
        rw [dite_eq_right hi0, dite_eq_right hk0]
    have hnext : (if h : i.1 + 1 < 2 * m then modeAltEven m u v y ⟨i.1 + 1, h⟩ else 0) =
        v * (y k + if h : k.1 + 1 < m then y ⟨k.1 + 1, h⟩ else 0) := by
      have heq_s : (⟨i.1 + 1, hsuc⟩ : Fin (2 * m)) = ⟨2 * k.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp [k]; omega)
      rw [dite_eq_left hsuc, heq_s, modeAltEven_apply_odd]
    have hschur := schurTridiag_mulVec_modeSet1 j k
    change (if h : 0 < k.1 then y k + y ⟨k.1 - 1, by omega⟩ else 0) +
        (y k + if h : k.1 + 1 < m then y ⟨k.1 + 1, h⟩ else 0) = c * y k at hschur
    simp only [hev, ↓reduceIte]
    rw [hcur, hpred, hnext]
    have hfac : (if h : 0 < k.1 then v * (y ⟨k.1 - 1, by omega⟩ + y k) else 0) +
        v * (y k + if h : k.1 + 1 < m then y ⟨k.1 + 1, h⟩ else 0) =
        v * (c * y k) := by
      rw [← hschur]
      by_cases hk0 : 0 < k.1
      · simp only [hk0, ↓reduceDIte]; ring
      · simp only [hk0, ↓reduceDIte]; ring
    rw [hfac]
    change α 0 * (u * y k) + α 1 * (v * (c * y k)) = (α 0 * u + α 1 * c * v) * y k
    ring
  · let k : Fin m := ⟨i.1 / 2, by omega⟩
    have hieq : i = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
    have hi0 : 0 < i.1 := by omega
    have hcur : modeAltEven m u v y i =
        v * (y k + if h : k.1 + 1 < m then y ⟨k.1 + 1, h⟩ else 0) := by
      rw [hieq, modeAltEven_apply_odd]
    have hprev : (if h : 0 < i.1 then modeAltEven m u v y ⟨i.1 - 1, by omega⟩ else 0) =
        u * y k := by
      have heq_p : (⟨i.1 - 1, by omega⟩ : Fin (2 * m)) = ⟨2 * k.1, by omega⟩ :=
        Fin.ext (by dsimp [k]; omega)
      rw [dite_eq_left hi0, heq_p, modeAltEven_apply_even]
    have hnext : (if h : i.1 + 1 < 2 * m then modeAltEven m u v y ⟨i.1 + 1, h⟩ else 0) =
        u * (if h : k.1 + 1 < m then y ⟨k.1 + 1, h⟩ else 0) := by
      by_cases hs : i.1 + 1 < 2 * m
      · have hk1 : k.1 + 1 < m := by dsimp [k] at *; omega
        have heq_s : (⟨i.1 + 1, hs⟩ : Fin (2 * m)) =
            ⟨2 * (⟨k.1 + 1, hk1⟩ : Fin m).1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
        rw [dite_eq_left hs, dite_eq_left hk1, heq_s, modeAltEven_apply_even]
      · have hk1 : ¬(k.1 + 1 < m) := by dsimp [k] at *; omega
        rw [dite_eq_right hs, dite_eq_right hk1, mul_zero]
    simp only [hev, ↓reduceIte]
    rw [hcur, hprev, hnext]
    change α 2 * (v * (y k + if h : k.1 + 1 < m then y ⟨k.1 + 1, h⟩ else 0)) +
        α 3 * (u * y k + u * if h : k.1 + 1 < m then y ⟨k.1 + 1, h⟩ else 0) =
      (α 3 * u + α 2 * v) * (y k + if h : k.1 + 1 < m then y ⟨k.1 + 1, h⟩ else 0)
    ring

/-- Invertibility of `altTridiag (2 * m) β` implies
`β 0 * β 2 - altTridiagSchurCoeff m j * β 1 * β 3 ≠ 0` for every `j : Fin m` (so the quadratic
equation in `λ` is genuinely non-degenerate). -/
theorem altTridiag_quad_coeff_ne_zero_of_isUnit {m : ℕ} {β : ℕ → ℂ}
    (hB : IsUnit (altTridiag (2 * m) β)) (j : Fin m) :
    β 0 * β 2 - (altTridiagSchurCoeff m j : ℂ) * β 1 * β 3 ≠ 0 := by
  let c : ℂ := (altTridiagSchurCoeff m j : ℂ)
  let y : Fin m → ℂ := Complex.ofReal ∘ modeSet1 m j
  have hy : y ≠ 0 := ofReal_comp_modeSet1_ne_zero m j
  intro hzero
  have hmul0 : ∀ u v : ℂ, β 0 * u + β 1 * c * v = 0 → β 3 * u + β 2 * v = 0 →
      u = 0 ∧ v = 0 := fun u v he hodd ↦ by
    have hx0 : modeAltEven m u v y = 0 := by
      rcases hB.exists_left_inv with ⟨B', hB'⟩
      calc
        modeAltEven m u v y
            = Matrix.mulVec (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
                (modeAltEven m u v y) := (Matrix.one_mulVec _).symm
        _ = Matrix.mulVec (B' * altTridiag (2 * m) β) (modeAltEven m u v y) := by rw [hB']
        _ = Matrix.mulVec B' (Matrix.mulVec (altTridiag (2 * m) β)
              (modeAltEven m u v y)) := (Matrix.mulVec_mulVec _ B' _).symm
        _ = Matrix.mulVec B' 0 := by
          congr 1
          rw [altTridiag_mulVec_modeAltEven]
          ext i
          by_cases hev : i.1 % 2 = 0
          · simp only [hev, ↓reduceIte, Pi.zero_apply]
            change (β 0 * u + β 1 * c * v) * y ⟨i.1 / 2, by omega⟩ = 0
            rw [he, zero_mul]
          · simp only [hev, ↓reduceIte, hodd, zero_mul, Pi.zero_apply]
        _ = 0 := Matrix.mulVec_zero B'
    by_contra huv
    have huv' : u ≠ 0 ∨ v ≠ 0 := not_and_or.mp huv
    exact modeAltEven_ne_zero huv' hy hx0
  by_cases h23 : β 2 = 0 ∧ β 3 = 0
  · by_cases h01 : β 0 = 0 ∧ β 1 = 0
    · have h1 := hmul0 1 0 (by rw [h01.1, h01.2]; ring) (by rw [h23.1, h23.2]; ring)
      exact one_ne_zero h1.1
    · have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (altTridiagSchurCoeff_pos m j).ne'
      have h1 := hmul0 (-(β 1 * c)) (β 0) (by ring) (by rw [h23.1, h23.2]; ring)
      have hb1 : β 1 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp h1.1)).resolve_right hc_ne
      exact h01 ⟨h1.2, hb1⟩
  · have h1 := hmul0 (-β 2) (β 3)
      (by
        calc
          β 0 * (-β 2) + β 1 * c * β 3 = -(β 0 * β 2 - c * β 1 * β 3) := by ring
          _ = -0 := by rw [hzero]
          _ = 0 := neg_zero)
      (by ring)
    exact h23 ⟨neg_eq_zero.mp h1.1, h1.2⟩

end AltTridiagSchur

end Papers.arxiv_2411_08239
