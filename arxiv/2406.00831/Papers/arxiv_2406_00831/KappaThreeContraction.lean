module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "Percolation games on rooted, edge-weighted random trees",
   arXiv:2406.00831, https://arxiv.org/abs/2406.00831v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00831.KappaThreeBounds

/-!
# Contraction Criterion for $\kappa = 3$ (Theorem 4.5)

This module proves the box-contraction estimate for the two-step operator `matH` on the box
$[A_{i,j}, B_{i,j}]$ and establishes Theorem 4.5 of `arXiv:2406.00831v2`: whenever
$E_{i,j} < 1$ in $[0, \infty]$ (`kappa3EENNReal`) for all $i, j \in \{1, 2\}$, `matH` admits a
unique fixed point in $\mathcal{S} = [0, 1]^{2 \times 2}$ and $d_{i,j} = 0$ for all
$i, j \in \{1, 2\}$.

## Main declarations

- `Papers.arxiv_2406_00831.kappa3A_mat`, `Papers.arxiv_2406_00831.kappa3B_mat`
- `Papers.arxiv_2406_00831.kappa3E_eq_sum_nonneg`,
  `Papers.arxiv_2406_00831.kappa3EENNReal_eq_ofReal_kappa3E`
- `Papers.arxiv_2406_00831.matH_l1_contraction_box`,
  `Papers.arxiv_2406_00831.matH_l1_contraction_box_ennreal`
- `Papers.arxiv_2406_00831.thm_kappa3` (Theorem 4.5)

## Source correspondence

- `arXiv:2406.00831v2` §4 (Theorem 4.5, Eq. (4.8)) and §6.7.2.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2406_00831

/-! ### 1. Matrix box endpoints and entrywise `matG` representation -/

section BoxMatrices

/-- Lower-bound matrix `A` with entries `kappa3A_{i,j}` for `κ = 3`. -/
@[nolint defsWithUnderscore]
def kappa3A_mat (χ : Measure ℕ) (pm1 p1 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then kappa3A11 χ pm1 else kappa3A12 χ pm1)
    else (if j = 0 then kappa3A21 χ pm1 else kappa3A22 χ pm1 p1)

/-- Definitional unfolding of `kappa3A_mat`. -/
theorem kappa3A_mat_def (χ : Measure ℕ) (pm1 p1 : ℝ) :
    kappa3A_mat χ pm1 p1 = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then kappa3A11 χ pm1 else kappa3A12 χ pm1)
      else (if j = 0 then kappa3A21 χ pm1 else kappa3A22 χ pm1 p1) := by rfl

/-- Entry evaluation of `kappa3A_mat`. -/
@[simp, grind =]
theorem kappa3A_mat_apply (χ : Measure ℕ) (pm1 p1 : ℝ) (i j : Fin 2) :
    kappa3A_mat χ pm1 p1 i j =
      if i = 0 then (if j = 0 then kappa3A11 χ pm1 else kappa3A12 χ pm1)
      else (if j = 0 then kappa3A21 χ pm1 else kappa3A22 χ pm1 p1) := by rfl

/-- Upper-bound matrix `B` with entries `kappa3B_{i,j}` for `κ = 3`. -/
@[nolint defsWithUnderscore]
def kappa3B_mat (χ : Measure ℕ) (pm1 p1 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then kappa3B11 χ pm1 p1 else kappa3B12 χ p1)
    else (if j = 0 then kappa3B21 χ p1 else kappa3B22 χ p1)

/-- Definitional unfolding of `kappa3B_mat`. -/
theorem kappa3B_mat_def (χ : Measure ℕ) (pm1 p1 : ℝ) :
    kappa3B_mat χ pm1 p1 = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then kappa3B11 χ pm1 p1 else kappa3B12 χ p1)
      else (if j = 0 then kappa3B21 χ p1 else kappa3B22 χ p1) := by rfl

/-- Entry evaluation of `kappa3B_mat`. -/
@[simp, grind =]
theorem kappa3B_mat_apply (χ : Measure ℕ) (pm1 p1 : ℝ) (i j : Fin 2) :
    kappa3B_mat χ pm1 p1 i j =
      if i = 0 then (if j = 0 then kappa3B11 χ pm1 p1 else kappa3B12 χ p1)
      else (if j = 0 then kappa3B21 χ p1 else kappa3B22 χ p1) := by rfl

/-- Explicit `kappa3f1` / `kappa3f2` representation of the entries of `matG` for `κ = 3`. -/
theorem matG_entry_eq_kappa3f (χ : Measure ℕ) {pm1 p0 p1 : ℝ} (hsum : pm1 + p0 + p1 = 1)
    (X : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2) :
    matG χ pm1 p0 p1 (κ := 3) X a b =
      if a = 0 then kappa3f1 χ p0 p1 (X b 0) (X b 1)
      else kappa3f2 χ pm1 p0 (X b 0) (X b 1) := by
  rw [matG_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    vecE1_apply, vecOne_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [matP_apply, Matrix.sub_apply, matJ_apply, Matrix.transpose_apply]
  fin_cases a
  · simp only [Fin.val_zero, Fin.val_one, Fin.zero_eta, Fin.isValue, ↓reduceIte,
      mul_one, zero_ne_one, Nat.zero_add, Nat.reduceAdd, Nat.reduceEqDiff, kappa3f1_def]
    congr 1; linarith [hsum]
  · simp only [Fin.val_one, Fin.val_zero, Fin.mk_one, Fin.isValue, one_ne_zero,
      ↓reduceIte, mul_zero, zero_mul, zero_add, Nat.reduceEqDiff, kappa3f2_def]
    congr 1; ring

end BoxMatrices

/-! ### 2. Component Lipschitz estimates and expansion of `kappa3E` -/

section LipschitzEstimates

private lemma kappa3f1_lipschitz_box (χ : Measure ℕ) [IsProbabilityMeasure χ] {p0 p1 : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum1 : p0 + p1 ≤ 1)
    (hG : DifferentiableOn ℝ (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1))
    {l1 l2 u1 u2 x1 x2 y1 y2 : ℝ} (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hu1 : u1 ≤ 1) (hu2 : u2 ≤ 1)
    (hx1 : x1 ∈ Icc l1 u1) (hx2 : x2 ∈ Icc l2 u2) (hy1 : y1 ∈ Icc l1 u1) (hy2 : y2 ∈ Icc l2 u2) :
    |kappa3f1 χ p0 p1 x1 x2 - kappa3f1 χ p0 p1 y1 y2| ≤
      derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) (1 - p1 * l2 - p0 * l1) *
        (p0 * |x1 - y1| + p1 * |x2 - y2|) := by
  let lo : ℝ := 1 - p1 * u2 - p0 * u1
  let hi : ℝ := 1 - p1 * l2 - p0 * l1
  have hlo0 : 0 ≤ lo := by dsimp [lo]; nlinarith
  have hhi1 : hi ≤ 1 := by dsimp [hi]; nlinarith
  have hxu : 1 - p1 * x2 - p0 * x1 ∈ Icc lo hi :=
    ⟨by dsimp [lo]; nlinarith [hx1.2, hx2.2], by dsimp [hi]; nlinarith [hx1.1, hx2.1]⟩
  have hyv : 1 - p1 * y2 - p0 * y1 ∈ Icc lo hi :=
    ⟨by dsimp [lo]; nlinarith [hy1.2, hy2.2], by dsimp [hi]; nlinarith [hy1.1, hy2.1]⟩
  have hG'0 : 0 ≤ derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) hi :=
    derivWithin_pgf_Icc_nonneg χ hG ⟨by linarith [hlo0, hxu.1, hxu.2], hhi1⟩
  have hstep := abs_pgf_sub_le_of_derivWithin χ hG hlo0 hhi1 hxu hyv
  have hlin : |1 - p1 * x2 - p0 * x1 - (1 - p1 * y2 - p0 * y1)| ≤
      p0 * |x1 - y1| + p1 * |x2 - y2| := by
    rw [show 1 - p1 * x2 - p0 * x1 - (1 - p1 * y2 - p0 * y1) =
        p0 * (y1 - x1) + p1 * (y2 - x2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg hp1, abs_sub_comm y1 x1,
      abs_sub_comm y2 x2]
  rw [kappa3f1_def, kappa3f1_def]
  exact hstep.trans (mul_le_mul_of_nonneg_left hlin hG'0)

private lemma kappa3f2_lipschitz_box (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p0 : ℝ}
    (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hsum2 : pm1 + p0 ≤ 1)
    (hG : DifferentiableOn ℝ (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1))
    {l1 l2 u1 u2 x1 x2 y1 y2 : ℝ} (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hu1 : u1 ≤ 1) (hu2 : u2 ≤ 1)
    (hx1 : x1 ∈ Icc l1 u1) (hx2 : x2 ∈ Icc l2 u2) (hy1 : y1 ∈ Icc l1 u1) (hy2 : y2 ∈ Icc l2 u2) :
    |kappa3f2 χ pm1 p0 x1 x2 - kappa3f2 χ pm1 p0 y1 y2| ≤
      derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) (p0 + pm1 - p0 * l2 - pm1 * l1) *
        (pm1 * |x1 - y1| + p0 * |x2 - y2|) := by
  let lo : ℝ := p0 + pm1 - p0 * u2 - pm1 * u1
  let hi : ℝ := p0 + pm1 - p0 * l2 - pm1 * l1
  have hlo0 : 0 ≤ lo := by dsimp [lo]; nlinarith
  have hhi1 : hi ≤ 1 := by dsimp [hi]; nlinarith
  have hxu : p0 + pm1 - p0 * x2 - pm1 * x1 ∈ Icc lo hi :=
    ⟨by dsimp [lo]; nlinarith [hx1.2, hx2.2], by dsimp [hi]; nlinarith [hx1.1, hx2.1]⟩
  have hyv : p0 + pm1 - p0 * y2 - pm1 * y1 ∈ Icc lo hi :=
    ⟨by dsimp [lo]; nlinarith [hy1.2, hy2.2], by dsimp [hi]; nlinarith [hy1.1, hy2.1]⟩
  have hG'0 : 0 ≤ derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) hi :=
    derivWithin_pgf_Icc_nonneg χ hG ⟨by linarith [hlo0, hxu.1, hxu.2], hhi1⟩
  have hstep := abs_pgf_sub_le_of_derivWithin χ hG hlo0 hhi1 hxu hyv
  have hlin : |p0 + pm1 - p0 * x2 - pm1 * x1 - (p0 + pm1 - p0 * y2 - pm1 * y1)| ≤
      pm1 * |x1 - y1| + p0 * |x2 - y2| := by
    rw [show p0 + pm1 - p0 * x2 - pm1 * x1 - (p0 + pm1 - p0 * y2 - pm1 * y1) =
        pm1 * (y1 - x1) + p0 * (y2 - x2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hpm1, abs_of_nonneg hp0, abs_sub_comm y1 x1,
      abs_sub_comm y2 x2]
  rw [kappa3f2_def, kappa3f2_def]
  exact hstep.trans (mul_le_mul_of_nonneg_left hlin hG'0)

/-- Sign-stripped non-negative sum expansion of `kappa3E χ pm1 p0 p1 (i + 1) (j + 1)`. -/
theorem kappa3E_eq_sum_nonneg (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p0 p1 : ℝ}
    (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
    (hG : DifferentiableOn ℝ (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1))
    (i j : Fin 2) :
    let A := kappa3A_mat χ pm1 p1
    let B := kappa3B_mat χ pm1 p1
    let G' := derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
    let pi1 := if i = 0 then p0 else p1
    let pi2 := if i = 0 then pm1 else p0
    let c1 := if j = 0 then p0 else p1
    let c2 := if j = 0 then pm1 else p0
    let g1A := G' (1 - p1 * A i 1 - p0 * A i 0)
    let g2A := G' (p0 + pm1 - p0 * A i 1 - pm1 * A i 0)
    let o11 := G' (1 - p1 * kappa3f1 χ p0 p1 (B 1 0) (B 1 1) -
      p0 * kappa3f1 χ p0 p1 (B 0 0) (B 0 1))
    let o12 := G' (1 - p1 * kappa3f2 χ pm1 p0 (B 1 0) (B 1 1) -
      p0 * kappa3f2 χ pm1 p0 (B 0 0) (B 0 1))
    let o21 := G' (p0 + pm1 - p0 * kappa3f1 χ p0 p1 (B 1 0) (B 1 1) -
      pm1 * kappa3f1 χ p0 p1 (B 0 0) (B 0 1))
    let o22 := G' (p0 + pm1 - p0 * kappa3f2 χ pm1 p0 (B 1 0) (B 1 1) -
      pm1 * kappa3f2 χ pm1 p0 (B 0 0) (B 0 1))
    kappa3E χ pm1 p0 p1 (i.1 + 1) (j.1 + 1) =
      pi1 * (c1 * g1A) * o11 + pi1 * (c2 * g2A) * o12 +
        pi2 * (c1 * g1A) * o21 + pi2 * (c2 * g2A) * o22 := by
  have hmem := kappa3A_B_mem_Icc χ hpm1 hp0 hp1 hsum
  have hA00 := hmem.1; have hA01 := hmem.2.1; have hA10 := hmem.2.2.1; have hA11 := hmem.2.2.2.1
  have hB00 := hmem.2.2.2.2.1; have hB01 := hmem.2.2.2.2.2.1
  have hB10 := hmem.2.2.2.2.2.2.1; have hB11 := hmem.2.2.2.2.2.2.2
  have hf10 : kappa3f1 χ p0 p1 (kappa3B11 χ pm1 p1) (kappa3B12 χ p1) ∈ Icc (0 : ℝ) 1 := by
    rw [kappa3f1_def]
    exact mapsTo_pgf_Icc χ ⟨by nlinarith [hB00.1, hB00.2, hB01.1, hB01.2],
      by nlinarith [hB00.1, hB00.2, hB01.1, hB01.2]⟩
  have hf11 : kappa3f1 χ p0 p1 (kappa3B21 χ p1) (kappa3B22 χ p1) ∈ Icc (0 : ℝ) 1 := by
    rw [kappa3f1_def]
    exact mapsTo_pgf_Icc χ ⟨by nlinarith [hB10.1, hB10.2, hB11.1, hB11.2],
      by nlinarith [hB10.1, hB10.2, hB11.1, hB11.2]⟩
  have hf20 : kappa3f2 χ pm1 p0 (kappa3B11 χ pm1 p1) (kappa3B12 χ p1) ∈ Icc (0 : ℝ) 1 := by
    rw [kappa3f2_def]
    exact mapsTo_pgf_Icc χ ⟨by nlinarith [hB00.1, hB00.2, hB01.1, hB01.2],
      by nlinarith [hB00.1, hB00.2, hB01.1, hB01.2]⟩
  have hf21 : kappa3f2 χ pm1 p0 (kappa3B21 χ p1) (kappa3B22 χ p1) ∈ Icc (0 : ℝ) 1 := by
    rw [kappa3f2_def]
    exact mapsTo_pgf_Icc χ ⟨by nlinarith [hB10.1, hB10.2, hB11.1, hB11.2],
      by nlinarith [hB10.1, hB10.2, hB11.1, hB11.2]⟩
  have hO11 : 0 ≤ derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
      (1 - p1 * kappa3f1 χ p0 p1 (kappa3B21 χ p1) (kappa3B22 χ p1) -
        p0 * kappa3f1 χ p0 p1 (kappa3B11 χ pm1 p1) (kappa3B12 χ p1)) :=
    derivWithin_pgf_Icc_nonneg χ hG ⟨by nlinarith [hf10.2, hf11.2], by nlinarith [hf10.1, hf11.1]⟩
  have hO12 : 0 ≤ derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
      (1 - p1 * kappa3f2 χ pm1 p0 (kappa3B21 χ p1) (kappa3B22 χ p1) -
        p0 * kappa3f2 χ pm1 p0 (kappa3B11 χ pm1 p1) (kappa3B12 χ p1)) :=
    derivWithin_pgf_Icc_nonneg χ hG ⟨by nlinarith [hf20.2, hf21.2], by nlinarith [hf20.1, hf21.1]⟩
  have hO21 : 0 ≤ derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
      (p0 + pm1 - p0 * kappa3f1 χ p0 p1 (kappa3B21 χ p1) (kappa3B22 χ p1) -
        pm1 * kappa3f1 χ p0 p1 (kappa3B11 χ pm1 p1) (kappa3B12 χ p1)) :=
    derivWithin_pgf_Icc_nonneg χ hG ⟨by nlinarith [hf10.2, hf11.2], by nlinarith [hf10.1, hf11.1]⟩
  have hO22 : 0 ≤ derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
      (p0 + pm1 - p0 * kappa3f2 χ pm1 p0 (kappa3B21 χ p1) (kappa3B22 χ p1) -
        pm1 * kappa3f2 χ pm1 p0 (kappa3B11 χ pm1 p1) (kappa3B12 χ p1)) :=
    derivWithin_pgf_Icc_nonneg χ hG ⟨by nlinarith [hf20.2, hf21.2], by nlinarith [hf20.1, hf21.1]⟩
  have hstrip : ∀ a b c d g1 g2 o11 o12 o21 o22 : ℝ,
      0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ g1 → 0 ≤ g2 →
      0 ≤ o11 → 0 ≤ o12 → 0 ≤ o21 → 0 ≤ o22 →
      |a * (-c * g1) * o11 + a * (-d * g2) * o12 +
          b * (-c * g1) * o21 + b * (-d * g2) * o22| =
        a * (c * g1) * o11 + a * (d * g2) * o12 +
          b * (c * g1) * o21 + b * (d * g2) * o22 := by
    intro a b c d g1 g2 o11 o12 o21 o22 ha hb hc hd hg1 hg2 ho1 ho2 ho3 ho4
    rw [show a * (-c * g1) * o11 + a * (-d * g2) * o12 +
          b * (-c * g1) * o21 + b * (-d * g2) * o22 =
        -(a * (c * g1) * o11 + a * (d * g2) * o12 +
          b * (c * g1) * o21 + b * (d * g2) * o22) by ring, abs_neg, abs_of_nonneg]
    positivity
  fin_cases i <;> fin_cases j <;> simp only [kappa3E_def, kappa3A_mat_apply, kappa3B_mat_apply,
    Fin.zero_eta, Fin.mk_one, Fin.isValue, Nat.zero_add, Nat.reduceAdd,
    OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, one_ne_zero, ↓reduceIte,
    or_true, true_or, and_self]
  · have hg1 := derivWithin_pgf_Icc_nonneg χ hG
      (x := 1 - p1 * kappa3A12 χ pm1 - p0 * kappa3A11 χ pm1)
      ⟨by nlinarith [hA00.2, hA01.2], by nlinarith [hA00.1, hA01.1]⟩
    have hg2 := derivWithin_pgf_Icc_nonneg χ hG
      (x := p0 + pm1 - p0 * kappa3A12 χ pm1 - pm1 * kappa3A11 χ pm1)
      ⟨by nlinarith [hA00.2, hA01.2], by nlinarith [hA00.1, hA01.1]⟩
    exact hstrip p0 pm1 p0 pm1 _ _ _ _ _ _ hp0 hpm1 hp0 hpm1 hg1 hg2 hO11 hO12 hO21 hO22
  · have hg1 := derivWithin_pgf_Icc_nonneg χ hG
      (x := 1 - p1 * kappa3A12 χ pm1 - p0 * kappa3A11 χ pm1)
      ⟨by nlinarith [hA00.2, hA01.2], by nlinarith [hA00.1, hA01.1]⟩
    have hg2 := derivWithin_pgf_Icc_nonneg χ hG
      (x := p0 + pm1 - p0 * kappa3A12 χ pm1 - pm1 * kappa3A11 χ pm1)
      ⟨by nlinarith [hA00.2, hA01.2], by nlinarith [hA00.1, hA01.1]⟩
    exact hstrip p0 pm1 p1 p0 _ _ _ _ _ _ hp0 hpm1 hp1 hp0 hg1 hg2 hO11 hO12 hO21 hO22
  · have hg1 := derivWithin_pgf_Icc_nonneg χ hG
      (x := 1 - p1 * kappa3A22 χ pm1 p1 - p0 * kappa3A21 χ pm1)
      ⟨by nlinarith [hA10.2, hA11.2], by nlinarith [hA10.1, hA11.1]⟩
    have hg2 := derivWithin_pgf_Icc_nonneg χ hG
      (x := p0 + pm1 - p0 * kappa3A22 χ pm1 p1 - pm1 * kappa3A21 χ pm1)
      ⟨by nlinarith [hA10.2, hA11.2], by nlinarith [hA10.1, hA11.1]⟩
    exact hstrip p1 p0 p0 pm1 _ _ _ _ _ _ hp1 hp0 hp0 hpm1 hg1 hg2 hO11 hO12 hO21 hO22
  · have hg1 := derivWithin_pgf_Icc_nonneg χ hG
      (x := 1 - p1 * kappa3A22 χ pm1 p1 - p0 * kappa3A21 χ pm1)
      ⟨by nlinarith [hA10.2, hA11.2], by nlinarith [hA10.1, hA11.1]⟩
    have hg2 := derivWithin_pgf_Icc_nonneg χ hG
      (x := p0 + pm1 - p0 * kappa3A22 χ pm1 p1 - pm1 * kappa3A21 χ pm1)
      ⟨by nlinarith [hA10.2, hA11.2], by nlinarith [hA10.1, hA11.1]⟩
    exact hstrip p1 p0 p1 p0 _ _ _ _ _ _ hp1 hp0 hp1 hp0 hg1 hg2 hO11 hO12 hO21 hO22

/-- When `pgf id χ` is differentiable on `[0, 1]`, `kappa3EENNReal` matches
`ENNReal.ofReal (kappa3E ...)`. -/
theorem kappa3EENNReal_eq_ofReal_kappa3E (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p0 p1 : ℝ}
    (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
    (hG : DifferentiableOn ℝ (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1))
    (i j : Fin 2) :
    kappa3EENNReal χ pm1 p0 p1 (i.1 + 1) (j.1 + 1) =
      ENNReal.ofReal (kappa3E χ pm1 p0 p1 (i.1 + 1) (j.1 + 1)) := by
  have hmem := kappa3A_B_mem_Icc χ hpm1 hp0 hp1 hsum
  have hA00 := hmem.1; have hA01 := hmem.2.1; have hA10 := hmem.2.2.1; have hA11 := hmem.2.2.2.1
  have hB00 := hmem.2.2.2.2.1; have hB01 := hmem.2.2.2.2.2.1
  have hB10 := hmem.2.2.2.2.2.2.1; have hB11 := hmem.2.2.2.2.2.2.2
  have hf10 : kappa3f1 χ p0 p1 (kappa3B11 χ pm1 p1) (kappa3B12 χ p1) ∈ Icc (0 : ℝ) 1 := by
    rw [kappa3f1_def]
    exact mapsTo_pgf_Icc χ ⟨by nlinarith [hB00.1, hB00.2, hB01.1, hB01.2],
      by nlinarith [hB00.1, hB00.2, hB01.1, hB01.2]⟩
  have hf11 : kappa3f1 χ p0 p1 (kappa3B21 χ p1) (kappa3B22 χ p1) ∈ Icc (0 : ℝ) 1 := by
    rw [kappa3f1_def]
    exact mapsTo_pgf_Icc χ ⟨by nlinarith [hB10.1, hB10.2, hB11.1, hB11.2],
      by nlinarith [hB10.1, hB10.2, hB11.1, hB11.2]⟩
  have hf20 : kappa3f2 χ pm1 p0 (kappa3B11 χ pm1 p1) (kappa3B12 χ p1) ∈ Icc (0 : ℝ) 1 := by
    rw [kappa3f2_def]
    exact mapsTo_pgf_Icc χ ⟨by nlinarith [hB00.1, hB00.2, hB01.1, hB01.2],
      by nlinarith [hB00.1, hB00.2, hB01.1, hB01.2]⟩
  have hf21 : kappa3f2 χ pm1 p0 (kappa3B21 χ p1) (kappa3B22 χ p1) ∈ Icc (0 : ℝ) 1 := by
    rw [kappa3f2_def]
    exact mapsTo_pgf_Icc χ ⟨by nlinarith [hB10.1, hB10.2, hB11.1, hB11.2],
      by nlinarith [hB10.1, hB10.2, hB11.1, hB11.2]⟩
  have ho11_mem : 1 - p1 * kappa3f1 χ p0 p1 (kappa3B21 χ p1) (kappa3B22 χ p1) -
      p0 * kappa3f1 χ p0 p1 (kappa3B11 χ pm1 p1) (kappa3B12 χ p1) ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hf10.2, hf11.2], by nlinarith [hf10.1, hf11.1]⟩
  have ho12_mem : 1 - p1 * kappa3f2 χ pm1 p0 (kappa3B21 χ p1) (kappa3B22 χ p1) -
      p0 * kappa3f2 χ pm1 p0 (kappa3B11 χ pm1 p1) (kappa3B12 χ p1) ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hf20.2, hf21.2], by nlinarith [hf20.1, hf21.1]⟩
  have ho21_mem : p0 + pm1 - p0 * kappa3f1 χ p0 p1 (kappa3B21 χ p1) (kappa3B22 χ p1) -
      pm1 * kappa3f1 χ p0 p1 (kappa3B11 χ pm1 p1) (kappa3B12 χ p1) ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hf10.2, hf11.2], by nlinarith [hf10.1, hf11.1]⟩
  have ho22_mem : p0 + pm1 - p0 * kappa3f2 χ pm1 p0 (kappa3B21 χ p1) (kappa3B22 χ p1) -
      pm1 * kappa3f2 χ pm1 p0 (kappa3B11 χ pm1 p1) (kappa3B12 χ p1) ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hf20.2, hf21.2], by nlinarith [hf20.1, hf21.1]⟩
  have hg10_mem : 1 - p1 * kappa3A12 χ pm1 - p0 * kappa3A11 χ pm1 ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hA00.2, hA01.2], by nlinarith [hA00.1, hA01.1]⟩
  have hg20_mem : p0 + pm1 - p0 * kappa3A12 χ pm1 - pm1 * kappa3A11 χ pm1 ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hA00.2, hA01.2], by nlinarith [hA00.1, hA01.1]⟩
  have hg11_mem : 1 - p1 * kappa3A22 χ pm1 p1 - p0 * kappa3A21 χ pm1 ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hA10.2, hA11.2], by nlinarith [hA10.1, hA11.1]⟩
  have hg21_mem : p0 + pm1 - p0 * kappa3A22 χ pm1 p1 - pm1 * kappa3A21 χ pm1 ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hA10.2, hA11.2], by nlinarith [hA10.1, hA11.1]⟩
  have ho11 := derivWithin_pgf_Icc_nonneg χ hG ho11_mem
  have ho12 := derivWithin_pgf_Icc_nonneg χ hG ho12_mem
  have ho21 := derivWithin_pgf_Icc_nonneg χ hG ho21_mem
  have ho22 := derivWithin_pgf_Icc_nonneg χ hG ho22_mem
  have hg10 := derivWithin_pgf_Icc_nonneg χ hG hg10_mem
  have hg20 := derivWithin_pgf_Icc_nonneg χ hG hg20_mem
  have hg11 := derivWithin_pgf_Icc_nonneg χ hG hg11_mem
  have hg21 := derivWithin_pgf_Icc_nonneg χ hG hg21_mem
  rw [kappa3E_eq_sum_nonneg χ hpm1 hp0 hp1 hsum hG i j]
  fin_cases i <;> fin_cases j <;>
    simp only [kappa3EENNReal_def, kappa3A_mat_apply, kappa3B_mat_apply,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Nat.zero_add, Nat.reduceAdd,
      OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, one_ne_zero, ↓reduceIte,
      or_true, true_or, and_self] at ho11 ho12 ho21 ho22 ⊢
  · rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    repeat rw [ENNReal.ofReal_mul (by positivity)]
    simp only [pgfDerivENNReal_eq_ofReal_derivWithin χ hG ho11_mem,
      pgfDerivENNReal_eq_ofReal_derivWithin χ hG ho12_mem,
      pgfDerivENNReal_eq_ofReal_derivWithin χ hG ho21_mem,
      pgfDerivENNReal_eq_ofReal_derivWithin χ hG ho22_mem,
      pgfDerivENNReal_eq_ofReal_derivWithin χ hG hg10_mem,
      pgfDerivENNReal_eq_ofReal_derivWithin χ hG hg20_mem]
  · rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    repeat rw [ENNReal.ofReal_mul (by positivity)]
    simp only [pgfDerivENNReal_eq_ofReal_derivWithin χ hG ho11_mem,
      pgfDerivENNReal_eq_ofReal_derivWithin χ hG ho12_mem,
      pgfDerivENNReal_eq_ofReal_derivWithin χ hG ho21_mem,
      pgfDerivENNReal_eq_ofReal_derivWithin χ hG ho22_mem,
      pgfDerivENNReal_eq_ofReal_derivWithin χ hG hg10_mem,
      pgfDerivENNReal_eq_ofReal_derivWithin χ hG hg20_mem]
  · rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    repeat rw [ENNReal.ofReal_mul (by positivity)]
    simp only [pgfDerivENNReal_eq_ofReal_derivWithin χ hG ho11_mem,
      pgfDerivENNReal_eq_ofReal_derivWithin χ hG ho12_mem,
      pgfDerivENNReal_eq_ofReal_derivWithin χ hG ho21_mem,
      pgfDerivENNReal_eq_ofReal_derivWithin χ hG ho22_mem,
      pgfDerivENNReal_eq_ofReal_derivWithin χ hG hg11_mem,
      pgfDerivENNReal_eq_ofReal_derivWithin χ hG hg21_mem]
  · rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    repeat rw [ENNReal.ofReal_mul (by positivity)]
    simp only [pgfDerivENNReal_eq_ofReal_derivWithin χ hG ho11_mem,
      pgfDerivENNReal_eq_ofReal_derivWithin χ hG ho12_mem,
      pgfDerivENNReal_eq_ofReal_derivWithin χ hG ho21_mem,
      pgfDerivENNReal_eq_ofReal_derivWithin χ hG ho22_mem,
      pgfDerivENNReal_eq_ofReal_derivWithin χ hG hg11_mem,
      pgfDerivENNReal_eq_ofReal_derivWithin χ hG hg21_mem]

/-- Entrywise $\ell^1$ contraction bound for `matH` on the `[A_{i,j}, B_{i,j}]` box. -/
theorem matH_l1_contraction_box (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p0 p1 : ℝ}
    (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
    (hG : DifferentiableOn ℝ (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1))
    {X Y : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : ∀ i j : Fin 2, X i j ∈ Icc (kappa3A_mat χ pm1 p1 i j) (kappa3B_mat χ pm1 p1 i j))
    (hY : ∀ i j : Fin 2, Y i j ∈ Icc (kappa3A_mat χ pm1 p1 i j) (kappa3B_mat χ pm1 p1 i j)) :
    ∑ a : Fin 2, ∑ b : Fin 2,
        |matH χ pm1 p0 p1 (κ := 3) X a b - matH χ pm1 p0 p1 (κ := 3) Y a b| ≤
      ∑ i : Fin 2, ∑ j : Fin 2, kappa3E χ pm1 p0 p1 (i.1 + 1) (j.1 + 1) * |X i j - Y i j| := by
  let A := kappa3A_mat χ pm1 p1
  let B := kappa3B_mat χ pm1 p1
  have hmem := kappa3A_B_mem_Icc χ hpm1 hp0 hp1 hsum
  have hA_mem : ∀ i j : Fin 2, A i j ∈ Icc (0 : ℝ) 1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [A, kappa3A_mat_apply, Fin.isValue]
    exacts [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1]
  have hB_mem : ∀ i j : Fin 2, B i j ∈ Icc (0 : ℝ) 1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [B, kappa3B_mat_apply, Fin.isValue]
    exacts [hmem.2.2.2.2.1, hmem.2.2.2.2.2.1, hmem.2.2.2.2.2.2.1, hmem.2.2.2.2.2.2.2]
  have hAS : A ∈ matS 3 := fun i j ↦ hA_mem i j
  have hBS : B ∈ matS 3 := fun i j ↦ hB_mem i j
  have hXS : X ∈ matS 3 := fun i j ↦
    ⟨(hA_mem i j).1.trans (hX i j).1, (hX i j).2.trans (hB_mem i j).2⟩
  have hYS : Y ∈ matS 3 := fun i j ↦
    ⟨(hA_mem i j).1.trans (hY i j).1, (hY i j).2.trans (hB_mem i j).2⟩
  let U := matG χ pm1 p0 p1 (κ := 3) X
  let V := matG χ pm1 p0 p1 (κ := 3) Y
  let L' := matG χ pm1 p0 p1 (κ := 3) B
  let U' := matG χ pm1 p0 p1 (κ := 3) A
  have hLS : L' ∈ matS 3 := matG_mapsTo χ hpm1 hp0 hp1 hsum 3 hBS
  have hUS : U' ∈ matS 3 := matG_mapsTo χ hpm1 hp0 hp1 hsum 3 hAS
  have hUX : ∀ a b : Fin 2, U a b ∈ Icc (L' a b) (U' a b) := fun a b ↦
    ⟨matG_antitoneOn χ hpm1 hp0 hp1 hsum 3 X hXS B hBS (fun i j ↦ (hX i j).2) a b,
     matG_antitoneOn χ hpm1 hp0 hp1 hsum 3 A hAS X hXS (fun i j ↦ (hX i j).1) a b⟩
  have hVY : ∀ a b : Fin 2, V a b ∈ Icc (L' a b) (U' a b) := fun a b ↦
    ⟨matG_antitoneOn χ hpm1 hp0 hp1 hsum 3 Y hYS B hBS (fun i j ↦ (hY i j).2) a b,
     matG_antitoneOn χ hpm1 hp0 hp1 hsum 3 A hAS Y hYS (fun i j ↦ (hY i j).1) a b⟩
  have hU_0b : ∀ b : Fin 2, |U 0 b - V 0 b| ≤
      derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
        (1 - p1 * A b 1 - p0 * A b 0) * (p0 * |X b 0 - Y b 0| + p1 * |X b 1 - Y b 1|) := by
    intro b
    rw [show U 0 b = kappa3f1 χ p0 p1 (X b 0) (X b 1) by simp [U, matG_entry_eq_kappa3f χ hsum],
      show V 0 b = kappa3f1 χ p0 p1 (Y b 0) (Y b 1) by simp [V, matG_entry_eq_kappa3f χ hsum]]
    exact kappa3f1_lipschitz_box χ hp0 hp1 (by linarith) hG (hA_mem b 0).1 (hA_mem b 1).1
      (hB_mem b 0).2 (hB_mem b 1).2 (hX b 0) (hX b 1) (hY b 0) (hY b 1)
  have hU_1b : ∀ b : Fin 2, |U 1 b - V 1 b| ≤
      derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
        (p0 + pm1 - p0 * A b 1 - pm1 * A b 0) * (pm1 * |X b 0 - Y b 0| + p0 * |X b 1 - Y b 1|) := by
    intro b
    rw [show U 1 b = kappa3f2 χ pm1 p0 (X b 0) (X b 1) by simp [U, matG_entry_eq_kappa3f χ hsum],
      show V 1 b = kappa3f2 χ pm1 p0 (Y b 0) (Y b 1) by simp [V, matG_entry_eq_kappa3f χ hsum]]
    exact kappa3f2_lipschitz_box χ hpm1 hp0 (by linarith) hG (hA_mem b 0).1 (hA_mem b 1).1
      (hB_mem b 0).2 (hB_mem b 1).2 (hX b 0) (hX b 1) (hY b 0) (hY b 1)
  have hH_0b : ∀ b : Fin 2,
      |matH χ pm1 p0 p1 (κ := 3) X 0 b - matH χ pm1 p0 p1 (κ := 3) Y 0 b| ≤
      derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
        (1 - p1 * L' b 1 - p0 * L' b 0) * (p0 * |U b 0 - V b 0| + p1 * |U b 1 - V b 1|) := by
    intro b
    rw [show matH χ pm1 p0 p1 (κ := 3) X 0 b = kappa3f1 χ p0 p1 (U b 0) (U b 1) by
        simp [matH_apply, U, matG_entry_eq_kappa3f χ hsum],
      show matH χ pm1 p0 p1 (κ := 3) Y 0 b = kappa3f1 χ p0 p1 (V b 0) (V b 1) by
        simp [matH_apply, V, matG_entry_eq_kappa3f χ hsum]]
    exact kappa3f1_lipschitz_box χ hp0 hp1 (by linarith) hG (hLS b 0).1 (hLS b 1).1
      (hUS b 0).2 (hUS b 1).2 (hUX b 0) (hUX b 1) (hVY b 0) (hVY b 1)
  have hH_1b : ∀ b : Fin 2,
      |matH χ pm1 p0 p1 (κ := 3) X 1 b - matH χ pm1 p0 p1 (κ := 3) Y 1 b| ≤
      derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
        (p0 + pm1 - p0 * L' b 1 - pm1 * L' b 0) *
          (pm1 * |U b 0 - V b 0| + p0 * |U b 1 - V b 1|) := by
    intro b
    rw [show matH χ pm1 p0 p1 (κ := 3) X 1 b = kappa3f2 χ pm1 p0 (U b 0) (U b 1) by
        simp [matH_apply, U, matG_entry_eq_kappa3f χ hsum],
      show matH χ pm1 p0 p1 (κ := 3) Y 1 b = kappa3f2 χ pm1 p0 (V b 0) (V b 1) by
        simp [matH_apply, V, matG_entry_eq_kappa3f χ hsum]]
    exact kappa3f2_lipschitz_box χ hpm1 hp0 (by linarith) hG (hLS b 0).1 (hLS b 1).1
      (hUS b 0).2 (hUS b 1).2 (hUX b 0) (hUX b 1) (hVY b 0) (hVY b 1)
  have hL'_eq : ∀ a b : Fin 2, L' a b =
      if a = 0 then kappa3f1 χ p0 p1 (B b 0) (B b 1)
      else kappa3f2 χ pm1 p0 (B b 0) (B b 1) :=
    fun a b ↦ matG_entry_eq_kappa3f χ hsum B a b
  have hO11 : 0 ≤ derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
      (1 - p1 * L' 0 1 - p0 * L' 0 0) :=
    derivWithin_pgf_Icc_nonneg χ hG ⟨by nlinarith [(hLS 0 0).2, (hLS 0 1).2],
      by nlinarith [(hLS 0 0).1, (hLS 0 1).1]⟩
  have hO12 : 0 ≤ derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
      (1 - p1 * L' 1 1 - p0 * L' 1 0) :=
    derivWithin_pgf_Icc_nonneg χ hG ⟨by nlinarith [(hLS 1 0).2, (hLS 1 1).2],
      by nlinarith [(hLS 1 0).1, (hLS 1 1).1]⟩
  have hO21 : 0 ≤ derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
      (p0 + pm1 - p0 * L' 0 1 - pm1 * L' 0 0) :=
    derivWithin_pgf_Icc_nonneg χ hG ⟨by nlinarith [(hLS 0 0).2, (hLS 0 1).2],
      by nlinarith [(hLS 0 0).1, (hLS 0 1).1]⟩
  have hO22 : 0 ≤ derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
      (p0 + pm1 - p0 * L' 1 1 - pm1 * L' 1 0) :=
    derivWithin_pgf_Icc_nonneg χ hG ⟨by nlinarith [(hLS 1 0).2, (hLS 1 1).2],
      by nlinarith [(hLS 1 0).1, (hLS 1 1).1]⟩
  have hcomb : |matH χ pm1 p0 p1 (κ := 3) X 0 0 - matH χ pm1 p0 p1 (κ := 3) Y 0 0| +
      |matH χ pm1 p0 p1 (κ := 3) X 0 1 - matH χ pm1 p0 p1 (κ := 3) Y 0 1| +
      |matH χ pm1 p0 p1 (κ := 3) X 1 0 - matH χ pm1 p0 p1 (κ := 3) Y 1 0| +
      |matH χ pm1 p0 p1 (κ := 3) X 1 1 - matH χ pm1 p0 p1 (κ := 3) Y 1 1| ≤
      kappa3E χ pm1 p0 p1 1 1 * |X 0 0 - Y 0 0| + kappa3E χ pm1 p0 p1 1 2 * |X 0 1 - Y 0 1| +
        kappa3E χ pm1 p0 p1 2 1 * |X 1 0 - Y 1 0| +
        kappa3E χ pm1 p0 p1 2 2 * |X 1 1 - Y 1 1| := by
    have h00 := hH_0b 0; have h01 := hH_0b 1; have h10 := hH_1b 0; have h11 := hH_1b 1
    have hu00 := hU_0b 0; have hu01 := hU_0b 1; have hu10 := hU_1b 0; have hu11 := hU_1b 1
    have hE00 := kappa3E_eq_sum_nonneg χ hpm1 hp0 hp1 hsum hG 0 0
    have hE01 := kappa3E_eq_sum_nonneg χ hpm1 hp0 hp1 hsum hG 0 1
    have hE10 := kappa3E_eq_sum_nonneg χ hpm1 hp0 hp1 hsum hG 1 0
    have hE11 := kappa3E_eq_sum_nonneg χ hpm1 hp0 hp1 hsum hG 1 1
    dsimp only at hE00 hE01 hE10 hE11
    simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.reduceAdd, one_ne_zero, ↓reduceIte]
      at hE00 hE01 hE10 hE11
    have hsub00 : derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
        (1 - p1 * L' 0 1 - p0 * L' 0 0) * (p0 * |U 0 0 - V 0 0| + p1 * |U 0 1 - V 0 1|) ≤
        derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
          (1 - p1 * L' 0 1 - p0 * L' 0 0) *
          (p0 * (derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
            (1 - p1 * A 0 1 - p0 * A 0 0) * (p0 * |X 0 0 - Y 0 0| + p1 * |X 0 1 - Y 0 1|)) +
          p1 * (derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
            (1 - p1 * A 1 1 - p0 * A 1 0) * (p0 * |X 1 0 - Y 1 0| + p1 * |X 1 1 - Y 1 1|))) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hu00 hp0)
        (mul_le_mul_of_nonneg_left hu01 hp1)) hO11
    have hsub01 : derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
        (1 - p1 * L' 1 1 - p0 * L' 1 0) * (p0 * |U 1 0 - V 1 0| + p1 * |U 1 1 - V 1 1|) ≤
        derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
          (1 - p1 * L' 1 1 - p0 * L' 1 0) *
          (p0 * (derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
            (p0 + pm1 - p0 * A 0 1 - pm1 * A 0 0) *
            (pm1 * |X 0 0 - Y 0 0| + p0 * |X 0 1 - Y 0 1|)) +
          p1 * (derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
            (p0 + pm1 - p0 * A 1 1 - pm1 * A 1 0) *
            (pm1 * |X 1 0 - Y 1 0| + p0 * |X 1 1 - Y 1 1|))) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hu10 hp0)
        (mul_le_mul_of_nonneg_left hu11 hp1)) hO12
    have hsub10 : derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
        (p0 + pm1 - p0 * L' 0 1 - pm1 * L' 0 0) *
        (pm1 * |U 0 0 - V 0 0| + p0 * |U 0 1 - V 0 1|) ≤
        derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
          (p0 + pm1 - p0 * L' 0 1 - pm1 * L' 0 0) *
          (pm1 * (derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
            (1 - p1 * A 0 1 - p0 * A 0 0) * (p0 * |X 0 0 - Y 0 0| + p1 * |X 0 1 - Y 0 1|)) +
          p0 * (derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
            (1 - p1 * A 1 1 - p0 * A 1 0) * (p0 * |X 1 0 - Y 1 0| + p1 * |X 1 1 - Y 1 1|))) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hu00 hpm1)
        (mul_le_mul_of_nonneg_left hu01 hp0)) hO21
    have hsub11 : derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
        (p0 + pm1 - p0 * L' 1 1 - pm1 * L' 1 0) *
        (pm1 * |U 1 0 - V 1 0| + p0 * |U 1 1 - V 1 1|) ≤
        derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
          (p0 + pm1 - p0 * L' 1 1 - pm1 * L' 1 0) *
          (pm1 * (derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
            (p0 + pm1 - p0 * A 0 1 - pm1 * A 0 0) *
            (pm1 * |X 0 0 - Y 0 0| + p0 * |X 0 1 - Y 0 1|)) +
          p0 * (derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
            (p0 + pm1 - p0 * A 1 1 - pm1 * A 1 0) *
            (pm1 * |X 1 0 - Y 1 0| + p0 * |X 1 1 - Y 1 1|))) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hu10 hpm1)
        (mul_le_mul_of_nonneg_left hu11 hp0)) hO22
    have hsum_bd := add_le_add (add_le_add (h00.trans hsub00) (h01.trans hsub01))
      (add_le_add (h10.trans hsub10) (h11.trans hsub11))
    rw [hE00, hE01, hE10, hE11]
    simp only [hL'_eq 0 0, hL'_eq 0 1, hL'_eq 1 0, hL'_eq 1 1, ite_true, one_ne_zero, ite_false]
      at hsum_bd ⊢
    linarith [hsum_bd]
  simpa only [Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.zero_add,
    Nat.reduceAdd, add_assoc] using hcomb

private lemma kappa3f1_ennreal_lipschitz_box (χ : Measure ℕ) [IsProbabilityMeasure χ] {p0 p1 : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum1 : p0 + p1 ≤ 1)
    {l1 l2 u1 u2 x1 x2 y1 y2 : ℝ} (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hu1 : u1 ≤ 1) (hu2 : u2 ≤ 1)
    (hx1 : x1 ∈ Icc l1 u1) (hx2 : x2 ∈ Icc l2 u2) (hy1 : y1 ∈ Icc l1 u1) (hy2 : y2 ∈ Icc l2 u2) :
    ENNReal.ofReal |kappa3f1 χ p0 p1 x1 x2 - kappa3f1 χ p0 p1 y1 y2| ≤
      pgfDerivENNReal χ (1 - p1 * l2 - p0 * l1) *
        (ENNReal.ofReal p0 * ENNReal.ofReal |x1 - y1| +
          ENNReal.ofReal p1 * ENNReal.ofReal |x2 - y2|) := by
  let lo : ℝ := 1 - p1 * u2 - p0 * u1
  let hi : ℝ := 1 - p1 * l2 - p0 * l1
  have hlo0 : 0 ≤ lo := by dsimp [lo]; nlinarith
  have hhi1 : hi ≤ 1 := by dsimp [hi]; nlinarith
  have hxu : 1 - p1 * x2 - p0 * x1 ∈ Icc lo hi :=
    ⟨by dsimp [lo]; nlinarith [hx1.2, hx2.2], by dsimp [hi]; nlinarith [hx1.1, hx2.1]⟩
  have hyv : 1 - p1 * y2 - p0 * y1 ∈ Icc lo hi :=
    ⟨by dsimp [lo]; nlinarith [hy1.2, hy2.2], by dsimp [hi]; nlinarith [hy1.1, hy2.1]⟩
  have hstep := ennreal_abs_pgf_sub_le χ hlo0 hhi1 hxu hyv
  have hlin : |1 - p1 * x2 - p0 * x1 - (1 - p1 * y2 - p0 * y1)| ≤
      p0 * |x1 - y1| + p1 * |x2 - y2| := by
    rw [show 1 - p1 * x2 - p0 * x1 - (1 - p1 * y2 - p0 * y1) =
        p0 * (y1 - x1) + p1 * (y2 - x2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg hp1, abs_sub_comm y1 x1,
      abs_sub_comm y2 x2]
  have hlin_e :
      ENNReal.ofReal |1 - p1 * x2 - p0 * x1 - (1 - p1 * y2 - p0 * y1)| ≤
        ENNReal.ofReal p0 * ENNReal.ofReal |x1 - y1| +
          ENNReal.ofReal p1 * ENNReal.ofReal |x2 - y2| := by
    refine (ENNReal.ofReal_le_ofReal hlin).trans ?_
    rw [ENNReal.ofReal_add (mul_nonneg hp0 (abs_nonneg _)) (mul_nonneg hp1 (abs_nonneg _)),
      ENNReal.ofReal_mul hp0, ENNReal.ofReal_mul hp1]
  rw [kappa3f1_def, kappa3f1_def]
  exact hstep.trans (mul_le_mul_of_nonneg_left hlin_e zero_le)

private lemma kappa3f2_ennreal_lipschitz_box (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p0 : ℝ}
    (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hsum2 : pm1 + p0 ≤ 1)
    {l1 l2 u1 u2 x1 x2 y1 y2 : ℝ} (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hu1 : u1 ≤ 1) (hu2 : u2 ≤ 1)
    (hx1 : x1 ∈ Icc l1 u1) (hx2 : x2 ∈ Icc l2 u2) (hy1 : y1 ∈ Icc l1 u1) (hy2 : y2 ∈ Icc l2 u2) :
    ENNReal.ofReal |kappa3f2 χ pm1 p0 x1 x2 - kappa3f2 χ pm1 p0 y1 y2| ≤
      pgfDerivENNReal χ (p0 + pm1 - p0 * l2 - pm1 * l1) *
        (ENNReal.ofReal pm1 * ENNReal.ofReal |x1 - y1| +
          ENNReal.ofReal p0 * ENNReal.ofReal |x2 - y2|) := by
  let lo : ℝ := p0 + pm1 - p0 * u2 - pm1 * u1
  let hi : ℝ := p0 + pm1 - p0 * l2 - pm1 * l1
  have hlo0 : 0 ≤ lo := by dsimp [lo]; nlinarith
  have hhi1 : hi ≤ 1 := by dsimp [hi]; nlinarith
  have hxu : p0 + pm1 - p0 * x2 - pm1 * x1 ∈ Icc lo hi :=
    ⟨by dsimp [lo]; nlinarith [hx1.2, hx2.2], by dsimp [hi]; nlinarith [hx1.1, hx2.1]⟩
  have hyv : p0 + pm1 - p0 * y2 - pm1 * y1 ∈ Icc lo hi :=
    ⟨by dsimp [lo]; nlinarith [hy1.2, hy2.2], by dsimp [hi]; nlinarith [hy1.1, hy2.1]⟩
  have hstep := ennreal_abs_pgf_sub_le χ hlo0 hhi1 hxu hyv
  have hlin : |p0 + pm1 - p0 * x2 - pm1 * x1 - (p0 + pm1 - p0 * y2 - pm1 * y1)| ≤
      pm1 * |x1 - y1| + p0 * |x2 - y2| := by
    rw [show p0 + pm1 - p0 * x2 - pm1 * x1 - (p0 + pm1 - p0 * y2 - pm1 * y1) =
        pm1 * (y1 - x1) + p0 * (y2 - x2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hpm1, abs_of_nonneg hp0, abs_sub_comm y1 x1,
      abs_sub_comm y2 x2]
  have hlin_e :
      ENNReal.ofReal |p0 + pm1 - p0 * x2 - pm1 * x1 - (p0 + pm1 - p0 * y2 - pm1 * y1)| ≤
        ENNReal.ofReal pm1 * ENNReal.ofReal |x1 - y1| +
          ENNReal.ofReal p0 * ENNReal.ofReal |x2 - y2| := by
    refine (ENNReal.ofReal_le_ofReal hlin).trans ?_
    rw [ENNReal.ofReal_add (mul_nonneg hpm1 (abs_nonneg _)) (mul_nonneg hp0 (abs_nonneg _)),
      ENNReal.ofReal_mul hpm1, ENNReal.ofReal_mul hp0]
  rw [kappa3f2_def, kappa3f2_def]
  exact hstep.trans (mul_le_mul_of_nonneg_left hlin_e zero_le)

/-- Unconditional extended-real entrywise $\ell^1$ contraction bound for `matH` on the
`[A_{i,j}, B_{i,j}]` box, requiring no differentiability hypothesis at `1`. -/
theorem matH_l1_contraction_box_ennreal (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p0 p1 : ℝ}
    (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
    {X Y : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : ∀ i j : Fin 2, X i j ∈ Icc (kappa3A_mat χ pm1 p1 i j) (kappa3B_mat χ pm1 p1 i j))
    (hY : ∀ i j : Fin 2, Y i j ∈ Icc (kappa3A_mat χ pm1 p1 i j) (kappa3B_mat χ pm1 p1 i j)) :
    ∑ a : Fin 2, ∑ b : Fin 2,
        ENNReal.ofReal |matH χ pm1 p0 p1 (κ := 3) X a b -
          matH χ pm1 p0 p1 (κ := 3) Y a b| ≤
      ∑ i : Fin 2, ∑ j : Fin 2,
        kappa3EENNReal χ pm1 p0 p1 (i.1 + 1) (j.1 + 1) * ENNReal.ofReal |X i j - Y i j| := by
  let A := kappa3A_mat χ pm1 p1
  let B := kappa3B_mat χ pm1 p1
  have hmem := kappa3A_B_mem_Icc χ hpm1 hp0 hp1 hsum
  have hA_mem : ∀ i j : Fin 2, A i j ∈ Icc (0 : ℝ) 1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [A, kappa3A_mat_apply, Fin.isValue]
    exacts [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1]
  have hB_mem : ∀ i j : Fin 2, B i j ∈ Icc (0 : ℝ) 1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [B, kappa3B_mat_apply, Fin.isValue]
    exacts [hmem.2.2.2.2.1, hmem.2.2.2.2.2.1, hmem.2.2.2.2.2.2.1, hmem.2.2.2.2.2.2.2]
  have hAS : A ∈ matS 3 := fun i j ↦ hA_mem i j
  have hBS : B ∈ matS 3 := fun i j ↦ hB_mem i j
  have hXS : X ∈ matS 3 := fun i j ↦
    ⟨(hA_mem i j).1.trans (hX i j).1, (hX i j).2.trans (hB_mem i j).2⟩
  have hYS : Y ∈ matS 3 := fun i j ↦
    ⟨(hA_mem i j).1.trans (hY i j).1, (hY i j).2.trans (hB_mem i j).2⟩
  let U := matG χ pm1 p0 p1 (κ := 3) X
  let V := matG χ pm1 p0 p1 (κ := 3) Y
  let L' := matG χ pm1 p0 p1 (κ := 3) B
  let U' := matG χ pm1 p0 p1 (κ := 3) A
  have hLS : L' ∈ matS 3 := matG_mapsTo χ hpm1 hp0 hp1 hsum 3 hBS
  have hUS : U' ∈ matS 3 := matG_mapsTo χ hpm1 hp0 hp1 hsum 3 hAS
  have hUX : ∀ a b : Fin 2, U a b ∈ Icc (L' a b) (U' a b) := fun a b ↦
    ⟨matG_antitoneOn χ hpm1 hp0 hp1 hsum 3 X hXS B hBS (fun i j ↦ (hX i j).2) a b,
     matG_antitoneOn χ hpm1 hp0 hp1 hsum 3 A hAS X hXS (fun i j ↦ (hX i j).1) a b⟩
  have hVY : ∀ a b : Fin 2, V a b ∈ Icc (L' a b) (U' a b) := fun a b ↦
    ⟨matG_antitoneOn χ hpm1 hp0 hp1 hsum 3 Y hYS B hBS (fun i j ↦ (hY i j).2) a b,
     matG_antitoneOn χ hpm1 hp0 hp1 hsum 3 A hAS Y hYS (fun i j ↦ (hY i j).1) a b⟩
  have hU_0b : ∀ b : Fin 2, ENNReal.ofReal |U 0 b - V 0 b| ≤
      pgfDerivENNReal χ (1 - p1 * A b 1 - p0 * A b 0) *
        (ENNReal.ofReal p0 * ENNReal.ofReal |X b 0 - Y b 0| +
          ENNReal.ofReal p1 * ENNReal.ofReal |X b 1 - Y b 1|) := fun b ↦ by
    rw [show U 0 b = kappa3f1 χ p0 p1 (X b 0) (X b 1) by simp [U, matG_entry_eq_kappa3f χ hsum],
      show V 0 b = kappa3f1 χ p0 p1 (Y b 0) (Y b 1) by simp [V, matG_entry_eq_kappa3f χ hsum]]
    exact kappa3f1_ennreal_lipschitz_box χ hp0 hp1 (by linarith) (hA_mem b 0).1 (hA_mem b 1).1
      (hB_mem b 0).2 (hB_mem b 1).2 (hX b 0) (hX b 1) (hY b 0) (hY b 1)
  have hU_1b : ∀ b : Fin 2, ENNReal.ofReal |U 1 b - V 1 b| ≤
      pgfDerivENNReal χ (p0 + pm1 - p0 * A b 1 - pm1 * A b 0) *
        (ENNReal.ofReal pm1 * ENNReal.ofReal |X b 0 - Y b 0| +
          ENNReal.ofReal p0 * ENNReal.ofReal |X b 1 - Y b 1|) := fun b ↦ by
    rw [show U 1 b = kappa3f2 χ pm1 p0 (X b 0) (X b 1) by simp [U, matG_entry_eq_kappa3f χ hsum],
      show V 1 b = kappa3f2 χ pm1 p0 (Y b 0) (Y b 1) by simp [V, matG_entry_eq_kappa3f χ hsum]]
    exact kappa3f2_ennreal_lipschitz_box χ hpm1 hp0 (by linarith) (hA_mem b 0).1 (hA_mem b 1).1
      (hB_mem b 0).2 (hB_mem b 1).2 (hX b 0) (hX b 1) (hY b 0) (hY b 1)
  have hH_0b : ∀ b : Fin 2,
      ENNReal.ofReal |matH χ pm1 p0 p1 (κ := 3) X 0 b -
          matH χ pm1 p0 p1 (κ := 3) Y 0 b| ≤
        pgfDerivENNReal χ (1 - p1 * L' b 1 - p0 * L' b 0) *
          (ENNReal.ofReal p0 * ENNReal.ofReal |U b 0 - V b 0| +
            ENNReal.ofReal p1 * ENNReal.ofReal |U b 1 - V b 1|) := fun b ↦ by
    rw [show matH χ pm1 p0 p1 (κ := 3) X 0 b = kappa3f1 χ p0 p1 (U b 0) (U b 1) by
        simp [matH_apply, U, matG_entry_eq_kappa3f χ hsum],
      show matH χ pm1 p0 p1 (κ := 3) Y 0 b = kappa3f1 χ p0 p1 (V b 0) (V b 1) by
        simp [matH_apply, V, matG_entry_eq_kappa3f χ hsum]]
    exact kappa3f1_ennreal_lipschitz_box χ hp0 hp1 (by linarith) (hLS b 0).1 (hLS b 1).1
      (hUS b 0).2 (hUS b 1).2 (hUX b 0) (hUX b 1) (hVY b 0) (hVY b 1)
  have hH_1b : ∀ b : Fin 2,
      ENNReal.ofReal |matH χ pm1 p0 p1 (κ := 3) X 1 b -
          matH χ pm1 p0 p1 (κ := 3) Y 1 b| ≤
        pgfDerivENNReal χ (p0 + pm1 - p0 * L' b 1 - pm1 * L' b 0) *
          (ENNReal.ofReal pm1 * ENNReal.ofReal |U b 0 - V b 0| +
            ENNReal.ofReal p0 * ENNReal.ofReal |U b 1 - V b 1|) := fun b ↦ by
    rw [show matH χ pm1 p0 p1 (κ := 3) X 1 b = kappa3f2 χ pm1 p0 (U b 0) (U b 1) by
        simp [matH_apply, U, matG_entry_eq_kappa3f χ hsum],
      show matH χ pm1 p0 p1 (κ := 3) Y 1 b = kappa3f2 χ pm1 p0 (V b 0) (V b 1) by
        simp [matH_apply, V, matG_entry_eq_kappa3f χ hsum]]
    exact kappa3f2_ennreal_lipschitz_box χ hpm1 hp0 (by linarith) (hLS b 0).1 (hLS b 1).1
      (hUS b 0).2 (hUS b 1).2 (hUX b 0) (hUX b 1) (hVY b 0) (hVY b 1)
  have hL'_eq : ∀ a b : Fin 2, L' a b =
      if a = 0 then kappa3f1 χ p0 p1 (B b 0) (B b 1)
      else kappa3f2 χ pm1 p0 (B b 0) (B b 1) :=
    fun a b ↦ matG_entry_eq_kappa3f χ hsum B a b
  have hcomb :
      ENNReal.ofReal |matH χ pm1 p0 p1 (κ := 3) X 0 0 - matH χ pm1 p0 p1 (κ := 3) Y 0 0| +
        ENNReal.ofReal |matH χ pm1 p0 p1 (κ := 3) X 0 1 - matH χ pm1 p0 p1 (κ := 3) Y 0 1| +
        ENNReal.ofReal |matH χ pm1 p0 p1 (κ := 3) X 1 0 - matH χ pm1 p0 p1 (κ := 3) Y 1 0| +
        ENNReal.ofReal |matH χ pm1 p0 p1 (κ := 3) X 1 1 - matH χ pm1 p0 p1 (κ := 3) Y 1 1| ≤
      kappa3EENNReal χ pm1 p0 p1 1 1 * ENNReal.ofReal |X 0 0 - Y 0 0| +
        kappa3EENNReal χ pm1 p0 p1 1 2 * ENNReal.ofReal |X 0 1 - Y 0 1| +
        kappa3EENNReal χ pm1 p0 p1 2 1 * ENNReal.ofReal |X 1 0 - Y 1 0| +
        kappa3EENNReal χ pm1 p0 p1 2 2 * ENNReal.ofReal |X 1 1 - Y 1 1| := by
    have h00 := hH_0b 0; have h01 := hH_0b 1; have h10 := hH_1b 0; have h11 := hH_1b 1
    have hu00 := hU_0b 0; have hu01 := hU_0b 1; have hu10 := hU_1b 0; have hu11 := hU_1b 1
    have hsub00 :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hu00 (zero_le : 0 ≤ ENNReal.ofReal p0))
          (mul_le_mul_of_nonneg_left hu01 (zero_le : 0 ≤ ENNReal.ofReal p1)))
        (zero_le : 0 ≤ pgfDerivENNReal χ (1 - p1 * L' 0 1 - p0 * L' 0 0))
    have hsub01 :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hu10 (zero_le : 0 ≤ ENNReal.ofReal p0))
          (mul_le_mul_of_nonneg_left hu11 (zero_le : 0 ≤ ENNReal.ofReal p1)))
        (zero_le : 0 ≤ pgfDerivENNReal χ (1 - p1 * L' 1 1 - p0 * L' 1 0))
    have hsub10 :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hu00 (zero_le : 0 ≤ ENNReal.ofReal pm1))
          (mul_le_mul_of_nonneg_left hu01 (zero_le : 0 ≤ ENNReal.ofReal p0)))
        (zero_le : 0 ≤ pgfDerivENNReal χ (p0 + pm1 - p0 * L' 0 1 - pm1 * L' 0 0))
    have hsub11 :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hu10 (zero_le : 0 ≤ ENNReal.ofReal pm1))
          (mul_le_mul_of_nonneg_left hu11 (zero_le : 0 ≤ ENNReal.ofReal p0)))
        (zero_le : 0 ≤ pgfDerivENNReal χ (p0 + pm1 - p0 * L' 1 1 - pm1 * L' 1 0))
    have hsum_bd := add_le_add (add_le_add (h00.trans hsub00) (h01.trans hsub01))
      (add_le_add (h10.trans hsub10) (h11.trans hsub11))
    simp only [hL'_eq 0 0, hL'_eq 0 1, hL'_eq 1 0, hL'_eq 1 1, ite_true, one_ne_zero, ite_false]
      at hsum_bd
    rw [← add_assoc] at hsum_bd
    refine hsum_bd.trans_eq ?_
    simp only [kappa3EENNReal_def, kappa3A_mat_apply, kappa3B_mat_apply, A, B,
      Fin.isValue, one_ne_zero, ↓reduceIte, or_true, and_self,
      show ¬((1 : ℕ) = 2) by decide, show ¬((2 : ℕ) = 1) by decide, or_false]
    ring
  simpa only [Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.zero_add,
    Nat.reduceAdd, add_assoc] using hcomb

end LipschitzEstimates

/-! ### 3. Theorem 4.5 -/

section TheoremKappa3

/-- **Theorem 4.5** of `arXiv:2406.00831v2`: when $\kappa = 3$ and
$E_{i,j} < 1$ in $[0, \infty]$ (`kappa3EENNReal`) for every $(i, j) \in \{1, 2\}^2$, the operator
`matH` has a unique fixed point in $\mathcal{S} = [0, 1]^{2 \times 2}$ and
`drawProb χ pm1 p0 p1 3 i j = 0` for all $i, j \in \{1, 2\}$. -/
theorem thm_kappa3 (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p0 p1 : ℝ}
    (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
    (hE : ∀ i ∈ ({1, 2} : Finset ℕ), ∀ j ∈ ({1, 2} : Finset ℕ),
      kappa3EENNReal χ pm1 p0 p1 i j < 1) :
    (∃! X, X ∈ matS 3 ∧ matH χ pm1 p0 p1 X = X) ∧
      (∀ i j, 1 ≤ i → i < 3 → 1 ≤ j → j < 3 → drawProb χ pm1 p0 p1 3 i j = 0) := by
  have ht1 := thm_1 χ hpm1 hp0 hp1 hsum 3
  obtain ⟨hLS, hLfix, _, hJWfix⟩ := ht1.1
  have hbd := kappa3_bounds χ hpm1 hp0 hp1 hsum
  let L : Matrix (Fin 2) (Fin 2) ℝ := matL χ pm1 p0 p1 3
  let U : Matrix (Fin 2) (Fin 2) ℝ := matJ 3 - matW χ pm1 p0 p1 3
  have hLU_le : ∀ i j : Fin 2, L i j ≤ U i j := fun i j ↦ by
    have hsum_le := winProb_add_lossProb_le_one χ hpm1 hp0 hp1 hsum 3 (i.1 + 1) (j.1 + 1)
    simp only [L, U, matL_apply, Matrix.sub_apply, matJ_apply, matW_apply]
    linarith
  have hA_le_L : ∀ i j : Fin 2, kappa3A_mat χ pm1 p1 i j ≤ L i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [L, matL_apply, kappa3A_mat_apply]
    · exact hbd.1
    · exact hbd.2.1
    · exact hbd.2.2.1
    · exact hbd.2.2.2.1
  have hU_le_B : ∀ i j : Fin 2, U i j ≤ kappa3B_mat χ pm1 p1 i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [U, Matrix.sub_apply, matJ_apply, matW_apply, kappa3B_mat_apply]
    · exact hbd.2.2.2.2.1
    · exact hbd.2.2.2.2.2.1
    · exact hbd.2.2.2.2.2.2.1
    · exact hbd.2.2.2.2.2.2.2
  have hL_box :
      ∀ i j : Fin 2, L i j ∈ Icc (kappa3A_mat χ pm1 p1 i j) (kappa3B_mat χ pm1 p1 i j) :=
    fun i j ↦ ⟨hA_le_L i j, (hLU_le i j).trans (hU_le_B i j)⟩
  have hU_box :
      ∀ i j : Fin 2, U i j ∈ Icc (kappa3A_mat χ pm1 p1 i j) (kappa3B_mat χ pm1 p1 i j) :=
    fun i j ↦ ⟨(hA_le_L i j).trans (hLU_le i j), hU_le_B i j⟩
  have hcontr := matH_l1_contraction_box_ennreal χ hpm1 hp0 hp1 hsum hL_box hU_box
  change ∑ a : Fin 2, ∑ b : Fin 2, ENNReal.ofReal |matH χ pm1 p0 p1 (κ := 3) L a b -
      matH χ pm1 p0 p1 (κ := 3) U a b| ≤ _ at hcontr
  have hLfix' : matH χ pm1 p0 p1 (κ := 3) L = L := hLfix
  have hJWfix' : matH χ pm1 p0 p1 (κ := 3) U = U := hJWfix
  rw [hLfix', hJWfix'] at hcontr
  have hL_eq_U : L = U := by
    by_contra hne
    have hex : ∃ i j : Fin 2, 0 < |L i j - U i j| := by
      by_contra h0; push Not at h0
      apply hne; ext i j
      exact sub_eq_zero.mp (abs_nonpos_iff.mp (h0 i j))
    obtain ⟨i₀, j₀, hpos⟩ := hex
    have hE_lt : ∀ i j : Fin 2, kappa3EENNReal χ pm1 p0 p1 (i.1 + 1) (j.1 + 1) < 1 := fun i j ↦
      hE (i.1 + 1) (by fin_cases i <;> decide) (j.1 + 1) (by fin_cases j <;> decide)
    have hterm_le : ∀ i j : Fin 2,
        kappa3EENNReal χ pm1 p0 p1 (i.1 + 1) (j.1 + 1) * ENNReal.ofReal |L i j - U i j| ≤
          ENNReal.ofReal |L i j - U i j| := fun i j ↦
      mul_le_of_le_one_left' (hE_lt i j).le
    have hterm_lt :
        kappa3EENNReal χ pm1 p0 p1 (i₀.1 + 1) (j₀.1 + 1) * ENNReal.ofReal |L i₀ j₀ - U i₀ j₀| <
          ENNReal.ofReal |L i₀ j₀ - U i₀ j₀| := by
      simpa using ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hpos).ne'
        ENNReal.ofReal_ne_top (hE_lt i₀ j₀)
    have hnt : ∀ i j : Fin 2,
        kappa3EENNReal χ pm1 p0 p1 (i.1 + 1) (j.1 + 1) * ENNReal.ofReal |L i j - U i j| ≠ ⊤ :=
      fun i j ↦ ((hterm_le i j).trans_lt ENNReal.ofReal_lt_top).ne
    have hstrict :
        (∑ i : Fin 2, ∑ j : Fin 2,
          kappa3EENNReal χ pm1 p0 p1 (i.1 + 1) (j.1 + 1) * ENNReal.ofReal |L i j - U i j|) <
          ∑ i : Fin 2, ∑ j : Fin 2, ENNReal.ofReal |L i j - U i j| := by
      simp only [Fin.sum_univ_two, Fin.isValue]
      fin_cases i₀ <;> fin_cases j₀
      · exact ENNReal.add_lt_add_of_lt_of_le
          (ENNReal.add_ne_top.mpr ⟨hnt 1 0, hnt 1 1⟩)
          (ENNReal.add_lt_add_of_lt_of_le (hnt 0 1) hterm_lt (hterm_le 0 1))
          (add_le_add (hterm_le 1 0) (hterm_le 1 1))
      · exact ENNReal.add_lt_add_of_lt_of_le
          (ENNReal.add_ne_top.mpr ⟨hnt 1 0, hnt 1 1⟩)
          (ENNReal.add_lt_add_of_le_of_lt (hnt 0 0) (hterm_le 0 0) hterm_lt)
          (add_le_add (hterm_le 1 0) (hterm_le 1 1))
      · exact ENNReal.add_lt_add_of_le_of_lt
          (ENNReal.add_ne_top.mpr ⟨hnt 0 0, hnt 0 1⟩)
          (add_le_add (hterm_le 0 0) (hterm_le 0 1))
          (ENNReal.add_lt_add_of_lt_of_le (hnt 1 1) hterm_lt (hterm_le 1 1))
      · exact ENNReal.add_lt_add_of_le_of_lt
          (ENNReal.add_ne_top.mpr ⟨hnt 0 0, hnt 0 1⟩)
          (add_le_add (hterm_le 0 0) (hterm_le 0 1))
          (ENNReal.add_lt_add_of_le_of_lt (hnt 1 0) (hterm_le 1 0) hterm_lt)
    exact (hcontr.trans_lt hstrict).false
  have huniq : ∃! X, X ∈ matS 3 ∧ matH χ pm1 p0 p1 X = X := by
    refine ⟨L, ⟨hLS, hLfix⟩, fun X ⟨hXS, hXfix⟩ ↦ ?_⟩
    have hbdX := ht1.2.1 X hXS hXfix
    exact matLE_antisymm (hL_eq_U ▸ hbdX.2) hbdX.1
  exact ⟨huniq, ht1.2.2.1.mpr huniq⟩

end TheoremKappa3

end Papers.arxiv_2406_00831
