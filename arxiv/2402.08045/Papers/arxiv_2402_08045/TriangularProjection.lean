module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. B. Aleksandrov, V. V. Peller,
   "Triangular projection on $\boldsymbol{S}_p,~0<p<1$, as $\boldsymbol{p}$ approaches 1",
   arXiv:2402.08045, https://arxiv.org/abs/2402.08045. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.08045/README.md.
-/

public import Papers.arxiv_2402_08045.DirichletKernelHp
public import Papers.arxiv_2402_08045.HankelSchatten
public import Papers.arxiv_2402_08045.SchattenInfinite

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sharp Estimates for the Triangular Projection $\mathcal{P}_n$ as $p \to 1^-$

This module formalizes Sections 6 (`\label{povedenie}`) and 7 (`\label{Osnova}`), together with
Eq. `(1.1)` (`\label{a_chto_esli_p=1?}`), of A. B. Aleksandrov and V. V. Peller,
*Triangular projection on $\boldsymbol{S}_p,~0<p<1$, as $\boldsymbol{p}$ approaches 1*
(`arXiv:2402.08045`).

## Main declarations

* `Papers.«arxiv-2402.08045».transformerPNorm_upperTriangularProj_le_dirichletKernelPlus`:
  upper bound $\|\mathcal{P}_n\|_{\mathcal{B}(\mathbf{S}_p)} \le (2n)^{1/p - 1} \|D_n^+\|_{H^p}$
  for all $0 < p \le 1$ and $n \ge 1$.
* `Papers.«arxiv-2402.08045».exists_const_transformerPNorm_upperTriangularProj_dirichletKernelPlus`:
  **Theorem 6.1** (`\label{cherepDn+}`, `\label{sverkhu-snizu}`), reducing
  $\|\mathcal{P}_n\|_{\mathcal{B}(\mathbf{S}_p)} = \|\chi_n\|_{\mathfrak{M}_p} =
  \|\Delta_n\|_{\mathfrak{M}_p}$ uniformly to $n^{1/p - 1} \|D_n^+\|_{H^p}$ for
  $p \in [1/2, 1)$ and $n \ge 1$.
* `Papers.«arxiv-2402.08045».exists_const_transformerPNorm_upperTriangularProj_bounds`:
  **Theorem 7.1** (`\label{koda}`), establishing the sharp uniform two-sided bounds
  $c n^{1/p - 1} \min\{(1 - p)^{-1}, \log n\} \le \|\mathcal{P}_n\|_{\mathcal{B}(\mathbf{S}_p)} =
  \|\chi_n\|_{\mathfrak{M}_p} = \|\Delta_n\|_{\mathfrak{M}_p} \le
  (2n)^{1/p - 1} \min\{2(1 - p)^{-1}, \log(5n)\}$ for $p \in [1/2, 1)$ and $n \ge 1$.
* `Papers.«arxiv-2402.08045».exists_const_transformerPNorm_upperTriangularProj_log_bounds` and
  `Papers.«arxiv-2402.08045».exists_const_transformerPNorm_one_upperTriangularProj_log_bounds`:
  the Section 7 logarithmic regime $1 - (\log n)^{-1} \le p < 1$ ($n \ge 3$) and its
  $p \to 1^-$ limit $k \log n \le \|\mathcal{P}_n\|_{\mathcal{B}(\mathbf{S}_1)} \le K \log n$.
* `Papers.«arxiv-2402.08045».exists_const_schurMultiplierPNorm_one_upperTriangularMask_bounds`:
  Eq. `(1.1)` (`\label{a_chto_esli_p=1?}`), $k \log(1 + n) \le \|\chi_n\|_{\mathfrak{M}_1} \le
  K \log(1 + n)$ for all $n \ge 1$.
* `Papers.«arxiv-2402.08045».exists_const_blockTransformerPNorm_blockUpperTriangularProj_bounds`:
  Section 7 Remark, extending Theorem 7.1 to the operator-valued block triangular projection
  $\mathcal{P}_n^{\mathcal{K}}$ on $\bigoplus_{j=1}^n \mathcal{K}$ for any nontrivial complex
  Hilbert space $\mathcal{K}$.

## Source correspondence

* `\label{cherepDn+}`, `\label{sverkhu-snizu}`, `\label{Pk-+}`, `\label{D+Pk-}`:
  `exists_const_transformerPNorm_upperTriangularProj_dirichletKernelPlus`.
* `\label{koda}`: `exists_const_transformerPNorm_upperTriangularProj_bounds`.
* Section 7 corollaries (`treugol_proektor_p-1.tex`, lines 831–838) and `\label{a_chto_esli_p=1?}`:
  `exists_const_transformerPNorm_upperTriangularProj_log_bounds`,
  `exists_const_transformerPNorm_one_upperTriangularProj_log_bounds`,
  `exists_const_schurMultiplierPNorm_one_upperTriangularMask_bounds`.
* Section 7 Remark (`treugol_proektor_p-1.tex`, lines 842–847):
  `exists_const_blockTransformerPNorm_blockUpperTriangularProj_bounds`.

## Formalization notes

None (in Section 6, `treugol_proektor_p-1.tex` line 702 prints `\Delta_{2^k - 1}` for
`\Delta_{2^k}` and lines 764–770 absorb the index shift $2^{k-1} - 1$ into $D_{2^{k-1}}^+$;
using $\Delta_{2^k}$ and the explicit shift $2^{k-1} - 1$ makes the chain exact for $k \ge 2$).
-/

namespace Papers.arxiv_2402_08045

public section
noncomputable section

open Complex MeasureTheory Set Filter
open scoped Real Topology ENNReal Matrix ContDiff

/-! ### 1. Dirichlet Kernel Coefficients and Elementary Triangular Lower Bounds -/

private def dirichletCoeff (n : ℕ) : ℤ →₀ ℂ :=
  Finsupp.onFinset (Finset.Icc (0 : ℤ) ((n : ℤ) - 1))
    (fun k ↦ if 0 ≤ k ∧ k ≤ (n : ℤ) - 1 then 1 else 0)
    (fun _ hk ↦ Finset.mem_Icc.mpr (by
      split_ifs at hk with h
      · exact h
      · exact absurd rfl hk))

private lemma dirichletCoeff_apply (n : ℕ) (k : ℤ) :
    dirichletCoeff n k = if 0 ≤ k ∧ k ≤ (n : ℤ) - 1 then 1 else 0 := by
  rw [dirichletCoeff, Finsupp.onFinset_apply]

private lemma dirichletCoeff_support_subset (n : ℕ) :
    ∀ k ∈ (dirichletCoeff n).support, k ∈ Set.Icc (0 : ℤ) ((n : ℤ) - 1) := by
  intro k hk
  rw [Finsupp.mem_support_iff, dirichletCoeff_apply] at hk
  split_ifs at hk with h
  · exact h
  · exact absurd rfl hk

private lemma trigPoly_dirichletCoeff (n : ℕ) :
    trigPoly (dirichletCoeff n) = dirichletKernelPlus n := by
  ext z
  have hsub : (dirichletCoeff n).support ⊆ Finset.Icc (0 : ℤ) ((n : ℤ) - 1) :=
    fun k hk ↦ Finset.mem_Icc.mpr (dirichletCoeff_support_subset n k hk)
  rw [trigPoly_apply, Finsupp.sum, Finset.sum_subset hsub
    (fun k _ hk ↦ by rw [Finsupp.notMem_support_iff.mp hk, zero_mul]), dirichletKernelPlus_apply]
  refine Finset.sum_nbij' (fun k : ℤ ↦ k.toNat) (fun j : ℕ ↦ (j : ℤ))
    (fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range, ← Int.ofNat_lt, Int.toNat_of_nonneg hk.1]; omega)
    (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk; exact Int.toNat_of_nonneg hk.1)
    (fun j _ ↦ Int.toNat_natCast j)
    fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  simp only [dirichletCoeff_apply, hk.1, hk.2, and_self, ↓reduceIte, one_mul,
    Int.toNat_of_nonneg hk.1]

private lemma hankelMatrix_dirichletCoeff (n : ℕ) :
    hankelMatrix n (dirichletCoeff n) = antiTriangularMask n := by
  ext i j
  simp only [hankelMatrix_apply, dirichletCoeff_apply, antiTriangularMask_apply]
  have hi : (i : ℕ) < n := i.isLt
  have hj : (j : ℕ) < n := j.isLt
  have hiff : (0 ≤ ((i : ℕ) : ℤ) + ((j : ℕ) : ℤ) ∧
      ((i : ℕ) : ℤ) + ((j : ℕ) : ℤ) ≤ (n : ℤ) - 1) ↔ (i : ℕ) + (j : ℕ) < n := by
    omega
  by_cases h : (i : ℕ) + (j : ℕ) < n
  · have hpos := hiff.mpr h
    simp only [h, hpos.1, hpos.2, and_self, ↓reduceIte]
  · simp only [h, mt hiff.mp h, ↓reduceIte]

private lemma one_le_schurMultiplierPNorm_upperTriangularMask {p : ℝ} (hp0 : 0 < p) {n : ℕ}
    (hn : 1 ≤ n) : 1 ≤ schurMultiplierPNorm p (upperTriangularMask n) := by
  let idx : Fin n := ⟨0, hn⟩
  let u : Fin n → ℂ := Pi.single idx 1
  have hu_sq : ∑ i : Fin n, ‖u i‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single idx (fun i _ hi ↦ by simp [u, hi])
      (fun h ↦ (h (Finset.mem_univ idx)).elim)]
    simp [u]
  let B : Matrix (Fin n) (Fin n) ℂ := Matrix.vecMulVec u u
  have hB_norm : Matrix.schattenNorm p B = 1 := by
    rw [schattenNorm_vecMulVec hp0, hu_sq, Real.one_rpow, one_mul]
  have hMaskB : upperTriangularMask n ⊙ B = B := by
    ext i j
    simp only [Matrix.hadamard_apply, upperTriangularMask_apply, B, Matrix.vecMulVec_apply,
      u, Pi.single_apply]
    by_cases hi : i = idx <;> by_cases hj : j = idx
    · subst hi hj; simp
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  calc (1 : ℝ) = Matrix.schattenNorm p (upperTriangularMask n ⊙ B) := by rw [hMaskB, hB_norm]
    _ ≤ schurMultiplierPNorm p (upperTriangularMask n) := by
        rw [schurMultiplierPNorm_def]
        exact le_csSup (bddAbove_schurMultiplier_set hp0 (upperTriangularMask n))
          ⟨B, hB_norm.le, rfl⟩

private lemma schurMultiplierPNorm_upperTriangularMask_mono {p : ℝ} (hp0 : 0 < p) {m n : ℕ}
    (hmn : m ≤ n) :
    schurMultiplierPNorm p (upperTriangularMask m) ≤
      schurMultiplierPNorm p (upperTriangularMask n) := by
  have hsub : upperTriangularMask m =
      (upperTriangularMask n).submatrix (Fin.castLE hmn) (Fin.castLE hmn) := by
    ext i j
    simp only [upperTriangularMask_apply, Matrix.submatrix_apply, Fin.le_def, Fin.val_castLE]
  rw [hsub]
  exact schurMultiplierPNorm_submatrix_le hp0 (upperTriangularMask n)
    (Fin.castLE_injective hmn) (Fin.castLE_injective hmn)

private lemma schattenNorm_submatrix_castLE_le {m n : ℕ} (hmn : m ≤ n) {p : ℝ} (hp0 : 0 < p)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.schattenNorm p (A.submatrix (Fin.castLE hmn) (Fin.castLE hmn)) ≤
      Matrix.schattenNorm p A := by
  let Tm := (Matrix.toEuclideanLin (A.submatrix (Fin.castLE hmn) (Fin.castLE hmn)))
    |>.toContinuousLinearMap
  let comp := lp2ToFin m ∘L embedMatrixCLM A ∘L (finToLp2 m).toContinuousLinearMap
  have hcomp : Tm = comp := by
    ext x i
    simp only [Tm, comp, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      lp2ToFin_apply, embedMatrixCLM_def, finToLp2_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply]
    have him : (i : ℕ) < m := i.isLt
    have hin : (i : ℕ) < n := him.trans_le hmn
    simp only [hin, ↓reduceDIte]
    change _ = (∑ j : Fin n, A ⟨i, hin⟩ j * if hj : (j : ℕ) < m then x.ofLp ⟨j, hj⟩ else 0)
    let emb : Fin m ↪ Fin n := ⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩
    have hzero : ∀ j ∈ (Finset.univ : Finset (Fin n)), j ∉ Finset.univ.map emb →
        A ⟨i, hin⟩ j * (if hj : (j : ℕ) < m then x.ofLp ⟨j, hj⟩ else 0) = 0 := fun j _ hj ↦ by
      have hnot : ¬ (j : ℕ) < m := fun hlt ↦
        hj (Finset.mem_map.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hnot]
    rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (j : ℕ) < m := j.isLt
    have hemb : emb j = Fin.castLE hmn j := rfl
    rw [hemb]
    simp only [Fin.val_castLE, hj, ↓reduceDIte]
    have hi_eq : Fin.castLE hmn i = ⟨i, hin⟩ := Fin.ext rfl
    have hj_eq : (⟨(j : ℕ), hj⟩ : Fin m) = j := Fin.eta j hj
    rw [hi_eq, hj_eq]
  have hgauge : Tm.schattenQuasiGauge p ≤ ENNReal.ofReal (Matrix.schattenNorm p A) := by
    rw [hcomp]
    refine (ContinuousLinearMap.schattenQuasiGauge_comp_comp_le hp0 _ _ _).trans ?_
    have hn1 : ‖lp2ToFin m‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (norm_lp2ToFin_le m)
    have hn2 : ‖(finToLp2 m).toContinuousLinearMap‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (finToLp2 m).norm_toContinuousLinearMap_le
    calc ‖lp2ToFin m‖ₑ * (embedMatrixCLM A).schattenQuasiGauge p *
            ‖(finToLp2 m).toContinuousLinearMap‖ₑ
        ≤ 1 * ENNReal.ofReal (Matrix.schattenNorm p A) * 1 := by
          gcongr; exact (schattenQuasiGauge_embedMatrixCLM hp0 A).le
      _ = ENNReal.ofReal (Matrix.schattenNorm p A) := by simp
  rw [schattenQuasiGauge_toEuclideanLin_eq hp0] at hgauge
  exact (ENNReal.ofReal_le_ofReal_iff (Matrix.schattenNorm_nonneg p A)).mp hgauge

/-! ### 2. Upper Estimate and Section 6 Dyadic Reduction (`\label{cherepDn+}`) -/

/-- Upper estimate of **Theorem 6.1** (`\label{cherepDn+}`, `\label{sverkhu-snizu}`) for all
$p \in (0, 1]$ and $n \ge 1$:
$$\|\mathcal{P}_n\|_{\mathcal{B}(\mathbf{S}_p)} = \|\chi_n\|_{\mathfrak{M}_p} =
\|\Delta_n\|_{\mathfrak{M}_p} \le (2n)^{1/p - 1} \|D_n^+\|_{H^p}.$$ -/
theorem transformerPNorm_upperTriangularProj_le_dirichletKernelPlus {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    transformerPNorm p (upperTriangularProj n) ≤
      (2 * (n : ℝ)) ^ (1 / p - 1) * circleLpQuasinorm p (dirichletKernelPlus n) := by
  have hmult := schurMultiplierPNorm_hankelMatrix_le hp0 hp1 hn (dirichletCoeff_support_subset n)
  rw [hankelMatrix_dirichletCoeff, trigPoly_dirichletCoeff] at hmult
  have heq := transformerPNorm_upperTriangularProj_eq hp0 n
  rwa [← heq.2, ← heq.1] at hmult

private lemma sampleCoeff_standardSmoothBump_symm (M : ℕ) (hM : 0 < M) (j : ℤ) :
    sampleCoeff (fun t : ℝ ↦ (standardSmoothBump t : ℂ))
        (hasCompactSupport_standardSmoothBump.comp_left ofReal_zero) M hM (-j) =
      sampleCoeff (fun t : ℝ ↦ (standardSmoothBump t : ℂ))
        (hasCompactSupport_standardSmoothBump.comp_left ofReal_zero) M hM j := by
  simp only [sampleCoeff_apply, Int.cast_neg, neg_div, standardSmoothBump_even]

private lemma circleLpPow_rieszProjStrictPlus_eq_rieszProjMinus (p : ℝ) (M : ℕ) (hM : 0 < M) :
    circleLpPow p (trigPoly (rieszProjStrictPlus
        (sampleCoeff (fun t : ℝ ↦ (standardSmoothBump t : ℂ))
          (hasCompactSupport_standardSmoothBump.comp_left ofReal_zero) M hM))) =
      circleLpPow p (trigPoly (rieszProjMinus
        (sampleCoeff (fun t : ℝ ↦ (standardSmoothBump t : ℂ))
          (hasCompactSupport_standardSmoothBump.comp_left ofReal_zero) M hM))) := by
  let qℂ : ℝ → ℂ := fun t ↦ (standardSmoothBump t : ℂ)
  have hq_supp : HasCompactSupport qℂ := hasCompactSupport_standardSmoothBump.comp_left ofReal_zero
  let s := sampleCoeff qℂ hq_supp M hM
  have hsymm : (fun z : UnitAddCircle ↦ trigPoly (rieszProjStrictPlus s) (-z)) =
      trigPoly (rieszProjMinus s) := by
    ext z
    rw [trigPoly_apply, trigPoly_apply, Finsupp.sum, Finsupp.sum]
    refine Finset.sum_nbij' (fun j : ℤ ↦ -j) (fun j : ℤ ↦ -j)
      (fun j hj ↦ by
        rw [Finsupp.mem_support_iff, rieszProjStrictPlus_apply] at hj
        split_ifs at hj with hjpos
        · rw [Finsupp.mem_support_iff, rieszProjMinus_apply]
          simp only [show -j < 0 by omega, ↓reduceIte]
          rw [show s (-j) = s j from sampleCoeff_standardSmoothBump_symm M hM j]
          exact hj
        · exact absurd rfl hj)
      (fun j hj ↦ by
        rw [Finsupp.mem_support_iff, rieszProjMinus_apply] at hj
        split_ifs at hj with hjneg
        · rw [Finsupp.mem_support_iff, rieszProjStrictPlus_apply]
          simp only [show 0 < -j by omega, ↓reduceIte]
          rw [show s (-j) = s j from sampleCoeff_standardSmoothBump_symm M hM j]
          exact hj
        · exact absurd rfl hj)
      (fun _ _ ↦ neg_neg _) (fun _ _ ↦ neg_neg _) fun j _ ↦ ?_
    simp only [rieszProjStrictPlus_apply, rieszProjMinus_apply]
    split_ifs with h1 h2
    · rw [sampleCoeff_standardSmoothBump_symm, fourier_apply, fourier_apply, neg_smul, smul_neg]
    · omega
    · omega
    · simp
  rw [← circleLpPow_comp_neg p (trigPoly (rieszProjStrictPlus s)), hsymm]

private lemma exists_const_dyadic_lower_bound :
    ∃ c₀ > 0, ∀ p ∈ Set.Ico (1 / 2 : ℝ) 1, ∀ k : ℕ, 2 ≤ k →
      c₀ * ((2 ^ k : ℕ) : ℝ) ^ (1 / p - 1) *
          circleLpQuasinorm p (dirichletKernelPlus (2 ^ (k - 1) - 1)) ≤
        schurMultiplierPNorm p (antiTriangularMask (2 ^ k)) := by
  let qℂ : ℝ → ℂ := fun t ↦ (standardSmoothBump t : ℂ)
  have hq_supp : HasCompactSupport qℂ := hasCompactSupport_standardSmoothBump.comp_left ofReal_zero
  have hq_smooth : ContDiff ℝ ∞ qℂ := Complex.ofRealCLM.contDiff.comp standardSmoothBump_contDiff
  have hq_tsupp : tsupport qℂ ⊆ Set.Icc (-1 : ℝ) 1 := by
    intro t ht
    have hsupp : Function.support qℂ = Function.support standardSmoothBump := by
      ext x; simp [qℂ]
    rw [← tsupport_standardSmoothBump]
    simpa only [tsupport, hsupp] using ht
  have hq_part : ∀ t ∈ Set.Icc (0 : ℝ) 1, qℂ t + qℂ (t - 1) = 1 := fun t ht ↦ by
    simp only [qℂ, ← Complex.ofReal_add, standardSmoothBump_add_sub_one ht, Complex.ofReal_one]
  obtain ⟨d, hd_pos, hd⟩ :=
    exists_const_hankelMatrix_schattenNorm_bounds (p₀ := 1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨S, hS_pos, hS⟩ :=
    exists_const_rpow_mul_circleLpQuasinorm_trigPolyOfSamples_le (p₀ := 1 / 2) (by norm_num)
      hq_supp hq_smooth
  refine ⟨d / (8 * S), by positivity, fun p hp k hk2 ↦ ?_⟩
  have hp_pos : 0 < p := by linarith [hp.1]
  have hp1_le : p ≤ 1 := hp.2.le
  set M : ℕ := 2 ^ (k - 1)
  have hM_pos : 0 < M := pow_pos two_pos _
  set m : ℕ := M - 1
  have hm1 : 1 ≤ m := by
    have h2 : 2 ≤ M := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right two_pos (by omega)
    omega
  have hm_succ : m + 1 = M := Nat.sub_add_cancel hM_pos
  set N : ℕ := 2 ^ k
  have hN_eq : N = 2 * M := by
    dsimp only [N, M]
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
  have hN_le : N ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right two_pos (by omega)
  let s : ℤ →₀ ℂ := sampleCoeff qℂ hq_supp M hM_pos
  let shift : ℤ ≃ ℤ := Equiv.addLeft (N : ℤ)
  let pk : ℤ →₀ ℂ := s.equivMapDomain shift
  let pkMinus : ℤ →₀ ℂ := pk.filter fun r ↦ r < (N : ℤ)
  have hs_supp : ∀ j ∈ s.support, j ∈ Set.Icc (-((M : ℤ) - 1)) ((M : ℤ) - 1) :=
    sampleCoeff_support_subset_Icc hq_supp hq_smooth.continuous hq_tsupp hM_pos
  have hpk_supp : ∀ r ∈ pk.support,
      r ∈ Set.Icc (((2 ^ (k - 1) : ℕ) : ℤ) + 1) (((2 ^ (k + 1) : ℕ) : ℤ) - 1) := by
    intro r hr
    rw [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply] at hr
    have hmem := hs_supp _ (Finsupp.mem_support_iff.mpr hr)
    have hsymm_eq : shift.symm r = r - (N : ℤ) := by
      simp only [shift, Equiv.addLeft_symm, Equiv.coe_addLeft]; ring
    rw [hsymm_eq] at hmem
    have h2k1 : 2 ^ (k + 1) = 4 * M := by
      have : k + 1 = 2 + (k - 1) := by omega
      rw [this, pow_add]; dsimp only [M]; ring
    rw [Set.mem_Icc, h2k1]
    change (M : ℤ) + 1 ≤ r ∧ r ≤ ((4 * M : ℕ) : ℤ) - 1
    rw [Set.mem_Icc, hN_eq] at hmem
    push_cast at hmem ⊢
    omega
  have hpkMinus_supp : ∀ r ∈ pkMinus.support,
      r ∈ Set.Icc (((2 ^ (k - 1) : ℕ) : ℤ) + 1) (((2 ^ (k + 1) : ℕ) : ℤ) - 1) := by
    intro r hr
    rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hr
    split_ifs at hr
    · exact hpk_supp r (Finsupp.mem_support_iff.mpr hr)
    · exact absurd rfl hr
  have hpkMinus_lt : ∀ r ∈ pkMinus.support, r < (N : ℤ) := by
    intro r hr
    rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hr
    split_ifs at hr with hlt
    · exact hlt
    · exact absurd rfl hr
  have htrig_pk : trigPoly pk = fun z ↦ fourier (N : ℤ) z * trigPoly s z := by
    ext z
    rw [trigPoly_apply, trigPoly_apply, Finsupp.sum, Finsupp.sum]
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun r : ℤ ↦ r - (N : ℤ)) (fun j : ℤ ↦ (N : ℤ) + j)
      (fun r hr ↦ by
        rw [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply] at hr
        have hsymm_eq : shift.symm r = r - (N : ℤ) := by
          simp only [shift, Equiv.addLeft_symm, Equiv.coe_addLeft]; ring
        rwa [hsymm_eq, ← Finsupp.mem_support_iff] at hr)
      (fun j hj ↦ by
        rw [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply]
        have hsymm_eq : shift.symm ((N : ℤ) + j) = j := by
          simp only [shift, Equiv.addLeft_symm, Equiv.coe_addLeft]; ring
        rwa [hsymm_eq, ← Finsupp.mem_support_iff])
      (fun r _ ↦ by ring) (fun j _ ↦ by ring) fun r _ ↦ ?_
    have h1 : pk r = s (r - (N : ℤ)) := by
      simp only [pk, Finsupp.equivMapDomain_apply, shift, Equiv.addLeft_symm, Equiv.coe_addLeft]
      ring_nf
    rw [h1, mul_left_comm, ← fourier_add, add_comm (N : ℤ), sub_add_cancel]
  have htrig_pkMinus :
      trigPoly pkMinus = fun z ↦ fourier (N : ℤ) z * trigPoly (rieszProjMinus s) z := by
    ext z
    rw [trigPoly_apply, trigPoly_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_nbij' (fun r : ℤ ↦ r - (N : ℤ)) (fun j : ℤ ↦ (N : ℤ) + j)
      (fun r hr ↦ by
        rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hr
        split_ifs at hr with hlt
        · rw [Finsupp.equivMapDomain_apply] at hr
          have hsymm_eq : shift.symm r = r - (N : ℤ) := by
            simp only [shift, Equiv.addLeft_symm, Equiv.coe_addLeft]; ring
          rw [hsymm_eq] at hr
          rw [Finsupp.mem_support_iff, rieszProjMinus_apply]
          simp only [show r - (N : ℤ) < 0 by omega, ↓reduceIte]
          exact hr
        · exact absurd rfl hr)
      (fun j hj ↦ by
        rw [Finsupp.mem_support_iff, rieszProjMinus_apply] at hj
        split_ifs at hj with hneg
        · rw [Finsupp.mem_support_iff, Finsupp.filter_apply]
          simp only [show (N : ℤ) + j < (N : ℤ) by omega, ↓reduceIte]
          rw [Finsupp.equivMapDomain_apply]
          have hsymm_eq : shift.symm ((N : ℤ) + j) = j := by
            simp only [shift, Equiv.addLeft_symm, Equiv.coe_addLeft]; ring
          rwa [hsymm_eq]
        · exact absurd rfl hj)
      (fun r _ ↦ by ring) (fun j _ ↦ by ring) fun r hr ↦ ?_
    rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hr
    split_ifs at hr with hlt
    · have h1 : pk r = s (r - (N : ℤ)) := by
        simp only [pk, Finsupp.equivMapDomain_apply, shift, Equiv.addLeft_symm, Equiv.coe_addLeft]
        ring_nf
      rw [Finsupp.filter_apply]
      simp only [hlt, ↓reduceIte]
      rw [h1, rieszProjMinus_apply]
      simp only [show r - (N : ℤ) < 0 by omega, ↓reduceIte]
      rw [mul_left_comm, ← fourier_add, add_comm (N : ℤ), sub_add_cancel]
    · exact absurd rfl hr
  have hDir_pow :
      circleLpPow p (dirichletKernelPlus m) ≤ 2 * circleLpPow p (trigPoly pkMinus) := by
    let Pplus : UnitAddCircle → ℂ := fun z ↦
      fourier (N : ℤ) z * trigPoly (rieszProjStrictPlus s) z
    let PminusShift : UnitAddCircle → ℂ := fun z ↦
      fourier ((M : ℤ)) z * trigPoly pkMinus z
    have hdec : (fun z : UnitAddCircle ↦ fourier ((N : ℤ) + 1) z * dirichletKernelPlus m z) =
        Pplus + PminusShift := by
      ext z
      have hdecomp := rieszProjStrictPlus_add_rieszProjMinus_trigPolyOfSamples hq_supp
        hq_smooth.continuous hq_tsupp hq_part m z
      have h1 : fourier ((N : ℤ) + 1) z * dirichletKernelPlus m z =
          fourier ((N : ℤ) + 1) z *
            (fourier (-1 : ℤ) z * trigPoly (rieszProjStrictPlus s) z +
              fourier (m : ℤ) z * trigPoly (rieszProjMinus s) z) := by
        have hcongr : sampleCoeff qℂ hq_supp (m + 1) (Nat.succ_pos m) = s := by
          ext j; simp [s, hm_succ]
        rw [← hdecomp, hcongr]
      rw [h1, mul_add]
      have hL : fourier ((N : ℤ) + 1) z *
          (fourier (-1 : ℤ) z * trigPoly (rieszProjStrictPlus s) z) = Pplus z := by
        dsimp only [Pplus]
        rw [← mul_assoc, ← fourier_add, show ((N : ℤ) + 1) + -1 = (N : ℤ) by ring]
      have hR : fourier ((N : ℤ) + 1) z * (fourier (m : ℤ) z * trigPoly (rieszProjMinus s) z) =
          PminusShift z := by
        dsimp only [PminusShift]
        rw [htrig_pkMinus, ← mul_assoc, ← mul_assoc, ← fourier_add, ← fourier_add]
        have hM_eq : (m : ℤ) + 1 = (M : ℤ) := by exact_mod_cast hm_succ
        have hexp_eq : (N : ℤ) + 1 + (m : ℤ) = (M : ℤ) + (N : ℤ) := by linarith
        rw [hexp_eq]
      rw [hL, hR]; rfl
    have hPplus_pow : circleLpPow p Pplus = circleLpPow p (trigPoly pkMinus) := by
      have h1 : circleLpPow p Pplus = circleLpPow p (trigPoly (rieszProjStrictPlus s)) :=
        circleLpPow_fourier_mul p (N : ℤ) _
      have h2 : circleLpPow p (trigPoly pkMinus) = circleLpPow p (trigPoly (rieszProjMinus s)) := by
        rw [htrig_pkMinus]; exact circleLpPow_fourier_mul p (N : ℤ) _
      rw [h1, h2, circleLpPow_rieszProjStrictPlus_eq_rieszProjMinus p M hM_pos]
    have hPminus_pow : circleLpPow p PminusShift = circleLpPow p (trigPoly pkMinus) :=
      circleLpPow_fourier_mul p (M : ℤ) _
    have hcont1 : Integrable (fun z : UnitAddCircle ↦ ‖Pplus z‖ ^ p) AddCircle.haarAddCircle :=
      ((((fourier (N : ℤ)).continuous.mul (continuous_trigPoly _)).norm).rpow_const
        fun _ ↦ Or.inr hp_pos.le).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hcont2 : Integrable (fun z : UnitAddCircle ↦ ‖PminusShift z‖ ^ p)
        AddCircle.haarAddCircle :=
      ((((fourier (M : ℤ)).continuous.mul (continuous_trigPoly pkMinus)).norm).rpow_const
        fun _ ↦ Or.inr hp_pos.le).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hsum := circleLpPow_add_le hp_pos hp1_le hcont1 hcont2
    rw [← hdec, circleLpPow_fourier_mul, hPplus_pow, hPminus_pow, ← two_mul] at hsum
    exact hsum
  have hDir_le : circleLpQuasinorm p (dirichletKernelPlus m) ≤
      4 * circleLpQuasinorm p (trigPoly pkMinus) := by
    rw [circleLpQuasinorm_def, circleLpQuasinorm_def]
    have h1 : (circleLpPow p (dirichletKernelPlus m)) ^ (1 / p) ≤
        (2 * circleLpPow p (trigPoly pkMinus)) ^ (1 / p) :=
      Real.rpow_le_rpow (circleLpPow_nonneg p _) hDir_pow (one_div_nonneg.mpr hp_pos.le)
    rw [Real.mul_rpow zero_le_two (circleLpPow_nonneg p _)] at h1
    have h2 : (2 : ℝ) ^ (1 / p) ≤ 4 := by
      have h1p : 1 / p ≤ 2 := by rw [div_le_iff₀ hp_pos]; linarith [hp.1]
      calc (2 : ℝ) ^ (1 / p) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two h1p
        _ = 4 := by norm_num
    exact h1.trans (mul_le_mul_of_nonneg_right h2
      (Real.rpow_nonneg (circleLpPow_nonneg p _) _))
  have hThm4_low := (hd p hp (by omega : 1 ≤ k) hpkMinus_supp).1
  have hThm4_high := (hd p hp (by omega : 1 ≤ k) hpk_supp).2
  have hHankel_chain :
      Matrix.schattenNorm p (hankelMatrix (2 ^ (k + 1)) pkMinus) ≤
        schurMultiplierPNorm p (antiTriangularMask N) *
          Matrix.schattenNorm p (hankelMatrix (2 ^ (k + 1)) pk) := by
    rw [schattenNorm_hankelMatrix_eq_of_le hp_pos hN_le hpkMinus_lt]
    have hfilt : hankelMatrix N pkMinus = hankelMatrix N pk ⊙ antiTriangularMask N := by
      simpa only [pkMinus] using hankelMatrix_filter_lt_self_eq_hadamard_antiTriangularMask N pk
    rw [hfilt, Matrix.hadamard_comm]
    have hsub_le : Matrix.schattenNorm p (hankelMatrix N pk) ≤
        Matrix.schattenNorm p (hankelMatrix (2 ^ (k + 1)) pk) := by
      have hsub : (hankelMatrix (2 ^ (k + 1)) pk).submatrix
          (Fin.castLE hN_le) (Fin.castLE hN_le) = hankelMatrix N pk := by ext i j; simp
      rw [← hsub]
      exact schattenNorm_submatrix_castLE_le hN_le hp_pos _
    exact (schattenNorm_hadamard_le_schurMultiplierPNorm_mul hp_pos _ _).trans
      (mul_le_mul_of_nonneg_left hsub_le (schurMultiplierPNorm_nonneg hp_pos _))
  have hPk_mult : d * circleLpQuasinorm p (trigPoly pkMinus) ≤
      schurMultiplierPNorm p (antiTriangularMask N) * circleLpQuasinorm p (trigPoly pk) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / p) := Real.rpow_pos_of_pos two_pos _
    have hcomb : (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / p) * (d * circleLpQuasinorm p (trigPoly pkMinus)) ≤
        (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / p) *
          (schurMultiplierPNorm p (antiTriangularMask N) * circleLpQuasinorm p (trigPoly pk)) := by
      calc (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / p) * (d * circleLpQuasinorm p (trigPoly pkMinus))
          = d * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / p) * circleLpQuasinorm p (trigPoly pkMinus) := by
            ring
        _ ≤ Matrix.schattenNorm p (hankelMatrix (2 ^ (k + 1)) pkMinus) := hThm4_low
        _ ≤ schurMultiplierPNorm p (antiTriangularMask N) *
              Matrix.schattenNorm p (hankelMatrix (2 ^ (k + 1)) pk) := hHankel_chain
        _ ≤ schurMultiplierPNorm p (antiTriangularMask N) *
              ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / p) * circleLpQuasinorm p (trigPoly pk)) :=
            mul_le_mul_of_nonneg_left hThm4_high (schurMultiplierPNorm_nonneg hp_pos _)
        _ = (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / p) *
              (schurMultiplierPNorm p (antiTriangularMask N) * circleLpQuasinorm p (trigPoly pk)) :=
            by ring
    exact le_of_mul_le_mul_left hcomb h2pos
  have hPk_upper :
      ((N : ℝ) ^ (1 / p - 1)) * circleLpQuasinorm p (trigPoly pk) ≤ 2 * S := by
    have hnorm_eq : circleLpQuasinorm p (trigPoly pk) = circleLpQuasinorm p (trigPoly s) := by
      rw [htrig_pk]; exact circleLpQuasinorm_fourier_mul p (N : ℤ) _
    have hS_bound := hS p ⟨hp.1, hp1_le⟩ M hM_pos
    have hN_split : ((N : ℝ) ^ (1 / p - 1)) =
        (2 : ℝ) ^ (1 / p - 1) * ((M : ℝ) ^ (1 / p - 1)) := by
      rw [hN_eq, Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow zero_le_two (Nat.cast_nonneg M)]
    have h2_le : (2 : ℝ) ^ (1 / p - 1) ≤ 2 := by
      have hexp : 1 / p - 1 ≤ 1 := by
        have : 1 / p ≤ 2 := by rw [div_le_iff₀ hp_pos]; linarith [hp.1]
        linarith
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hexp
    rw [hnorm_eq, hN_split, mul_assoc]
    exact mul_le_mul h2_le hS_bound
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg M) _) (circleLpQuasinorm_nonneg p _))
      zero_le_two
  calc (d / (8 * S)) * (N : ℝ) ^ (1 / p - 1) * circleLpQuasinorm p (dirichletKernelPlus m)
      ≤ (d / (8 * S)) * (N : ℝ) ^ (1 / p - 1) * (4 * circleLpQuasinorm p (trigPoly pkMinus)) :=
        mul_le_mul_of_nonneg_left hDir_le (by positivity)
    _ = (1 / (2 * S)) * (N : ℝ) ^ (1 / p - 1) * (d * circleLpQuasinorm p (trigPoly pkMinus)) := by
        ring
    _ ≤ (1 / (2 * S)) * (N : ℝ) ^ (1 / p - 1) *
          (schurMultiplierPNorm p (antiTriangularMask N) * circleLpQuasinorm p (trigPoly pk)) :=
        mul_le_mul_of_nonneg_left hPk_mult (by positivity)
    _ = (1 / (2 * S)) * ((N : ℝ) ^ (1 / p - 1) * circleLpQuasinorm p (trigPoly pk)) *
          schurMultiplierPNorm p (antiTriangularMask N) := by ring
    _ ≤ (1 / (2 * S)) * (2 * S) * schurMultiplierPNorm p (antiTriangularMask N) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPk_upper (by positivity))
          (schurMultiplierPNorm_nonneg hp_pos _)
    _ = schurMultiplierPNorm p (antiTriangularMask N) := by
        rw [one_div, inv_mul_cancel₀ (by positivity : 2 * S ≠ 0), one_mul]

/-- **Theorem 6.1** (`\label{cherepDn+}`, `\label{sverkhu-snizu}`):
uniformly for $p \in [1/2, 1)$ and $n \ge 1$, there exists a universal constant $c > 0$ such that
$$c \, n^{1/p - 1} \|D_n^+\|_{H^p} \le \|\mathcal{P}_n\|_{\mathcal{B}(\mathbf{S}_p)} =
\|\chi_n\|_{\mathfrak{M}_p} = \|\Delta_n\|_{\mathfrak{M}_p} \le
(2n)^{1/p - 1} \|D_n^+\|_{H^p}.$$ -/
theorem exists_const_transformerPNorm_upperTriangularProj_dirichletKernelPlus :
    ∃ c > 0, ∀ p ∈ Set.Ico (1 / 2 : ℝ) 1, ∀ {n : ℕ}, 1 ≤ n →
      c * (n : ℝ) ^ (1 / p - 1) * circleLpQuasinorm p (dirichletKernelPlus n) ≤
        transformerPNorm p (upperTriangularProj n) ∧
      transformerPNorm p (upperTriangularProj n) =
        schurMultiplierPNorm p (upperTriangularMask n) ∧
      schurMultiplierPNorm p (upperTriangularMask n) =
        schurMultiplierPNorm p (antiTriangularMask n) ∧
      schurMultiplierPNorm p (antiTriangularMask n) =
        infSchurMultiplierPNorm p (infAntiTriangularMask n) ∧
      transformerPNorm p (upperTriangularProj n) ≤
        (2 * (n : ℝ)) ^ (1 / p - 1) * circleLpQuasinorm p (dirichletKernelPlus n) := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_const_dyadic_lower_bound
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_const_dirichletKernelPlus_natLog_le
  have hlog15_pos : 0 < Real.log 15 := Real.log_pos (by norm_num)
  let c : ℝ := min (3 * Real.log 15)⁻¹ (c₀ * c₁ / 2)
  refine ⟨c, lt_min (inv_pos.mpr (by positivity)) (by positivity), fun p hp n hn ↦ ?_⟩
  have hp_pos : 0 < p := by linarith [hp.1]
  have heq := transformerPNorm_upperTriangularProj_eq hp_pos n
  have hinf := infSchurMultiplierPNorm_infAntiTriangularMask hp_pos n
  refine ⟨?_, heq.1, heq.2, hinf.symm,
    transformerPNorm_upperTriangularProj_le_dirichletKernelPlus hp_pos hp.2.le hn⟩
  rw [heq.1]
  have hexp_nn : 0 ≤ 1 / p - 1 := sub_nonneg.mpr (one_le_one_div hp_pos hp.2.le)
  have hexp_le1 : 1 / p - 1 ≤ 1 := by
    have : 1 / p ≤ 2 := by rw [div_le_iff₀ hp_pos]; linarith [hp.1]
    linarith
  by_cases hn4 : 4 ≤ n
  · set k : ℕ := Nat.log 2 n
    have hk2 : 2 ≤ k := Nat.le_log_of_pow_le one_lt_two (by simpa using hn4)
    have h2k_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hn_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two n
    have hn_rpow_le : (n : ℝ) ^ (1 / p - 1) ≤ 2 * ((2 ^ k : ℕ) : ℝ) ^ (1 / p - 1) := by
      have hn_le_mul : (n : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
        exact_mod_cast (show n ≤ 2 * 2 ^ k by rw [pow_succ'] at hn_lt; omega)
      calc (n : ℝ) ^ (1 / p - 1)
          ≤ (2 * ((2 ^ k : ℕ) : ℝ)) ^ (1 / p - 1) :=
            Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_mul hexp_nn
        _ = (2 : ℝ) ^ (1 / p - 1) * ((2 ^ k : ℕ) : ℝ) ^ (1 / p - 1) :=
            Real.mul_rpow zero_le_two (Nat.cast_nonneg _)
        _ ≤ 2 * ((2 ^ k : ℕ) : ℝ) ^ (1 / p - 1) :=
            mul_le_mul_of_nonneg_right
              (by simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le1)
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hdyad := hc₀ p hp k hk2
    have hdir := hc₁ p hp n hn4
    have hmask : schurMultiplierPNorm p (antiTriangularMask (2 ^ k)) ≤
        schurMultiplierPNorm p (upperTriangularMask n) := by
      rw [← (transformerPNorm_upperTriangularProj_eq hp_pos (2 ^ k)).2]
      exact schurMultiplierPNorm_upperTriangularMask_mono hp_pos h2k_le
    calc c * (n : ℝ) ^ (1 / p - 1) * circleLpQuasinorm p (dirichletKernelPlus n)
        ≤ (c₀ * c₁ / 2) * (n : ℝ) ^ (1 / p - 1) *
            circleLpQuasinorm p (dirichletKernelPlus n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _)
            (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (circleLpQuasinorm_nonneg p _)
      _ ≤ (c₀ * c₁ / 2) * (2 * ((2 ^ k : ℕ) : ℝ) ^ (1 / p - 1)) *
            circleLpQuasinorm p (dirichletKernelPlus n) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hn_rpow_le (by positivity))
            (circleLpQuasinorm_nonneg p _)
      _ = c₀ * ((2 ^ k : ℕ) : ℝ) ^ (1 / p - 1) *
            (c₁ * circleLpQuasinorm p (dirichletKernelPlus n)) := by ring
      _ ≤ c₀ * ((2 ^ k : ℕ) : ℝ) ^ (1 / p - 1) *
            circleLpQuasinorm p (dirichletKernelPlus (2 ^ (k - 1) - 1)) :=
          mul_le_mul_of_nonneg_left hdir
            (mul_nonneg hc₀_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      _ ≤ schurMultiplierPNorm p (antiTriangularMask (2 ^ k)) := hdyad
      _ ≤ schurMultiplierPNorm p (upperTriangularMask n) := hmask
  · have hn3 : n ≤ 3 := by omega
    have hn_rpow : (n : ℝ) ^ (1 / p - 1) ≤ 3 := by
      calc (n : ℝ) ^ (1 / p - 1) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) hexp_le1
        _ = (n : ℝ) := Real.rpow_one _
        _ ≤ 3 := by exact_mod_cast hn3
    have hdir_le : circleLpQuasinorm p (dirichletKernelPlus n) ≤ Real.log 15 := by
      calc circleLpQuasinorm p (dirichletKernelPlus n)
          ≤ min (2 * (1 - p)⁻¹) (Real.log (5 * (n : ℝ))) :=
            circleLpQuasinorm_dirichletKernelPlus_le hp.1 hp.2 hn
        _ ≤ Real.log (5 * (n : ℝ)) := min_le_right _ _
        _ ≤ Real.log 15 :=
            Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 5 * n ≤ 15))
    calc c * (n : ℝ) ^ (1 / p - 1) * circleLpQuasinorm p (dirichletKernelPlus n)
        ≤ (3 * Real.log 15)⁻¹ * (n : ℝ) ^ (1 / p - 1) *
            circleLpQuasinorm p (dirichletKernelPlus n) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (min_le_left _ _)
              (Real.rpow_nonneg (Nat.cast_nonneg n) _))
            (circleLpQuasinorm_nonneg p _)
      _ ≤ (3 * Real.log 15)⁻¹ * 3 * Real.log 15 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hn_rpow (by positivity)) hdir_le
            (circleLpQuasinorm_nonneg p _) (by positivity)
      _ = 1 := by field_simp [hlog15_pos.ne']
      _ ≤ schurMultiplierPNorm p (upperTriangularMask n) :=
          one_le_schurMultiplierPNorm_upperTriangularMask hp_pos hn

/-! ### 3. Main Theorem (Theorem 7.1), $p \to 1^-$ Corollaries, Eq. `(1.1)`, and Block Remark -/

/-- **Theorem 7.1** (`\label{koda}`): uniformly for $p \in [1/2, 1)$ and $n \ge 1$, there exists a
universal constant $c > 0$ such that
$$c \, n^{1/p - 1} \min\{(1 - p)^{-1}, \log n\} \le
\|\mathcal{P}_n\|_{\mathcal{B}(\mathbf{S}_p)} = \|\chi_n\|_{\mathfrak{M}_p} =
\|\Delta_n\|_{\mathfrak{M}_p} \le
(2n)^{1/p - 1} \min\{2(1 - p)^{-1}, \log(5n)\}.$$ -/
theorem exists_const_transformerPNorm_upperTriangularProj_bounds :
    ∃ c > 0, ∀ p ∈ Set.Ico (1 / 2 : ℝ) 1, ∀ {n : ℕ}, 1 ≤ n →
      c * (n : ℝ) ^ (1 / p - 1) * min ((1 - p)⁻¹) (Real.log (n : ℝ)) ≤
        transformerPNorm p (upperTriangularProj n) ∧
      transformerPNorm p (upperTriangularProj n) =
        schurMultiplierPNorm p (upperTriangularMask n) ∧
      schurMultiplierPNorm p (upperTriangularMask n) =
        schurMultiplierPNorm p (antiTriangularMask n) ∧
      schurMultiplierPNorm p (antiTriangularMask n) =
        infSchurMultiplierPNorm p (infAntiTriangularMask n) ∧
      transformerPNorm p (upperTriangularProj n) ≤
        (2 * (n : ℝ)) ^ (1 / p - 1) * min (2 * (1 - p)⁻¹) (Real.log (5 * (n : ℝ))) := by
  obtain ⟨c₁, hc₁_pos, hc₁⟩ :=
    exists_const_transformerPNorm_upperTriangularProj_dirichletKernelPlus
  let c₀ : ℝ := Real.sqrt 2 * (1 - Real.exp (-1)) ^ 2 / (4 * π)
  have hc₀_pos : 0 < c₀ := by
    have : 0 < 1 - Real.exp (-1) := by
      have : Real.exp (-1) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
      rw [Real.exp_zero] at this; linarith
    positivity
  refine ⟨c₁ * c₀, mul_pos hc₁_pos hc₀_pos, fun p hp n hn ↦ ?_⟩
  obtain ⟨hlow, heq1, heq2, heq3, hhigh⟩ := hc₁ p hp hn
  obtain ⟨hd_low, hd_high⟩ := circleLpQuasinorm_dirichletKernelPlus_bounds hp.1 hp.2 hn
  refine ⟨?_, heq1, heq2, heq3, ?_⟩
  · calc c₁ * c₀ * (n : ℝ) ^ (1 / p - 1) * min ((1 - p)⁻¹) (Real.log (n : ℝ))
        = c₁ * (n : ℝ) ^ (1 / p - 1) * (c₀ * min ((1 - p)⁻¹) (Real.log (n : ℝ))) := by ring
      _ ≤ c₁ * (n : ℝ) ^ (1 / p - 1) * circleLpQuasinorm p (dirichletKernelPlus n) :=
          mul_le_mul_of_nonneg_left hd_low
            (mul_nonneg hc₁_pos.le (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      _ ≤ transformerPNorm p (upperTriangularProj n) := hlow
  · exact hhigh.trans
      (mul_le_mul_of_nonneg_left hd_high (Real.rpow_nonneg (by positivity) _))

private lemma one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) := by
  rw [← Real.log_exp 1]
  refine Real.log_lt_log (Real.exp_pos 1) ?_
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [Real.exp_one_lt_d9]

/-- **Section 7 logarithmic regime corollary** (`treugol_proektor_p-1.tex`, lines 831–834):
there exist universal constants $k, K > 0$ such that for every $n \ge 3$ and every
$p \in [1 - (\log n)^{-1}, 1)$,
$$k \log n \le \|\mathcal{P}_n\|_{\mathcal{B}(\mathbf{S}_p)} \le K \log n.$$ -/
theorem exists_const_transformerPNorm_upperTriangularProj_log_bounds :
    ∃ k > 0, ∃ K > 0, ∀ {n : ℕ}, 3 ≤ n →
      ∀ p ∈ Set.Ico (1 - (Real.log (n : ℝ))⁻¹) 1,
        k * Real.log (n : ℝ) ≤ transformerPNorm p (upperTriangularProj n) ∧
        transformerPNorm p (upperTriangularProj n) ≤ K * Real.log (n : ℝ) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_const_transformerPNorm_upperTriangularProj_bounds
  have hlog3_gt1 : 1 < Real.log (3 : ℝ) := one_lt_log_of_three_le le_rfl
  let p₃ : ℝ := 1 - (Real.log (3 : ℝ))⁻¹
  have hp₃_pos : 0 < p₃ := by
    dsimp only [p₃]
    have hinv : (Real.log (3 : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlog3_gt1
    linarith
  have hlog7_pos : 0 < Real.log (7 : ℝ) := Real.log_pos (by norm_num)
  let k : ℝ := min c (Real.log (7 : ℝ))⁻¹
  let K : ℝ := max (2 * Real.exp 2 * (1 + Real.log 5))
    ((14 : ℝ) ^ (1 / p₃ - 1) * (1 + Real.log 5))
  refine ⟨k, lt_min hc_pos (inv_pos.mpr hlog7_pos),
    K, lt_of_lt_of_le (by have := Real.log_pos (by norm_num : (1 : ℝ) < 5); positivity)
      (le_max_left _ _), fun {n} hn p hp ↦ ?_⟩
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hp_ge_p₃ : p₃ ≤ p := by
    have hlog3_le : Real.log (3 : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hinv_le : (Real.log (n : ℝ))⁻¹ ≤ (Real.log (3 : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) hlog3_le
    linarith [hp.1]
  have hp_pos : 0 < p := hp₃_pos.trans_le hp_ge_p₃
  have hlog5n_le : Real.log (5 * (n : ℝ)) ≤ (1 + Real.log 5) * Real.log (n : ℝ) := by
    rw [Real.log_mul (by norm_num) hn_pos.ne']
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 5)]
  have hdir_int : Integrable (fun t : UnitAddCircle ↦ ‖dirichletKernelPlus n t‖)
      AddCircle.haarAddCircle := by
    have hcont : Continuous fun t : UnitAddCircle ↦ ‖dirichletKernelPlus n t‖ := by
      simp only [dirichletKernelPlus_apply]
      exact (continuous_finsetSum (Finset.range n) fun j _ ↦
        (fourier (T := 1) (j : ℤ)).continuous).norm
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hup_all : transformerPNorm p (upperTriangularProj n) ≤
      (2 * (n : ℝ)) ^ (1 / p - 1) * Real.log (5 * (n : ℝ)) :=
    (transformerPNorm_upperTriangularProj_le_dirichletKernelPlus hp_pos hp.2.le
      (by omega)).trans (mul_le_mul_of_nonneg_left
        ((circleLpQuasinorm_le_one hp_pos hp.2.le hdir_int).trans
          (circleLpQuasinorm_dirichletKernelPlus_one_le (by omega)))
        (Real.rpow_nonneg (by positivity) _))
  have hmin_eq : min ((1 - p)⁻¹) (Real.log (n : ℝ)) = Real.log (n : ℝ) := by
    refine min_eq_right ?_
    have h1p : 1 - p ≤ (Real.log (n : ℝ))⁻¹ := by linarith [hp.1]
    have hinv : Real.log (n : ℝ) ≤ (1 - p)⁻¹ := by
      rw [← inv_inv (Real.log (n : ℝ))]
      exact inv_anti₀ (by linarith [hp.2]) h1p
    exact hinv
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := zero_le_one.trans hlogn_gt1.le
  have hlogn_ne : Real.log (n : ℝ) ≠ 0 := (zero_lt_one.trans hlogn_gt1).ne'
  by_cases hp_half : 1 / 2 ≤ p
  · obtain ⟨hlow, _, _, _, _⟩ := hc p ⟨hp_half, hp.2⟩ (by omega : 1 ≤ n)
    have h1_le_nrpow : 1 ≤ (n : ℝ) ^ (1 / p - 1) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n))
        (sub_nonneg.mpr (one_le_one_div hp_pos hp.2.le))
    have hlow_res : k * Real.log (n : ℝ) ≤ transformerPNorm p (upperTriangularProj n) := by
      rw [hmin_eq] at hlow
      calc k * Real.log (n : ℝ)
          ≤ c * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right (min_le_left _ _) hlogn_nn
        _ ≤ c * (n : ℝ) ^ (1 / p - 1) * Real.log (n : ℝ) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (le_mul_of_one_le_left hlogn_nn h1_le_nrpow) hc_pos.le
        _ ≤ transformerPNorm p (upperTriangularProj n) := hlow
    have hnrpow_le_exp2 : (n : ℝ) ^ (1 / p - 1) ≤ Real.exp 2 := by
      rw [Real.rpow_def_of_pos hn_pos]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (1 / p - 1) * Real.log (n : ℝ) = ((1 - p) * Real.log (n : ℝ)) / p := by
        field_simp [hp_pos.ne']
      have h2 : (1 - p) * Real.log (n : ℝ) ≤ 1 := by
        have : 1 - p ≤ (Real.log (n : ℝ))⁻¹ := by linarith [hp.1]
        calc (1 - p) * Real.log (n : ℝ)
            ≤ (Real.log (n : ℝ))⁻¹ * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_right this hlogn_nn
          _ = 1 := inv_mul_cancel₀ hlogn_ne
      rw [mul_comm, h1, div_le_iff₀ hp_pos]; linarith
    have h2rpow_le : (2 : ℝ) ^ (1 / p - 1) ≤ 2 := by
      have hexp : 1 / p - 1 ≤ 1 := by
        have : 1 / p ≤ 2 := by rw [div_le_iff₀ hp_pos]; linarith
        linarith
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hexp
    have hup_res : transformerPNorm p (upperTriangularProj n) ≤ K * Real.log (n : ℝ) := by
      calc transformerPNorm p (upperTriangularProj n)
          ≤ (2 * (n : ℝ)) ^ (1 / p - 1) * Real.log (5 * (n : ℝ)) := hup_all
        _ = (2 : ℝ) ^ (1 / p - 1) * (n : ℝ) ^ (1 / p - 1) * Real.log (5 * (n : ℝ)) := by
            rw [Real.mul_rpow zero_le_two hn_pos.le]
        _ ≤ (2 * Real.exp 2) * ((1 + Real.log 5) * Real.log (n : ℝ)) :=
            mul_le_mul (mul_le_mul h2rpow_le hnrpow_le_exp2
              (Real.rpow_nonneg hn_pos.le _) zero_le_two) hlog5n_le
              (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 5 * n)))
              (mul_nonneg zero_le_two (Real.exp_pos 2).le)
        _ = (2 * Real.exp 2 * (1 + Real.log 5)) * Real.log (n : ℝ) := by ring
        _ ≤ K * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hlogn_nn
    exact ⟨hlow_res, hup_res⟩
  · have hn_lt8 : n ≤ 7 := by
      by_contra h8
      have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast (by omega : 8 ≤ n)
      have hlog8 : 2 < Real.log (n : ℝ) := by
        rw [← Real.log_exp 2]
        refine Real.log_lt_log (Real.exp_pos 2) ?_
        have hexp2 : Real.exp 2 < 8 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, ← sq]
          nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
        linarith
      have hinv_lt : (Real.log (n : ℝ))⁻¹ < 1 / 2 := by
        rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith
      linarith [hp.1]
    have hlow_res : k * Real.log (n : ℝ) ≤ transformerPNorm p (upperTriangularProj n) := by
      have hlog_le7 : Real.log (n : ℝ) ≤ Real.log 7 :=
        Real.log_le_log hn_pos (by exact_mod_cast hn_lt8)
      calc k * Real.log (n : ℝ)
          ≤ (Real.log 7)⁻¹ * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hlogn_nn
        _ ≤ (Real.log 7)⁻¹ * Real.log 7 :=
            mul_le_mul_of_nonneg_left hlog_le7 (inv_nonneg.mpr hlog7_pos.le)
        _ = 1 := inv_mul_cancel₀ hlog7_pos.ne'
        _ ≤ schurMultiplierPNorm p (upperTriangularMask n) :=
            one_le_schurMultiplierPNorm_upperTriangularMask hp_pos (by omega)
        _ = transformerPNorm p (upperTriangularProj n) :=
            (transformerPNorm_upperTriangularProj_eq hp_pos n).1.symm
    have h2n_le14 : (2 * (n : ℝ)) ≤ 14 := by exact_mod_cast (by omega : 2 * n ≤ 14)
    have h1p_le : 1 / p - 1 ≤ 1 / p₃ - 1 :=
      sub_le_sub_right (one_div_le_one_div_of_le hp₃_pos hp_ge_p₃) 1
    have h2nrpow_le : (2 * (n : ℝ)) ^ (1 / p - 1) ≤ (14 : ℝ) ^ (1 / p₃ - 1) := by
      calc (2 * (n : ℝ)) ^ (1 / p - 1)
          ≤ (14 : ℝ) ^ (1 / p - 1) :=
            Real.rpow_le_rpow (by positivity) h2n_le14
              (sub_nonneg.mpr (one_le_one_div hp_pos hp.2.le))
        _ ≤ (14 : ℝ) ^ (1 / p₃ - 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1p_le
    have hup_res : transformerPNorm p (upperTriangularProj n) ≤ K * Real.log (n : ℝ) := by
      calc transformerPNorm p (upperTriangularProj n)
          ≤ (2 * (n : ℝ)) ^ (1 / p - 1) * Real.log (5 * (n : ℝ)) := hup_all
        _ ≤ (14 : ℝ) ^ (1 / p₃ - 1) * ((1 + Real.log 5) * Real.log (n : ℝ)) :=
            mul_le_mul h2nrpow_le hlog5n_le
              (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 5 * n))) (by positivity)
        _ = ((14 : ℝ) ^ (1 / p₃ - 1) * (1 + Real.log 5)) * Real.log (n : ℝ) := by ring
        _ ≤ K * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hlogn_nn
    exact ⟨hlow_res, hup_res⟩

/-- **Section 7 $p = 1$ corollary** (`treugol_proektor_p-1.tex`, lines 835–838):
letting $p \to 1^-$ in the logarithmic regime yields universal constants $k, K > 0$ such that
for all $n \ge 3$,
$$k \log n \le \|\mathcal{P}_n\|_{\mathcal{B}(\mathbf{S}_1)} = \|\chi_n\|_{\mathfrak{M}_1} =
\|\Delta_n\|_{\mathfrak{M}_1} \le K \log n.$$ -/
theorem exists_const_transformerPNorm_one_upperTriangularProj_log_bounds :
    ∃ k > 0, ∃ K > 0, ∀ {n : ℕ}, 3 ≤ n →
      k * Real.log (n : ℝ) ≤ transformerPNorm 1 (upperTriangularProj n) ∧
      transformerPNorm 1 (upperTriangularProj n) =
        schurMultiplierPNorm 1 (upperTriangularMask n) ∧
      schurMultiplierPNorm 1 (upperTriangularMask n) =
        schurMultiplierPNorm 1 (antiTriangularMask n) ∧
      schurMultiplierPNorm 1 (antiTriangularMask n) =
        infSchurMultiplierPNorm 1 (infAntiTriangularMask n) ∧
      transformerPNorm 1 (upperTriangularProj n) ≤ K * Real.log (n : ℝ) := by
  obtain ⟨k, hk_pos, K, hK_pos, hlog⟩ :=
    exists_const_transformerPNorm_upperTriangularProj_log_bounds
  refine ⟨k, hk_pos, K, hK_pos, fun {n} hn ↦ ?_⟩
  have heq := transformerPNorm_upperTriangularProj_eq one_pos n
  have hinf := infSchurMultiplierPNorm_infAntiTriangularMask one_pos n
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hn
  have hlt1 : 1 - (Real.log (n : ℝ))⁻¹ < 1 := by
    have : 0 < (Real.log (n : ℝ))⁻¹ := inv_pos.mpr (by linarith)
    linarith
  have htend : Tendsto (fun p : ℝ ↦ transformerPNorm p (upperTriangularProj n))
      (𝓝[<] 1) (𝓝 (transformerPNorm 1 (upperTriangularProj n))) :=
    (tendsto_transformerPNorm_one (upperTriangularProj n)).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ p in 𝓝[<] (1 : ℝ),
      k * Real.log (n : ℝ) ≤ transformerPNorm p (upperTriangularProj n) ∧
      transformerPNorm p (upperTriangularProj n) ≤ K * Real.log (n : ℝ) := by
    filter_upwards [Ico_mem_nhdsLT hlt1] with p hp
    exact hlog hn p hp
  exact ⟨ge_of_tendsto htend (hev.mono fun _ h ↦ h.1), heq.1, heq.2, hinf.symm,
    le_of_tendsto htend (hev.mono fun _ h ↦ h.2)⟩

/-- **Equation `(1.1)` (`\label{a_chto_esli_p=1?}`)** for all $n \ge 1$:
$$k \log(1 + n) \le \|\chi_n\|_{\mathfrak{M}_1} \le K \log(1 + n).$$ -/
theorem exists_const_schurMultiplierPNorm_one_upperTriangularMask_bounds :
    ∃ k > 0, ∃ K > 0, ∀ {n : ℕ}, 1 ≤ n →
      k * Real.log (1 + (n : ℝ)) ≤ schurMultiplierPNorm 1 (upperTriangularMask n) ∧
      schurMultiplierPNorm 1 (upperTriangularMask n) ≤ K * Real.log (1 + (n : ℝ)) := by
  obtain ⟨k₀, hk₀_pos, K₀, hK₀_pos, h3⟩ :=
    exists_const_transformerPNorm_one_upperTriangularProj_log_bounds
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨min (k₀ / 2) (Real.log 3)⁻¹, lt_min (by positivity) (inv_pos.mpr hlog3_pos),
    max K₀ (Real.log 10 / Real.log 2), lt_of_lt_of_le hK₀_pos (le_max_left _ _), fun {n} hn ↦ ?_⟩
  by_cases hn3 : 3 ≤ n
  · obtain ⟨hlow, heq1, _, _, hhigh⟩ := h3 hn3
    rw [heq1] at hlow hhigh
    have hlog_le : Real.log (1 + (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
      have hsq : 1 + (n : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        nlinarith
      calc Real.log (1 + (n : ℝ)) ≤ Real.log ((n : ℝ) ^ (2 : ℕ)) :=
            Real.log_le_log (by positivity) hsq
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
    have hlog_ge : Real.log (n : ℝ) ≤ Real.log (1 + (n : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    refine ⟨?_, ?_⟩
    · calc min (k₀ / 2) (Real.log 3)⁻¹ * Real.log (1 + (n : ℝ))
          ≤ (k₀ / 2) * (2 * Real.log (n : ℝ)) :=
            mul_le_mul (min_le_left _ _) hlog_le (Real.log_nonneg (by linarith)) (by positivity)
        _ = k₀ * Real.log (n : ℝ) := by ring
        _ ≤ schurMultiplierPNorm 1 (upperTriangularMask n) := hlow
    · calc schurMultiplierPNorm 1 (upperTriangularMask n)
          ≤ K₀ * Real.log (n : ℝ) := hhigh
        _ ≤ max K₀ (Real.log 10 / Real.log 2) * Real.log (1 + (n : ℝ)) :=
            mul_le_mul (le_max_left _ _) hlog_ge
              (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (by positivity)
  · have hn_le2 : n ≤ 2 := by omega
    have hlog_ge2 : Real.log 2 ≤ Real.log (1 + (n : ℝ)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 ≤ 1 + n))
    have hlog_le3 : Real.log (1 + (n : ℝ)) ≤ Real.log 3 :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 1 + n ≤ 3))
    have hlow : min (k₀ / 2) (Real.log 3)⁻¹ * Real.log (1 + (n : ℝ)) ≤
        schurMultiplierPNorm 1 (upperTriangularMask n) := by
      calc min (k₀ / 2) (Real.log 3)⁻¹ * Real.log (1 + (n : ℝ))
          ≤ (Real.log 3)⁻¹ * Real.log 3 :=
            mul_le_mul (min_le_right _ _) hlog_le3 (Real.log_nonneg (by linarith)) (by positivity)
        _ = 1 := inv_mul_cancel₀ hlog3_pos.ne'
        _ ≤ schurMultiplierPNorm 1 (upperTriangularMask n) :=
            one_le_schurMultiplierPNorm_upperTriangularMask one_pos hn
    have hup : schurMultiplierPNorm 1 (upperTriangularMask n) ≤
        max K₀ (Real.log 10 / Real.log 2) * Real.log (1 + (n : ℝ)) := by
      have h1 := transformerPNorm_upperTriangularProj_le_dirichletKernelPlus one_pos le_rfl hn
      rw [(transformerPNorm_upperTriangularProj_eq one_pos n).1] at h1
      simp only [div_one, sub_self, Real.rpow_zero, one_mul] at h1
      have h2 := h1.trans (circleLpQuasinorm_dirichletKernelPlus_one_le hn)
      have h3' : Real.log (5 * (n : ℝ)) ≤ Real.log 10 :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 5 * n ≤ 10))
      calc schurMultiplierPNorm 1 (upperTriangularMask n)
          ≤ Real.log 10 := h2.trans h3'
        _ = (Real.log 10 / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
        _ ≤ max K₀ (Real.log 10 / Real.log 2) * Real.log (1 + (n : ℝ)) :=
            mul_le_mul (le_max_right _ _) hlog_ge2 hlog2_pos.le
              (le_trans (div_nonneg (Real.log_nonneg (by norm_num)) hlog2_pos.le)
                (le_max_right _ _))
    exact ⟨hlow, hup⟩

/-- **Section 7 Remark** (`treugol_proektor_p-1.tex`, lines 842–847): for every nontrivial complex
Hilbert space $\mathcal{K}$, $p \in [1/2, 1)$, and $n \ge 1$, the block upper triangular projection
$\mathcal{P}_n^{\mathcal{K}}$ on $\bigoplus_{j=1}^n \mathcal{K}$ satisfies the exact same uniform
two-sided bounds as Theorem 7.1:
$$c \, n^{1/p - 1} \min\{(1 - p)^{-1}, \log n\} \le
\|\mathcal{P}_n^{\mathcal{K}}\|_{\mathbf{S}_p \to \mathbf{S}_p} \le
(2n)^{1/p - 1} \min\{2(1 - p)^{-1}, \log(5n)\}.$$ -/
theorem exists_const_blockTransformerPNorm_blockUpperTriangularProj_bounds :
    ∃ c > 0, ∀ (𝒦 : Type*) [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦]
        [Nontrivial 𝒦], ∀ p ∈ Set.Ico (1 / 2 : ℝ) 1, ∀ {n : ℕ}, 1 ≤ n →
      c * (n : ℝ) ^ (1 / p - 1) * min ((1 - p)⁻¹) (Real.log (n : ℝ)) ≤
        blockTransformerPNorm p (blockUpperTriangularProj 𝒦 n) ∧
      blockTransformerPNorm p (blockUpperTriangularProj 𝒦 n) =
        transformerPNorm p (upperTriangularProj n) ∧
      blockTransformerPNorm p (blockUpperTriangularProj 𝒦 n) ≤
        (2 * (n : ℝ)) ^ (1 / p - 1) * min (2 * (1 - p)⁻¹) (Real.log (5 * (n : ℝ))) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_const_transformerPNorm_upperTriangularProj_bounds
  refine ⟨c, hc_pos, fun 𝒦 _ _ _ _ p hp n hn ↦ ?_⟩
  obtain ⟨hlow, _, _, _, hhigh⟩ := hc p hp hn
  have hblk := blockTransformerPNorm_blockUpperTriangularProj_eq 𝒦
    (by linarith [hp.1] : 0 < p) hp.2.le n
  exact ⟨hblk ▸ hlow, hblk, hblk ▸ hhigh⟩

end

end

end Papers.arxiv_2402_08045
