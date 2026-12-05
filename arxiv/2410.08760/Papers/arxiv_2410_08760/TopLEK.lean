module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Burlachenko, Peter Richtárik,
   "Unlocking FedNL: Self-Contained Compute-Optimized Implementation", arXiv:2410.08760 (v1),
   https://arxiv.org/abs/2410.08760. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.NumericalAnalysis.CircularConvolution
public import PaperLib.Optimization.Compression.Contractive
public import PaperLib.Optimization.Compression.TopK
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Adaptive TopLEK Contractive Compressor

Formalization of Section 8 and Appendix D of `fednl-in-practice.tex` (`arXiv:2410.08760v1`),
under standard Lean axioms: Top-$K$ scaling homogeneity and sharp pessimism locus
($|u_{j_1}| = |u_{j_2}|$); the adaptive `TopLEK` compressor (Algorithm 4) with measurability and
exact contraction $(1 - k/d)\|u\|^2$; Frobenius-norm matrix class $\mathcal{C}(\delta)$ and
`matrixEntryTopLEK`; and positive/sharpness witnesses.

## Main declarations

- `topKRankFin_smul`, `topKSupport_smul`, `topKApply_smul`, `norm_inv_smul_topKApply_smul_sub_sq`,
  `topK_contraction_scale_equiv`.
- `topK_contraction_iff_div`, `topK_alpha_eq_div_iff_abs_eq`, `sign_flipped_topK_sharpness`.
- `unitIntervalProb`, `unitIntervalProb_real_Iio_of_mem_Icc`.
- `topKAlpha`, `div_le_topKAlpha`, `topLEKUpperK`, `topLEKLowerK`, `topLEKProb`,
  `topLEKSupport`, `topLEKApply`, `card_topLEKSupport_le`, `norm_topLEKApply_le`,
  `measurable_topLEKUpperK`, `measurable_topLEKProb`, `stronglyMeasurable_topLEKApply`,
  `stronglyMeasurable_uncurry_topLEKApply`, `integral_norm_topLEKApply_sub_sq_eq`,
  `isContractiveCompressor_topLEKApply`.
- `IsMatrixContractiveCompressor`, `frobenius_mask_norm_le`, `matrixEntryTopLEK`,
  `norm_matrixEntryTopLEK_le`, `integral_norm_matrixEntryTopLEK_sub_sq_eq`,
  `isMatrixContractiveCompressor_matrixEntryTopLEK`.
- `exists_strictly_fewer_coords_topLEK_witness`, `not_isContractiveCompressor_topLEK_of_gt`.

## Source correspondence

Anchored to `fednl-in-practice.tex` (`arXiv:2410.08760v1`):
Appendix D, Eq. (6) (contractive compressor class), pessimism analysis, Algorithm 4 (`TopLEK`),
and matrix class $\mathcal{C}(\delta)$. See `README.md` (`Formalization Notes`) for the exact
contraction locus (`topK_alpha_eq_div_iff_abs_eq`, `sign_flipped_topK_sharpness`) and Algorithm 4
boundary guards (`topLEKUpperK`, `topLEKApply_zero_vec`).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2410_08760

/-! ### Top-K nonzero scalar homogeneity -/

section Homogeneity

/-- Scaling a vector by a nonzero scalar preserves all deterministic Top-$K$ ranks. -/
theorem topKRankFin_smul {d : ℕ} {β : ℝ} (hβ : β ≠ 0) (u : EuclideanSpace ℝ (Fin d))
    (j : Fin d) : Optimization.topKRankFin (β • u) j = Optimization.topKRankFin u j := by
  rw [Optimization.topKRankFin_def, Optimization.topKRankFin_def]; congr 1; ext i
  have habs : 0 < |β| := abs_pos.mpr hβ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, PiLp.smul_apply, smul_eq_mul,
    abs_mul, mul_lt_mul_iff_right₀ habs, mul_eq_mul_left_iff, habs.ne', or_false]
/-- Scaling a vector by a nonzero scalar preserves its Top-$K$ coordinate support. -/
theorem topKSupport_smul {ι : Type*} [Fintype ι] (K : ℕ) {β : ℝ} (hβ : β ≠ 0)
    (u : EuclideanSpace ℝ ι) :
    Optimization.topKSupport ι K (β • u) = Optimization.topKSupport ι K u := by
  ext j; simp only [Optimization.mem_topKSupport]
  rw [show WithLp.toLp 2 ((β • u) ∘ (Fintype.equivFin ι).symm) =
    β • WithLp.toLp 2 (u ∘ (Fintype.equivFin ι).symm) by ext k; rfl, topKRankFin_smul hβ]
/-- Deterministic Top-$K$ compression is homogeneous for all real scalars $\beta$. -/
theorem topKApply_smul (ι : Type*) [Fintype ι] [DecidableEq ι] (K : ℕ) (β : ℝ)
    (u : EuclideanSpace ℝ ι) :
    Optimization.topKApply ι K (β • u) = β • Optimization.topKApply ι K u := by
  by_cases hβ : β = 0; · subst hβ; simp
  ext j; simp only [Optimization.topKApply_apply, PiLp.smul_apply, smul_eq_mul,
    topKSupport_smul K hβ]
  split_ifs <;> ring
/-- Rescaling `Optimization.topKApply ι K (β • u)` by $\beta^{-1}$ for $\beta \ne 0$ recovers the
same approximation error to `u` as `Optimization.topKApply ι K u`. -/
theorem norm_inv_smul_topKApply_smul_sub_sq (ι : Type*) [Fintype ι] [DecidableEq ι] (K : ℕ)
    {β : ℝ} (hβ : β ≠ 0) (u : EuclideanSpace ℝ ι) :
    ‖β⁻¹ • Optimization.topKApply ι K (β • u) - u‖ ^ 2 =
      ‖Optimization.topKApply ι K u - u‖ ^ 2 := by
  rw [topKApply_smul, smul_smul, inv_mul_cancel₀ hβ, one_smul]
/-- For nonzero $\beta$, deterministic $\alpha$-contraction holds at $u$ iff at $\beta u$. -/
theorem topK_contraction_scale_equiv (ι : Type*) [Fintype ι] [DecidableEq ι] (K : ℕ)
    {β : ℝ} (hβ : β ≠ 0) (u : EuclideanSpace ℝ ι) (α : ℝ) :
    ‖Optimization.topKApply ι K u - u‖ ^ 2 ≤ (1 - α) * ‖u‖ ^ 2 ↔
      ‖Optimization.topKApply ι K (β • u) - β • u‖ ^ 2 ≤ (1 - α) * ‖β • u‖ ^ 2 := by
  rw [show Optimization.topKApply ι K (β • u) - β • u = β • (Optimization.topKApply ι K u - u)
      by rw [topKApply_smul, smul_sub],
    norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
    show (1 - α) * (β ^ 2 * ‖u‖ ^ 2) = β ^ 2 * ((1 - α) * ‖u‖ ^ 2) by ring,
    mul_le_mul_iff_right₀ (sq_pos_of_ne_zero hβ)]

end Homogeneity

/-! ### Pessimism and optimal contraction characterization -/

section Pessimism

/-- For nonzero `u`, Top-$K$ is $\alpha$-contractive iff
$\alpha \le \|C_{\mathrm{Top}K}(u)\|^2 / \|u\|^2$. -/
theorem topK_contraction_iff_div {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) (α : ℝ) :
    ‖Optimization.topKApply ι K u - u‖ ^ 2 ≤ (1 - α) * ‖u‖ ^ 2 ↔
      α ≤ ‖Optimization.topKApply ι K u‖ ^ 2 / ‖u‖ ^ 2 := by
  rw [show ‖Optimization.topKApply ι K u - u‖ ^ 2 =
      ‖u‖ ^ 2 - ‖Optimization.topKApply ι K u‖ ^ 2 by
      linarith [Optimization.norm_topKApply_sq_add_norm_sub_sq ι K u],
    le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hu))]
  constructor <;> intro h <;> linarith

/-- When $1 \le K < \mathrm{card}(\iota)$ and $u \ne 0$, the Top-$K$ energy fraction equals
$K / \mathrm{card}(\iota)$ iff all coordinates of $u$ have equal absolute value. -/
theorem topK_alpha_eq_div_iff_abs_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}
    (hK_pos : 1 ≤ K) (hK_lt : K < Fintype.card ι) {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) :
    ‖Optimization.topKApply ι K u‖ ^ 2 / ‖u‖ ^ 2 = (K : ℝ) / (Fintype.card ι : ℝ) ↔
      ∀ j₁ j₂ : ι, |u j₁| = |u j₂| := by
  have hd_pos_nat : 0 < Fintype.card ι := lt_of_le_of_lt (Nat.zero_le K) hK_lt
  have hnorm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  let S := Optimization.topKSupport ι K u; let T := Finset.univ \ S
  have hS_card : S.card = K := Optimization.card_topKSupport_of_le hK_lt.le u
  have hT_card : T.card = Fintype.card ι - K := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ] at h; change T.card + S.card = Fintype.card ι at h; omega
  constructor
  · intro heq
    have hcross := (div_eq_div_iff hnorm_pos.ne' (Nat.cast_pos.mpr hd_pos_nat).ne').mp heq
    have hbal : (K : ℝ) * ‖Optimization.topKApply ι K u - u‖ ^ 2 =
        ((Fintype.card ι : ℝ) - (K : ℝ)) * ‖Optimization.topKApply ι K u‖ ^ 2 := by
      rw [show ‖Optimization.topKApply ι K u - u‖ ^ 2 =
          ‖u‖ ^ 2 - ‖Optimization.topKApply ι K u‖ ^ 2 by
            linarith [Optimization.norm_topKApply_sq_add_norm_sub_sq ι K u],
        mul_sub, ← hcross]; ring
    have hdiff : ∑ j ∈ S, ∑ j' ∈ T, ((u j) ^ 2 - (u j') ^ 2) = 0 := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.mul_sum, hS_card, hT_card, Nat.cast_sub hK_lt.le,
        ← Optimization.norm_topKApply_sq_eq ι K u, ← Optimization.norm_topKApply_sub_sq_eq ι K u]
      linarith
    have hnn : ∀ j ∈ S, ∀ j' ∈ T, 0 ≤ (u j) ^ 2 - (u j') ^ 2 := fun j hj j' hj' ↦
      sub_nonneg.mpr (Optimization.sq_le_sq_of_mem_topKSupport hj (Finset.mem_sdiff.mp hj').2)
    have hpair : ∀ j ∈ S, ∀ j' ∈ T, (u j) ^ 2 = (u j') ^ 2 := fun j hj j' hj' ↦ by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a ha ↦ Finset.sum_nonneg (hnn a ha)).mp
        hdiff j hj
      linarith [(Finset.sum_eq_zero_iff_of_nonneg (hnn j hj)).mp h1 j' hj']
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (hS_card ▸ hK_pos)
    obtain ⟨j₀', hj₀'⟩ := Finset.card_pos.mp (hT_card ▸ Nat.sub_pos_of_lt hK_lt)
    have hconst : ∀ j : ι, (u j) ^ 2 = (u j₀) ^ 2 := fun j ↦ by
      by_cases hjS : j ∈ S
      · exact (hpair j hjS j₀' hj₀').trans (hpair j₀ hj₀ j₀' hj₀').symm
      · exact (hpair j₀ hj₀ j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩)).symm
    exact fun j₁ j₂ ↦ (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
      (by simpa only [sq_abs] using (hconst j₁).trans (hconst j₂).symm)
  · intro habs; obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hd_pos_nat
    have hsq : ∀ j : ι, (u j) ^ 2 = (u j₀) ^ 2 := fun j ↦
      (sq_abs _).symm.trans ((congr_arg (· ^ 2) (habs j j₀)).trans (sq_abs _))
    have hden : ‖u‖ ^ 2 = (Fintype.card ι : ℝ) * (u j₀) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_congr rfl fun j _ ↦ hsq j,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show ‖Optimization.topKApply ι K u‖ ^ 2 = (K : ℝ) * (u j₀) ^ 2 by
        rw [Optimization.norm_topKApply_sq_eq, Finset.sum_congr rfl fun j _ ↦ hsq j,
          Finset.sum_const, nsmul_eq_mul, hS_card],
      hden, mul_div_mul_right _ _ fun h0 ↦ hnorm_pos.ne' (by rw [hden, h0, mul_zero])]

/-- Sign-flipped counterexample on `EuclideanSpace ℝ (Fin 4)` with `K = 2`: `(1, -1, 1, -1)`
attains contraction ratio `2 / 4` without equal coordinates `u i = u j`. -/
theorem sign_flipped_topK_sharpness :
    let u : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, -1, 1, -1]
    ‖Optimization.topKApply (Fin 4) 2 u‖ ^ 2 / ‖u‖ ^ 2 = (2 : ℝ) / 4 ∧
      ¬ (∀ i j : Fin 4, u i = u j) := by
  dsimp only; let u : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, -1, 1, -1]
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) h0; simp [u] at h
  have heq := (topK_alpha_eq_div_iff_abs_eq (K := 2) (ι := Fin 4) (by decide) (by decide)
    hu_ne).mpr fun j₁ j₂ ↦ by
      have hone : ∀ j : Fin 4, |u j| = 1 := fun j ↦ by fin_cases j <;> simp [u]
      rw [hone j₁, hone j₂]
  rw [(by norm_num : (Fintype.card (Fin 4) : ℝ) = 4)] at heq
  exact ⟨heq, fun hall ↦ by have h01 := hall 0 1; norm_num [u] at h01⟩

end Pessimism

/-! ### TopLEK threshold search and randomization -/

section TopLEKDef

/-- Retained-energy ratio $\alpha_m(u) = \|\mathrm{TopK}_m(u)\|^2 / \|u\|^2$ ($0$ at $u = 0$). -/
noncomputable def topKAlpha (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ)
    (u : EuclideanSpace ℝ ι) : ℝ :=
  if u = 0 then 0 else ‖Optimization.topKApply ι m u‖ ^ 2 / ‖u‖ ^ 2
theorem topKAlpha_def (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) (u : EuclideanSpace ℝ ι) :
    topKAlpha ι m u =
      if u = 0 then 0 else ‖Optimization.topKApply ι m u‖ ^ 2 / ‖u‖ ^ 2 := by rfl
@[simp] theorem topKAlpha_zero_vec (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) :
    topKAlpha ι m 0 = 0 := by rw [topKAlpha_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
theorem topKAlpha_apply_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ)
    {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) :
    topKAlpha ι m u = ‖Optimization.topKApply ι m u‖ ^ 2 / ‖u‖ ^ 2 := by
  rw [topKAlpha_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hu h)]
@[simp] theorem topKAlpha_zero (ι : Type*) [Fintype ι] [DecidableEq ι] (u : EuclideanSpace ℝ ι) :
    topKAlpha ι 0 u = 0 := by
  by_cases hu : u = 0; · subst hu; simp
  rw [topKAlpha_apply_of_ne_zero 0 hu, Optimization.topKApply_zero_k, norm_zero]; simp
/-- `topKAlpha` is monotone in the support threshold $m$. -/
theorem topKAlpha_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {m m' : ℕ} (hm : m ≤ m')
    (u : EuclideanSpace ℝ ι) : topKAlpha ι m u ≤ topKAlpha ι m' u := by
  by_cases hu : u = 0; · subst hu; simp
  rw [topKAlpha_apply_of_ne_zero m hu, topKAlpha_apply_of_ne_zero m' hu]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg ‖u‖)
  rw [Optimization.norm_topKApply_sq_eq, Optimization.norm_topKApply_sq_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
    rw [Optimization.mem_topKSupport] at hj ⊢; exact lt_of_lt_of_le hj hm) fun _ _ _ ↦ sq_nonneg _
/-- For $u \ne 0$, $1 - \alpha_m(u)$ equals the relative squared compression error. -/
theorem topKAlpha_eq_one_sub_err {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ)
    {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) :
    1 - topKAlpha ι m u = ‖Optimization.topKApply ι m u - u‖ ^ 2 / ‖u‖ ^ 2 := by
  have hpyth := Optimization.norm_topKApply_sq_add_norm_sub_sq ι m u
  rw [topKAlpha_apply_of_ne_zero m hu, one_sub_div (sq_pos_of_pos (norm_pos_iff.mpr hu)).ne']
  congr 1; linarith
/-- Lower bound $k / d \le \alpha_k(u)$ for $1 \le d$, $k \le d$, and $u \ne 0$. -/
theorem div_le_topKAlpha {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hd : 1 ≤ Fintype.card ι) (hk : k ≤ Fintype.card ι) {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) :
    (k : ℝ) / (Fintype.card ι : ℝ) ≤ topKAlpha ι k u := by
  have hdiv := Optimization.norm_topKApply_sub_sq_le_div hd hk u
  rw [← div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hu)), ← topKAlpha_eq_one_sub_err k hu]
    at hdiv
  linarith

/-- Minimal threshold $m \in \{1, \dots, k\}$ with $k / d \le \alpha_m(u)$
($0$ outside the valid domain). -/
noncomputable def topLEKUpperK (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ)
    (u : EuclideanSpace ℝ ι) : ℕ :=
  if h : u ≠ 0 ∧ 1 ≤ k ∧ k ≤ Fintype.card ι then
    Nat.find (p := fun m ↦ (k : ℝ) / (Fintype.card ι : ℝ) ≤ topKAlpha ι m u)
      ⟨k, div_le_topKAlpha (h.2.1.trans h.2.2) h.2.2 h.1⟩ else 0
theorem topLEKUpperK_def (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ)
    (u : EuclideanSpace ℝ ι) :
    topLEKUpperK ι k u = if h : u ≠ 0 ∧ 1 ≤ k ∧ k ≤ Fintype.card ι then
      Nat.find (p := fun m ↦ (k : ℝ) / (Fintype.card ι : ℝ) ≤ topKAlpha ι m u)
        ⟨k, div_le_topKAlpha (h.2.1.trans h.2.2) h.2.2 h.1⟩ else 0 := by rfl
private lemma topLEKUpperK_eq_find {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk_pos : 1 ≤ k) (hk : k ≤ Fintype.card ι) {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) :
    topLEKUpperK ι k u = Nat.find (p := fun m ↦ (k : ℝ) / (Fintype.card ι : ℝ) ≤ topKAlpha ι m u)
      ⟨k, div_le_topKAlpha (hk_pos.trans hk) hk hu⟩ := by
  rw [topLEKUpperK_def]; split_ifs with h <;> [rfl; exact False.elim (h ⟨hu, hk_pos, hk⟩)]
private lemma topLEKUpperK_eq_zero_of_not {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk : ¬ (1 ≤ k ∧ k ≤ Fintype.card ι)) (u : EuclideanSpace ℝ ι) : topLEKUpperK ι k u = 0 := by
  rw [topLEKUpperK_def]; split_ifs with h <;> [exact False.elim (hk ⟨h.2.1, h.2.2⟩); rfl]
@[simp] theorem topLEKUpperK_zero (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    topLEKUpperK ι k 0 = 0 := by
  rw [topLEKUpperK_def]; split_ifs with h <;> [exact False.elim (h.1 rfl); rfl]

/-- Lower support threshold $m_1 = m_2 - 1$ paired with `topLEKUpperK`. -/
noncomputable def topLEKLowerK (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ)
    (u : EuclideanSpace ℝ ι) : ℕ := topLEKUpperK ι k u - 1
theorem topLEKLowerK_def (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ)
    (u : EuclideanSpace ℝ ι) : topLEKLowerK ι k u = topLEKUpperK ι k u - 1 := by rfl
@[simp] theorem topLEKLowerK_zero (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    topLEKLowerK ι k 0 = 0 := by rw [topLEKLowerK_def, topLEKUpperK_zero]

/-- For $1 \le k \le d$ and $u \ne 0$, `1 ≤ topLEKUpperK ι k u`. -/
theorem one_le_topLEKUpperK {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk_pos : 1 ≤ k) (hk : k ≤ Fintype.card ι) {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) :
    1 ≤ topLEKUpperK ι k u := by
  rw [topLEKUpperK_eq_find hk_pos hk hu]; by_contra! hlt
  have hspec := Nat.find_spec (p := fun m ↦ (k : ℝ) / (Fintype.card ι : ℝ) ≤ topKAlpha ι m u)
    ⟨k, div_le_topKAlpha (hk_pos.trans hk) hk hu⟩
  rw [Nat.lt_one_iff.mp hlt, topKAlpha_zero] at hspec
  exact (div_pos (Nat.cast_pos.mpr hk_pos) (Nat.cast_pos.mpr (hk_pos.trans hk))).not_ge hspec
/-- For all `u`, `topLEKUpperK ι k u ≤ k`. -/
theorem topLEKUpperK_le (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ)
    (u : EuclideanSpace ℝ ι) : topLEKUpperK ι k u ≤ k := by
  rw [topLEKUpperK_def]; split_ifs with h
  · exact Nat.find_min' _ (div_le_topKAlpha (h.2.1.trans h.2.2) h.2.2 h.1)
  · exact Nat.zero_le k
/-- For $1 \le k \le d$ and $u \ne 0$, `topLEKLowerK ι k u < topLEKUpperK ι k u`. -/
theorem topLEKLowerK_lt_topLEKUpperK {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk_pos : 1 ≤ k) (hk : k ≤ Fintype.card ι) {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) :
    topLEKLowerK ι k u < topLEKUpperK ι k u := by
  have := one_le_topLEKUpperK hk_pos hk hu; rw [topLEKLowerK_def]; omega
/-- For $1 \le k \le d$ and $u \ne 0$, `topLEKLowerK ι k u < k`. -/
theorem topLEKLowerK_lt {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (hk_pos : 1 ≤ k)
    (hk : k ≤ Fintype.card ι) {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) : topLEKLowerK ι k u < k :=
  (topLEKLowerK_lt_topLEKUpperK hk_pos hk hu).trans_le (topLEKUpperK_le ι k u)
/-- For all `u`, `topLEKLowerK ι k u ≤ k`. -/
theorem topLEKLowerK_le (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ)
    (u : EuclideanSpace ℝ ι) : topLEKLowerK ι k u ≤ k :=
  (Nat.sub_le _ 1).trans (topLEKUpperK_le ι k u)
/-- Strict inequality $\alpha_{m_1}(u) < k / d$ at the lower threshold for $u \ne 0$. -/
theorem topKAlpha_topLEKLowerK_lt {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk_pos : 1 ≤ k) (hk : k ≤ Fintype.card ι) {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) :
    topKAlpha ι (topLEKLowerK ι k u) u < (k : ℝ) / (Fintype.card ι : ℝ) := by
  have hlt := topLEKLowerK_lt_topLEKUpperK hk_pos hk hu
  rw [topLEKLowerK_def, topLEKUpperK_eq_find hk_pos hk hu] at hlt ⊢
  exact lt_of_not_ge (Nat.find_min _ hlt)
/-- Target inequality $k / d \le \alpha_{m_2}(u)$ at the upper threshold for $u \ne 0$. -/
theorem div_le_topKAlpha_topLEKUpperK {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk_pos : 1 ≤ k) (hk : k ≤ Fintype.card ι) {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) :
    (k : ℝ) / (Fintype.card ι : ℝ) ≤ topKAlpha ι (topLEKUpperK ι k u) u := by
  rw [topLEKUpperK_eq_find hk_pos hk hu]
  exact Nat.find_spec (p := fun m ↦ (k : ℝ) / (Fintype.card ι : ℝ) ≤ topKAlpha ι m u)
    ⟨k, div_le_topKAlpha (hk_pos.trans hk) hk hu⟩
/-- The gap $\alpha_{m_2}(u) - \alpha_{m_1}(u)$ is strictly positive for $1 \le k \le d$ and
$u \ne 0$. -/
theorem topKAlpha_topLEKUpperK_sub_topKAlpha_topLEKLowerK_pos {ι : Type*} [Fintype ι]
    [DecidableEq ι] {k : ℕ} (hk_pos : 1 ≤ k) (hk : k ≤ Fintype.card ι)
    {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) :
    0 < topKAlpha ι (topLEKUpperK ι k u) u - topKAlpha ι (topLEKLowerK ι k u) u :=
  sub_pos.mpr ((topKAlpha_topLEKLowerK_lt hk_pos hk hu).trans_le
    (div_le_topKAlpha_topLEKUpperK hk_pos hk hu))

/-- Bernoulli selection probability for `topLEKLowerK ι k u` in `TopLEK`. -/
noncomputable def topLEKProb (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ)
    (u : EuclideanSpace ℝ ι) : ℝ :=
  if u = 0 then 1
  else (topKAlpha ι (topLEKUpperK ι k u) u - (k : ℝ) / (Fintype.card ι : ℝ)) /
    (topKAlpha ι (topLEKUpperK ι k u) u - topKAlpha ι (topLEKLowerK ι k u) u)
theorem topLEKProb_def (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) (u : EuclideanSpace ℝ ι) :
    topLEKProb ι k u = if u = 0 then 1
      else (topKAlpha ι (topLEKUpperK ι k u) u - (k : ℝ) / (Fintype.card ι : ℝ)) /
        (topKAlpha ι (topLEKUpperK ι k u) u - topKAlpha ι (topLEKLowerK ι k u) u) := by rfl
@[simp] theorem topLEKProb_zero_vec (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    topLEKProb ι k 0 = 1 := by rw [topLEKProb_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
/-- For $1 \le k \le d$ and $u \ne 0$, `topLEKProb ι k u ∈ Set.Ico 0 1`. -/
theorem topLEKProb_mem_Ico {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk_pos : 1 ≤ k) (hk : k ≤ Fintype.card ι) {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) :
    topLEKProb ι k u ∈ Set.Ico (0 : ℝ) 1 := by
  rw [topLEKProb_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hu h)]
  have hden := topKAlpha_topLEKUpperK_sub_topKAlpha_topLEKLowerK_pos hk_pos hk hu
  exact ⟨div_nonneg (sub_nonneg.mpr (div_le_topKAlpha_topLEKUpperK hk_pos hk hu)) hden.le,
    (div_lt_one hden).mpr (by linarith [topKAlpha_topLEKLowerK_lt hk_pos hk hu])⟩
/-- For all $k$ and $u$, `topLEKProb ι k u` lies in $[0, 1]$. -/
theorem topLEKProb_mem_Icc (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ)
    (u : EuclideanSpace ℝ ι) : topLEKProb ι k u ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hu : u = 0; · subst hu; simp
  by_cases hk : 1 ≤ k ∧ k ≤ Fintype.card ι
  · exact Set.Ico_subset_Icc_self (topLEKProb_mem_Ico hk.1 hk.2 hu)
  · have hup0 := topLEKUpperK_eq_zero_of_not hk u
    rw [topLEKProb_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hu h), hup0,
      show topLEKLowerK ι k u = 0 by rw [topLEKLowerK_def, hup0], sub_self, div_zero]
    exact ⟨le_rfl, zero_le_one⟩

end TopLEKDef

/-! ### TopLEK operator, exact contraction, and matrix TopLEK -/

section TopLEKOperator

/-- Randomized coordinate support selected by `TopLEK` for seed $\xi \in \mathbb{R}$. -/
noncomputable def topLEKSupport (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ)
    (ξ : ℝ) (u : EuclideanSpace ℝ ι) : Finset ι :=
  if ξ < topLEKProb ι k u then Optimization.topKSupport ι (topLEKLowerK ι k u) u
  else Optimization.topKSupport ι (topLEKUpperK ι k u) u
theorem topLEKSupport_def (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ)
    (ξ : ℝ) (u : EuclideanSpace ℝ ι) : topLEKSupport ι k ξ u =
      if ξ < topLEKProb ι k u then Optimization.topKSupport ι (topLEKLowerK ι k u) u
      else Optimization.topKSupport ι (topLEKUpperK ι k u) u := by rfl

/-- Randomized adaptive `TopLEK` compressor on `EuclideanSpace ℝ ι`. -/
noncomputable def topLEKApply (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ)
    (ξ : ℝ) (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  if ξ < topLEKProb ι k u then Optimization.topKApply ι (topLEKLowerK ι k u) u
  else Optimization.topKApply ι (topLEKUpperK ι k u) u
theorem topLEKApply_def (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ)
    (ξ : ℝ) (u : EuclideanSpace ℝ ι) : topLEKApply ι k ξ u =
      if ξ < topLEKProb ι k u then Optimization.topKApply ι (topLEKLowerK ι k u) u
      else Optimization.topKApply ι (topLEKUpperK ι k u) u := by rfl
@[simp, grind =] theorem topLEKApply_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (ξ : ℝ) (u : EuclideanSpace ℝ ι) (j : ι) :
    topLEKApply ι k ξ u j = if j ∈ topLEKSupport ι k ξ u then u j else 0 := by
  rw [topLEKApply_def, topLEKSupport_def]
  by_cases hξ : ξ < topLEKProb ι k u <;> simp [hξ, Optimization.topKApply_apply]
@[simp, grind =] theorem topLEKApply_zero_vec (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ)
    (ξ : ℝ) : topLEKApply ι k ξ 0 = 0 := by
  rw [topLEKApply_def]; split_ifs <;> exact Optimization.topKApply_zero_vec ι _
/-- `TopLEK` retains at most $k$ coordinates for every seed $\xi$ and vector $u$. -/
theorem card_topLEKSupport_le (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ)
    (ξ : ℝ) (u : EuclideanSpace ℝ ι) : (topLEKSupport ι k ξ u).card ≤ k := by
  rw [topLEKSupport_def]; split_ifs <;> rw [Optimization.card_topKSupport]
  · exact (min_le_left _ _).trans (topLEKLowerK_le ι k u)
  · exact (min_le_left _ _).trans (topLEKUpperK_le ι k u)
/-- `TopLEK` never increases the Euclidean norm: `‖topLEKApply ι k ξ u‖ ≤ ‖u‖`. -/
theorem norm_topLEKApply_le (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ)
    (ξ : ℝ) (u : EuclideanSpace ℝ ι) : ‖topLEKApply ι k ξ u‖ ≤ ‖u‖ := by
  rw [topLEKApply_def]; split_ifs <;> exact Optimization.norm_topKApply_le ι _ u

/-- For every threshold $m$, `topKAlpha ι m` is Borel measurable on `EuclideanSpace ℝ ι`. -/
theorem measurable_topKAlpha (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) :
    Measurable (topKAlpha ι m) := by
  rw [show topKAlpha ι m = fun u : EuclideanSpace ℝ ι ↦ if u = 0 then 0 else
    ‖Optimization.topKApply ι m u‖ ^ 2 / ‖u‖ ^ 2 from funext (topKAlpha_def ι m)]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (((Optimization.measurable_topKApply ι m).norm.pow_const 2).div
      (continuous_norm.measurable.pow_const 2))
/-- The upper threshold `topLEKUpperK ι k` is Borel measurable on `EuclideanSpace ℝ ι`. -/
theorem measurable_topLEKUpperK (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    Measurable (topLEKUpperK ι k) := by
  by_cases hk : 1 ≤ k ∧ k ≤ Fintype.card ι
  · refine measurable_to_countable' fun m ↦ ?_
    by_cases hm0 : m = 0
    · subst hm0; rw [show (topLEKUpperK ι k) ⁻¹' {0} = {0} from by
        ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun _ ↦ by by_contra hu; have := one_le_topLEKUpperK hk.1 hk.2 hu; omega,
          fun hu ↦ hu ▸ topLEKUpperK_zero ι k⟩]
      exact measurableSet_singleton 0
    · by_cases hmk : m ≤ k
      · rw [show (topLEKUpperK ι k) ⁻¹' {m} = ({0} : Set (EuclideanSpace ℝ ι))ᶜ ∩
            {u | (k : ℝ) / (Fintype.card ι : ℝ) ≤ topKAlpha ι m u} ∩
            {u | topKAlpha ι (m - 1) u < (k : ℝ) / (Fintype.card ι : ℝ)} from by
          ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
            Set.mem_compl_iff, Set.mem_ofPred_eq]
          refine ⟨fun hm ↦ ?_, fun ⟨⟨hu, hge⟩, hlt⟩ ↦ ?_⟩
          · have hu : u ≠ 0 := fun hu0 ↦ hm0 (by subst hu0; simpa using hm.symm)
            exact ⟨⟨hu, hm ▸ div_le_topKAlpha_topLEKUpperK hk.1 hk.2 hu⟩,
              by rw [← hm, ← topLEKLowerK_def]; exact topKAlpha_topLEKLowerK_lt hk.1 hk.2 hu⟩
          · have hm1 : topLEKUpperK ι k u ≤ m := by
              rw [topLEKUpperK_eq_find hk.1 hk.2 hu]; exact Nat.find_min' _ hge
            by_contra! hne; have hlt' : topLEKUpperK ι k u ≤ m - 1 := by omega
            linarith [topKAlpha_mono hlt' u, div_le_topKAlpha_topLEKUpperK hk.1 hk.2 hu]]
        exact ((measurableSet_singleton 0).compl.inter
          ((measurable_topKAlpha ι m) measurableSet_Ici)).inter
          ((measurable_topKAlpha ι (m - 1)) measurableSet_Iio)
      · rw [show (topLEKUpperK ι k) ⁻¹' {m} = ∅ from by
          ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false]; exact fun hm ↦ hmk (hm ▸ topLEKUpperK_le ι k u)]
        exact MeasurableSet.empty
  · rw [show topLEKUpperK ι k = 0 from funext (topLEKUpperK_eq_zero_of_not hk)]
    exact measurable_const
/-- The lower threshold `topLEKLowerK ι k` is Borel measurable on `EuclideanSpace ℝ ι`. -/
theorem measurable_topLEKLowerK (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    Measurable (topLEKLowerK ι k) := by
  rw [show topLEKLowerK ι k = fun u ↦ topLEKUpperK ι k u - 1 from funext (topLEKLowerK_def ι k)]
  exact (measurable_from_top (f := fun n : ℕ ↦ n - 1)).comp (measurable_topLEKUpperK ι k)
private lemma measurable_apply_nat_bounded {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {idx : α → ℕ} (hidx : Measurable idx) (N : ℕ) (hN : ∀ x, idx x ≤ N)
    {f : ℕ → α → E} (hf : ∀ m, Measurable (f m)) : Measurable (fun x ↦ f (idx x) x) := by
  rw [show (fun x ↦ f (idx x) x) =
      fun x ↦ ∑ m ∈ Finset.range (N + 1), if idx x = m then f m x else 0 from by
    ext x; rw [Finset.sum_eq_single (idx x)]
    · simp
    · exact fun _ _ hm ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hm h.symm)
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (hN x))))]
  exact (Finset.stronglyMeasurable_fun_sum _ fun m _ ↦ StronglyMeasurable.ite
    ((measurableSet_singleton m).preimage hidx) (hf m).stronglyMeasurable
    stronglyMeasurable_const).measurable
/-- The `TopLEK` mixing probability `topLEKProb ι k` is Borel measurable. -/
theorem measurable_topLEKProb (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    Measurable (topLEKProb ι k) := by
  have hup := measurable_apply_nat_bounded (measurable_topLEKUpperK ι k) k
    (topLEKUpperK_le ι k) (measurable_topKAlpha ι)
  have hlow := measurable_apply_nat_bounded (measurable_topLEKLowerK ι k) k
    (topLEKLowerK_le ι k) (measurable_topKAlpha ι)
  rw [show topLEKProb ι k = fun u : EuclideanSpace ℝ ι ↦ if u = 0 then 1
      else (topKAlpha ι (topLEKUpperK ι k u) u - (k : ℝ) / (Fintype.card ι : ℝ)) /
        (topKAlpha ι (topLEKUpperK ι k u) u - topKAlpha ι (topLEKLowerK ι k u) u) from
    funext (topLEKProb_def ι k)]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    ((hup.sub_const _).div (hup.sub hlow))
/-- For every fixed input `u`, `fun ξ ↦ topLEKApply ι k ξ u` is strongly measurable. -/
theorem stronglyMeasurable_topLEKApply (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ)
    (u : EuclideanSpace ℝ ι) : StronglyMeasurable (fun ξ : ℝ ↦ topLEKApply ι k ξ u) := by
  rw [show (fun ξ : ℝ ↦ topLEKApply ι k ξ u) = fun ξ : ℝ ↦
      if ξ < topLEKProb ι k u then Optimization.topKApply ι (topLEKLowerK ι k u) u
      else Optimization.topKApply ι (topLEKUpperK ι k u) u from funext (topLEKApply_def ι k · u)]
  exact StronglyMeasurable.ite (measurableSet_lt measurable_id measurable_const)
    stronglyMeasurable_const stronglyMeasurable_const
/-- The uncurried `TopLEK` operator is jointly strongly measurable on `ℝ × EuclideanSpace ℝ ι`. -/
theorem stronglyMeasurable_uncurry_topLEKApply (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    StronglyMeasurable (Function.uncurry (topLEKApply ι k)) := by
  have hlow := measurable_apply_nat_bounded (measurable_topLEKLowerK ι k) k
    (topLEKLowerK_le ι k) (Optimization.measurable_topKApply ι)
  have hup := measurable_apply_nat_bounded (measurable_topLEKUpperK ι k) k
    (topLEKUpperK_le ι k) (Optimization.measurable_topKApply ι)
  rw [show Function.uncurry (topLEKApply ι k) = fun p : ℝ × EuclideanSpace ℝ ι ↦
      if p.1 < topLEKProb ι k p.2 then Optimization.topKApply ι (topLEKLowerK ι k p.2) p.2
      else Optimization.topKApply ι (topLEKUpperK ι k p.2) p.2 from
    funext fun ⟨ξ, u⟩ ↦ topLEKApply_def ι k ξ u]
  exact StronglyMeasurable.ite
    (measurableSet_lt measurable_fst ((measurable_topLEKProb ι k).comp measurable_snd))
    (hlow.stronglyMeasurable.comp_measurable measurable_snd)
    (hup.stronglyMeasurable.comp_measurable measurable_snd)

/-- Uniform probability measure on `[0, 1] ⊂ ℝ` used as the randomness source for `TopLEK`. -/
noncomputable def unitIntervalProb : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `unitIntervalProb`. -/
theorem unitIntervalProb_def :
    unitIntervalProb = volume.restrict (Set.Icc (0 : ℝ) 1) := by rfl

/-- `unitIntervalProb` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUnitIntervalProb : IsProbabilityMeasure unitIntervalProb :=
  ⟨by rw [unitIntervalProb_def, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one]⟩

/-- For `p ∈ [0, 1]`, the probability of `(-∞, p)` under `unitIntervalProb` equals `p`. -/
theorem unitIntervalProb_real_Iio_of_mem_Icc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    unitIntervalProb.real (Set.Iio p) = p := by
  have hinter : Set.Iio p ∩ Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) p := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun ⟨hxp, hx0, _⟩ ↦ ⟨hx0, hxp⟩, fun ⟨hx0, hxp⟩ ↦ ⟨hxp, hx0, hxp.le.trans hp1⟩⟩
  change (unitIntervalProb (Set.Iio p)).toReal = p
  rw [unitIntervalProb_def, Measure.restrict_apply measurableSet_Iio,
    hinter, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hp0]

private lemma integral_ite_lt_unitIntervalProb {p a b : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ξ, (if ξ < p then a else b) ∂unitIntervalProb = p * a + (1 - p) * b := by
  rw [show (fun ξ : ℝ ↦ if ξ < p then a else b) =
      fun ξ : ℝ ↦ b + (Set.Iio p).indicator (fun _ ↦ a - b) ξ from
      funext fun ξ ↦ by by_cases hξ : ξ < p <;> simp [hξ],
    integral_add (integrable_const b)
      ((integrable_const (μ := unitIntervalProb) (a - b)).indicator
        measurableSet_Iio),
    integral_const, probReal_univ, one_smul, integral_indicator measurableSet_Iio,
    setIntegral_const, smul_eq_mul,
    unitIntervalProb_real_Iio_of_mem_Icc hp.1 hp.2]
  ring

/-- Exact contraction equality of `TopLEK`: for $1 \le k \le \mathrm{card}(\iota)$ and all `u`,
$\mathbb{E}[\|\mathrm{TopLEK}_k(\xi, u) - u\|^2] = (1 - k / \mathrm{card}(\iota))\|u\|^2$. -/
theorem integral_norm_topLEKApply_sub_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk_pos : 1 ≤ k) (hk : k ≤ Fintype.card ι) (u : EuclideanSpace ℝ ι) :
    ∫ ξ, ‖topLEKApply ι k ξ u - u‖ ^ 2 ∂unitIntervalProb =
      (1 - (k : ℝ) / (Fintype.card ι : ℝ)) * ‖u‖ ^ 2 := by
  by_cases hu : u = 0; · subst hu; simp
  simp_rw [show ∀ ξ : ℝ, ‖topLEKApply ι k ξ u - u‖ ^ 2 = if ξ < topLEKProb ι k u
      then ‖Optimization.topKApply ι (topLEKLowerK ι k u) u - u‖ ^ 2
      else ‖Optimization.topKApply ι (topLEKUpperK ι k u) u - u‖ ^ 2 from
    fun ξ ↦ by rw [topLEKApply_def]; split_ifs <;> rfl]
  rw [integral_ite_lt_unitIntervalProb (topLEKProb_mem_Icc ι k u)]
  have herr : ∀ m, ‖Optimization.topKApply ι m u - u‖ ^ 2 =
      (1 - topKAlpha ι m u) * ‖u‖ ^ 2 := fun m ↦ by
    rw [topKAlpha_eq_one_sub_err _ hu,
      div_mul_cancel₀ _ (sq_pos_of_pos (norm_pos_iff.mpr hu)).ne']
  have hden := (topKAlpha_topLEKUpperK_sub_topKAlpha_topLEKLowerK_pos hk_pos hk hu).ne'
  rw [herr, herr, topLEKProb_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hu h)]
  field_simp [hden]; ring

/-- For $1 \le k \le \mathrm{card}(\iota)$, `topLEKApply ι k` is a stochastic
$(k / \mathrm{card}(\iota))$-contractive compressor under `unitIntervalProb`. -/
theorem isContractiveCompressor_topLEKApply {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk_pos : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    Optimization.IsContractiveCompressor (topLEKApply ι k) unitIntervalProb
      ((k : ℝ) / (Fintype.card ι : ℝ)) := by
  rw [Optimization.isContractiveCompressor_iff]
  exact ⟨fun u ↦ MemLp.of_bound (stronglyMeasurable_topLEKApply ι k u).aestronglyMeasurable
      ‖u‖ (ae_of_all _ fun ξ ↦ norm_topLEKApply_le ι k ξ u),
    fun u ↦ le_of_eq (integral_norm_topLEKApply_sub_sq_eq hk_pos hk u)⟩

end TopLEKOperator

/-! ### Matrix contractive class and entrywise matrix TopLEK -/

section MatrixTopLEK

open scoped Matrix.Norms.Frobenius

/-- Matrix $\delta$-contractive compressor class under the Frobenius norm: requires $L^2(\mu)$
membership, expected squared Frobenius contraction, and deterministic nonexpansiveness. -/
def IsMatrixContractiveCompressor {Ξ : Type*} [MeasurableSpace Ξ] (d : ℕ)
    (C : Ξ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (μ : Measure Ξ) (δ : ℝ) : Prop :=
  Optimization.IsContractiveCompressor C μ δ ∧
    ∀ (ξ : Ξ) (M : Matrix (Fin d) (Fin d) ℝ), ‖C ξ M‖ ≤ ‖M‖
theorem isMatrixContractiveCompressor_def {Ξ : Type*} [MeasurableSpace Ξ] (d : ℕ)
    (C : Ξ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) (μ : Measure Ξ) (δ : ℝ) :
    IsMatrixContractiveCompressor d C μ δ = (Optimization.IsContractiveCompressor C μ δ ∧
      ∀ (ξ : Ξ) (M : Matrix (Fin d) (Fin d) ℝ), ‖C ξ M‖ ≤ ‖M‖) := by rfl
@[simp, grind =] theorem isMatrixContractiveCompressor_iff {Ξ : Type*} [MeasurableSpace Ξ]
    {d : ℕ} {C : Ξ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    {μ : Measure Ξ} {δ : ℝ} : IsMatrixContractiveCompressor d C μ δ ↔
      (∀ M : Matrix (Fin d) (Fin d) ℝ, MemLp (fun ξ ↦ C ξ M) 2 μ) ∧
        (∀ M : Matrix (Fin d) (Fin d) ℝ, ∫ ξ, ‖C ξ M - M‖ ^ 2 ∂μ ≤ (1 - δ) * ‖M‖ ^ 2) ∧
        (∀ (ξ : Ξ) (M : Matrix (Fin d) (Fin d) ℝ), ‖C ξ M‖ ≤ ‖M‖) := by
  rw [isMatrixContractiveCompressor_def, Optimization.isContractiveCompressor_iff, and_assoc]
  rfl

private lemma frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖M‖ ^ 2 = ∑ i : m, ∑ j : n, (M i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp_rw [sq]
/-- Zeroing any subset of entries of a real matrix never increases its Frobenius norm. -/
theorem frobenius_mask_norm_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (S : Finset (m × n)) (M : Matrix m n ℝ) :
    ‖Matrix.of (fun i j ↦ if (i, j) ∈ S then M i j else 0)‖ ≤ ‖M‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_norm_sq_eq_sum_sq,
    frobenius_norm_sq_eq_sum_sq]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  change (if (i, j) ∈ S then M i j else 0) ^ 2 ≤ (M i j) ^ 2; split_ifs <;> simp [sq_nonneg]

/-- Entrywise `TopLEK` compressor on $d \times d$ real matrices via
`NeuralNetwork.matrixFrobeniusEquiv d d`. -/
noncomputable def matrixEntryTopLEK (d k : ℕ) (ξ : ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (NeuralNetwork.matrixFrobeniusEquiv d d).symm
    (topLEKApply (Fin d × Fin d) k ξ (NeuralNetwork.matrixFrobeniusEquiv d d M))
theorem matrixEntryTopLEK_def (d k : ℕ) (ξ : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    matrixEntryTopLEK d k ξ M = (NeuralNetwork.matrixFrobeniusEquiv d d).symm
      (topLEKApply (Fin d × Fin d) k ξ (NeuralNetwork.matrixFrobeniusEquiv d d M)) := by rfl
@[simp, grind =] theorem matrixEntryTopLEK_apply (d k : ℕ) (ξ : ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    matrixEntryTopLEK d k ξ M i j = if (i, j) ∈ topLEKSupport (Fin d × Fin d) k ξ
        (NeuralNetwork.matrixFrobeniusEquiv d d M) then M i j else 0 := by
  rw [matrixEntryTopLEK_def, NeuralNetwork.matrixFrobeniusEquiv_symm_apply, topLEKApply_apply,
    NeuralNetwork.matrixFrobeniusEquiv_apply]
/-- `matrixEntryTopLEK` is deterministically nonexpansive under the Frobenius norm. -/
theorem norm_matrixEntryTopLEK_le (d k : ℕ) (ξ : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖matrixEntryTopLEK d k ξ M‖ ≤ ‖M‖ :=
  (show matrixEntryTopLEK d k ξ M = Matrix.of (fun i j ↦
      if (i, j) ∈ topLEKSupport (Fin d × Fin d) k ξ
          (NeuralNetwork.matrixFrobeniusEquiv d d M) then M i j else 0) from by
    ext i j; exact matrixEntryTopLEK_apply d k ξ M i j) ▸ frobenius_mask_norm_le _ M

/-- Exact expected squared Frobenius contraction equality for `matrixEntryTopLEK`. -/
theorem integral_norm_matrixEntryTopLEK_sub_sq_eq {d k : ℕ}
    (hk_pos : 1 ≤ k) (hk : k ≤ d * d) (M : Matrix (Fin d) (Fin d) ℝ) :
    ∫ ξ, ‖matrixEntryTopLEK d k ξ M - M‖ ^ 2 ∂unitIntervalProb =
      (1 - (k : ℝ) / ((d : ℝ) * (d : ℝ))) * ‖M‖ ^ 2 := by
  let e := NeuralNetwork.matrixFrobeniusEquiv d d
  simp_rw [show ∀ ξ : ℝ, ‖matrixEntryTopLEK d k ξ M - M‖ ^ 2 =
      ‖topLEKApply (Fin d × Fin d) k ξ (e M) - e M‖ ^ 2 from fun ξ ↦ by
    rw [← e.norm_map, map_sub, matrixEntryTopLEK_def, e.apply_symm_apply]]
  rw [integral_norm_topLEKApply_sub_sq_eq hk_pos (by simpa using hk) (e M),
    LinearIsometryEquiv.norm_map, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]

/-- `matrixEntryTopLEK d k` belongs to $\mathcal{C}(k / d^2)$ under
`unitIntervalProb` whenever $1 \le k \le d^2$. -/
theorem isMatrixContractiveCompressor_matrixEntryTopLEK {d k : ℕ}
    (hk_pos : 1 ≤ k) (hk : k ≤ d * d) :
    IsMatrixContractiveCompressor d (matrixEntryTopLEK d k) unitIntervalProb
      ((k : ℝ) / ((d : ℝ) * (d : ℝ))) := by
  rw [isMatrixContractiveCompressor_iff]; let e := NeuralNetwork.matrixFrobeniusEquiv d d
  refine ⟨fun M ↦ MemLp.of_bound ?_ ‖M‖ (ae_of_all _ fun ξ ↦ norm_matrixEntryTopLEK_le d k ξ M),
    fun M ↦ le_of_eq (integral_norm_matrixEntryTopLEK_sub_sq_eq hk_pos hk M),
    norm_matrixEntryTopLEK_le d k⟩
  rw [show (fun ξ ↦ matrixEntryTopLEK d k ξ M) = fun ξ ↦
    e.symm (topLEKApply (Fin d × Fin d) k ξ (e M)) from funext (matrixEntryTopLEK_def d k · M)]
  exact (e.symm.continuous.comp_stronglyMeasurable
    (stronglyMeasurable_topLEKApply (Fin d × Fin d) k (e M))).aestronglyMeasurable

end MatrixTopLEK

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- Positive witness on `EuclideanSpace ℝ (Fin 4)` with `k = 2`: on `(10, 0, 0, 0)`,
`topLEKApply` uses at most `1 < 2` coordinate (and `0` coordinates when $\xi < 1 / 2$) while
attaining exact expected contraction `50`. -/
theorem exists_strictly_fewer_coords_topLEK_witness :
    let u : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![10, 0, 0, 0]
    (∀ ξ : ℝ, (topLEKSupport (Fin 4) 2 ξ u).card ≤ 1) ∧
      (∀ ξ : ℝ, ξ < 1 / 2 → topLEKSupport (Fin 4) 2 ξ u = ∅ ∧ topLEKApply (Fin 4) 2 ξ u = 0) ∧
      (∫ ξ, ‖topLEKApply (Fin 4) 2 ξ u - u‖ ^ 2 ∂unitIntervalProb = 50) := by
  dsimp only; let u : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![10, 0, 0, 0]
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) h0; simp [u] at h
  have hu_norm : ‖u‖ ^ 2 = 100 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]; simp [u]; norm_num
  have hsupp1 : Optimization.topKSupport (Fin 4) 1 u = {0} := by
    have hcard := Optimization.card_topKSupport_of_le (ι := Fin 4) (K := 1) (by decide) u
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (hcard ▸ Nat.one_pos)
    have h0 : (0 : Fin 4) ∈ Optimization.topKSupport (Fin 4) 1 u := by
      by_contra h0; have hle := Optimization.abs_le_abs_of_mem_topKSupport hj₀ h0
      fin_cases j₀; · exact h0 hj₀
      all_goals simp [u] at hle; norm_num at hle
    exact Finset.eq_singleton_iff_unique_mem.mpr
      ⟨h0, fun j hj ↦ Finset.card_le_one.mp hcard.le j hj 0 h0⟩
  have halpha1 : topKAlpha (Fin 4) 1 u = 1 := by
    rw [topKAlpha_apply_of_ne_zero 1 hu_ne, show Optimization.topKApply (Fin 4) 1 u = u by
      ext j; rw [Optimization.topKApply_apply, hsupp1]; fin_cases j <;> simp [u], hu_norm]
    norm_num
  have hup_eq : topLEKUpperK (Fin 4) 2 u = 1 := le_antisymm
    (topLEKUpperK_eq_find (k := 2) (by decide) (by decide) hu_ne ▸
      Nat.find_min' _ (by rw [halpha1]; norm_num))
    (one_le_topLEKUpperK (k := 2) (ι := Fin 4) (by decide) (by decide) hu_ne)
  have hprob_eq : topLEKProb (Fin 4) 2 u = 1 / 2 := by
    rw [topLEKProb_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hu_ne h),
      topLEKLowerK_def, hup_eq, halpha1, topKAlpha_zero]; norm_num
  refine ⟨fun ξ ↦ ?_, fun ξ hξ ↦ ?_, ?_⟩
  · rw [topLEKSupport_def, topLEKLowerK_def, hup_eq]
    split_ifs <;> rw [Optimization.card_topKSupport] <;> norm_num
  · rw [topLEKSupport_def, topLEKApply_def, hprob_eq, topLEKLowerK_def, hup_eq]
    simp_rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hξ)]
    exact ⟨Finset.card_eq_zero.mp (by rw [Optimization.card_topKSupport]; norm_num),
      Optimization.topKApply_zero_k (Fin 4) u⟩
  · rw [integral_norm_topLEKApply_sub_sq_eq (k := 2) (ι := Fin 4) (by decide) (by decide) u,
      hu_norm]; norm_num

/-- Sharpness counterexample: `topLEKApply (Fin 4) 2` fails `Optimization.IsContractiveCompressor`
under `unitIntervalProb` for every $\alpha > 1 / 2$. -/
theorem not_isContractiveCompressor_topLEK_of_gt {α : ℝ} (hα : (1 / 2 : ℝ) < α) :
    ¬ Optimization.IsContractiveCompressor (topLEKApply (Fin 4) 2)
      unitIntervalProb α := by
  intro hC; let u : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, 0, 0]
  have hle := hC.integral_norm_sub_sq_le u
  rw [integral_norm_topLEKApply_sub_sq_eq (k := 2) (ι := Fin 4) (by decide) (by decide) u,
    (by norm_num : (Fintype.card (Fin 4) : ℝ) = 4)] at hle
  linarith [mul_lt_mul_of_pos_right (by linarith : 1 - α < 1 - (2 : ℝ) / 4)
    (by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]; simp [u] : 0 < ‖u‖ ^ 2)]

end Witnesses

end Papers.arxiv_2410_08760
