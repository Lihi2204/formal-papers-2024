module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Unique Subedi, Ambuj Tewari, "Controlling
   Statistical, Discretization, and Truncation Errors in Learning Fourier Linear Operators",
   arXiv:2408.09004 (v1), https://arxiv.org/abs/2408.09004v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09004.LowerBoundSetup

/-!
# Excess Risk Lower Bound for Empirical DFT Least-Squares Learning

This module formalizes Section 3.3 (`\label{thm:lowerbounds}`, `main.tex:423-426`) and Appendix E
(`\label{appdx:proof_lower}`, `main.tex:1087-1194`) of `arXiv:2408.09004v1`, proving the expected
excess risk lower bound for the constrained empirical DFT least-squares estimator $\widehat{T}_K^N$
over $\mathcal{H}^s(\mathbb{T}^d, \mathbb{R}) \times \mathcal{H}^s(\mathbb{T}^d, \mathbb{R})$ with
$C = 1$, building on `Papers.arxiv_2408_09004.LowerBoundSetup`.

## Main declarations

* `Papers.arxiv_2408_09004.theorem2_excessRisk_lowerBound_repaired`: repaired excess risk lower
  bound valid for all $d, s, n, N, K \ge 1$ with $s > d / 2$ and every Sobolev radius $B > 0$.
* `Papers.arxiv_2408_09004.theorem2_excessRisk_lowerBound_existsB`: existential-$B$ corollary
  matching the quantifier order of `main.tex:423-426`.

## Source correspondence

* `main.tex` (`arXiv:2408.09004v1`), Section 3.3
  (`\label{thm:lowerbounds}`, `main.tex:423-426`) and Appendix E (`\label{appdx:proof_lower}`,
  `main.tex:1087-1194`).

## Formalization Notes

1. **Sobolev $(2\pi)^{2s}$ derivative scaling (`main.tex:1108-1114`)**: On $\mathbb{T}^d$,
   differentiating $\psi_m(x)$ with respect to $x_1$ $k_1$ times introduces $(2\pi m_1)^{k_1}$
   (matching Section 2.3 and Appendix C, `main.tex:666`). Using
   $\sum_{r=0}^s (2\pi q)^{2r} \le \frac{36}{35}(2\pi q)^{2s} \le \frac{18}{35}(s+1)(2\pi q)^{2s}$
   for $s \ge 1$ and scaling $\gamma_m = B / (\sqrt{\frac{18}{35}(s + 1)}\,(2\pi |m|_\infty)^s)$
   ensures $\|v\|_{\mathcal{H}^s}, \|w\|_{\mathcal{H}^s} \le B$ almost surely, preserves
   $|\sqrt{2}\gamma_{Nr} / \gamma_0| = \sqrt{2} / (2\pi N)^s < 1$ for every $B > 0$ without
   needing $N^s \ge \sqrt{2} B$, and yields the prefactor $B^2 / (3(s + 1)(2\pi)^{2s})$ with the
   exact truncation numerator $2 / (K + 2)^{2s}$.
2. **Truncation mode $q_{\mathrm{trunc}}$ and $N = 1$ grid (`main.tex:425`, `1103`, `1130`,
   `1178`)**: For $N \ge 2$, choosing $q_{\mathrm{trunc}} = K + 2$ when $N \mid (K + 1)$ and
   $K + 1$ otherwise ensures $N \nmid q_{\mathrm{trunc}}$ and $K < q_{\mathrm{trunc}} \le K + 2$,
   while weighting the three mixture blocks by $(5/16, 3/8, 5/16)$ preserves
   $2 / (K + 2)^{2s}$. When $N = 1$, a point-mass witness on modes $0$ and $r$ yields the bound
   directly.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_09004

open Complex Filter MeasureTheory Set Topology UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Real

/-! ### 1. Case $N = 1$: Point-Mass Discretization Lower Bound -/

private theorem excessRisk_lowerBound_grid_one {d s n K : ℕ} {B : ℝ}
    (hd : 0 < d) (hs : 1 ≤ s) (hn : 0 < n) (hB : 0 < B) :
    ∃ μ : Measure (SobolevTorus d s × SobolevTorus d s),
      IsProbabilityMeasure μ ∧ (∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) ∧
      B ^ 2 / (3 * ((s : ℝ) + 1) * (2 * Real.pi) ^ (2 * s)) *
          (1 / (8 * (n : ℝ)) + 1 / (1 : ℝ) ^ (2 * s) + 2 / ((K : ℝ) + 2) ^ (2 * s)) ≤
        excessRisk n K 1 1 μ := by
  let γ₀ : ℝ := modeScale s B 0
  let γ₁ : ℝ := modeScale s B 1
  let p₀ : SobolevTorus d s × SobolevTorus d s :=
    (γ₀ • symmFourierSobolev s (0 : Fin d → ℤ), γ₁ • symmFourierSobolev s (axisMode hd 1))
  let wU : Unit → ℝ≥0 := fun _ ↦ 1
  let xU : Unit → SobolevTorus d s × SobolevTorus d s := fun _ ↦ p₀
  have hwU : (∑ a : Unit, (wU a : ℝ)) = 1 := by simp [wU]
  let μ := diracMix wU xU
  refine ⟨μ, isProbabilityMeasure_diracMix hwU xU, ae_diracMix wU xU fun _ ↦
    ⟨norm_modeScale_zero_smul_le hs hB.le, norm_modeScale_smul_axisMode_le hd hs hB.le le_rfl⟩, ?_⟩
  let S₀ : Fin n → SobolevTorus d s × SobolevTorus d s := fun _ ↦ p₀
  have hexcess : excessRisk n K 1 1 μ =
      popRisk μ (dftLeastSquaresEstimator K 1 1 S₀) - sInf (popRisk μ '' fourierOpClass d 1) := by
    rw [excessRisk_def, integral_pi_diracMix hwU xU]; simp [wU, xU, S₀]
  have hlam0_sq : ‖dftModeEstimator 1 (fun i ↦ gridValues 1 (S₀ i).1.eval)
      (fun i ↦ gridValues 1 (S₀ i).2.eval) 0‖ ^ 2 * γ₀ ^ 2 = 2 * γ₁ ^ 2 :=
    norm_dftModeEstimator_zero_sq hs le_rfl hB (p := fun _ ↦ True) ⟨⟨0, hn⟩, trivial⟩
      (fun _ ↦ by simpa [S₀, p₀, γ₀, axisMode_zero] using
        gridDFT_smul_symmFourierSobolev_zero (s := s) hd zero_lt_one γ₀ 0)
      (fun _ _ ↦ by simpa [S₀, p₀, γ₁, mul_comm] using
        gridDFT_smul_symmFourierSobolev_zero (s := s) hd zero_lt_one γ₁ 1)
  have hpop_hat : popRisk μ (dftLeastSquaresEstimator K 1 1 S₀) = 3 * γ₁ ^ 2 := by
    rw [popRisk_def, integral_diracMix, Fintype.sum_unique]
    simp only [wU, xU, p₀, NNReal.coe_one, one_mul, dftLeastSquaresEstimator_def]
    rw [residual_sq_truncated_zero_axisMode hd K _ le_rfl γ₀ γ₁, hlam0_sq]; ring
  have hpop_zero : popRisk μ 0 = γ₁ ^ 2 := by
    rw [popRisk_def, integral_diracMix, Fintype.sum_unique]
    simp [wU, xU, p₀, zero_apply, SobolevTorus.toL2_smul, symmFourierSobolev_toL2,
      norm_smul, norm_symmFourierL2, Real.norm_eq_abs, sq_abs]
  have hinf_le : sInf (popRisk μ '' fourierOpClass d 1) ≤ γ₁ ^ 2 :=
    hpop_zero ▸ csInf_le (bddBelow_image_popRisk μ (fourierOpClass d 1))
      (Set.mem_image_of_mem (popRisk μ) (zero_mem_fourierOpClass zero_le_one))
  have hγ₁_sq : γ₁ ^ 2 = (35 / 6 : ℝ) *
      (B ^ 2 / (3 * ((s : ℝ) + 1) * (2 * Real.pi) ^ (2 * s))) := by
    simpa [γ₁] using modeScale_sq_eq s B (q := 1) le_rfl
  have hsum_rates :
      1 / (8 * (n : ℝ)) + 1 / (1 : ℝ) ^ (2 * s) + 2 / ((K : ℝ) + 2) ^ (2 * s) ≤ 35 / 3 := by
    have hn1 : 1 / (8 * (n : ℝ)) ≤ 1 / 8 := div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn; linarith)
    have hK1 : 1 / ((K : ℝ) + 2) ^ (2 * s) ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) K])) (by positivity)
    rw [one_pow, div_one, show (2 : ℝ) / ((K : ℝ) + 2) ^ (2 * s) =
      2 * (1 / ((K : ℝ) + 2) ^ (2 * s)) by ring]
    linarith
  rw [hexcess]
  exact (mul_le_mul_of_nonneg_left hsum_rates (by positivity)).trans (by linarith)

/-! ### 2. Case $N \ge 2$: Finite Mixture $\mu_\xi$ and Repaired Lower Bound -/

private def jSet (n N : ℕ) : Finset ℕ := (Finset.Icc 1 (2 * n)).filter fun q ↦ ¬ (N ∣ q)

private theorem one_mem_jSet {n N : ℕ} (hn : 0 < n) (hN : 2 ≤ N) : 1 ∈ jSet n N := by
  rw [jSet, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨le_rfl, by omega⟩, fun hdvd ↦ by have := Nat.le_of_dvd zero_lt_one hdvd; omega⟩

private theorem card_jSet_le (n N : ℕ) : (jSet n N).card ≤ 2 * n :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

private theorem le_card_jSet {n N : ℕ} (hN : 2 ≤ N) : n ≤ (jSet n N).card := by
  let pick : ℕ → ℕ := fun t ↦ if N ∣ (2 * t + 1) then 2 * t + 2 else 2 * t + 1
  have hmem : ∀ t ∈ Finset.range n, pick t ∈ jSet n N := fun t ht ↦ by
    rw [Finset.mem_range] at ht; dsimp only [pick]; split_ifs with hdvd1
    · rw [jSet, Finset.mem_filter, Finset.mem_Icc]; refine ⟨⟨by omega, by omega⟩, fun hdvd2 ↦ ?_⟩
      have := Nat.le_of_dvd zero_lt_one (by simpa using Nat.dvd_sub hdvd2 hdvd1); omega
    · rw [jSet, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, by omega⟩, hdvd1⟩
  have hinj : Set.InjOn pick (Finset.range n) := fun t₁ _ t₂ _ heq ↦ by
    have hdiv (t : ℕ) : (pick t - 1) / 2 = t := by dsimp only [pick]; split_ifs <;> omega
    rw [← hdiv t₁, ← hdiv t₂, heq]
  simpa using Finset.card_le_card_of_injOn pick hmem hinj

private def qTrunc (K N : ℕ) : ℕ := if N ∣ (K + 1) then K + 2 else K + 1

private theorem lt_qTrunc (K N : ℕ) : K < qTrunc K N := by unfold qTrunc; split_ifs <;> omega

private theorem qTrunc_le (K N : ℕ) : qTrunc K N ≤ K + 2 := by unfold qTrunc; split_ifs <;> omega

private theorem not_dvd_qTrunc (K : ℕ) {N : ℕ} (hN : 2 ≤ N) : ¬ (N ∣ qTrunc K N) := by
  unfold qTrunc; split_ifs with hdvd1
  · exact fun hdvd2 ↦ by
      have := Nat.le_of_dvd zero_lt_one (by simpa using Nat.dvd_sub hdvd2 hdvd1); omega
  · exact hdvd1

private abbrev AtomIdx (n N : ℕ) : Type := Unit ⊕ Unit ⊕ {q : ℕ // q ∈ jSet n N}

private def atomWeight (n N : ℕ) : AtomIdx n N → ℝ≥0
  | Sum.inl () => 5 / 16
  | Sum.inr (Sum.inl ()) => 3 / 8
  | Sum.inr (Sum.inr _) => 5 / (16 * ((jSet n N).card : ℝ≥0))

private theorem sum_atomWeight {n N : ℕ} (hn : 0 < n) (hN : 2 ≤ N) :
    (∑ a : AtomIdx n N, (atomWeight n N a : ℝ)) = 1 := by
  have hcard_ne : ((jSet n N).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (lt_of_lt_of_le hn (le_card_jSet hN)).ne'
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [atomWeight, Finset.sum_const, Finset.card_univ, Fintype.card_unique,
    Fintype.card_coe, one_smul, nsmul_eq_mul]
  push_cast; field_simp [hcard_ne]; ring

private def boolSign (b : Bool) : ℝ := if b then 1 else -1

private theorem abs_boolSign (b : Bool) : |boolSign b| = 1 := by cases b <;> simp [boolSign]

private def atomPair {d s n : ℕ} (hd : 0 < d) (B : ℝ) (K N : ℕ) (b : Bool) :
    AtomIdx n N → SobolevTorus d s × SobolevTorus d s
  | Sum.inl () => (modeScale s B 0 • symmFourierSobolev s (0 : Fin d → ℤ),
      modeScale s B N • symmFourierSobolev s (axisMode hd N))
  | Sum.inr (Sum.inl ()) =>
      let q := qTrunc K N
      (modeScale s B q • symmFourierSobolev s (axisMode hd q),
        modeScale s B q • symmFourierSobolev s (axisMode hd q))
  | Sum.inr (Sum.inr q) =>
      (modeScale s B q.1 • symmFourierSobolev s (axisMode hd q.1),
        ((if q.1 = 1 then boolSign b else 1) * modeScale s B q.1) •
          symmFourierSobolev s (axisMode hd q.1))

private abbrev atomMixMeasure {d s n : ℕ} (hd : 0 < d) (B : ℝ) (K N : ℕ) (b : Bool) :
    Measure (SobolevTorus d s × SobolevTorus d s) :=
  diracMix (atomWeight n N) (atomPair (s := s) hd B K N b)

private theorem norm_atomPair_le {d s n : ℕ} (hd : 0 < d) (hs : 1 ≤ s) {B : ℝ} (hB : 0 ≤ B)
    (K : ℕ) {N : ℕ} (hN : 2 ≤ N) (b : Bool) (a : AtomIdx n N) :
    ‖(atomPair (s := s) (n := n) hd B K N b a).1‖ ≤ B ∧
      ‖(atomPair (s := s) (n := n) hd B K N b a).2‖ ≤ B := by
  rcases a with ⟨⟩ | ⟨⟩ | ⟨q, hq⟩
  · exact ⟨norm_modeScale_zero_smul_le hs hB, norm_modeScale_smul_axisMode_le hd hs hB (by omega)⟩
  · have hq1 : 1 ≤ qTrunc K N := by have := lt_qTrunc K N; omega
    exact ⟨norm_modeScale_smul_axisMode_le hd hs hB hq1,
      norm_modeScale_smul_axisMode_le hd hs hB hq1⟩
  · have hq1 : 1 ≤ q := (Finset.mem_Icc.1 (Finset.mem_filter.1 hq).1).1
    refine ⟨norm_modeScale_smul_axisMode_le hd hs hB hq1, ?_⟩
    dsimp only [atomPair]
    have hsign_abs : |if q = 1 then boolSign b else 1| = 1 := by
      split_ifs
      · exact abs_boolSign b
      · norm_num
    rw [← smul_smul, norm_smul, Real.norm_eq_abs, hsign_abs, one_mul]
    exact norm_modeScale_smul_axisMode_le hd hs hB hq1

private def bestOpMultiplier {d : ℕ} (hd : 0 < d) (b : Bool) (m : Fin d → ℤ) : ℂ :=
  if m = 0 then 0 else if m = axisMode hd 1 ∨ m = -axisMode hd 1 then (boolSign b : ℂ) else 1

private theorem norm_bestOpMultiplier_le {d : ℕ} (hd : 0 < d) (b : Bool) (m : Fin d → ℤ) :
    ‖bestOpMultiplier hd b m‖ ≤ 1 := by
  unfold bestOpMultiplier; split_ifs <;> simp [Complex.norm_real, Real.norm_eq_abs, abs_boolSign]

private theorem bestOpMultiplier_axisMode_of_ge_two {d : ℕ} (hd : 0 < d) (b : Bool) {q : ℕ}
    (hq : 2 ≤ q) : bestOpMultiplier hd b (axisMode hd q) = 1 ∧
      bestOpMultiplier hd b (-axisMode hd q) = 1 := by
  have hm0 : axisMode hd q ≠ 0 := axisMode_ne_zero hd (by omega)
  have h1 : ¬ (axisMode hd q = axisMode hd 1 ∨ axisMode hd q = -axisMode hd 1) := by
    rintro (h | h) <;> have hn := congrArg maxNormInt h <;>
      simp only [maxNormInt_neg, maxNormInt_axisMode] at hn <;> omega
  have h2 : ¬ (-axisMode hd q = axisMode hd 1 ∨ -axisMode hd q = -axisMode hd 1) := by
    rintro (h | h) <;> have hn := congrArg maxNormInt h <;>
      simp only [maxNormInt_neg, maxNormInt_axisMode] at hn <;> omega
  exact ⟨by simp only [bestOpMultiplier, hm0, h1, ↓reduceIte],
    by simp only [bestOpMultiplier, neg_ne_zero.2 hm0, h2, ↓reduceIte]⟩

private theorem sInf_popRisk_le_atomMix {d s n : ℕ} (hd : 0 < d) (B : ℝ) {K : ℕ} (hK : 0 < K)
    {N : ℕ} (hN : 2 ≤ N) (b : Bool) :
    sInf (popRisk (atomMixMeasure (s := s) (n := n) hd B K N b) '' fourierOpClass d 1) ≤
      (5 / 16 : ℝ) * modeScale s B N ^ 2 := by
  let μ := atomMixMeasure (s := s) (n := n) hd B K N b
  let hbound : ∃ C : ℝ, ∀ m : Fin d → ℤ, ‖bestOpMultiplier hd b m‖ ≤ C :=
    ⟨1, norm_bestOpMultiplier_le hd b⟩
  let T_b : FourierOp d := fourierLinearOp (bestOpMultiplier hd b) hbound
  have hmem : T_b ∈ fourierOpClass d 1 :=
    mem_fourierOpClass_iff.2 ⟨bestOpMultiplier hd b, hbound, norm_bestOpMultiplier_le hd b, rfl⟩
  refine (csInf_le (bddBelow_image_popRisk μ (fourierOpClass d 1))
    (Set.mem_image_of_mem (popRisk μ) hmem)).trans_eq ?_
  dsimp only [μ, atomMixMeasure]
  rw [popRisk_def, integral_diracMix, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_unique]
  have h0 : ‖T_b (atomPair (s := s) (n := n) hd B K N b (Sum.inl ())).1.toL2 -
      realToComplexL2 (atomPair (s := s) (n := n) hd B K N b (Sum.inl ())).2.toL2‖ ^ 2 =
      modeScale s B N ^ 2 := by
    dsimp only [T_b, atomPair]; rw [residual_sq_zero_axisMode hd _ hbound (by omega)]
    simp [bestOpMultiplier]
  have htrunc : ‖T_b (atomPair (s := s) (n := n) hd B K N b (Sum.inr (Sum.inl ()))).1.toL2 -
      realToComplexL2
        (atomPair (s := s) (n := n) hd B K N b (Sum.inr (Sum.inl ()))).2.toL2‖ ^ 2 = 0 := by
    have hq2 : 2 ≤ qTrunc K N := by have := lt_qTrunc K N; omega
    obtain ⟨hb1, hb2⟩ := bestOpMultiplier_axisMode_of_ge_two hd b hq2
    dsimp only [T_b, atomPair]; rw [residual_sq_axisMode hd _ hbound (by omega), hb1, hb2]; simp
  have hj (q : {q : ℕ // q ∈ jSet n N}) :
      ‖T_b (atomPair (s := s) (n := n) hd B K N b (Sum.inr (Sum.inr q))).1.toL2 -
        realToComplexL2
          (atomPair (s := s) (n := n) hd B K N b (Sum.inr (Sum.inr q))).2.toL2‖ ^ 2 = 0 := by
    have hq1 : 1 ≤ q.1 := (Finset.mem_Icc.1 (Finset.mem_filter.1 q.2).1).1
    dsimp only [T_b, atomPair]; rw [residual_sq_axisMode hd _ hbound hq1]
    by_cases hq_eq : q.1 = 1
    · rw [hq_eq]; have hr0 : axisMode hd 1 ≠ 0 := axisMode_ne_zero hd le_rfl
      simp [bestOpMultiplier, hr0, neg_ne_zero.2 hr0]
    · obtain ⟨hb1, hb2⟩ := bestOpMultiplier_axisMode_of_ge_two hd b (q := q.1) (by omega)
      simp [hq_eq, hb1, hb2]
  simp only [h0, htrunc, hj, mul_zero, Finset.sum_const_zero, add_zero, atomWeight]
  push_cast; ring

private theorem dftModeEstimator_zero_atomMix {d s n : ℕ} (hd : 0 < d) (hs : 1 ≤ s)
    {B : ℝ} (hB : 0 < B) (K : ℕ) {N : ℕ} (hN : 2 ≤ N) (b : Bool)
    {u : Fin n → AtomIdx n N} (hu : ∃ i : Fin n, u i = Sum.inl ()) :
    let S := fun i : Fin n ↦ atomPair (s := s) hd B K N b (u i)
    ‖dftModeEstimator 1 (fun i ↦ gridValues N (S i).1.eval)
        (fun i ↦ gridValues N (S i).2.eval) 0‖ ^ 2 * modeScale s B 0 ^ 2 =
      2 * modeScale s B N ^ 2 := by
  classical
  intro S
  have hN_pos : 0 < N := by omega
  refine norm_dftModeEstimator_zero_sq hs (by omega) hB (p := fun i ↦ u i = Sum.inl ()) hu
    (fun i ↦ ?_) (fun i hi ↦ ?_)
  · rcases hcase : u i with ⟨⟩ | ⟨⟩ | ⟨q, hq⟩
    · simpa [S, hcase, atomPair, axisMode_zero] using
        gridDFT_smul_symmFourierSobolev_zero (s := s) hd hN_pos (modeScale s B 0) 0
    · have hq0 : qTrunc K N ≠ 0 := by have := lt_qTrunc K N; omega
      simpa [S, hcase, atomPair, hq0, not_dvd_qTrunc K hN] using
        gridDFT_smul_symmFourierSobolev_zero (s := s) hd hN_pos
          (modeScale s B (qTrunc K N)) (qTrunc K N)
    · have hq0 : q ≠ 0 := by
        have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hq).1).1; omega
      simpa [S, hcase, atomPair, hq0, (Finset.mem_filter.1 hq).2] using
        gridDFT_smul_symmFourierSobolev_zero (s := s) hd hN_pos (modeScale s B q) q
  · have hN0 : N ≠ 0 := by omega
    simpa [S, hi, atomPair, hN0, mul_comm] using
      gridDFT_smul_symmFourierSobolev_zero (s := s) hd hN_pos (modeScale s B N) N

private theorem one_sub_mul_le_pow {t : ℝ} (ht1 : t ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * t ≤ (1 - t) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have hmul := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - t by linarith)
    have hkt : 0 ≤ (k : ℝ) * t ^ 2 := by positivity
    linarith

private theorem two_le_norm_sub_one_add_sq (z : ℂ) : 2 ≤ ‖z - 1‖ ^ 2 + ‖z - (-1 : ℂ)‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im]
  linarith [mul_self_nonneg z.re, mul_self_nonneg z.im]

private theorem rate_comb_ge_two {s n N K : ℕ} (hn : 0 < n) (hN : 2 ≤ N) :
    let M : ℝ := ((jSet n N).card : ℝ)
    1 / (8 * (n : ℝ)) + 1 / (N : ℝ) ^ (2 * s) + 2 / ((K : ℝ) + 2) ^ (2 * s) ≤
      (35 / 6 : ℝ) * (5 / (16 * M) * (1 - 5 / (16 * M)) ^ n) +
        (35 / 6 : ℝ) * ((5 / 8 : ℝ) * (1 - (11 / 16 : ℝ) ^ n)) * (1 / (N : ℝ) ^ (2 * s)) +
        (35 / 6 : ℝ) * (3 / 8 : ℝ) * (1 / ((K : ℝ) + 2) ^ (2 * s)) := by
  intro M
  have hM_ge_n : (n : ℝ) ≤ M := Nat.cast_le.2 (le_card_jSet hN)
  have hM_le_2n : M ≤ 2 * (n : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).2 (card_jSet_le n N); push_cast at h; exact h
  have hn1_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
  have hM_ge1 : (1 : ℝ) ≤ M := by linarith
  have hM_pos : 0 < M := by linarith
  have ht1 : 5 / (16 * M) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hbern : 11 / 16 ≤ (1 - 5 / (16 * M)) ^ n := by
    have hb := one_sub_mul_le_pow ht1 n
    have hsub : (n : ℝ) * (5 / (16 * M)) ≤ 5 / 16 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hMinv : 5 / (32 * (n : ℝ)) ≤ 5 / (16 * M) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hstat : 1 / (8 * (n : ℝ)) ≤ (35 / 6 : ℝ) * (5 / (16 * M) * (1 - 5 / (16 * M)) ^ n) := by
    have h1 : 1 / (8 * (n : ℝ)) ≤ (35 / 6 : ℝ) * (5 / (32 * (n : ℝ)) * (11 / 16)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      rw [show (35 / 6 : ℝ) * (5 / (32 * (n : ℝ)) * (11 / 16)) =
          1925 / 3072 / (n : ℝ) by ring,
        show 1 / (8 * (n : ℝ)) = (1 / 8 : ℝ) / (n : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hn_pos.le
    exact h1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hMinv hbern (by norm_num) (by positivity)) (by norm_num))
  have hpow_le : (11 / 16 : ℝ) ^ n ≤ 11 / 16 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans_eq (pow_one _)
  have hdisc : 1 / (N : ℝ) ^ (2 * s) ≤
      (35 / 6 : ℝ) * ((5 / 8 : ℝ) * (1 - (11 / 16 : ℝ) ^ n)) * (1 / (N : ℝ) ^ (2 * s)) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have htrunc : 2 / ((K : ℝ) + 2) ^ (2 * s) ≤
      (35 / 6 : ℝ) * (3 / 8 : ℝ) * (1 / ((K : ℝ) + 2) ^ (2 * s)) := by
    rw [show (35 / 6 : ℝ) * (3 / 8 : ℝ) * (1 / ((K : ℝ) + 2) ^ (2 * s)) =
      (35 / 16 : ℝ) / ((K : ℝ) + 2) ^ (2 * s) by ring]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  linarith

private def sampleGap {d s n : ℕ} (hd : 0 < d) (B : ℝ) (K N : ℕ) (b : Bool)
    (u : Fin n → AtomIdx n N) : ℝ :=
  popRisk (atomMixMeasure (s := s) (n := n) hd B K N b)
      (dftLeastSquaresEstimator K N 1 (fun i ↦ atomPair (s := s) hd B K N b (u i))) -
    sInf (popRisk (atomMixMeasure (s := s) (n := n) hd B K N b) '' fourierOpClass d 1)

private theorem sampleGap_avg_ge {d s n N K : ℕ} {B : ℝ}
    (hd : 0 < d) (hs : 1 ≤ s) (hn : 0 < n) (hN : 2 ≤ N) (hK : 0 < K) (hB : 0 < B)
    (u : Fin n → AtomIdx n N) :
    let M : ℝ := ((jSet n N).card : ℝ)
    let a₁ : AtomIdx n N := Sum.inr (Sum.inr ⟨1, one_mem_jSet hn hN⟩)
    (if ∀ i : Fin n, u i ≠ a₁ then 5 / (16 * M) * modeScale s B 1 ^ 2 else 0) +
      (if ∃ i : Fin n, u i = Sum.inl () then (5 / 8 : ℝ) * modeScale s B N ^ 2 else 0) +
      (3 / 8 : ℝ) * modeScale s B (K + 2) ^ 2 ≤
      (sampleGap (s := s) hd B K N true u + sampleGap (s := s) hd B K N false u) / 2 := by
  classical
  intro M a₁
  let wA := atomWeight n N
  let S_of (b : Bool) : Fin n → SobolevTorus d s × SobolevTorus d s :=
    fun i ↦ atomPair (s := s) hd B K N b (u i)
  let lamHat (b : Bool) : (Fin d → ℤ) → ℂ :=
    dftModeEstimator 1 (fun i ↦ gridValues N (S_of b i).1.eval)
      (fun i ↦ gridValues N (S_of b i).2.eval)
  let r : Fin d → ℤ := axisMode hd 1
  let q₁ : {q : ℕ // q ∈ jSet n N} := ⟨1, one_mem_jSet hn hN⟩
  have hsample_lb (b : Bool) :
      5 / (16 * M) * modeScale s B 1 ^ 2 * ((‖lamHat b r - (boolSign b : ℂ)‖ ^ 2 +
          ‖lamHat b (-r) - (boolSign b : ℂ)‖ ^ 2) / 2) +
        (if ∃ i : Fin n, u i = Sum.inl () then (5 / 8 : ℝ) * modeScale s B N ^ 2 else 0) +
        (3 / 8 : ℝ) * modeScale s B (K + 2) ^ 2 ≤ sampleGap (s := s) hd B K N b u := by
    have hinf := sInf_popRisk_le_atomMix (s := s) (n := n) hd B hK hN b
    dsimp only [sampleGap, atomMixMeasure]
    rw [popRisk_def, integral_diracMix, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_unique, dftLeastSquaresEstimator_def]
    change _ ≤ (wA (Sum.inl ()) : ℝ) *
        ‖truncatedFourierOp K (lamHat b)
            (atomPair (s := s) (n := n) hd B K N b (Sum.inl ())).1.toL2 -
          realToComplexL2 (atomPair (s := s) (n := n) hd B K N b (Sum.inl ())).2.toL2‖ ^ 2 +
      ((wA (Sum.inr (Sum.inl ())) : ℝ) *
        ‖truncatedFourierOp K (lamHat b)
            (atomPair (s := s) (n := n) hd B K N b (Sum.inr (Sum.inl ()))).1.toL2 -
          realToComplexL2
            (atomPair (s := s) (n := n) hd B K N b (Sum.inr (Sum.inl ()))).2.toL2‖ ^ 2 +
      ∑ q : {q : ℕ // q ∈ jSet n N}, (wA (Sum.inr (Sum.inr q)) : ℝ) *
        ‖truncatedFourierOp K (lamHat b)
            (atomPair (s := s) (n := n) hd B K N b (Sum.inr (Sum.inr q))).1.toL2 -
          realToComplexL2
            (atomPair (s := s) (n := n) hd B K N b (Sum.inr (Sum.inr q))).2.toL2‖ ^ 2) -
      sInf (popRisk (atomMixMeasure (s := s) (n := n) hd B K N b) '' fourierOpClass d 1)
    have hrmem : r ∈ modesLe d K := by simp only [r, mem_modesLe_iff, maxNormInt_axisMode]; omega
    have hnegrmem : -r ∈ modesLe d K := by
      simp only [r, mem_modesLe_iff, maxNormInt_neg, maxNormInt_axisMode]; omega
    have htrunc_not : axisMode hd (qTrunc K N) ∉ modesLe d K ∧
        -axisMode hd (qTrunc K N) ∉ modesLe d K := by
      have := lt_qTrunc K N; constructor <;> simp [mem_modesLe_iff] <;> omega
    have h_inl : ‖truncatedFourierOp K (lamHat b)
          (atomPair (s := s) (n := n) hd B K N b (Sum.inl ())).1.toL2 -
        realToComplexL2 (atomPair (s := s) (n := n) hd B K N b (Sum.inl ())).2.toL2‖ ^ 2 =
        ‖lamHat b 0‖ ^ 2 * modeScale s B 0 ^ 2 + modeScale s B N ^ 2 := by
      dsimp only [atomPair]; exact residual_sq_truncated_zero_axisMode hd K (lamHat b) (by omega)
        (modeScale s B 0) (modeScale s B N)
    have h_inl_scaled : (if ∃ i : Fin n, u i = Sum.inl () then
          (5 / 8 : ℝ) * modeScale s B N ^ 2 else 0) + (5 / 16 : ℝ) * modeScale s B N ^ 2 ≤
        (wA (Sum.inl ()) : ℝ) * (‖lamHat b 0‖ ^ 2 * modeScale s B 0 ^ 2 + modeScale s B N ^ 2) := by
      rw [show (wA (Sum.inl ()) : ℝ) = 5 / 16 by simp [wA, atomWeight]]
      by_cases hex : ∃ i : Fin n, u i = Sum.inl ()
      · simp only [hex, ↓reduceIte]
        linarith [dftModeEstimator_zero_atomMix (s := s) hd hs hB K hN b hex]
      · simp only [hex, ↓reduceIte]; nlinarith [sq_nonneg ‖lamHat b 0‖, sq_nonneg (modeScale s B 0)]
    have h_trunc : (3 / 8 : ℝ) * modeScale s B (K + 2) ^ 2 ≤
        (wA (Sum.inr (Sum.inl ())) : ℝ) *
          ‖truncatedFourierOp K (lamHat b)
              (atomPair (s := s) (n := n) hd B K N b (Sum.inr (Sum.inl ()))).1.toL2 -
            realToComplexL2
              (atomPair (s := s) (n := n) hd B K N b (Sum.inr (Sum.inl ()))).2.toL2‖ ^ 2 := by
      have hq1 : 1 ≤ qTrunc K N := by have := lt_qTrunc K N; omega
      dsimp only [atomPair, wA, atomWeight]; rw [residual_sq_truncated_axisMode hd K (lamHat b) hq1]
      simp only [htrunc_not.1, htrunc_not.2, ↓reduceIte, zero_mul, zero_sub, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hanti := modeScale_anti (s := s) hB.le hq1 (qTrunc_le K N)
      have hnn := modeScale_nonneg (s := s) hB.le (K + 2)
      push_cast; nlinarith
    have h_j : 5 / (16 * M) * modeScale s B 1 ^ 2 * ((‖lamHat b r - (boolSign b : ℂ)‖ ^ 2 +
          ‖lamHat b (-r) - (boolSign b : ℂ)‖ ^ 2) / 2) ≤
        ∑ q : {q : ℕ // q ∈ jSet n N}, (wA (Sum.inr (Sum.inr q)) : ℝ) *
          ‖truncatedFourierOp K (lamHat b)
              (atomPair (s := s) (n := n) hd B K N b (Sum.inr (Sum.inr q))).1.toL2 -
            realToComplexL2
              (atomPair (s := s) (n := n) hd B K N b (Sum.inr (Sum.inr q))).2.toL2‖ ^ 2 := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun q : {q : ℕ // q ∈ jSet n N} ↦
        (wA (Sum.inr (Sum.inr q)) : ℝ) *
          ‖truncatedFourierOp K (lamHat b)
              (atomPair (s := s) (n := n) hd B K N b (Sum.inr (Sum.inr q))).1.toL2 -
            realToComplexL2
              (atomPair (s := s) (n := n) hd B K N b (Sum.inr (Sum.inr q))).2.toL2‖ ^ 2)
        (fun _ _ ↦ mul_nonneg (wA _).coe_nonneg (sq_nonneg _)) (Finset.mem_univ q₁))
      dsimp only [wA, atomWeight, atomPair, q₁]
      rw [residual_sq_truncated_axisMode hd K (lamHat b) le_rfl]
      simp only [↓reduceIte, r, hrmem, hnegrmem]
      have hfac (z : ℂ) : ‖z * (modeScale s B 1 : ℂ) -
          ((boolSign b * modeScale s B 1 : ℝ) : ℂ)‖ ^ 2 =
          ‖z - (boolSign b : ℂ)‖ ^ 2 * modeScale s B 1 ^ 2 := by
        rw [show z * (modeScale s B 1 : ℂ) - ((boolSign b * modeScale s B 1 : ℝ) : ℂ) =
          (z - (boolSign b : ℂ)) * (modeScale s B 1 : ℂ) by push_cast; ring,
          norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hfac, hfac]; push_cast; exact le_of_eq (by ring)
    rw [h_inl]; linarith
  have ht := hsample_lb true; have hf := hsample_lb false
  have hstat_avg : (if ∀ i : Fin n, u i ≠ a₁ then 5 / (16 * M) * modeScale s B 1 ^ 2 else 0) ≤
      (5 / (16 * M) * modeScale s B 1 ^ 2 * ((‖lamHat true r - (boolSign true : ℂ)‖ ^ 2 +
            ‖lamHat true (-r) - (boolSign true : ℂ)‖ ^ 2) / 2) +
        5 / (16 * M) * modeScale s B 1 ^ 2 * ((‖lamHat false r - (boolSign false : ℂ)‖ ^ 2 +
            ‖lamHat false (-r) - (boolSign false : ℂ)‖ ^ 2) / 2)) / 2 := by
    split_ifs with hall
    · have hS_eq : S_of true = S_of false := by
        ext i : 1; rcases hcase : u i with ⟨⟩ | ⟨⟩ | ⟨q, hq⟩
        · simp [S_of, hcase, atomPair]
        · simp [S_of, hcase, atomPair]
        · have hq_ne1 : q ≠ 1 := by rintro rfl; exact hall i hcase
          simp [S_of, hcase, atomPair, hq_ne1]
      have hlam_eq : lamHat false = lamHat true := by simp [lamHat, hS_eq]
      rw [hlam_eq, show (boolSign true : ℂ) = 1 by simp [boolSign],
        show (boolSign false : ℂ) = -1 by simp [boolSign]]
      have hp1 := two_le_norm_sub_one_add_sq (lamHat true r)
      have hp2 := two_le_norm_sub_one_add_sq (lamHat true (-r))
      have hM_nn : 0 ≤ M := Nat.cast_nonneg _
      have hfac_nn : 0 ≤ 5 / (16 * M) * modeScale s B 1 ^ 2 := by positivity
      nlinarith
    · have hM_nn : 0 ≤ M := Nat.cast_nonneg _; positivity
  linarith

private theorem excessRisk_lowerBound_grid_ge_two {d s n N K : ℕ} {B : ℝ}
    (hd : 0 < d) (hs : 1 ≤ s) (hn : 0 < n) (hN : 2 ≤ N) (hK : 0 < K) (hB : 0 < B) :
    ∃ μ : Measure (SobolevTorus d s × SobolevTorus d s),
      IsProbabilityMeasure μ ∧ (∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) ∧
      B ^ 2 / (3 * ((s : ℝ) + 1) * (2 * Real.pi) ^ (2 * s)) *
          (1 / (8 * (n : ℝ)) + 1 / (N : ℝ) ^ (2 * s) + 2 / ((K : ℝ) + 2) ^ (2 * s)) ≤
        excessRisk n K N 1 μ := by
  classical
  let wA := atomWeight n N
  have hwA : (∑ a : AtomIdx n N, (wA a : ℝ)) = 1 := sum_atomWeight hn hN
  let μF (b : Bool) := atomMixMeasure (s := s) (n := n) hd B K N b
  let a₁ : AtomIdx n N := Sum.inr (Sum.inr ⟨1, one_mem_jSet hn hN⟩)
  let M : ℝ := ((jSet n N).card : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.2 (lt_of_lt_of_le hn (le_card_jSet hN))
  have hexcess_avg :
      5 / (16 * M) * (1 - 5 / (16 * M)) ^ n * modeScale s B 1 ^ 2 +
        (5 / 8 : ℝ) * (1 - (11 / 16 : ℝ) ^ n) * modeScale s B N ^ 2 +
        (3 / 8 : ℝ) * modeScale s B (K + 2) ^ 2 ≤
      (excessRisk n K N 1 (μF true) + excessRisk n K N 1 (μF false)) / 2 := by
    rw [excessRisk_def, excessRisk_def]; dsimp only [μF, atomMixMeasure]
    rw [integral_pi_diracMix hwA, integral_pi_diracMix hwA]
    change _ ≤ ((∑ u, (∏ i, (wA (u i) : ℝ)) * sampleGap (s := s) hd B K N true u) +
      ∑ u, (∏ i, (wA (u i) : ℝ)) * sampleGap (s := s) hd B K N false u) / 2
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_congr rfl fun u _ ↦ show
      ((∏ i, (wA (u i) : ℝ)) * sampleGap (s := s) hd B K N true u +
        (∏ i, (wA (u i) : ℝ)) * sampleGap (s := s) hd B K N false u) / 2 =
      (∏ i, (wA (u i) : ℝ)) *
        ((sampleGap (s := s) hd B K N true u + sampleGap (s := s) hd B K N false u) / 2) by ring]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
      (sampleGap_avg_ge hd hs hn hN hK hB u) (Finset.prod_nonneg fun i _ ↦ (wA (u i)).coe_nonneg))
    have h1 := sum_prod_weight_avoid (n := n) hwA a₁
    have h2 := sum_prod_weight_avoid (n := n) hwA (Sum.inl () : AtomIdx n N)
    have htot := sum_prod_weight_eq_one (n := n) hwA
    have hw_a1 : (wA a₁ : ℝ) = 5 / (16 * M) := by simp [wA, a₁, atomWeight, M]
    have hw_inl : (wA (Sum.inl ()) : ℝ) = 5 / 16 := by simp [wA, atomWeight]
    have hexists_sum : (∑ u : Fin n → AtomIdx n N,
          if ∃ i : Fin n, u i = Sum.inl () then (∏ i : Fin n, (wA (u i) : ℝ)) else 0) =
        1 - (11 / 16 : ℝ) ^ n := by
      have hpart : (∑ u : Fin n → AtomIdx n N, ∏ i : Fin n, (wA (u i) : ℝ)) =
          (∑ u : Fin n → AtomIdx n N,
            if ∀ i : Fin n, u i ≠ Sum.inl () then (∏ i : Fin n, (wA (u i) : ℝ)) else 0) +
          (∑ u : Fin n → AtomIdx n N,
            if ∃ i : Fin n, u i = Sum.inl () then (∏ i : Fin n, (wA (u i) : ℝ)) else 0) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hall : ∀ i : Fin n, u i ≠ Sum.inl ()
        · simp [hall]
        · have hex : ∃ i : Fin n, u i = Sum.inl () := by push Not at hall; exact hall
          simp [hall, hex]
      rw [htot, h2, hw_inl, show (1 - (5 / 16 : ℝ)) = 11 / 16 by norm_num] at hpart; linarith
    simp_rw [mul_add]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hs1 : (∑ u : Fin n → AtomIdx n N, (∏ i : Fin n, (wA (u i) : ℝ)) *
          (if ∀ i : Fin n, u i ≠ a₁ then 5 / (16 * M) * modeScale s B 1 ^ 2 else 0)) =
        5 / (16 * M) * (1 - 5 / (16 * M)) ^ n * modeScale s B 1 ^ 2 := by
      rw [show (∑ u : Fin n → AtomIdx n N, (∏ i : Fin n, (wA (u i) : ℝ)) *
            (if ∀ i : Fin n, u i ≠ a₁ then 5 / (16 * M) * modeScale s B 1 ^ 2 else 0)) =
          (∑ u : Fin n → AtomIdx n N,
            if ∀ i : Fin n, u i ≠ a₁ then (∏ i : Fin n, (wA (u i) : ℝ)) else 0) *
            (5 / (16 * M) * modeScale s B 1 ^ 2) by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring,
        h1, hw_a1]; ring
    have hs2 : (∑ u : Fin n → AtomIdx n N, (∏ i : Fin n, (wA (u i) : ℝ)) *
          (if ∃ i : Fin n, u i = Sum.inl () then (5 / 8 : ℝ) * modeScale s B N ^ 2 else 0)) =
        (5 / 8 : ℝ) * (1 - (11 / 16 : ℝ) ^ n) * modeScale s B N ^ 2 := by
      rw [show (∑ u : Fin n → AtomIdx n N, (∏ i : Fin n, (wA (u i) : ℝ)) *
            (if ∃ i : Fin n, u i = Sum.inl () then (5 / 8 : ℝ) * modeScale s B N ^ 2 else 0)) =
          (∑ u : Fin n → AtomIdx n N,
            if ∃ i : Fin n, u i = Sum.inl () then (∏ i : Fin n, (wA (u i) : ℝ)) else 0) *
            ((5 / 8 : ℝ) * modeScale s B N ^ 2) by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring,
        hexists_sum]; ring
    have hs3 : (∑ u : Fin n → AtomIdx n N, (∏ i : Fin n, (wA (u i) : ℝ)) *
          ((3 / 8 : ℝ) * modeScale s B (K + 2) ^ 2)) =
        (3 / 8 : ℝ) * modeScale s B (K + 2) ^ 2 := by rw [← Finset.sum_mul, htot, one_mul]
    rw [hs1, hs2, hs3]
  let P : ℝ := B ^ 2 / (3 * ((s : ℝ) + 1) * (2 * Real.pi) ^ (2 * s))
  have hP_nn : 0 ≤ P := by positivity
  have hγ1 : modeScale s B 1 ^ 2 = (35 / 6 : ℝ) * P := by
    simpa [P] using modeScale_sq_eq s B (q := 1) le_rfl
  have hγN : modeScale s B N ^ 2 = (35 / 6 : ℝ) * P * (1 / (N : ℝ) ^ (2 * s)) :=
    modeScale_sq_eq s B (q := N) (by omega)
  have hγK : modeScale s B (K + 2) ^ 2 = (35 / 6 : ℝ) * P * (1 / ((K : ℝ) + 2) ^ (2 * s)) := by
    simpa [P, Nat.cast_add, Nat.cast_ofNat] using modeScale_sq_eq s B (q := K + 2) (by omega)
  have halg : 5 / (16 * M) * (1 - 5 / (16 * M)) ^ n * modeScale s B 1 ^ 2 +
      (5 / 8 : ℝ) * (1 - (11 / 16 : ℝ) ^ n) * modeScale s B N ^ 2 +
      (3 / 8 : ℝ) * modeScale s B (K + 2) ^ 2 =
      P * ((35 / 6 : ℝ) * (5 / (16 * M) * (1 - 5 / (16 * M)) ^ n) +
        (35 / 6 : ℝ) * ((5 / 8 : ℝ) * (1 - (11 / 16 : ℝ) ^ n)) * (1 / (N : ℝ) ^ (2 * s)) +
        (35 / 6 : ℝ) * (3 / 8 : ℝ) * (1 / ((K : ℝ) + 2) ^ (2 * s))) := by
    rw [hγ1, hγN, hγK]; ring
  have htarget_le_avg :
      P * (1 / (8 * (n : ℝ)) + 1 / (N : ℝ) ^ (2 * s) + 2 / ((K : ℝ) + 2) ^ (2 * s)) ≤
      (excessRisk n K N 1 (μF true) + excessRisk n K N 1 (μF false)) / 2 :=
    (mul_le_mul_of_nonneg_left (rate_comb_ge_two (K := K) hn hN) hP_nn).trans
      (halg.symm.le.trans hexcess_avg)
  have ⟨b, hb⟩ : ∃ b : Bool,
      P * (1 / (8 * (n : ℝ)) + 1 / (N : ℝ) ^ (2 * s) + 2 / ((K : ℝ) + 2) ^ (2 * s)) ≤
        excessRisk n K N 1 (μF b) := by
    by_contra hnone; push Not at hnone; linarith [hnone true, hnone false]
  exact ⟨μF b, isProbabilityMeasure_diracMix hwA _,
    ae_diracMix wA _ (norm_atomPair_le hd hs hB.le K hN b), hb⟩

/-- **Repaired Excess Risk Lower Bound** (`\label{thm:lowerbounds}`, `main.tex:423-426`,
`1087-1194`): for any $d, s, n, N, K \in \mathbb{N}$ with $0 < d$, $d / 2 < s$, $0 < n$, $0 < N$,
$0 < K$, and any Sobolev norm bound $B > 0$, there exists a Borel probability measure $\mu$ on
$\mathcal{H}^s(\mathbb{T}^d, \mathbb{R}) \times \mathcal{H}^s(\mathbb{T}^d, \mathbb{R})$ supported
on $\{ (v, w) : \|v\|_{\mathcal{H}^s} \le B \wedge \|w\|_{\mathcal{H}^s} \le B \}$ such that the
constrained empirical DFT least-squares estimator $\widehat{T}_K^N$ ($C = 1$) satisfies
$\mathcal{E}_n(\widehat{T}_K^N, \mathcal{T}, \mu) \ge \frac{B^2}{3(s + 1)(2\pi)^{2s}}
\left(\frac{1}{8n} + \frac{1}{N^{2s}} + \frac{2}{(K + 2)^{2s}}\right)$. -/
theorem theorem2_excessRisk_lowerBound_repaired {d s n N K : ℕ} {B : ℝ}
    (hd : 0 < d) (hs : (d : ℝ) / 2 < (s : ℝ)) (hn : 0 < n) (hN : 0 < N) (hK : 0 < K)
    (hB : 0 < B) :
    ∃ μ : Measure (SobolevTorus d s × SobolevTorus d s),
      IsProbabilityMeasure μ ∧
      (∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) ∧
      B ^ 2 / (3 * ((s : ℝ) + 1) * (2 * Real.pi) ^ (2 * s)) *
          (1 / (8 * (n : ℝ)) + 1 / (N : ℝ) ^ (2 * s) + 2 / ((K : ℝ) + 2) ^ (2 * s)) ≤
        excessRisk n K N 1 μ := by
  have hs1 : 1 ≤ s := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
    exact Nat.succ_le_of_lt ((Nat.cast_pos (α := ℝ)).1 (by linarith))
  by_cases hN2 : 2 ≤ N
  · exact excessRisk_lowerBound_grid_ge_two hd hs1 hn hN2 hK hB
  · obtain rfl : N = 1 := by omega
    simpa using excessRisk_lowerBound_grid_one (K := K) hd hs1 hn hB

/-- Existential-$B$ formulation of the excess risk lower bound matching the quantifier shape of
`main.tex:423-426`. -/
theorem theorem2_excessRisk_lowerBound_existsB {d s n N K : ℕ}
    (hd : 0 < d) (hs : (d : ℝ) / 2 < (s : ℝ)) (hn : 0 < n) (hN : 0 < N) (hK : 0 < K) :
    ∃ μ : Measure (SobolevTorus d s × SobolevTorus d s),
      IsProbabilityMeasure μ ∧
      ∃ B : ℝ, 0 < B ∧
        (∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) ∧
        B ^ 2 / (3 * ((s : ℝ) + 1) * (2 * Real.pi) ^ (2 * s)) *
            (1 / (8 * (n : ℝ)) + 1 / (N : ℝ) ^ (2 * s) + 2 / ((K : ℝ) + 2) ^ (2 * s)) ≤
          excessRisk n K N 1 μ := by
  obtain ⟨μ, hprob, hae, hlb⟩ :=
    theorem2_excessRisk_lowerBound_repaired hd hs hn hN hK zero_lt_one
  exact ⟨μ, hprob, 1, zero_lt_one, hae, hlb⟩

end Papers.arxiv_2408_09004
