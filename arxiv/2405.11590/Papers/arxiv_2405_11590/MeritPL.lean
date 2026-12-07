module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youbang Sun, Shixiang Chen, Alfredo Garcia,
   Shahin Shahrampour, "Retraction-Free Decentralized Non-convex Optimization with Orthogonal
   Constraints", arXiv:2405.11590 (v2), https://arxiv.org/abs/2405.11590. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11590.SafetyAndStability

import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Merit Function PL Domination, Polar Descent, and Quadratic Growth (`arXiv:2405.11590v2`)

This module proves the local Polyak-Łojasiewicz pseudo-gradient domination bound
(`lem:pseudo-grad-dominate`), Stiefel local-minimizer stationarity and landing-field Lipschitz
distance bounds, polar-projection merit gap lower bounds and the reverse descent inequality
(`lem:descent_lemma`), and the local quadratic growth inequality (`lem:KL-QG`) via Ekeland's
variational principle on the Stiefel manifold, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_11590.meritFunc_sub_le_plMeritFactor_inv_mul_landingField_sq`:
  pseudo-gradient domination $\mathcal{L}(x) - f_{\mathcal{S}}^* \le
  \frac{1}{\mu'}\|\Lambda(x)\|_{\mathrm{F}}^2$ (`lem:pseudo-grad-dominate`).
* `Papers.arxiv_2405_11590.relGrad_eq_zero_of_isLocalMinOn`,
  `Papers.arxiv_2405_11590.norm_landingField_le_combinedLip_mul_infDist`:
  first-order Stiefel stationarity and landing-field distance bound.
* `Papers.arxiv_2405_11590.meritFunc_sub_g_proj_ge`,
  `Papers.arxiv_2405_11590.g_proj_sub_fStar_ge`:
  polar-projection merit excess and tangential descent lower bounds.
* `Papers.arxiv_2405_11590.norm_landingField_sq_le_meritFunc_sub`:
  reverse descent bound $\|\Lambda(x)\|_{\mathrm{F}}^2 \le \frac{12 L'}{\rho^2}
  (\mathcal{L}(x) - f_{\mathcal{S}}^*)$ (`lem:descent_lemma`).
* `Papers.arxiv_2405_11590.meritFunc_qg_on_safetyRegion`,
  `Papers.arxiv_2405_11590.fStar_le_meritFunc_of_mem_safetyRegion`:
  local quadratic growth $\frac{\mu' \rho^2}{4}\mathrm{dist}(x, \mathcal{S})^2 \le
  \mathcal{L}(x) - f_{\mathcal{S}}^*$ and basin lower bound (`lem:KL-QG`).

## Source correspondence

* Pseudo-gradient domination (`appendix.tex:120-134`):
  `meritFunc_sub_le_plMeritFactor_inv_mul_landingField_sq`.
* Reverse descent inequality (`appendix.tex:235-239`):
  `meritFunc_sub_g_proj_ge`, `g_proj_sub_fStar_ge`, `norm_landingField_sq_le_meritFunc_sub`.
* Local quadratic growth (`root.tex:616-623`):
  `meritFunc_qg_on_safetyRegion`, `fStar_le_meritFunc_of_mem_safetyRegion`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_11590

open Filter Matrix Metric Set Topology
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Local Inner-Product, Metric-Thickening, and Polar-Retraction Helpers -/

private lemma frob_inner_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma frob_inner_smul_left {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) : ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  simpa using Matrix.frobenius_inner_smul_left c A B

private lemma frob_inner_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) : ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frob_inner_smul_left, real_inner_comm]

private lemma frob_inner_mul_left {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) (C : Matrix l n ℝ) :
    ⟪A * B, C⟫_ℝ = ⟪B, Aᵀ * C⟫_ℝ := by
  rw [frob_inner_eq_trace, frob_inner_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc]

private lemma frob_inner_mul_right {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) (C : Matrix l n ℝ) :
    ⟪A * B, C⟫_ℝ = ⟪A, C * Bᵀ⟫_ℝ := by
  rw [frob_inner_eq_trace, frob_inner_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc,
    Matrix.trace_mul_comm Bᵀ (Aᵀ * C), Matrix.mul_assoc]

private lemma frob_inner_symPart_of_isSymm {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    {S : Matrix n n ℝ} (hS : S.IsSymm) : ⟪A.symPart, S⟫_ℝ = ⟪A, S⟫_ℝ := by
  conv_rhs => rw [← Matrix.symPart_add_skewPart A]
  have hzero : ⟪A.skewPart, S⟫_ℝ = 0 := by
    rw [← (Matrix.symPart_eq_self_iff S).mpr hS, real_inner_comm]
    exact Matrix.frobenius_inner_symPart_skewPart S A
  rw [inner_add_left, hzero, add_zero]

private lemma abs_entry_le_frob_norm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ ‖A‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  have hsq : ∀ a b, A a b * A a b = (A a b) ^ 2 := fun a b ↦ (sq (A a b)).symm
  simp_rw [hsq]
  exact (Finset.single_le_sum (fun b _ ↦ sq_nonneg (A i b)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg (A a b))
      (Finset.mem_univ i))

private lemma frob_norm_transpose_mul_self_le {l m : Type*} [Fintype l] [Fintype m]
    (A : Matrix l m ℝ) : ‖Aᵀ * A‖ ≤ ‖A‖ ^ 2 := by
  classical
  calc ‖Aᵀ * A‖ ≤ Matrix.spectralNorm Aᵀ * ‖A‖ :=
        Matrix.frobenius_norm_mul_le_spectralNorm_mul Aᵀ A
    _ ≤ ‖Aᵀ‖ * ‖A‖ := mul_le_mul_of_nonneg_right (Matrix.spectralNorm_le_frobenius_norm Aᵀ)
        (norm_nonneg A)
    _ = ‖A‖ ^ 2 := by rw [Matrix.frobenius_norm_transpose, sq]

private lemma frobenius_norm_sq_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) :
    ‖Matrix.diagonal d‖ ^ 2 = ∑ k : n, d k ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frob_inner_eq_trace, Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  exact Finset.sum_congr rfl fun k _ ↦ (sq (d k)).symm

private lemma norm_sub_sq_le_two_mul_sq_add {E : Type*} [SeminormedAddCommGroup E]
    (a b : E) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma infDist_le_of_mem_cthickening {α : Type*} [PseudoMetricSpace α]
    {s : Set α} (_hs : s.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ) {x : α}
    (hx : x ∈ Metric.cthickening δ s) : Metric.infDist x s ≤ δ := by
  rw [Metric.mem_cthickening_iff] at hx
  rw [Metric.infDist]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq (ENNReal.toReal_ofReal hδ)

private lemma mem_cthickening_of_infDist_le {α : Type*} [PseudoMetricSpace α]
    {s : Set α} (hs : s.Nonempty) {δ : ℝ} {x : α}
    (hx : Metric.infDist x s ≤ δ) : x ∈ Metric.cthickening δ s := by
  rw [Metric.mem_cthickening_iff, ← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hs)]
  exact ENNReal.ofReal_le_ofReal hx

private lemma norm_sub_projStiefel_le_infDist {d r : ℕ} {ε : ℝ} (hε1 : ε < 1)
    {S : Set (Matrix (Fin d) (Fin r) ℝ)} (hS_ne : S.Nonempty)
    (hS_sub : S ⊆ Matrix.stiefelMatrixSet (Fin d) (Fin r))
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) :
    ‖x - projStiefel x‖ ≤ Metric.infDist x S := by
  refine (Metric.le_infDist hS_ne).mpr fun y hy ↦ ?_
  rw [dist_eq_norm]
  exact norm_sub_projStiefel_le_of_mem_stiefel hε1 hx (hS_sub hy)

private lemma infDist_projStiefel_le_two_mul {d r : ℕ} {ε δ : ℝ} (hε1 : ε < 1) (hδ0 : 0 ≤ δ)
    {S : Set (Matrix (Fin d) (Fin r) ℝ)} (hS_ne : S.Nonempty)
    (hS_sub : S ⊆ Matrix.stiefelMatrixSet (Fin d) (Fin r))
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε)
    (hct : x ∈ Metric.cthickening δ S) :
    Metric.infDist (projStiefel x) S ≤ 2 * δ := by
  have hinf : Metric.infDist x S ≤ δ := infDist_le_of_mem_cthickening hS_ne hδ0 hct
  have hdist : dist (projStiefel x) x ≤ Metric.infDist x S := by
    rw [dist_comm, dist_eq_norm]
    exact norm_sub_projStiefel_le_infDist hε1 hS_ne hS_sub hx
  linarith [Metric.infDist_le_infDist_add_dist (x := projStiefel x) (y := x) (s := S)]

private lemma infDist_projStiefel_le_sqrt_two_mul {d r : ℕ} {ε : ℝ} (hε : ε ≤ 3 / 4)
    {S : Set (Matrix (Fin d) (Fin r) ℝ)} (hS_ne : S.Nonempty)
    (hS_sub : S ⊆ Matrix.stiefelMatrixSet (Fin d) (Fin r))
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) :
    Metric.infDist (projStiefel x) S ≤ Real.sqrt 2 * Metric.infDist x S := by
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  rw [← div_le_iff₀' hsq2]
  refine (Metric.le_infDist hS_ne).mpr fun s hs ↦ ?_
  rw [div_le_iff₀' hsq2, dist_eq_norm]
  calc Metric.infDist (projStiefel x) S
      ≤ dist (projStiefel x) s := Metric.infDist_le_dist_of_mem hs
    _ = ‖projStiefel x - s‖ := dist_eq_norm _ _
    _ ≤ Real.sqrt 2 * ‖x - s‖ := norm_projStiefel_sub_le_sqrt_two hε hx (hS_sub hs)

private lemma inner_gradient_relGrad_ge_norm_sq {d r : ℕ}
    (g : Matrix (Fin d) (Fin r) ℝ → ℝ) {s : Matrix (Fin d) (Fin r) ℝ}
    (hs : s ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)) :
    ‖relGrad g s‖ ^ 2 ≤ ⟪gradient g s, relGrad g s⟫_ℝ := by
  have hs_orth : s.IsOrthonormalCols := Matrix.mem_stiefelMatrixSet_iff.mp hs
  set K : Matrix (Fin d) (Fin d) ℝ := (gradient g s * sᵀ).skewPart
  have hinner : ⟪gradient g s, relGrad g s⟫_ℝ = ‖K‖ ^ 2 := by
    rw [relGrad_def, real_inner_comm, frob_inner_mul_right]
    have hsym_skew : (gradient g s * sᵀ).symPart + K = gradient g s * sᵀ :=
      Matrix.symPart_add_skewPart _
    have hzero : ⟪K, (gradient g s * sᵀ).symPart⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Matrix.frobenius_inner_symPart_skewPart _ _
    calc ⟪(gradient g s * sᵀ).skewPart, gradient g s * sᵀ⟫_ℝ
        = ⟪K, (gradient g s * sᵀ).symPart + K⟫_ℝ := congrArg (⟪K, ·⟫_ℝ) hsym_skew.symm
      _ = ⟪K, (gradient g s * sᵀ).symPart⟫_ℝ + ⟪K, K⟫_ℝ := inner_add_right _ _ _
      _ = ‖K‖ ^ 2 := by rw [hzero, zero_add, real_inner_self_eq_norm_sq]
  have hnorm : ‖relGrad g s‖ ≤ ‖K‖ := by
    rw [relGrad_def]
    calc ‖K * s‖ ≤ ‖K‖ * Matrix.spectralNorm s :=
          Matrix.frobenius_norm_mul_le_mul_spectralNorm K s
      _ ≤ ‖K‖ * 1 := mul_le_mul_of_nonneg_left hs_orth.spectralNorm_le_one (norm_nonneg K)
      _ = ‖K‖ := mul_one _
  rw [hinner]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

private lemma gram_sub_one_sub_smul_relGrad {d r : ℕ} (g : Matrix (Fin d) (Fin r) ℝ → ℝ)
    {s : Matrix (Fin d) (Fin r) ℝ} (hs : s ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)) (t : ℝ) :
    (s - t • relGrad g s)ᵀ * (s - t • relGrad g s) - 1 =
      (t ^ 2) • ((relGrad g s)ᵀ * relGrad g s) := by
  have hs_orth : sᵀ * s = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hs)
  have horth : sᵀ * relGrad g s + (relGrad g s)ᵀ * s = 0 := by
    rw [relGrad_def]
    set K := (gradient g s * sᵀ).skewPart
    have hK : Kᵀ = -K := Matrix.transpose_skewPart _
    rw [Matrix.transpose_mul, hK, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
      add_neg_cancel]
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    hs_orth, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  ext a b
  have h0 := congr_fun (congr_fun horth a) b
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.zero_apply, smul_eq_mul] at h0 ⊢
  rw [show t * t = t ^ 2 from (sq t).symm]
  linear_combination -t * h0

/-! ### 2. Pseudo-Gradient Domination -/

/-- Pseudo-gradient domination (`lem:pseudo-grad-dominate`, Appendix Lemma 6.8,
`appendix.tex:120-134`) on $\mathrm{St}(d,r)^\epsilon \cap \mathcal{D}(\mathcal{S}, \delta)$:
under the local Riemannian PL condition and local smoothness,
$\mathcal{L}(x) - f_{\mathcal{S}}^* \le \frac{1}{\mu'}\|\Lambda(x)\|_{\mathrm{F}}^2$. -/
theorem meritFunc_sub_le_plMeritFactor_inv_mul_landingField_sq {n d r : ℕ}
    {L G ε lam γ μ δ fStar : ℝ} {S : Set (Matrix (Fin d) (Fin r) ℝ)}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hsm : HasSmoothLocalObjectives L G ε f) (hhess : HasLocallyLipschitzHessian (globalObj f))
    (hpl : HasLocalRiemannianPL μ δ fStar S (globalObj f))
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hlam : 0 < lam) (hγ0 : 0 ≤ γ)
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε ∩ Metric.cthickening δ S) :
    meritFunc γ (globalObj f) x - fStar ≤
      (plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε)⁻¹ *
        ‖landingField lam (globalObj f) x‖ ^ 2 := by
  set g := globalObj f
  set x' := projStiefel x
  set Lp := combinedLip L γ lam ε f
  set hatL := gradLipBound L ε g
  obtain ⟨hμ, hδ0, hS, hPL⟩ := (hasLocalRiemannianPL_def μ δ fStar S g).mp hpl
  obtain ⟨hS_ne, hS_eq⟩ := (isLocalMinSetWithValue_def g S fStar).mp hS
  have hS_sub : S ⊆ Matrix.stiefelMatrixSet (Fin d) (Fin r) := fun y hy ↦ by
    rw [hS_eq] at hy; exact hy.1
  have hg_c2 : ContDiff ℝ 2 g := ((hasSmoothLocalObjectives_def L G ε f).mp hsm).2.2.2.1
  have hx_safe : x ∈ safetyRegion d r ε := hx.1
  have hx'_st : x' ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r) :=
    projStiefel_mem_stiefel_of_mem_safetyRegion hε1 hx_safe
  have hx'_safe : x' ∈ safetyRegion d r ε := stiefelMatrixSet_subset_safetyRegion hε0 hx'_st
  have hx'_ct : x' ∈ Metric.cthickening (2 * δ) S :=
    mem_cthickening_of_infDist_le hS_ne
      (infDist_projStiefel_le_two_mul hε1 hδ0.le hS_ne hS_sub hx_safe hx.2)
  have hg_pl : g x' - fStar ≤ 1 / (2 * μ) * ‖relGrad g x'‖ ^ 2 :=
    (le_abs_self _).trans (hPL x' ⟨hx'_st, hx'_ct⟩)
  have hmerit_gap : meritFunc γ g x - g x' ≤ Lp / 2 * ‖x - x'‖ ^ 2 := by
    have hsm_merit := ((isSmoothOnWith_def _ _ _).mp
      (meritFunc_isSmoothOnWith_combinedLip lam hsm hhess hε0 hε1 hγ0)).2.2.2 x' hx'_safe x
        hx_safe
    have horth := inner_gradient_meritFunc_projStiefel_eq_zero γ hg_c2 hε1 hx_safe
    rw [meritFunc_eq_on_stiefel γ g hx'_st, horth, sub_zero] at hsm_merit
    exact (le_abs_self _).trans hsm_merit
  have hrel_diff : ‖relGrad g x'‖ ^ 2 ≤
      2 * ‖relGrad g x‖ ^ 2 + 2 * ((3 + 2 * ε) * hatL) ^ 2 * ‖x - x'‖ ^ 2 := by
    have h1 := norm_sub_sq_le_two_mul_sq_add (relGrad g x) (relGrad g x - relGrad g x')
    rw [sub_sub_cancel] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_relGrad_sub_projStiefel_le hsm hε1 hx_safe) 2
    rw [mul_pow] at h2
    linarith
  have hdist_p : ‖x - x'‖ ^ 2 ≤
      (1 / (lam ^ 2 * (1 - ε) ^ 2)) * (lam ^ 2 * ‖quarticPenaltyGrad x‖ ^ 2) := by
    have h1 : (1 - ε) * ‖x - x'‖ ≤ ‖quarticPenaltyGrad x‖ := by
      rw [quarticPenaltyGrad_def]
      exact (mul_le_mul_of_nonneg_left (norm_sub_projStiefel_le_norm_gram_sub_one hε1 hx_safe)
        (by linarith)).trans (mul_frobenius_norm_ge_one_sub_of_mem_safetyRegion hε1 hx_safe _)
    have h2 := pow_le_pow_left₀ (by nlinarith [norm_nonneg (x - x')]) h1 2
    rw [mul_pow] at h2
    have h1me_pos : 0 < (1 - ε) ^ 2 := sq_pos_of_pos (by linarith)
    have hlam_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam
    have hden_pos : 0 < lam ^ 2 * (1 - ε) ^ 2 := mul_pos hlam_pos h1me_pos
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hden_pos]
    nlinarith
  have hcomb : meritFunc γ g x - fStar ≤
      (1 / μ) * ‖relGrad g x‖ ^ 2 +
        ((2 * (3 + 2 * ε) ^ 2 * hatL ^ 2 + μ * Lp) / (2 * μ * lam ^ 2 * (1 - ε) ^ 2)) *
          (lam ^ 2 * ‖quarticPenaltyGrad x‖ ^ 2) := by
    have h1 : meritFunc γ g x - fStar ≤
        (1 / μ) * ‖relGrad g x‖ ^ 2 +
          ((3 + 2 * ε) ^ 2 * hatL ^ 2 / μ + Lp / 2) * ‖x - x'‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hrel_diff (show 0 ≤ 1 / (2 * μ) by positivity)
      have hrw1 : 1 / (2 * μ) * (2 * ‖relGrad g x‖ ^ 2 +
          2 * ((3 + 2 * ε) * hatL) ^ 2 * ‖x - x'‖ ^ 2) =
          (1 / μ) * ‖relGrad g x‖ ^ 2 + (3 + 2 * ε) ^ 2 * hatL ^ 2 / μ * ‖x - x'‖ ^ 2 := by
        field_simp [hμ.ne']
      rw [hrw1] at hmul
      linarith
    have hcoeff_nn : 0 ≤ (3 + 2 * ε) ^ 2 * hatL ^ 2 / μ + Lp / 2 := by
      have hLp_pos : 0 < Lp := combinedLip_pos γ lam hsm
      positivity
    have h2 := mul_le_mul_of_nonneg_left hdist_p hcoeff_nn
    have h1me_ne : (1 - ε) ^ 2 ≠ 0 := (sq_pos_of_pos (by linarith)).ne'
    have hcoeff_eq :
        ((3 + 2 * ε) ^ 2 * hatL ^ 2 / μ + Lp / 2) * (1 / (lam ^ 2 * (1 - ε) ^ 2)) =
          (2 * (3 + 2 * ε) ^ 2 * hatL ^ 2 + μ * Lp) / (2 * μ * lam ^ 2 * (1 - ε) ^ 2) := by
      field_simp [hμ.ne', hlam.ne', h1me_ne]
    rw [← mul_assoc, hcoeff_eq] at h2
    linarith
  have hinv_eq : (plMeritFactor μ Lp hatL lam ε)⁻¹ =
      max (1 / μ) ((2 * (3 + 2 * ε) ^ 2 * hatL ^ 2 + μ * Lp) /
        (2 * μ * lam ^ 2 * (1 - ε) ^ 2)) := by
    rw [plMeritFactor_def, inv_inv]
  rw [hinv_eq, norm_landingField_sq lam g x, mul_add]
  refine hcomb.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ### 3. Stiefel Local-Min Stationarity and Landing-Field Distance Bound -/

/-- First-order Riemannian stationarity on the Stiefel manifold: at any local minimizer
$s \in \mathrm{St}(d,r)$ of a globally $L$-smooth function $g$, $\mathrm{grad}\, g(s) = 0$. -/
theorem relGrad_eq_zero_of_isLocalMinOn {d r : ℕ} {L : ℝ}
    {g : Matrix (Fin d) (Fin r) ℝ → ℝ} (hg : TauCeti.HasLipschitzGrad L g (gradient g))
    {s : Matrix (Fin d) (Fin r) ℝ} (hs : s ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r))
    (hmin : IsLocalMinOn g (Matrix.stiefelMatrixSet (Fin d) (Fin r)) s) :
    relGrad g s = 0 := by
  set u := relGrad g s
  let z : ℝ → Matrix (Fin d) (Fin r) ℝ := fun t ↦ s - t • u
  let y : ℝ → Matrix (Fin d) (Fin r) ℝ := fun t ↦ projStiefel (z t)
  set t₀ : ℝ := 1 / (2 * (‖u‖ ^ 2 + 1))
  have ht₀_pos : 0 < t₀ := by positivity
  have hz_safe : ∀ t : ℝ, 0 < t → t < t₀ → z t ∈ safetyRegion d r (1 / 2) := by
    intro t ht0 ht_lt
    rw [mem_safetyRegion_iff, gram_sub_one_sub_smul_relGrad g hs t, norm_smul,
      Real.norm_of_nonneg (sq_nonneg t)]
    have h1 : t ^ 2 * ‖uᵀ * u‖ ≤ t ^ 2 * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (frob_norm_transpose_mul_self_le u) (sq_nonneg t)
    have htu : t * (‖u‖ ^ 2 + 1) ≤ 1 / 2 := by
      have hmul := mul_le_mul_of_nonneg_right ht_lt.le (show 0 ≤ 2 * (‖u‖ ^ 2 + 1) by positivity)
      have hid : t₀ * (2 * (‖u‖ ^ 2 + 1)) = 1 := by
        simp only [t₀]; field_simp [show (‖u‖ ^ 2 + 1 : ℝ) ≠ 0 by positivity]
      linarith
    have ht1 : t ≤ 1 / 2 := by nlinarith [sq_nonneg ‖u‖]
    nlinarith [sq_nonneg ‖u‖]
  have hy_st : ∀ t : ℝ, 0 < t → t < t₀ → y t ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r) :=
    fun t ht0 ht_lt ↦
      projStiefel_mem_stiefel_of_mem_safetyRegion (by norm_num) (hz_safe t ht0 ht_lt)
  have hy_sub_z : ∀ t : ℝ, 0 < t → t < t₀ → ‖y t - z t‖ ≤ t ^ 2 * ‖u‖ ^ 2 := by
    intro t ht0 ht_lt
    rw [norm_sub_rev]
    calc ‖z t - y t‖ ≤ ‖(z t)ᵀ * z t - 1‖ :=
          norm_sub_projStiefel_le_norm_gram_sub_one (by norm_num) (hz_safe t ht0 ht_lt)
      _ = t ^ 2 * ‖uᵀ * u‖ := by
          rw [gram_sub_one_sub_smul_relGrad g hs t, norm_smul, Real.norm_of_nonneg (sq_nonneg t)]
      _ ≤ t ^ 2 * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (frob_norm_transpose_mul_self_le u) (sq_nonneg t)
  have hy_tendsto : Tendsto y (𝓝[>] 0) (𝓝 s) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    rw [Metric.tendsto_nhds]
    intro η hη
    have hcont_f : Continuous fun t : ℝ ↦ t ^ 2 * ‖u‖ ^ 2 + t * ‖u‖ :=
      ((continuous_pow 2).mul continuous_const).add (continuous_id.mul continuous_const)
    have hcont : Tendsto (fun t : ℝ ↦ t ^ 2 * ‖u‖ ^ 2 + t * ‖u‖) (𝓝[>] 0) (𝓝 0) := by
      have h0 := (hcont_f.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
      rwa [show (0 : ℝ) ^ 2 * ‖u‖ ^ 2 + 0 * ‖u‖ = 0 by ring] at h0
    filter_upwards [Ioo_mem_nhdsGT ht₀_pos, hcont.eventually (gt_mem_nhds hη)] with t
      ⟨ht0, ht_lt⟩ hlt
    rw [Real.dist_eq]
    have htri : ‖y t - s‖ ≤ ‖y t - z t‖ + ‖z t - s‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y t - z t) (z t - s)
    have hzs : ‖z t - s‖ = t * ‖u‖ := by
      simp [z, norm_smul, Real.norm_of_nonneg ht0.le]
    have hent : |y t i j - s i j| ≤ ‖y t - s‖ := by
      simpa [Matrix.sub_apply] using abs_entry_le_frob_norm (y t - s) i j
    linarith [hy_sub_z t ht0 ht_lt]
  have hy_min : ∀ᶠ t : ℝ in 𝓝[>] 0, g s ≤ g (y t) := by
    have hmin' : ∀ᶠ v in 𝓝[Matrix.stiefelMatrixSet (Fin d) (Fin r)] s, g s ≤ g v := hmin
    rw [eventually_nhdsWithin_iff] at hmin'
    filter_upwards [hy_tendsto.eventually hmin', Ioo_mem_nhdsGT ht₀_pos] with t ht ⟨ht0, ht_lt⟩
    exact ht (hy_st t ht0 ht_lt)
  set C : ℝ := ‖gradient g s‖ * ‖u‖ ^ 2 + L / 2 * (‖u‖ + 1) ^ 2
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖u‖ ^ 2 ≤ C * t := by
    filter_upwards [hy_min, Ioo_mem_nhdsGT ht₀_pos] with t hg_ge ⟨ht0, ht_lt⟩
    have htu : t * ‖u‖ ^ 2 ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_right ht_lt.le (show 0 ≤ 2 * (‖u‖ ^ 2 + 1) by positivity)
      have hid : t₀ * (2 * (‖u‖ ^ 2 + 1)) = 1 := by
        simp only [t₀]; field_simp [show (‖u‖ ^ 2 + 1 : ℝ) ≠ 0 by positivity]
      nlinarith
    have hyz : ‖y t - z t‖ ≤ t ^ 2 * ‖u‖ ^ 2 := hy_sub_z t ht0 ht_lt
    have hys : ‖y t - s‖ ≤ t * (‖u‖ + 1) := by
      have htri : ‖y t - s‖ ≤ ‖y t - z t‖ + ‖z t - s‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (y t - z t) (z t - s)
      have hzs : ‖z t - s‖ = t * ‖u‖ := by simp [z, norm_smul, Real.norm_of_nonneg ht0.le]
      nlinarith
    have hupper := hg.apply_le_add_inner_add_div_norm_sq s (y t)
    have hinner_split : ⟪gradient g s, y t - s⟫_ℝ =
        ⟪gradient g s, y t - z t⟫_ℝ - t * ⟪gradient g s, u⟫_ℝ := by
      rw [show y t - s = (y t - z t) - t • u by dsimp only [z]; abel, inner_sub_right,
        frob_inner_smul_right]
    have hinner_yz : ⟪gradient g s, y t - z t⟫_ℝ ≤ ‖gradient g s‖ * (t ^ 2 * ‖u‖ ^ 2) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hyz (norm_nonneg _))
    have hinner_u : ‖u‖ ^ 2 ≤ ⟪gradient g s, u⟫_ℝ := inner_gradient_relGrad_ge_norm_sq g hs
    have hquad : L / 2 * ‖y t - s‖ ^ 2 ≤ L / 2 * (‖u‖ + 1) ^ 2 * t ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hys 2
      have hL0 : 0 ≤ L := hg.nonneg
      nlinarith
    have hcomb : t * ‖u‖ ^ 2 ≤ C * t ^ 2 := by
      have h1 : t * ‖u‖ ^ 2 ≤ t * ⟪gradient g s, u⟫_ℝ := mul_le_mul_of_nonneg_left hinner_u ht0.le
      simp only [C]
      nlinarith
    have hdiv : ‖u‖ ^ 2 * t ≤ (C * t) * t := by linarith
    exact le_of_mul_le_mul_right hdiv ht0
  have hcont_rhs : Continuous fun t : ℝ ↦ C * t := continuous_const.mul continuous_id
  have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds
    (hcont_rhs.continuousWithinAt (s := Ioi 0) (x := 0)) hev
  dsimp only at hlim
  rw [mul_zero] at hlim
  have hu0 : ‖u‖ = 0 := by nlinarith [norm_nonneg u]
  exact norm_eq_zero.mp hu0

/-- Lipschitz distance bound on the landing field: for every $x \in \mathrm{St}(d,r)^\epsilon$
($\epsilon < 1$), $\|\Lambda(x)\|_{\mathrm{F}} \le L' \mathrm{dist}(x, \mathcal{S})$. -/
theorem norm_landingField_le_combinedLip_mul_infDist {n d r : ℕ} (γ lam : ℝ)
    {L G ε fStar : ℝ} {S : Set (Matrix (Fin d) (Fin r) ℝ)}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hsm : HasSmoothLocalObjectives L G ε f)
    (hS : IsLocalMinSetWithValue (globalObj f) S fStar)
    (hε1 : ε < 1) {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) :
    ‖landingField lam (globalObj f) x‖ ≤
      combinedLip L γ lam ε f * Metric.infDist x S := by
  have hε0 : 0 ≤ ε := nonneg_of_mem_safetyRegion hx
  set g := globalObj f
  set Lp := combinedLip L γ lam ε f
  have hLp_pos : 0 < Lp := combinedLip_pos γ lam hsm
  obtain ⟨hS_ne, hS_eq⟩ := (isLocalMinSetWithValue_def g S fStar).mp hS
  have hlip := ((isJointLipOnWith_def _ _ _ _).mp
    (landingField_isJointLipOnWith_combinedLip γ lam hsm hε0 hε1)).2.1
  rw [← div_le_iff₀' hLp_pos]
  refine (Metric.le_infDist hS_ne).mpr fun s hs ↦ ?_
  rw [div_le_iff₀' hLp_pos, dist_eq_norm]
  have hs_mem : s ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r) ∧
      IsLocalMinOn g (Matrix.stiefelMatrixSet (Fin d) (Fin r)) s ∧ g s = fStar := by
    rwa [hS_eq] at hs
  have hs_zero : landingField lam g s = 0 := by
    rw [landingField_on_stiefel lam g hs_mem.1]
    exact relGrad_eq_zero_of_isLocalMinOn (globalObj_hasLipschitzGrad hsm) hs_mem.1 hs_mem.2.1
  have hs_safe : s ∈ safetyRegion d r ε := stiefelMatrixSet_subset_safetyRegion hε0 hs_mem.1
  simpa only [g, Lp, hs_zero, sub_zero] using hlip x hx s hs_safe

/-! ### 4. Polar-Projection Merit Gap and Reverse Descent -/

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum ha hi) (ha i hi)

/-- Merit excess above the polar Stiefel projection: for $\epsilon < \frac{3}{4}$, $\lambda > 0$,
and $\gamma \ge \gamma_{\mathrm{lb}}$,
$$\left(\frac{\gamma}{20} + \frac{2 \hat{L}^2 (1+\epsilon)^2}{5 \lambda (3 - 4\epsilon)(1-\epsilon)}
\right)\|x^\top x - I_r\|_{\mathrm{F}}^2 \le \mathcal{L}(x) - f(\mathrm{Proj}_{\mathrm{St}}(x)).
$$ -/
theorem meritFunc_sub_g_proj_ge {n d r : ℕ} {L G ε lam γ : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hsm : HasSmoothLocalObjectives L G ε f)
    (hε34 : ε < 3 / 4) (hlam : 0 < lam)
    (hγ : gammaLowerBound L lam ε (globalObj f) ≤ γ)
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) :
    (γ / 20 + (2 / 5) * gradLipBound L ε (globalObj f) ^ 2 * (1 + ε) ^ 2 /
      (lam * (3 - 4 * ε) * (1 - ε))) * ‖xᵀ * x - 1‖ ^ 2 ≤
      meritFunc γ (globalObj f) x - globalObj f (projStiefel x) := by
  have hε0 : 0 ≤ ε := nonneg_of_mem_safetyRegion hx
  have hε1 : ε < 1 := by linarith
  set g := globalObj f
  set x' := projStiefel x
  set Gx := gradient g x
  set Sx := (xᵀ * Gx).symPart
  set Δ : Matrix (Fin r) (Fin r) ℝ := xᵀ * x - 1
  set s := symGradBound ε g
  set hatL := gradLipBound L ε g
  set σ : Fin r → ℝ := fun k ↦ x.singularValue k
  set σm : ℝ := Real.sqrt (1 - ε)
  have hg_lip := globalObj_hasLipschitzGrad hsm
  have hL : 0 < L := ((hasSmoothLocalObjectives_def L G ε f).mp hsm).1
  have hs_nn : 0 ≤ s := symGradBound_nonneg ε g
  have hSx_le : ‖Sx‖ ≤ s := norm_symPart_mul_gradient_le_symGradBound hg_lip.continuous_grad hx
  have hσm_sq : σm ^ 2 = 1 - ε := Real.sq_sqrt (by linarith)
  have hσm_gt_half : (1 / 2 : ℝ) < σm := by
    have h1 : (1 / 2 : ℝ) ^ 2 < 1 - ε := by linarith
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ < Real.sqrt (1 - ε) := Real.sqrt_lt_sqrt (by positivity) h1
  have hσm_le_one : σm ≤ 1 := by
    calc σm = Real.sqrt (1 - ε) := rfl
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have hσm_pos : 0 < σm := by linarith
  obtain ⟨U, V, hU, hV, hVVt, hσ_pos, hx_svd, hproj⟩ :=
    exists_thinSVD_and_projStiefel_of_mem_safetyRegion hε1 hx
  have hσ_ge : ∀ k : Fin r, σm ≤ σ k := fun k ↦
    (singularValue_mem_Icc_of_mem_safetyRegion hε1 hx k).1
  have hΔ_svd : Δ = V * Matrix.diagonal (fun k : Fin r ↦ σ k ^ 2 - 1) * Vᵀ := by
    have hxt_x : xᵀ * x = V * Matrix.diagonal (fun k : Fin r ↦ σ k ^ 2) * Vᵀ := by
      rw [hx_svd, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
        Matrix.diagonal_transpose]
      calc V * (Matrix.diagonal σ * Uᵀ) * (U * Matrix.diagonal σ * Vᵀ)
          = V * (Matrix.diagonal σ * ((Uᵀ * U) * Matrix.diagonal σ)) * Vᵀ := by
            simp only [Matrix.mul_assoc]
        _ = V * (Matrix.diagonal σ * Matrix.diagonal σ) * Vᵀ := by
            rw [Matrix.isOrthonormalCols_iff.mp hU, Matrix.one_mul]
        _ = V * Matrix.diagonal (fun k : Fin r ↦ σ k ^ 2) * Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal,
              show (fun i ↦ σ i * σ i) = fun k ↦ σ k ^ 2 from funext fun k ↦ (sq (σ k)).symm]
    have hone : (1 : Matrix (Fin r) (Fin r) ℝ) =
        V * Matrix.diagonal (fun _ : Fin r ↦ (1 : ℝ)) * Vᵀ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hVVt]
    simp only [Δ, hxt_x, hone, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  have hΔ_norm_sq : ‖Δ‖ ^ 2 = ∑ k : Fin r, (σ k ^ 2 - 1) ^ 2 := by
    rw [hΔ_svd, hV.frobenius_norm_mul_transpose_right, hV.frobenius_norm_mul_left_eq,
      frobenius_norm_sq_diagonal]
  have hdiff_svd : x - x' = U * Matrix.diagonal (fun k : Fin r ↦ σ k - 1) * Vᵀ := by
    have hUV : U * Vᵀ = U * Matrix.diagonal (fun _ : Fin r ↦ (1 : ℝ)) * Vᵀ := by
      rw [Matrix.diagonal_one, Matrix.mul_one]
    dsimp only [x']
    rw [hproj, hx_svd, hUV, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  have hdiff_norm_sq : ‖x - x'‖ ^ 2 = ∑ k : Fin r, (σ k - 1) ^ 2 := by
    rw [hdiff_svd, hV.frobenius_norm_mul_transpose_right, hU.frobenius_norm_mul_left_eq,
      frobenius_norm_sq_diagonal]
  set a : Fin r → ℝ := fun k ↦ (σ k - 1) / σ k
  set b : Fin r → ℝ := fun k ↦ -((σ k - 1) ^ 2 * (σ k + 2)) / (2 * σ k)
  set A : Matrix (Fin r) (Fin r) ℝ := V * Matrix.diagonal a * Vᵀ
  set B : Matrix (Fin r) (Fin r) ℝ := V * Matrix.diagonal b * Vᵀ
  have hA_sym : A.IsSymm := by
    rw [Matrix.IsSymm]; simp [A, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hdiff_mul : x - x' = x * A := by
    have hx_σ : x = U * Matrix.diagonal σ * Vᵀ := hx_svd
    calc x - x' = U * Matrix.diagonal (fun k : Fin r ↦ σ k - 1) * Vᵀ := hdiff_svd
      _ = U * (Matrix.diagonal σ * Matrix.diagonal a) * Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; congr 1; funext k
          exact (mul_div_cancel₀ (σ k - 1) (hσ_pos k).ne').symm
      _ = U * Matrix.diagonal σ * (Vᵀ * V) * Matrix.diagonal a * Vᵀ := by
          rw [Matrix.isOrthonormalCols_iff.mp hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = x * A := by rw [hx_σ]; simp only [A, Matrix.mul_assoc]
  have hB_eq : A - (1 / 2 : ℝ) • Δ = B := by
    have hsm : (1 / 2 : ℝ) • Δ =
        V * Matrix.diagonal (fun k : Fin r ↦ (1 / 2 : ℝ) * (σ k ^ 2 - 1)) * Vᵀ := by
      rw [hΔ_svd, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext k j; simp [Matrix.diagonal_apply]
    dsimp only [A, B]
    rw [hsm, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext k j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply]
    split_ifs with hkj
    · subst hkj
      have hσne : σ k ≠ 0 := (hσ_pos k).ne'
      simp only [a, b]
      field_simp [hσne]; ring
    · simp
  have hlin_aux : ⟪Gx, x - x'⟫_ℝ + meritAux g x = ⟪Sx, B⟫_ℝ := by
    have h1 : ⟪Gx, x - x'⟫_ℝ = ⟪Sx, A⟫_ℝ := by
      rw [hdiff_mul, real_inner_comm, frob_inner_mul_left, real_inner_comm,
        ← frob_inner_symPart_of_isSymm (xᵀ * Gx) hA_sym]
    rw [h1, meritAux_def, ← frob_inner_smul_right, ← inner_add_right]
    have hrhs : A + (-(1 / 2 : ℝ)) • (xᵀ * x - 1) = B := by
      rw [neg_smul, ← sub_eq_add_neg]; exact hB_eq
    rw [hrhs]
  have hB_norm : ‖B‖ ≤ (σm + 2) / (2 * σm * (σm + 1) ^ 2) * ‖Δ‖ ^ 2 := by
    set Cs : ℝ := (σm + 2) / (2 * σm * (σm + 1) ^ 2)
    have hCs_nn : 0 ≤ Cs := by positivity
    refine (sq_le_sq₀ (norm_nonneg B) (by positivity)).mp ?_
    rw [hB_eq.symm, ← hB_eq.symm]
    have hB_sq : ‖B‖ ^ 2 = ∑ k : Fin r, b k ^ 2 := by
      rw [show B = V * Matrix.diagonal b * Vᵀ from rfl, hV.frobenius_norm_mul_transpose_right,
        hV.frobenius_norm_mul_left_eq, frobenius_norm_sq_diagonal]
    rw [hB_sq, mul_pow, hΔ_norm_sq]
    have hpt : ∀ k : Fin r, b k ^ 2 ≤ Cs ^ 2 * ((σ k ^ 2 - 1) ^ 2) ^ 2 := by
      intro k
      have hσk_pos : 0 < σ k := hσ_pos k
      have hσk_ge : σm ≤ σ k := hσ_ge k
      have hfac : (σ k + 2) / (2 * σ k * (σ k + 1) ^ 2) ≤ Cs := by
        simp only [Cs]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hdiff_ge : 0 ≤ σ k - σm := sub_nonneg.mpr hσk_ge
        have hid : (σm + 2) * (2 * σ k * (σ k + 1) ^ 2) -
            (σ k + 2) * (2 * σm * (σm + 1) ^ 2) =
            2 * (σ k - σm) * (σ k * σm * (σ k + σm + 2) +
              2 * (σ k ^ 2 + σ k * σm + σm ^ 2) + 4 * (σ k + σm) + 2) := by ring
        nlinarith [mul_nonneg hdiff_ge (show 0 ≤ σ k * σm * (σ k + σm + 2) +
          2 * (σ k ^ 2 + σ k * σm + σm ^ 2) + 4 * (σ k + σm) + 2 by positivity)]
      have hbk_eq : b k ^ 2 =
          ((σ k + 2) / (2 * σ k * (σ k + 1) ^ 2)) ^ 2 * ((σ k ^ 2 - 1) ^ 2) ^ 2 := by
        simp only [b]
        field_simp [hσk_pos.ne', (show σ k + 1 ≠ 0 by linarith)]; ring
      rw [hbk_eq]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hfac 2) (sq_nonneg _)
    calc ∑ k : Fin r, b k ^ 2
        ≤ ∑ k : Fin r, Cs ^ 2 * ((σ k ^ 2 - 1) ^ 2) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hpt k
      _ = Cs ^ 2 * ∑ k : Fin r, ((σ k ^ 2 - 1) ^ 2) ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ Cs ^ 2 * (∑ k : Fin r, (σ k ^ 2 - 1) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (sum_sq_le_sq_sum Finset.univ fun k _ ↦ sq_nonneg _) (sq_nonneg Cs)
  have hdiff_Δ : ‖x - x'‖ ^ 2 ≤ 1 / (σm + 1) ^ 2 * ‖Δ‖ ^ 2 := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), hdiff_norm_sq, hΔ_norm_sq,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hσk_ge : σm ≤ σ k := hσ_ge k
    calc (σ k - 1) ^ 2 * (σm + 1) ^ 2
        ≤ (σ k - 1) ^ 2 * (σ k + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) (sq_nonneg _)
      _ = (σ k ^ 2 - 1) ^ 2 := by ring
  have hcert1 : L / (2 * (σm + 1) ^ 2) ≤ (4 / 5) * (L * (1 - ε) / (2 * (3 - 4 * ε))) := by
    have h34_eq : 3 - 4 * ε = 4 * σm ^ 2 - 1 := by linarith
    have h34_pos : 0 < 3 - 4 * ε := by linarith
    rw [show (4 / 5 : ℝ) * (L * (1 - ε) / (2 * (3 - 4 * ε))) =
        (4 * L * (1 - ε)) / (10 * (3 - 4 * ε)) by field_simp [h34_pos.ne']; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hpoly : 0 ≤ 4 * σm ^ 2 * (σm + 1) ^ 2 - 5 * (4 * σm ^ 2 - 1) := by
      have hid : 4 * σm ^ 2 * (σm + 1) ^ 2 - 5 * (4 * σm ^ 2 - 1) =
          (2 * σm ^ 2 + 2 * σm - 3) ^ 2 + 4 * (2 * σm - 1) * (1 - σm) := by ring
      rw [hid]
      nlinarith [sq_nonneg (2 * σm ^ 2 + 2 * σm - 3)]
    have h1me : 1 - ε = σm ^ 2 := hσm_sq.symm
    rw [h34_eq, h1me]
    nlinarith
  have hcert2 : s * ((σm + 2) / (2 * σm * (σm + 1) ^ 2)) ≤
      (4 / 5) * (3 * s / (2 * (3 - 4 * ε))) := by
    have h34_eq : 3 - 4 * ε = 4 * σm ^ 2 - 1 := by linarith
    have h34_pos : 0 < 3 - 4 * ε := by linarith
    rw [show s * ((σm + 2) / (2 * σm * (σm + 1) ^ 2)) =
        (s * (σm + 2)) / (2 * σm * (σm + 1) ^ 2) by
        field_simp [hσm_pos.ne', (show σm + 1 ≠ 0 by positivity)],
      show (4 / 5 : ℝ) * (3 * s / (2 * (3 - 4 * ε))) = (12 * s) / (10 * (3 - 4 * ε)) by
        field_simp [h34_pos.ne']; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hpoly : 0 ≤ 12 * σm * (σm + 1) ^ 2 - 5 * (σm + 2) * (4 * σm ^ 2 - 1) := by
      have hid : 12 * σm * (σm + 1) ^ 2 - 5 * (σm + 2) * (4 * σm ^ 2 - 1) =
          (1 - σm) * (8 * σm ^ 2 + 24 * σm + 7) + 3 := by ring
      rw [hid]
      nlinarith [sq_nonneg σm]
    rw [h34_eq]
    nlinarith
  have hg_low : ⟪Gx, x - x'⟫_ℝ - L / 2 * ‖x - x'‖ ^ 2 ≤ g x - g x' := by
    have h := hg_lip.apply_le_add_inner_add_div_norm_sq x x'
    have hrev : x' - x = -(x - x') := by abel
    rw [hrev, inner_neg_right, norm_neg] at h
    linarith
  have hSB_low : -(s * ((σm + 2) / (2 * σm * (σm + 1) ^ 2)) * ‖Δ‖ ^ 2) ≤ ⟪Sx, B⟫_ℝ := by
    have h1 : |⟪Sx, B⟫_ℝ| ≤ s * ((σm + 2) / (2 * σm * (σm + 1) ^ 2) * ‖Δ‖ ^ 2) :=
      (abs_real_inner_le_norm Sx B).trans (mul_le_mul hSx_le hB_norm (norm_nonneg B) hs_nn)
    linarith [(abs_le.mp h1).1]
  have hL_term : L / 2 * ‖x - x'‖ ^ 2 ≤ L / (2 * (σm + 1) ^ 2) * ‖Δ‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hdiff_Δ (show 0 ≤ L / 2 by positivity)
    linarith [show L / 2 * (1 / (σm + 1) ^ 2 * ‖Δ‖ ^ 2) =
      L / (2 * (σm + 1) ^ 2) * ‖Δ‖ ^ 2 by
      field_simp [(show σm + 1 ≠ 0 by positivity)]]
  have hγ_split :
      (4 / 5) * (L * (1 - ε) / (2 * (3 - 4 * ε))) + (4 / 5) * (3 * s / (2 * (3 - 4 * ε))) +
        (2 / 5) * hatL ^ 2 * (1 + ε) ^ 2 / (lam * (3 - 4 * ε) * (1 - ε)) ≤ γ / 5 := by
    rw [gammaLowerBound_def] at hγ
    have h34_ne : 3 - 4 * ε ≠ 0 := (show 0 < 3 - 4 * ε by linarith).ne'
    have h1me_ne : 1 - ε ≠ 0 := (show 0 < 1 - ε by linarith).ne'
    have hid :
        (4 / 5) * (L * (1 - ε) / (2 * (3 - 4 * ε))) + (4 / 5) * (3 * s / (2 * (3 - 4 * ε))) +
          (2 / 5) * hatL ^ 2 * (1 + ε) ^ 2 / (lam * (3 - 4 * ε) * (1 - ε)) =
        (2 / (3 - 4 * ε) * (L * (1 - ε) + 3 * s +
          hatL ^ 2 * ((1 + ε) ^ 2 / (lam * (1 - ε))))) / 5 := by
      field_simp [h34_ne, hlam.ne', h1me_ne]; ring
    rw [hid]
    linarith
  have hcoeff_comb :
      γ / 20 + (2 / 5) * hatL ^ 2 * (1 + ε) ^ 2 / (lam * (3 - 4 * ε) * (1 - ε)) ≤
        γ / 4 - L / (2 * (σm + 1) ^ 2) - s * ((σm + 2) / (2 * σm * (σm + 1) ^ 2)) := by
    linarith
  have hmul_Δ := mul_le_mul_of_nonneg_right hcoeff_comb (sq_nonneg ‖Δ‖)
  rw [meritFunc_def, quarticPenalty_def]
  change _ ≤ g x + meritAux g x + γ * ((1 / 4 : ℝ) * ‖Δ‖ ^ 2) - g x'
  linarith

/-- Tangential polar-step descent lower bound on the Stiefel projection:
for $\epsilon < \frac{3}{4}$, $\delta \le 1$, and
$x \in \mathrm{St}(d,r)^\epsilon \cap \mathcal{D}(\mathcal{S}, \delta)$,
$\frac{1}{24 L'}\|\mathrm{grad}\, f(\mathrm{Proj}_{\mathrm{St}}(x))\|_{\mathrm{F}}^2 \le
f(\mathrm{Proj}_{\mathrm{St}}(x)) - f_{\mathcal{S}}^*$. -/
theorem g_proj_sub_fStar_ge {n d r : ℕ} (γ lam : ℝ)
    {L G ε μ δ fStar : ℝ} {S : Set (Matrix (Fin d) (Fin r) ℝ)}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hsm : HasSmoothLocalObjectives L G ε f)
    (hpl : HasLocalRiemannianPL μ δ fStar S (globalObj f))
    (hbasin : HasLocalBasinMinOn δ fStar S (globalObj f))
    (hε34 : ε < 3 / 4) (hδ : δ ≤ 1)
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε ∩ Metric.cthickening δ S) :
    1 / (24 * combinedLip L γ lam ε f) * ‖relGrad (globalObj f) (projStiefel x)‖ ^ 2 ≤
      globalObj f (projStiefel x) - fStar := by
  have hε0 : 0 ≤ ε := nonneg_of_mem_safetyRegion hx.1
  have hε1 : ε < 1 := by linarith
  set g := globalObj f
  set Lp := combinedLip L γ lam ε f
  set x' := projStiefel x
  set u' := relGrad g x'
  obtain ⟨_, hδ0, hS, _⟩ := (hasLocalRiemannianPL_def μ δ fStar S g).mp hpl
  obtain ⟨hS_ne, hS_eq⟩ := (isLocalMinSetWithValue_def g S fStar).mp hS
  have hS_sub : S ⊆ Matrix.stiefelMatrixSet (Fin d) (Fin r) := fun y hy ↦ by
    rw [hS_eq] at hy; exact hy.1
  have hg_lip := globalObj_hasLipschitzGrad hsm
  have hLp_pos : 0 < Lp := combinedLip_pos γ lam hsm
  have hL_le : L ≤ Lp := (le_gradLipBound L ε g).trans (gradLipBound_le_combinedLip L γ lam ε f)
  have hx'_st : x' ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r) :=
    projStiefel_mem_stiefel_of_mem_safetyRegion hε1 hx.1
  have hx'_safe : x' ∈ safetyRegion d r ε := stiefelMatrixSet_subset_safetyRegion hε0 hx'_st
  have hGx'_le : ‖gradient g x'‖ ≤ Lp :=
    (norm_gradient_le_gradLipBound L hg_lip.continuous_grad hx'_safe).trans
      (gradLipBound_le_combinedLip L γ lam ε f)
  have hinf_x' : Metric.infDist x' S ≤ Real.sqrt 2 * δ :=
    (infDist_projStiefel_le_sqrt_two_mul hε34.le hS_ne hS_sub hx.1).trans
      (mul_le_mul_of_nonneg_left (infDist_le_of_mem_cthickening hS_ne hδ0.le hx.2)
        (Real.sqrt_nonneg 2))
  have hu'_le : ‖u'‖ ≤ Real.sqrt 2 * Lp * δ := by
    have h1 := norm_landingField_le_combinedLip_mul_infDist γ lam hsm hS hε1 hx'_safe
    rw [landingField_on_stiefel lam g hx'_st] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hinf_x' hLp_pos.le).trans_eq (by ring))
  set t : ℝ := 1 / (8 * Lp)
  have ht_pos : 0 < t := by positivity
  set z : Matrix (Fin d) (Fin r) ℝ := x' - t • u'
  set y : Matrix (Fin d) (Fin r) ℝ := projStiefel z
  have htu_le : t * ‖u'‖ ≤ Real.sqrt 2 / 8 * δ := by
    calc t * ‖u'‖ ≤ (1 / (8 * Lp)) * (Real.sqrt 2 * Lp * δ) :=
          mul_le_mul_of_nonneg_left hu'_le ht_pos.le
      _ = Real.sqrt 2 / 8 * δ := by field_simp [hLp_pos.ne']
  have hsq2_lt_two : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have htu_lt_quarter : t * ‖u'‖ ≤ 1 / 4 := by nlinarith
  have hz_gram : ‖zᵀ * z - 1‖ ≤ t ^ 2 * ‖u'‖ ^ 2 := by
    rw [gram_sub_one_sub_smul_relGrad g hx'_st t, norm_smul, Real.norm_of_nonneg (sq_nonneg t)]
    exact mul_le_mul_of_nonneg_left (frob_norm_transpose_mul_self_le u') (sq_nonneg t)
  have ht2u2_le : t ^ 2 * ‖u'‖ ^ 2 ≤ (1 / 32) * δ ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) htu_le 2
    have hl : (t * ‖u'‖) ^ 2 = t ^ 2 * ‖u'‖ ^ 2 := by ring
    have hr : (Real.sqrt 2 / 8 * δ) ^ 2 = (1 / 32) * δ ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two]; norm_num
    linarith
  have hz_safe : z ∈ safetyRegion d r (1 / 32) := by
    rw [mem_safetyRegion_iff]
    exact hz_gram.trans (ht2u2_le.trans (by nlinarith))
  have hy_st : y ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r) :=
    projStiefel_mem_stiefel_of_mem_safetyRegion (by norm_num) hz_safe
  have hy_z : ‖y - z‖ ≤ t ^ 2 * ‖u'‖ ^ 2 := by
    rw [norm_sub_rev]
    exact (norm_sub_projStiefel_le_norm_gram_sub_one (by norm_num) hz_safe).trans hz_gram
  have hy_x' : ‖y - x'‖ ≤ t * ‖u'‖ + t ^ 2 * ‖u'‖ ^ 2 := by
    have htri : ‖y - x'‖ ≤ ‖y - z‖ + ‖z - x'‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y - z) (z - x')
    have hzx' : ‖z - x'‖ = t * ‖u'‖ := by simp [z, norm_smul, Real.norm_of_nonneg ht_pos.le]
    linarith
  have hy_ct : y ∈ Metric.cthickening (2 * δ) S := by
    refine mem_cthickening_of_infDist_le hS_ne ?_
    have hdist_yx' : dist y x' ≤ (Real.sqrt 2 / 8 + 1 / 32) * δ := by
      rw [dist_eq_norm]
      have hδ_sq : δ ^ 2 ≤ δ := by nlinarith
      linarith
    have hsq2_bound : 9 / 8 * Real.sqrt 2 + 1 / 32 ≤ 2 := by
      have h4 : 4 * Real.sqrt 2 ≤ 7 := by
        refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
        rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
      linarith
    have hinf_y : Metric.infDist y S ≤ (9 / 8 * Real.sqrt 2 + 1 / 32) * δ := by
      linarith [Metric.infDist_le_infDist_add_dist (x := y) (y := x') (s := S)]
    exact hinf_y.trans (mul_le_mul_of_nonneg_right hsq2_bound hδ0.le)
  have hfStar_le : fStar ≤ g y := (hasLocalBasinMinOn_def δ fStar S g).mp hbasin y ⟨hy_st, hy_ct⟩
  have hupper := hg_lip.apply_le_add_inner_add_div_norm_sq x' y
  have hinner_split : ⟪gradient g x', y - x'⟫_ℝ =
      ⟪gradient g x', y - z⟫_ℝ - t * ⟪gradient g x', u'⟫_ℝ := by
    rw [show y - x' = (y - z) - t • u' by dsimp only [z]; abel, inner_sub_right,
      frob_inner_smul_right]
  have hinner_yz : ⟪gradient g x', y - z⟫_ℝ ≤ Lp * (t ^ 2 * ‖u'‖ ^ 2) :=
    (real_inner_le_norm _ _).trans (mul_le_mul hGx'_le hy_z (norm_nonneg _) hLp_pos.le)
  have hinner_u' : ‖u'‖ ^ 2 ≤ ⟪gradient g x', u'⟫_ℝ := inner_gradient_relGrad_ge_norm_sq g hx'_st
  have hy_x'_sq : ‖y - x'‖ ^ 2 ≤ (25 / 16 : ℝ) * (t ^ 2 * ‖u'‖ ^ 2) := by
    have h1 : ‖y - x'‖ ≤ (5 / 4 : ℝ) * (t * ‖u'‖) := by
      have hprod : t ^ 2 * ‖u'‖ ^ 2 ≤ (1 / 4 : ℝ) * (t * ‖u'‖) := by
        have h := mul_le_mul_of_nonneg_right htu_lt_quarter (by positivity : 0 ≤ t * ‖u'‖)
        linarith
      linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith [show ((5 / 4 : ℝ) * (t * ‖u'‖)) ^ 2 = (25 / 16 : ℝ) * (t ^ 2 * ‖u'‖ ^ 2) by ring]
  have hquad : L / 2 * ‖y - x'‖ ^ 2 ≤ Lp / 2 * ((25 / 16 : ℝ) * (t ^ 2 * ‖u'‖ ^ 2)) :=
    mul_le_mul (by linarith) hy_x'_sq (sq_nonneg _) (by positivity)
  have hcoeff : 1 / (24 * Lp) ≤ t - Lp * t ^ 2 - (25 / 32 : ℝ) * Lp * t ^ 2 := by
    have hid : t - Lp * t ^ 2 - (25 / 32 : ℝ) * Lp * t ^ 2 = 199 / (2048 * Lp) := by
      simp only [t]; field_simp [hLp_pos.ne']; ring
    rw [hid, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hgap : (t - Lp * t ^ 2 - (25 / 32 : ℝ) * Lp * t ^ 2) * ‖u'‖ ^ 2 ≤ g x' - fStar := by
    have h1 : t * ‖u'‖ ^ 2 ≤ t * ⟪gradient g x', u'⟫_ℝ :=
      mul_le_mul_of_nonneg_left hinner_u' ht_pos.le
    linarith
  exact (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖u'‖)).trans hgap

private lemma norm_landingField_term2_coeff {ε lam Lp ρ : ℝ}
    (hε0 : 0 ≤ ε) (hε34 : ε < 3 / 4) (hlam : 0 < lam) (hρ_pos : 0 < ρ)
    (hρ_half : ρ ≤ 1 / 2) (h2lam : 2 * lam ≤ Lp) :
    2 * ((3 + 2 * ε) ^ 2 / (2 - ε) ^ 2) ≤
      (12 * Lp / ρ ^ 2) * ((2 / 5) * (1 + ε) ^ 2 / (lam * (3 - 4 * ε) * (1 - ε))) := by
  have h2me_pos : 0 < 2 - ε := by linarith
  have h34_pos : 0 < 3 - 4 * ε := by linarith
  have h1me_pos : 0 < 1 - ε := by linarith
  have hpoly : 5 * (3 + 2 * ε) ^ 2 * (3 - 4 * ε) * (1 - ε) ≤
      96 * (1 + ε) ^ 2 * (2 - ε) ^ 2 := by
    have ha : (3 - 4 * ε) * (1 - ε) ≤ 3 := by
      have hid : (3 - 4 * ε) * (1 - ε) = 3 - 7 * ε + 4 * ε ^ 2 := by ring
      have h4 : 4 * ε ^ 2 ≤ 3 * ε := by
        have := mul_le_mul_of_nonneg_right hε34.le hε0
        linarith
      linarith
    have h32 : (3 + 2 * ε) ^ 2 ≤ (9 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hlhs : 5 * (3 + 2 * ε) ^ 2 * ((3 - 4 * ε) * (1 - ε)) ≤ 384 := by
      calc 5 * (3 + 2 * ε) ^ 2 * ((3 - 4 * ε) * (1 - ε))
          ≤ 5 * (9 / 2 : ℝ) ^ 2 * 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h32 (by positivity)) ha
              (mul_nonneg (by linarith) (by linarith)) (by positivity)
        _ ≤ 384 := by norm_num
    have hc : 2 ≤ (1 + ε) * (2 - ε) := by
      have hid : (1 + ε) * (2 - ε) = 2 + ε * (1 - ε) := by ring
      have hnn : 0 ≤ ε * (1 - ε) := mul_nonneg hε0 (by linarith)
      linarith
    have hd : 4 ≤ (1 + ε) ^ 2 * (2 - ε) ^ 2 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ ((1 + ε) * (2 - ε)) ^ 2 := pow_le_pow_left₀ zero_le_two hc 2
        _ = (1 + ε) ^ 2 * (2 - ε) ^ 2 := by ring
    calc 5 * (3 + 2 * ε) ^ 2 * (3 - 4 * ε) * (1 - ε)
        = 5 * (3 + 2 * ε) ^ 2 * ((3 - 4 * ε) * (1 - ε)) := by ring
      _ ≤ 384 := hlhs
      _ = 96 * 4 := by norm_num
      _ ≤ 96 * ((1 + ε) ^ 2 * (2 - ε) ^ 2) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = 96 * (1 + ε) ^ 2 * (2 - ε) ^ 2 := by ring
  have hcoeff2 : 2 * ((3 + 2 * ε) ^ 2 / (2 - ε) ^ 2) ≤
      (192 / 5 : ℝ) * (1 + ε) ^ 2 / ((3 - 4 * ε) * (1 - ε)) := by
    rw [show 2 * ((3 + 2 * ε) ^ 2 / (2 - ε) ^ 2) =
        (2 * (3 + 2 * ε) ^ 2) / (2 - ε) ^ 2 by ring,
      show (192 / 5 : ℝ) * (1 + ε) ^ 2 / ((3 - 4 * ε) * (1 - ε)) =
        (192 * (1 + ε) ^ 2) / (5 * (3 - 4 * ε) * (1 - ε)) by
        field_simp [h34_pos.ne', h1me_pos.ne'],
      div_le_div_iff₀ (sq_pos_of_pos h2me_pos) (by positivity)]
    linarith
  have hfactor : (192 / 5 : ℝ) ≤ (12 * Lp / ρ ^ 2) * (2 / 5) / lam := by
    have hρ2 : ρ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hρ_pos.le hρ_half 2
    have h4ρ : 4 * ρ ^ 2 ≤ 1 := by linarith
    have h8 : 8 * lam * ρ ^ 2 ≤ Lp := by
      calc 8 * lam * ρ ^ 2 ≤ 4 * Lp * ρ ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ρ)
        _ = Lp * (4 * ρ ^ 2) := by ring
        _ ≤ Lp * 1 := mul_le_mul_of_nonneg_left h4ρ (by linarith)
        _ = Lp := by ring
    rw [le_div_iff₀ hlam, show (12 * Lp / ρ ^ 2) * (2 / 5) = (24 * Lp) / (5 * ρ ^ 2) by ring,
      le_div_iff₀ (by positivity)]
    linarith
  refine hcoeff2.trans ?_
  have hid1 : (12 * Lp / ρ ^ 2) * ((2 / 5) * (1 + ε) ^ 2 / (lam * (3 - 4 * ε) * (1 - ε))) =
      ((12 * Lp / ρ ^ 2) * (2 / 5) / lam) * ((1 + ε) ^ 2 / ((3 - 4 * ε) * (1 - ε))) := by
    field_simp [hρ_pos.ne', hlam.ne', h34_pos.ne', h1me_pos.ne']
  have hid2 : (192 / 5 : ℝ) * (1 + ε) ^ 2 / ((3 - 4 * ε) * (1 - ε)) =
      (192 / 5 : ℝ) * ((1 + ε) ^ 2 / ((3 - 4 * ε) * (1 - ε))) := by
    field_simp [h34_pos.ne', h1me_pos.ne']
  rw [hid1, hid2]
  exact mul_le_mul_of_nonneg_right hfactor
    (div_nonneg (sq_nonneg _) (mul_pos h34_pos h1me_pos).le)

private lemma norm_landingField_term3_coeff {ε lam γ Lp ρ : ℝ}
    (hε0 : 0 ≤ ε) (hlam : 0 < lam) (hρ_pos : 0 < ρ)
    (hρ_half : ρ ≤ 1 / 2) (hρ_frac : ρ ≤ γ / (4 * lam * (1 + ε))) (h2lam : 2 * lam ≤ Lp) :
    lam ^ 2 * (1 + ε) ≤ (12 * Lp / ρ ^ 2) * (γ / 20) := by
  have h1pe_pos : 0 < 1 + ε := add_pos_of_pos_of_nonneg zero_lt_one hε0
  have hprod : ρ ^ 2 ≤ (1 / 2 : ℝ) * (γ / (4 * lam * (1 + ε))) := by
    have h := mul_le_mul hρ_half hρ_frac hρ_pos.le (by positivity)
    rwa [← sq] at h
  have h8 : 8 * lam * (1 + ε) * ρ ^ 2 ≤ γ := by
    calc 8 * lam * (1 + ε) * ρ ^ 2
        ≤ 8 * lam * (1 + ε) * ((1 / 2 : ℝ) * (γ / (4 * lam * (1 + ε)))) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = (4 * lam * (1 + ε)) * (γ / (4 * lam * (1 + ε))) := by ring
      _ = γ := mul_div_cancel₀ γ (by positivity)
  have hmul : 5 * lam ^ 2 * (1 + ε) * ρ ^ 2 ≤ 3 * Lp * γ := by
    calc 5 * lam ^ 2 * (1 + ε) * ρ ^ 2
        = 5 * (lam ^ 2 * (1 + ε) * ρ ^ 2) := by ring
      _ ≤ 48 * (lam ^ 2 * (1 + ε) * ρ ^ 2) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 3 * (2 * lam) * (8 * lam * (1 + ε) * ρ ^ 2) := by ring
      _ ≤ 3 * Lp * γ :=
          mul_le_mul (by linarith) h8 (by positivity) (by linarith)
  rw [show (12 * Lp / ρ ^ 2) * (γ / 20) = (3 * Lp * γ) / (5 * ρ ^ 2) by ring,
    le_div_iff₀ (by positivity)]
  linarith

/-- Reverse descent inequality on $\mathrm{St}(d,r)^\epsilon \cap \mathcal{D}(\mathcal{S}, \delta)$:
for $0 \le \epsilon < \frac{3}{4}$, $\lambda > 0$, $\gamma \ge \gamma_{\mathrm{lb}}$, and
$\delta \le 1$,
$\|\Lambda(x)\|_{\mathrm{F}}^2 \le \frac{12 L'}{\rho^2}
(\mathcal{L}(x) - f_{\mathcal{S}}^*)$. -/
theorem norm_landingField_sq_le_meritFunc_sub {n d r : ℕ}
    {L G ε lam γ μ δ fStar : ℝ} {S : Set (Matrix (Fin d) (Fin r) ℝ)}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hsm : HasSmoothLocalObjectives L G ε f)
    (hpl : HasLocalRiemannianPL μ δ fStar S (globalObj f))
    (hbasin : HasLocalBasinMinOn δ fStar S (globalObj f))
    (hε0 : 0 ≤ ε) (hε34 : ε < 3 / 4) (hlam : 0 < lam)
    (hγ : gammaLowerBound L lam ε (globalObj f) ≤ γ) (hδ : δ ≤ 1)
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε ∩ Metric.cthickening δ S) :
    ‖landingField lam (globalObj f) x‖ ^ 2 ≤
      12 * combinedLip L γ lam ε f / meritRho γ lam ε ^ 2 *
        (meritFunc γ (globalObj f) x - fStar) := by
  set g := globalObj f
  set Lp := combinedLip L γ lam ε f
  set hatL := gradLipBound L ε g
  set ρ := meritRho γ lam ε
  set x' := projStiefel x
  have hLp_pos : 0 < Lp := combinedLip_pos γ lam hsm
  have hγ_pos : 0 < γ := gamma_pos hsm hε34 hlam hγ
  have hρ_pos : 0 < ρ := meritRho_pos hγ_pos hlam hε0
  have hρ_half : ρ ≤ 1 / 2 := meritRho_le_half γ lam ε
  have hε1 : ε < 1 := by linarith
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain ⟨_, _, hS, _⟩ := (hasLocalRiemannianPL_def μ δ fStar S g).mp hpl
    obtain ⟨⟨s, hs⟩, hS_eq⟩ := (isLocalMinSetWithValue_def g S fStar).mp hS
    have hxs : x = s := Subsingleton.elim x s
    have hs_mem : s ∈ Matrix.stiefelMatrixSet (Fin d) (Fin 0) ∧
        IsLocalMinOn g (Matrix.stiefelMatrixSet (Fin d) (Fin 0)) s ∧ g s = fStar := by
      rwa [hS_eq] at hs
    have hlam0 : landingField lam g x = 0 := Subsingleton.elim _ _
    rw [hlam0, norm_zero, zero_pow two_ne_zero, hxs, meritFunc_eq_on_stiefel γ g hs_mem.1,
      hs_mem.2.2, sub_self, mul_zero]
  · have hproj_gap := g_proj_sub_fStar_ge γ lam hsm hpl hbasin hε34 hδ hx
    have hmerit_gap := meritFunc_sub_g_proj_ge hsm hε34 hlam hγ hx.1
    have hinv_ρ_sq : 2 ≤ 1 / (2 * ρ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ρ]
    have hterm1 : 2 * ‖relGrad g x'‖ ^ 2 ≤ (12 * Lp / ρ ^ 2) * (g x' - fStar) := by
      have h1 := mul_le_mul_of_nonneg_left hproj_gap (show 0 ≤ 12 * Lp / ρ ^ 2 by positivity)
      have hid : 12 * Lp / ρ ^ 2 * (1 / (24 * Lp) * ‖relGrad g x'‖ ^ 2) =
          1 / (2 * ρ ^ 2) * ‖relGrad g x'‖ ^ 2 := by
        field_simp [hLp_pos.ne', hρ_pos.ne']; ring
      rw [hid] at h1
      exact (mul_le_mul_of_nonneg_right hinv_ρ_sq (sq_nonneg _)).trans h1
    rcases eq_or_lt_of_le hε0 with rfl | hε_pos
    · have hx_st : x ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r) := by
        have h0 : ‖xᵀ * x - 1‖ = 0 := le_antisymm (mem_safetyRegion_iff.mp hx.1) (norm_nonneg _)
        rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
        exact sub_eq_zero.mp (norm_eq_zero.mp h0)
      have hx'_eq : x' = x := projStiefel_eq_self_of_mem_stiefel hx_st
      rw [landingField_on_stiefel lam g hx_st, meritFunc_eq_on_stiefel γ g hx_st]
      rw [hx'_eq] at hterm1
      linarith [sq_nonneg ‖relGrad g x‖]
    · have hrd : r ≤ d := (rank_eq_and_le_of_mem_safetyRegion hε1 hx.1).2
      have h2lam : 2 * lam ≤ Lp :=
        two_mul_lam_le_combinedLip_of_pos_rank γ hsm hr hrd hε_pos hε1 hlam.le
      have hρ_le_frac : ρ ≤ γ / (4 * lam * (1 + ε)) := by
        rw [show ρ = meritRho γ lam ε from rfl, meritRho_def]; exact min_le_right _ _
      set Δ : Matrix (Fin r) (Fin r) ℝ := xᵀ * x - 1
      have hsplit : ‖landingField lam g x‖ ^ 2 ≤
          2 * ‖relGrad g x'‖ ^ 2 + 2 * ‖relGrad g x - relGrad g x'‖ ^ 2 +
            lam ^ 2 * ‖quarticPenaltyGrad x‖ ^ 2 := by
        rw [norm_landingField_sq lam g x]
        have h := norm_sub_sq_le_two_mul_sq_add (relGrad g x') (relGrad g x' - relGrad g x)
        rw [sub_sub_cancel, norm_sub_rev] at h
        linarith
      have hterm2 : 2 * ‖relGrad g x - relGrad g x'‖ ^ 2 ≤
          (12 * Lp / ρ ^ 2) *
            ((2 / 5) * hatL ^ 2 * (1 + ε) ^ 2 / (lam * (3 - 4 * ε) * (1 - ε)) * ‖Δ‖ ^ 2) := by
        have hdiff_u := norm_relGrad_sub_projStiefel_le hsm hε1 hx.1
        have hdist_Δ := mul_norm_sub_projStiefel_le_norm_gram_sub_one hε1 hx.1
        have h2me_pos : 0 < 2 - ε := by linarith
        have hdiff_sq : ‖relGrad g x - relGrad g x'‖ ^ 2 ≤
            ((3 + 2 * ε) ^ 2 / (2 - ε) ^ 2) * hatL ^ 2 * ‖Δ‖ ^ 2 := by
          have h1 : (2 - ε) * ‖relGrad g x - relGrad g x'‖ ≤ (3 + 2 * ε) * hatL * ‖Δ‖ := by
            calc (2 - ε) * ‖relGrad g x - relGrad g x'‖
                ≤ (2 - ε) * ((3 + 2 * ε) * hatL * ‖x - x'‖) :=
                  mul_le_mul_of_nonneg_left hdiff_u h2me_pos.le
              _ = (3 + 2 * ε) * hatL * ((2 - ε) * ‖x - x'‖) := by ring
              _ ≤ (3 + 2 * ε) * hatL * ‖Δ‖ :=
                  mul_le_mul_of_nonneg_left hdist_Δ (mul_nonneg (by linarith)
                    (gradLipBound_pos ((hasSmoothLocalObjectives_def L G ε f).mp hsm).1 ε g).le)
          have h2 := pow_le_pow_left₀ (by positivity) h1 2
          rw [mul_pow, mul_pow, mul_pow] at h2
          rw [show (3 + 2 * ε) ^ 2 / (2 - ε) ^ 2 * hatL ^ 2 * ‖Δ‖ ^ 2 =
            ((3 + 2 * ε) ^ 2 * hatL ^ 2 * ‖Δ‖ ^ 2) / (2 - ε) ^ 2 by ring,
            le_div_iff₀ (sq_pos_of_pos h2me_pos)]
          linarith
        have hcoeff_full := norm_landingField_term2_coeff hε0 hε34 hlam hρ_pos hρ_half h2lam
        calc 2 * ‖relGrad g x - relGrad g x'‖ ^ 2
            ≤ 2 * (((3 + 2 * ε) ^ 2 / (2 - ε) ^ 2) * hatL ^ 2 * ‖Δ‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hdiff_sq zero_le_two
          _ = (2 * ((3 + 2 * ε) ^ 2 / (2 - ε) ^ 2)) * (hatL ^ 2 * ‖Δ‖ ^ 2) := by ring
          _ ≤ ((12 * Lp / ρ ^ 2) * ((2 / 5) * (1 + ε) ^ 2 / (lam * (3 - 4 * ε) * (1 - ε)))) *
                (hatL ^ 2 * ‖Δ‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hcoeff_full (by positivity)
          _ = (12 * Lp / ρ ^ 2) *
                ((2 / 5) * hatL ^ 2 * (1 + ε) ^ 2 / (lam * (3 - 4 * ε) * (1 - ε)) * ‖Δ‖ ^ 2) := by
              ring
      have hterm3 : lam ^ 2 * ‖quarticPenaltyGrad x‖ ^ 2 ≤
          (12 * Lp / ρ ^ 2) * (γ / 20 * ‖Δ‖ ^ 2) := by
        have hp_sq : ‖quarticPenaltyGrad x‖ ^ 2 ≤ (1 + ε) * ‖Δ‖ ^ 2 := by
          rw [quarticPenaltyGrad_def]
          have h := pow_le_pow_left₀ (norm_nonneg _)
            (mul_frobenius_norm_le_sqrt_of_mem_safetyRegion hε1 hx.1 Δ) 2
          rwa [mul_pow, Real.sq_sqrt (by linarith)] at h
        have hcoeff3 := norm_landingField_term3_coeff hε0 hlam hρ_pos hρ_half hρ_le_frac h2lam
        calc lam ^ 2 * ‖quarticPenaltyGrad x‖ ^ 2
            ≤ lam ^ 2 * ((1 + ε) * ‖Δ‖ ^ 2) := mul_le_mul_of_nonneg_left hp_sq (sq_nonneg lam)
          _ = (lam ^ 2 * (1 + ε)) * ‖Δ‖ ^ 2 := by ring
          _ ≤ ((12 * Lp / ρ ^ 2) * (γ / 20)) * ‖Δ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hcoeff3 (sq_nonneg _)
          _ = (12 * Lp / ρ ^ 2) * (γ / 20 * ‖Δ‖ ^ 2) := by ring
      have hmerit_scaled := mul_le_mul_of_nonneg_left hmerit_gap
        (show 0 ≤ 12 * Lp / ρ ^ 2 from
          div_nonneg (mul_nonneg (by norm_num) hLp_pos.le) (sq_nonneg ρ))
      linarith

/-! ### 5. Local Quadratic Growth via Ekeland's Variational Principle -/

private lemma stiefel_qg_on_projStiefel {n d r : ℕ} {L G ε μ δ fStar : ℝ}
    {S : Set (Matrix (Fin d) (Fin r) ℝ)} {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hsm : HasSmoothLocalObjectives L G ε f)
    (hpl : HasLocalRiemannianPL μ δ fStar S (globalObj f))
    (hbasin : HasLocalBasinMinOn δ fStar S (globalObj f))
    (hε34 : ε < 3 / 4)
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε ∩ Metric.cthickening δ S) :
    (5 / 64 : ℝ) * μ * Metric.infDist (projStiefel x) S ^ 2 ≤
      globalObj f (projStiefel x) - fStar := by
  have hε1 : ε < 1 := by linarith
  set g := globalObj f
  set x' := projStiefel x
  obtain ⟨hμ, hδ0, hS, hPL⟩ := (hasLocalRiemannianPL_def μ δ fStar S g).mp hpl
  obtain ⟨hS_ne, hS_eq⟩ := (isLocalMinSetWithValue_def g S fStar).mp hS
  have hS_sub : S ⊆ Matrix.stiefelMatrixSet (Fin d) (Fin r) := fun y hy ↦ by
    rw [hS_eq] at hy; exact hy.1
  have hg_lip := globalObj_hasLipschitzGrad hsm
  have hg_cont : Continuous g := ((hasSmoothLocalObjectives_def L G ε f).mp hsm).2.2.2.1.continuous
  have hx'_st : x' ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r) :=
    projStiefel_mem_stiefel_of_mem_safetyRegion hε1 hx.1
  have hinf_x' : Metric.infDist x' S ≤ Real.sqrt 2 * δ :=
    (infDist_projStiefel_le_sqrt_two_mul hε34.le hS_ne hS_sub hx.1).trans
      (mul_le_mul_of_nonneg_left (infDist_le_of_mem_cthickening hS_ne hδ0.le hx.2)
        (Real.sqrt_nonneg 2))
  set R : ℝ := (2 - Real.sqrt 2) * δ
  have hsq2_lt_two : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hR_pos : 0 < R := mul_pos (by linarith) hδ0
  set Bset : Set (Matrix (Fin d) (Fin r) ℝ) :=
    Matrix.stiefelMatrixSet (Fin d) (Fin r) ∩ Metric.closedBall x' R
  have hB_closed : IsClosed Bset := by
    have hst_closed : IsClosed (Matrix.stiefelMatrixSet (Fin d) (Fin r)) := by
      have heq : Matrix.stiefelMatrixSet (Fin d) (Fin r) =
          {z : Matrix (Fin d) (Fin r) ℝ | zᵀ * z = 1} := by
        ext z; exact Matrix.mem_stiefelMatrixSet_iff.trans Matrix.isOrthonormalCols_iff
      rw [heq]
      exact isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
    exact hst_closed.inter Metric.isClosed_closedBall
  have hB_ct : ∀ z ∈ Bset, z ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r) ∩
      Metric.cthickening (2 * δ) S := by
    intro z hz
    refine ⟨hz.1, mem_cthickening_of_infDist_le hS_ne ?_⟩
    have hdz : dist z x' ≤ R := Metric.mem_closedBall.mp hz.2
    have htri := Metric.infDist_le_infDist_add_dist (x := z) (y := x') (s := S)
    have hsum : Real.sqrt 2 * δ + R = 2 * δ := by simp only [R]; ring
    linarith
  have hB_ge : ∀ z ∈ Bset, fStar ≤ g z := fun z hz ↦
    (hasLocalBasinMinOn_def δ fStar S g).mp hbasin z (hB_ct z hz)
  have hx'_B : x' ∈ Bset := ⟨hx'_st, Metric.mem_closedBall_self hR_pos.le⟩
  let φ : Bset → ℝ := fun z ↦ Real.sqrt (g z.1 - fStar)
  have hφ_lsc : LowerSemicontinuous φ :=
    (((hg_cont.comp continuous_subtype_val).sub continuous_const).sqrt).lowerSemicontinuous
  have hφ_bdd : BddBelow (Set.range φ) := ⟨0, fun _ ⟨z, hz⟩ ↦ hz ▸ Real.sqrt_nonneg _⟩
  set c : ℝ := Real.sqrt (15 / 32 * μ)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨y, hy_le, hy_min⟩ :=
    @LowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist Bset _
      hB_closed.completeSpace_coe φ hφ_lsc hφ_bdd c hc_pos ⟨x', hx'_B⟩
  have hy_dichot : g y.1 = fStar ∨ dist y.1 x' = R := by
    by_contra hnot
    push Not at hnot
    have hg_pos : 0 < g y.1 - fStar :=
      sub_pos.mpr (lt_of_le_of_ne (hB_ge y.1 y.2) (Ne.symm hnot.1))
    have hdist_lt : dist y.1 x' < R := lt_of_le_of_ne (Metric.mem_closedBall.mp y.2.2) hnot.2
    set u := relGrad g y.1
    have hPL_y : g y.1 - fStar ≤ 1 / (2 * μ) * ‖u‖ ^ 2 :=
      (le_abs_self _).trans (hPL y.1 (hB_ct y.1 y.2))
    have h2μ_le : 2 * μ * (g y.1 - fStar) ≤ ‖u‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hPL_y (show 0 ≤ 2 * μ by positivity)
      have hid : 2 * μ * (1 / (2 * μ) * ‖u‖ ^ 2) = ‖u‖ ^ 2 := by field_simp [hμ.ne']
      linarith
    have hu_pos : 0 < ‖u‖ := by
      have hu_sq_pos : 0 < ‖u‖ ^ 2 := lt_of_lt_of_le (by positivity) h2μ_le
      nlinarith [norm_nonneg u]
    let w : ℝ → Matrix (Fin d) (Fin r) ℝ := fun t ↦ y.1 - t • u
    let z : ℝ → Matrix (Fin d) (Fin r) ℝ := fun t ↦ projStiefel (w t)
    set M : ℝ := (‖gradient g y.1‖ + 2 * L) * ‖u‖ ^ 2
    have hM_nn : 0 ≤ M := by
      have hL0 : 0 ≤ L := hg_lip.nonneg
      positivity
    set t₁ : ℝ := min (1 / (2 * (‖u‖ ^ 2 + 1)))
      (min (1 / (2 * (‖u‖ + 1)))
        (min ((R - dist y.1 x') / (2 * (‖u‖ + 1))) (‖u‖ ^ 2 / (2 * (M + 1)))))
    have ht₁_pos : 0 < t₁ := by
      refine lt_min (by positivity) (lt_min (by positivity) (lt_min ?_ (by positivity)))
      exact div_pos (sub_pos.mpr hdist_lt) (by positivity)
    set a : ℝ := Real.sqrt (g y.1 - fStar)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr hg_pos
    have ha_sq : a ^ 2 = g y.1 - fStar := Real.sq_sqrt hg_pos.le
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖u‖ ^ 2 - M * t ≤ 2 * a * c * (‖u‖ + t * ‖u‖ ^ 2) := by
      filter_upwards [Ioo_mem_nhdsGT ht₁_pos] with t ⟨ht0, ht_lt⟩
      have ht_b1 : t < 1 / (2 * (‖u‖ ^ 2 + 1)) := ht_lt.trans_le (min_le_left _ _)
      have ht_b2 : t < 1 / (2 * (‖u‖ + 1)) :=
        ht_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have ht_b3 : t < (R - dist y.1 x') / (2 * (‖u‖ + 1)) :=
        ht_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have ht_b4 : t < ‖u‖ ^ 2 / (2 * (M + 1)) :=
        ht_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have htu2 : t * (‖u‖ ^ 2 + 1) ≤ 1 / 2 := by
        have h := mul_le_mul_of_nonneg_right ht_b1.le (show 0 ≤ 2 * (‖u‖ ^ 2 + 1) by positivity)
        have hid : 1 / (2 * (‖u‖ ^ 2 + 1)) * (2 * (‖u‖ ^ 2 + 1)) = 1 := by
          field_simp [show (‖u‖ ^ 2 + 1 : ℝ) ≠ 0 by positivity]
        linarith
      have htu1 : t * ‖u‖ < 1 / 2 := by
        have h := mul_lt_mul_of_pos_right ht_b2 (show 0 < 2 * (‖u‖ + 1) by positivity)
        have hid : 1 / (2 * (‖u‖ + 1)) * (2 * (‖u‖ + 1)) = 1 := by
          field_simp [show (‖u‖ + 1 : ℝ) ≠ 0 by positivity]
        have hle : 2 * (t * ‖u‖) ≤ t * (2 * (‖u‖ + 1)) := by linarith
        linarith
      have hw_safe : w t ∈ safetyRegion d r (1 / 2) := by
        rw [mem_safetyRegion_iff, gram_sub_one_sub_smul_relGrad g y.2.1 t, norm_smul,
          Real.norm_of_nonneg (sq_nonneg t)]
        have h1 := mul_le_mul_of_nonneg_left (frob_norm_transpose_mul_self_le u) (sq_nonneg t)
        have ht_half : t ≤ 1 / 2 := by
          have : t * 1 ≤ t * (‖u‖ ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖u‖]) ht0.le
          linarith
        have htu2' : t * ‖u‖ ^ 2 ≤ 1 / 2 := by linarith
        calc t ^ 2 * ‖uᵀ * u‖ ≤ t ^ 2 * ‖u‖ ^ 2 := h1
          _ = t * (t * ‖u‖ ^ 2) := by ring
          _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) := mul_le_mul ht_half htu2' (by positivity) (by norm_num)
          _ ≤ 1 / 2 := by norm_num
      have hz_st : z t ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r) :=
        projStiefel_mem_stiefel_of_mem_safetyRegion (by norm_num) hw_safe
      have hzw : ‖z t - w t‖ ≤ t ^ 2 * ‖u‖ ^ 2 := by
        rw [norm_sub_rev]
        calc ‖w t - z t‖ ≤ ‖(w t)ᵀ * w t - 1‖ :=
              norm_sub_projStiefel_le_norm_gram_sub_one (by norm_num) hw_safe
          _ = t ^ 2 * ‖uᵀ * u‖ := by
              rw [gram_sub_one_sub_smul_relGrad g y.2.1 t, norm_smul,
                Real.norm_of_nonneg (sq_nonneg t)]
          _ ≤ t ^ 2 * ‖u‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (frob_norm_transpose_mul_self_le u) (sq_nonneg t)
      have hwy : ‖w t - y.1‖ = t * ‖u‖ := by simp [w, norm_smul, Real.norm_of_nonneg ht0.le]
      have hzy_le : ‖z t - y.1‖ ≤ t * ‖u‖ + t ^ 2 * ‖u‖ ^ 2 := by
        have htri : ‖z t - y.1‖ ≤ ‖z t - w t‖ + ‖w t - y.1‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (z t - w t) (w t - y.1)
        linarith
      have htu_sq_le : t ^ 2 * ‖u‖ ^ 2 ≤ (1 / 2 : ℝ) * (t * ‖u‖) := by
        calc t ^ 2 * ‖u‖ ^ 2 = (t * ‖u‖) * (t * ‖u‖) := by ring
          _ ≤ (1 / 2 : ℝ) * (t * ‖u‖) := mul_le_mul_of_nonneg_right htu1.le (by positivity)
      have hzy_le2 : ‖z t - y.1‖ ≤ 2 * t * ‖u‖ := by
        have hpos_tu : 0 ≤ t * ‖u‖ := by positivity
        linarith
      have hzy_pos : 0 < ‖z t - y.1‖ := by
        have htri : ‖w t - y.1‖ ≤ ‖w t - z t‖ + ‖z t - y.1‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (w t - z t) (z t - y.1)
        rw [norm_sub_rev (w t) (z t)] at htri
        have hpos_tu : 0 < t * ‖u‖ := mul_pos ht0 hu_pos
        linarith
      have hzy_ne : z t ≠ y.1 := fun h ↦ by simp [h] at hzy_pos
      have hz_B : z t ∈ Bset := by
        refine ⟨hz_st, Metric.mem_closedBall.mpr ?_⟩
        have h1 : 2 * t * ‖u‖ ≤ R - dist y.1 x' := by
          have h := mul_lt_mul_of_pos_right ht_b3 (show 0 < 2 * (‖u‖ + 1) by positivity)
          have hid : (R - dist y.1 x') / (2 * (‖u‖ + 1)) * (2 * (‖u‖ + 1)) = R - dist y.1 x' := by
            field_simp [show (‖u‖ + 1 : ℝ) ≠ 0 by positivity]
          have hle : 2 * t * ‖u‖ ≤ t * (2 * (‖u‖ + 1)) := by linarith
          linarith
        have htri := dist_triangle (z t) y.1 x'
        rw [dist_eq_norm (z t) y.1] at htri
        linarith
      have hek : a < Real.sqrt (g (z t) - fStar) + c * ‖z t - y.1‖ := by
        have h := hy_min ⟨z t, hz_B⟩ (fun h ↦ hzy_ne (congrArg Subtype.val h))
        simpa only [φ, Subtype.dist_eq, dist_eq_norm] using h
      set b : ℝ := Real.sqrt (g (z t) - fStar)
      have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
      have hb_sq : b ^ 2 = g (z t) - fStar := Real.sq_sqrt (sub_nonneg.mpr (hB_ge (z t) hz_B))
      have hupper := hg_lip.apply_le_add_inner_add_div_norm_sq y.1 (z t)
      have hinner_split : ⟪gradient g y.1, z t - y.1⟫_ℝ =
          ⟪gradient g y.1, z t - w t⟫_ℝ - t * ⟪gradient g y.1, u⟫_ℝ := by
        rw [show z t - y.1 = (z t - w t) - t • u by dsimp only [w]; abel, inner_sub_right,
          frob_inner_smul_right]
      have hinner_zw : ⟪gradient g y.1, z t - w t⟫_ℝ ≤ ‖gradient g y.1‖ * (t ^ 2 * ‖u‖ ^ 2) :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hzw (norm_nonneg _))
      have hinner_u : ‖u‖ ^ 2 ≤ ⟪gradient g y.1, u⟫_ℝ :=
        inner_gradient_relGrad_ge_norm_sq g y.2.1
      have hquad : L / 2 * ‖z t - y.1‖ ^ 2 ≤ 2 * L * t ^ 2 * ‖u‖ ^ 2 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hzy_le2 2
        have hL0 : 0 ≤ L := hg_lip.nonneg
        calc L / 2 * ‖z t - y.1‖ ^ 2 ≤ L / 2 * (2 * t * ‖u‖) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 2 * L * t ^ 2 * ‖u‖ ^ 2 := by ring
      have hdiff_sq : t * ‖u‖ ^ 2 - M * t ^ 2 ≤ a ^ 2 - b ^ 2 := by
        have h1 : t * ‖u‖ ^ 2 ≤ t * ⟪gradient g y.1, u⟫_ℝ :=
          mul_le_mul_of_nonneg_left hinner_u ht0.le
        simp only [M]
        linarith
      have hdiff_pos : 0 < t * ‖u‖ ^ 2 - M * t ^ 2 := by
        have h := mul_lt_mul_of_pos_right ht_b4 (show 0 < 2 * (M + 1) by positivity)
        have hid : ‖u‖ ^ 2 / (2 * (M + 1)) * (2 * (M + 1)) = ‖u‖ ^ 2 := by
          field_simp [show (M + 1 : ℝ) ≠ 0 by positivity]
        have h2M : 2 * (M * t) ≤ t * (2 * (M + 1)) := by linarith
        have hMt_lt : 2 * (M * t) < ‖u‖ ^ 2 := by linarith
        have hprod := mul_lt_mul_of_pos_right hMt_lt ht0
        have hpos_Mt : 0 ≤ M * t ^ 2 := mul_nonneg hM_nn (sq_nonneg t)
        linarith [show 2 * (M * t) * t = 2 * (M * t ^ 2) by ring]
      have hb_lt_a : b < a := lt_of_pow_lt_pow_left₀ 2 ha_pos.le (by linarith)
      have hab : t * ‖u‖ ^ 2 - M * t ^ 2 ≤ 2 * a * c * (t * ‖u‖ + t ^ 2 * ‖u‖ ^ 2) := by
        have h1 : a ^ 2 - b ^ 2 ≤ (a - b) * (2 * a) := by
          have hid : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
          rw [hid]
          exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h2 : a - b ≤ c * (t * ‖u‖ + t ^ 2 * ‖u‖ ^ 2) := by
          have hcm : c * ‖z t - y.1‖ ≤ c * (t * ‖u‖ + t ^ 2 * ‖u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hzy_le hc_pos.le
          linarith
        have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 2 * a)
        linarith [show c * (t * ‖u‖ + t ^ 2 * ‖u‖ ^ 2) * (2 * a) =
          2 * a * c * (t * ‖u‖ + t ^ 2 * ‖u‖ ^ 2) by ring]
      have hdiv : (‖u‖ ^ 2 - M * t) * t ≤ (2 * a * c * (‖u‖ + t * ‖u‖ ^ 2)) * t := by linarith
      exact le_of_mul_le_mul_right hdiv ht0
    have hcont_l : Continuous fun t : ℝ ↦ ‖u‖ ^ 2 - M * t :=
      continuous_const.sub (continuous_const.mul continuous_id)
    have hcont_r : Continuous fun t : ℝ ↦ 2 * a * c * (‖u‖ + t * ‖u‖ ^ 2) :=
      continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const))
    have hlim := le_of_tendsto_of_tendsto hcont_l.continuousWithinAt hcont_r.continuousWithinAt hev
    simp only [mul_zero, sub_zero, zero_mul, add_zero] at hlim
    have hu_le_2ac : ‖u‖ ≤ 2 * a * c := by
      have h : ‖u‖ * ‖u‖ ≤ (2 * a * c) * ‖u‖ := by linarith [sq ‖u‖]
      exact le_of_mul_le_mul_right h hu_pos
    have hu_sq_le : ‖u‖ ^ 2 ≤ (15 / 8 : ℝ) * μ * (g y.1 - fStar) := by
      have hsq := pow_le_pow_left₀ hu_pos.le hu_le_2ac 2
      have hc_sq : c ^ 2 = 15 / 32 * μ := Real.sq_sqrt (by positivity)
      have hid : (2 * a * c) ^ 2 = 4 * a ^ 2 * c ^ 2 := by ring
      rw [hid, ha_sq, hc_sq] at hsq
      linarith
    nlinarith
  have hc_sq : c ^ 2 = 15 / 32 * μ := Real.sq_sqrt (by positivity)
  have hy_ek : c * dist y.1 x' ≤ Real.sqrt (g x' - fStar) := by
    have h1 : Real.sqrt (g y.1 - fStar) + c * dist y.1 x' ≤ Real.sqrt (g x' - fStar) := by
      simpa only [φ, Subtype.dist_eq] using hy_le
    linarith [Real.sqrt_nonneg (g y.1 - fStar)]
  have hgx'_sq : c ^ 2 * dist y.1 x' ^ 2 ≤ g x' - fStar := by
    have hsq := pow_le_pow_left₀ (mul_nonneg hc_pos.le dist_nonneg) hy_ek 2
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr (hB_ge x' hx'_B))] at hsq
    exact hsq
  by_cases hdist_eq : dist y.1 x' = R
  · rw [hdist_eq] at hgx'_sq
    have h12 : 12 * Real.sqrt 2 ≤ 17 := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
    have hR_sq : (2 - Real.sqrt 2) ^ 2 = 6 - 4 * Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt zero_le_two]
    have hinf_sq : Metric.infDist x' S ^ 2 ≤ 2 * δ ^ 2 := by
      have hsq := pow_le_pow_left₀ Metric.infDist_nonneg hinf_x' 2
      rwa [mul_pow, Real.sq_sqrt zero_le_two] at hsq
    have hstep1 : (15 / 64 : ℝ) * (6 - 4 * Real.sqrt 2) * μ * Metric.infDist x' S ^ 2 ≤
        c ^ 2 * R ^ 2 := by
      rw [hc_sq, show R ^ 2 = (2 - Real.sqrt 2) ^ 2 * δ ^ 2 by simp only [R, mul_pow], hR_sq]
      have hpos : 0 ≤ 6 - 4 * Real.sqrt 2 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hinf_sq
        (show 0 ≤ (15 / 64 : ℝ) * (6 - 4 * Real.sqrt 2) * μ from
          mul_nonneg (mul_nonneg (by norm_num) hpos) hμ.le)
      calc (15 / 64 : ℝ) * (6 - 4 * Real.sqrt 2) * μ * Metric.infDist x' S ^ 2
          ≤ (15 / 64 : ℝ) * (6 - 4 * Real.sqrt 2) * μ * (2 * δ ^ 2) := hmul
        _ = 15 / 32 * μ * ((6 - 4 * Real.sqrt 2) * δ ^ 2) := by ring
    have h5 : (5 : ℝ) / 64 ≤ (15 / 64 : ℝ) * (6 - 4 * Real.sqrt 2) := by linarith
    have hstep2 : (5 / 64 : ℝ) * μ ≤ (15 / 64 : ℝ) * (6 - 4 * Real.sqrt 2) * μ :=
      mul_le_mul_of_nonneg_right h5 hμ.le
    exact ((mul_le_mul_of_nonneg_right hstep2 (sq_nonneg _)).trans hstep1).trans hgx'_sq
  · have hg_eq : g y.1 = fStar := hy_dichot.resolve_right hdist_eq
    have hdist_lt : dist y.1 x' < R := lt_of_le_of_ne (Metric.mem_closedBall.mp y.2.2) hdist_eq
    have hy_localMin : IsLocalMinOn g (Matrix.stiefelMatrixSet (Fin d) (Fin r)) y.1 := by
      change ∀ᶠ z in 𝓝[Matrix.stiefelMatrixSet (Fin d) (Fin r)] y.1, g y.1 ≤ g z
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds y.1 (sub_pos.mpr hdist_lt)] with z hz hz_st
      have hz_B : z ∈ Bset := by
        refine ⟨hz_st, Metric.mem_closedBall.mpr ?_⟩
        have h1 : dist z y.1 < R - dist y.1 x' := Metric.mem_ball.mp hz
        linarith [dist_triangle z y.1 x']
      rw [hg_eq]
      exact hB_ge z hz_B
    have hy_S : y.1 ∈ S := by rw [hS_eq]; exact ⟨y.2.1, hy_localMin, hg_eq⟩
    have hinf_le : Metric.infDist x' S ≤ dist y.1 x' := by
      rw [dist_comm]; exact Metric.infDist_le_dist_of_mem hy_S
    have hsq := pow_le_pow_left₀ Metric.infDist_nonneg hinf_le 2
    rw [hc_sq] at hgx'_sq
    have hmul1 : (5 / 64 : ℝ) * μ * Metric.infDist x' S ^ 2 ≤
        (15 / 32 : ℝ) * μ * Metric.infDist x' S ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hmul2 : (15 / 32 : ℝ) * μ * Metric.infDist x' S ^ 2 ≤
        (15 / 32 : ℝ) * μ * dist y.1 x' ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    exact (hmul1.trans hmul2).trans hgx'_sq

/-- Local quadratic growth on $\mathrm{St}(d,r)^\epsilon \cap \mathcal{D}(\mathcal{S}, \delta)$:
for $0 \le \epsilon < \frac{3}{4}$, $\lambda > 0$, and $\gamma \ge \gamma_{\mathrm{lb}}$,
$$\frac{\mu' \rho^2}{4}\mathrm{dist}(x, \mathcal{S})^2 \le
  \mathcal{L}(x) - f_{\mathcal{S}}^*.$$ -/
theorem meritFunc_qg_on_safetyRegion {n d r : ℕ}
    {L G ε lam γ μ δ fStar : ℝ} {S : Set (Matrix (Fin d) (Fin r) ℝ)}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hsm : HasSmoothLocalObjectives L G ε f)
    (hpl : HasLocalRiemannianPL μ δ fStar S (globalObj f))
    (hbasin : HasLocalBasinMinOn δ fStar S (globalObj f))
    (hε0 : 0 ≤ ε) (hε34 : ε < 3 / 4) (hlam : 0 < lam)
    (hγ : gammaLowerBound L lam ε (globalObj f) ≤ γ)
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε ∩ Metric.cthickening δ S) :
    plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε *
      meritRho γ lam ε ^ 2 / 4 * Metric.infDist x S ^ 2 ≤
      meritFunc γ (globalObj f) x - fStar := by
  set g := globalObj f
  set Lp := combinedLip L γ lam ε f
  set hatL := gradLipBound L ε g
  set μ' := plMeritFactor μ Lp hatL lam ε
  set ρ := meritRho γ lam ε
  set x' := projStiefel x
  obtain ⟨hμ, _, hS, _⟩ := (hasLocalRiemannianPL_def μ δ fStar S g).mp hpl
  have hLp_pos : 0 < Lp := combinedLip_pos γ lam hsm
  have hγ_pos : 0 < γ := gamma_pos hsm hε34 hlam hγ
  have hρ_pos : 0 < ρ := meritRho_pos hγ_pos hlam hε0
  have hρ_half : ρ ≤ 1 / 2 := meritRho_le_half γ lam ε
  have hε1 : ε < 1 := by linarith
  have hμ'_pos : 0 < μ' := plMeritFactor_pos hμ hLp_pos hlam hε1
  have hμ'_le : μ' ≤ μ := plMeritFactor_le_mu hμ hLp_pos hlam hε1
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain ⟨⟨s, hs⟩, hS_eq⟩ := (isLocalMinSetWithValue_def g S fStar).mp hS
    have hxs : x = s := Subsingleton.elim x s
    have hs_mem : s ∈ Matrix.stiefelMatrixSet (Fin d) (Fin 0) ∧
        IsLocalMinOn g (Matrix.stiefelMatrixSet (Fin d) (Fin 0)) s ∧ g s = fStar := by
      rwa [hS_eq] at hs
    rw [hxs, Metric.infDist_zero_of_mem hs, zero_pow two_ne_zero, mul_zero,
      meritFunc_eq_on_stiefel γ g hs_mem.1, hs_mem.2.2, sub_self]
  · have hqg_st := stiefel_qg_on_projStiefel hsm hpl hbasin hε34 hx
    rcases eq_or_lt_of_le hε0 with rfl | hε_pos
    · have hx_st : x ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r) := by
        have h0 : ‖xᵀ * x - 1‖ = 0 := le_antisymm (mem_safetyRegion_iff.mp hx.1) (norm_nonneg _)
        rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
        exact sub_eq_zero.mp (norm_eq_zero.mp h0)
      have hx'_eq : x' = x := projStiefel_eq_self_of_mem_stiefel hx_st
      rw [show projStiefel x = x from hx'_eq] at hqg_st
      rw [meritFunc_eq_on_stiefel γ g hx_st]
      have hcoeff : μ' * ρ ^ 2 / 4 ≤ (5 / 64 : ℝ) * μ := by
        have hρ_sq : ρ ^ 2 ≤ 1 / 4 := by nlinarith
        nlinarith
      exact (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)).trans hqg_st
    · have hrd : r ≤ d := (rank_eq_and_le_of_mem_safetyRegion hε1 hx.1).2
      have h2lam : 2 * lam ≤ Lp :=
        two_mul_lam_le_combinedLip_of_pos_rank γ hsm hr hrd hε_pos hε1 hlam.le
      have hmerit_gap := meritFunc_sub_g_proj_ge hsm hε34 hlam hγ hx.1
      have hmerit_γ : γ / 20 * (2 - ε) ^ 2 * ‖x - x'‖ ^ 2 ≤ meritFunc γ g x - g x' := by
        have h2nd_nn : 0 ≤ (2 / 5) * hatL ^ 2 * (1 + ε) ^ 2 / (lam * (3 - 4 * ε) * (1 - ε)) :=
          div_nonneg (by positivity) (mul_pos (mul_pos hlam (by linarith)) (by linarith)).le
        have h1 : γ / 20 * ‖xᵀ * x - 1‖ ^ 2 ≤ meritFunc γ g x - g x' :=
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h2nd_nn) (sq_nonneg _)).trans
            hmerit_gap
        have hdist_sq := pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _))
          (mul_norm_sub_projStiefel_le_norm_gram_sub_one hε1 hx.1) 2
        rw [mul_pow] at hdist_sq
        calc γ / 20 * (2 - ε) ^ 2 * ‖x - x'‖ ^ 2
            = γ / 20 * ((2 - ε) ^ 2 * ‖x - projStiefel x‖ ^ 2) := by dsimp only [x']; ring
          _ ≤ γ / 20 * ‖xᵀ * x - 1‖ ^ 2 := mul_le_mul_of_nonneg_left hdist_sq (by positivity)
          _ ≤ meritFunc γ g x - g x' := h1
      have hinf_split : Metric.infDist x S ^ 2 ≤
          5 * ‖x - x'‖ ^ 2 + (5 / 4 : ℝ) * Metric.infDist x' S ^ 2 := by
        have htri : Metric.infDist x S ≤ ‖x - x'‖ + Metric.infDist x' S := by
          have h := Metric.infDist_le_infDist_add_dist (x := x) (y := x') (s := S)
          rw [dist_eq_norm] at h; linarith
        have hsq := pow_le_pow_left₀ Metric.infDist_nonneg htri 2
        nlinarith [sq_nonneg (2 * ‖x - x'‖ - Metric.infDist x' S / 2)]
      have hμ'_ub : μ' ≤ 2 * lam ^ 2 * (1 - ε) ^ 2 / Lp := by
        rw [show μ' = plMeritFactor μ Lp hatL lam ε from rfl, plMeritFactor_def]
        have hden_pos : 0 < 2 * μ * lam ^ 2 * (1 - ε) ^ 2 :=
          mul_pos (mul_pos (mul_pos zero_lt_two hμ) (sq_pos_of_pos hlam))
            (sq_pos_of_pos (by linarith))
        have hmax_ge : Lp / (2 * lam ^ 2 * (1 - ε) ^ 2) ≤
            max (1 / μ) ((2 * (3 + 2 * ε) ^ 2 * hatL ^ 2 + μ * Lp) /
              (2 * μ * lam ^ 2 * (1 - ε) ^ 2)) := by
          refine le_trans ?_ (le_max_right _ _)
          have heq : Lp / (2 * lam ^ 2 * (1 - ε) ^ 2) =
              (μ * Lp) / (2 * μ * lam ^ 2 * (1 - ε) ^ 2) := by
            field_simp [hμ.ne', hlam.ne', (show 1 - ε ≠ 0 by linarith)]
          rw [heq]
          exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hden_pos.le
        exact (inv_anti₀ (div_pos hLp_pos (by positivity)) hmax_ge).trans_eq (inv_div _ _)
      have hρ_le_frac : ρ ≤ γ / (4 * lam * (1 + ε)) := by
        rw [show ρ = meritRho γ lam ε from rfl, meritRho_def]; exact min_le_right _ _
      have h1pe_ne : 1 + ε ≠ 0 := by linarith
      have hρ_sq_ub : ρ ^ 2 ≤ γ / (8 * lam * (1 + ε)) := by
        have h := mul_le_mul hρ_half hρ_le_frac hρ_pos.le (by positivity)
        have hid : (1 / 2 : ℝ) * (γ / (4 * lam * (1 + ε))) = γ / (8 * lam * (1 + ε)) := by
          field_simp [hlam.ne', h1pe_ne]; ring
        linarith [show ρ * ρ = ρ ^ 2 from (sq ρ).symm]
      have hcoeff_norm : (5 / 4 : ℝ) * (μ' * ρ ^ 2) ≤ γ / 20 * (2 - ε) ^ 2 := by
        have h1 : μ' * ρ ^ 2 ≤ (lam / Lp) * ((1 - ε) ^ 2 / (4 * (1 + ε))) * γ := by
          calc μ' * ρ ^ 2
              ≤ (2 * lam ^ 2 * (1 - ε) ^ 2 / Lp) * (γ / (8 * lam * (1 + ε))) :=
                mul_le_mul hμ'_ub hρ_sq_ub (sq_nonneg ρ) (by positivity)
            _ = (lam / Lp) * ((1 - ε) ^ 2 / (4 * (1 + ε))) * γ := by
                field_simp [hLp_pos.ne', hlam.ne', h1pe_ne]; ring
        have h2 : μ' * ρ ^ 2 ≤ ((1 - ε) ^ 2 / (8 * (1 + ε))) * γ := by
          have hlam_Lp : lam / Lp ≤ 1 / 2 := by rw [div_le_iff₀ hLp_pos]; linarith
          calc μ' * ρ ^ 2 ≤ (lam / Lp) * ((1 - ε) ^ 2 / (4 * (1 + ε))) * γ := h1
            _ ≤ (1 / 2) * ((1 - ε) ^ 2 / (4 * (1 + ε))) * γ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hlam_Lp (by positivity)) hγ_pos.le
            _ = ((1 - ε) ^ 2 / (8 * (1 + ε))) * γ := by
                field_simp [h1pe_ne]; ring
        have h3 : (5 / 4 : ℝ) * ((1 - ε) ^ 2 / (8 * (1 + ε))) ≤ (2 - ε) ^ 2 / 20 := by
          rw [show (5 / 4 : ℝ) * ((1 - ε) ^ 2 / (8 * (1 + ε))) =
              (5 * (1 - ε) ^ 2) / (32 * (1 + ε)) by field_simp [h1pe_ne]; ring,
            div_le_div_iff₀ (by positivity) (by positivity)]
          have hpoly : 0 ≤ 8 * (1 + ε) * (2 - ε) ^ 2 - 25 * (1 - ε) ^ 2 := by
            have hid : 8 * (1 + ε) * (2 - ε) ^ 2 - 25 * (1 - ε) ^ 2 =
                8 * ε ^ 3 + ε * (50 - 49 * ε) + 7 := by ring
            rw [hid]
            have h50 : 0 ≤ 50 - 49 * ε := by linarith
            positivity
          linarith
        have h4 : (5 / 4 : ℝ) * (μ' * ρ ^ 2) ≤ ((2 - ε) ^ 2 / 20) * γ :=
          (mul_le_mul_of_nonneg_left h2 (by positivity)).trans
            ((by ring : _ = ((5 / 4 : ℝ) * ((1 - ε) ^ 2 / (8 * (1 + ε)))) * γ).trans_le
              (mul_le_mul_of_nonneg_right h3 hγ_pos.le))
        linarith
      have hcoeff_inf : (5 / 4 : ℝ) * (μ' * ρ ^ 2 / 4) ≤ (5 / 64 : ℝ) * μ := by
        have hρ_sq : ρ ^ 2 ≤ 1 / 4 := by nlinarith
        nlinarith
      calc μ' * ρ ^ 2 / 4 * Metric.infDist x S ^ 2
          ≤ μ' * ρ ^ 2 / 4 * (5 * ‖x - x'‖ ^ 2 + (5 / 4 : ℝ) * Metric.infDist x' S ^ 2) :=
            mul_le_mul_of_nonneg_left hinf_split (by positivity)
        _ = (5 / 4 : ℝ) * (μ' * ρ ^ 2) * ‖x - x'‖ ^ 2 +
              (5 / 4 : ℝ) * (μ' * ρ ^ 2 / 4) * Metric.infDist x' S ^ 2 := by ring
        _ ≤ γ / 20 * (2 - ε) ^ 2 * ‖x - x'‖ ^ 2 +
              (5 / 64 : ℝ) * μ * Metric.infDist x' S ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right hcoeff_norm (sq_nonneg _))
              (mul_le_mul_of_nonneg_right hcoeff_inf (sq_nonneg _))
        _ ≤ (meritFunc γ g x - g x') + (g x' - fStar) := add_le_add hmerit_γ hqg_st
        _ = meritFunc γ g x - fStar := by ring

/-- Nonnegativity of the merit excess $\mathcal{L}(x) \ge f_{\mathcal{S}}^*$ on
$\mathrm{St}(d,r)^\epsilon \cap \mathcal{D}(\mathcal{S}, \delta)$. -/
theorem fStar_le_meritFunc_of_mem_safetyRegion {n d r : ℕ}
    {L G ε lam γ μ δ fStar : ℝ} {S : Set (Matrix (Fin d) (Fin r) ℝ)}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hsm : HasSmoothLocalObjectives L G ε f)
    (hpl : HasLocalRiemannianPL μ δ fStar S (globalObj f))
    (hbasin : HasLocalBasinMinOn δ fStar S (globalObj f))
    (hε0 : 0 ≤ ε) (hε34 : ε < 3 / 4) (hlam : 0 < lam)
    (hγ : gammaLowerBound L lam ε (globalObj f) ≤ γ)
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε ∩ Metric.cthickening δ S) :
    fStar ≤ meritFunc γ (globalObj f) x := by
  have hμ : 0 < μ := ((hasLocalRiemannianPL_def μ δ fStar S (globalObj f)).mp hpl).1
  have hρ_pos : 0 < meritRho γ lam ε := meritRho_pos (gamma_pos hsm hε34 hlam hγ) hlam hε0
  have hμ'_pos : 0 < plMeritFactor μ (combinedLip L γ lam ε f)
      (gradLipBound L ε (globalObj f)) lam ε :=
    plMeritFactor_pos hμ (combinedLip_pos γ lam hsm) hlam (by linarith)
  have hqg := meritFunc_qg_on_safetyRegion hsm hpl hbasin hε0 hε34 hlam hγ hx
  nlinarith [show 0 ≤ plMeritFactor μ (combinedLip L γ lam ε f)
    (gradLipBound L ε (globalObj f)) lam ε * meritRho γ lam ε ^ 2 / 4 *
    Metric.infDist x S ^ 2 by positivity]

end Papers.arxiv_2405_11590

end

end
