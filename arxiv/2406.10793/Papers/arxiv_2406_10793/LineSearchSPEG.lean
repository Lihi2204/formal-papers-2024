module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-xiang Yuan, Yi Zhang, "Symplectic
   Extra-gradient Type Method for Solving General Non-monotone Inclusion Problem",
   arXiv:2406.10793, https://arxiv.org/abs/2406.10793. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10793.Defs

import Papers.arxiv_2406_10793.LineSearch

/-!
# Line Search Framework for SPEG+ and Planar Spiral Witness (`arxiv-2406.10793`)

Formalizes `coro:linesearchspeg+` (`Manuscript.tex:1005-1020`) and the non-monotone cohypomonotone
planar spiral witness (Eq. (36) `eq:seg+linesearchoriginal`, `Manuscript.tex:809-832`) of
Ya-xiang Yuan and Yi Zhang, *Symplectic Extra-gradient Type Method for Solving General
Non-monotone Inclusion Problem* (`arXiv:2406.10793`), under standard Lean axioms.

## Main declarations & source correspondence

- `Manuscript.tex:1005-1020` (`coro:linesearchspeg+`): `lineSearchSPEGSum`, `lineSearchSPEGLyap`,
  `lineSearchSPEG_lyap_diff_le`, `lineSearchSPEG_rate`, plus counterexamples
  `lineSearchSPEG_alpha_denom_counterexample` (`L1014`) and
  `lineSearchSPEG_gap_extra_r_counterexample` (`L1016`).
- `Manuscript.tex:809-832` (Eq. (36) `eq:seg+linesearchoriginal`):
  `lineSearchSEG_planarSpiral_witness` (requires `LineSearchSEG` rates).
-/

public section

namespace Papers.arxiv_2406_10793

open Filter Metric MonotoneOperator Optimization Topology VariationalAnalysis
open scoped InnerProductSpace

section Helpers

private lemma le_mul_infDist_sq_of_forall_mem {H : Type*} [NormedAddCommGroup H] {S : Set H}
    (hS : S.Nonempty) {z₀ : H} {c K : ℝ} (hK : 0 ≤ K) (h : ∀ y ∈ S, c ≤ K * ‖z₀ - y‖ ^ 2) :
    c ≤ K * infDist z₀ S ^ 2 := by
  have hcont : Continuous fun ε : ℝ ↦ K * (infDist z₀ S + ε) ^ 2 := by fun_prop
  have htend : Tendsto (fun ε : ℝ ↦ K * (infDist z₀ S + ε) ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (K * infDist z₀ S ^ 2)) := by
    simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine ge_of_tendsto htend ?_; filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨y, hy, hdist⟩ := (infDist_lt_iff hS).mp (lt_add_of_pos_right _ hε)
  rw [dist_eq_norm] at hdist
  exact (h y hy).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist.le 2) hK)

end Helpers

/-! ## Line Search SPEG+ Convergence and Counterexamples -/

section LineSearchSPEG

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Cumulative inverse-Lipschitz sum `\sum_{i=0}^{k-1} L_i^{-1}` for line-search SPEG+. -/
noncomputable def lineSearchSPEGSum (L : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, (L i)⁻¹

/-- Lyapunov function `\mathcal{E}_{\mathrm{SPEG}}(k)` for line-search SPEG+. -/
noncomputable def lineSearchSPEGLyap (F : H → H) (C : Set H) (α L : ℕ → ℝ) (r D : ℝ)
    (z₀ z_star : H) (k : ℕ) : ℝ :=
  (D / 4) * (lineSearchSPEGSum L k) ^ 2 *
      ‖F (lineSearchSPEGZ F C α L r D z₀ k) + lineSearchSPEGCTilde F C α L r D z₀ k‖ ^ 2 +
    (D * r / 2) * lineSearchSPEGSum L k *
      ⟪F (lineSearchSPEGZ F C α L r D z₀ k) + lineSearchSPEGCTilde F C α L r D z₀ k,
        lineSearchSPEGZ F C α L r D z₀ k - lineSearchSPEGU F C α L r D z₀ k⟫_ℝ +
    ((r ^ 3 - r ^ 2) / 2) * ‖lineSearchSPEGU F C α L r D z₀ k - z_star‖ ^ 2

theorem lineSearchSPEGSum_def (L : ℕ → ℝ) (k : ℕ) :
    lineSearchSPEGSum L k = ∑ i ∈ Finset.range k, (L i)⁻¹ := (rfl)
theorem lineSearchSPEGLyap_def (F : H → H) (C : Set H) (α L : ℕ → ℝ) (r D : ℝ) (z₀ z_star : H)
    (k : ℕ) : lineSearchSPEGLyap F C α L r D z₀ z_star k =
      (D / 4) * (lineSearchSPEGSum L k) ^ 2 *
          ‖F (lineSearchSPEGZ F C α L r D z₀ k) + lineSearchSPEGCTilde F C α L r D z₀ k‖ ^ 2 +
        (D * r / 2) * lineSearchSPEGSum L k *
          ⟪F (lineSearchSPEGZ F C α L r D z₀ k) + lineSearchSPEGCTilde F C α L r D z₀ k,
            lineSearchSPEGZ F C α L r D z₀ k - lineSearchSPEGU F C α L r D z₀ k⟫_ℝ +
        ((r ^ 3 - r ^ 2) / 2) * ‖lineSearchSPEGU F C α L r D z₀ k - z_star‖ ^ 2 := (rfl)
@[simp] theorem lineSearchSPEGSum_zero (L : ℕ → ℝ) : lineSearchSPEGSum L 0 = 0 := by
  simp [lineSearchSPEGSum_def]
@[simp] theorem lineSearchSPEGSum_succ (L : ℕ → ℝ) (k : ℕ) :
    lineSearchSPEGSum L (k + 1) = lineSearchSPEGSum L k + (L k)⁻¹ := by
  simp [lineSearchSPEGSum_def, Finset.sum_range_succ]
@[simp] theorem lineSearchSPEGLyap_zero (F : H → H) (C : Set H) (α L : ℕ → ℝ) (r D : ℝ)
    (z₀ z_star : H) :
    lineSearchSPEGLyap F C α L r D z₀ z_star 0 = ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 := by
  simp [lineSearchSPEGLyap_def]

/-- Nonnegativity of `lineSearchSPEGSum L k` when `0 < L i` for all `i`. -/
theorem lineSearchSPEGSum_nonneg {L : ℕ → ℝ} (hL : ∀ k, 0 < L k) (k : ℕ) :
    0 ≤ lineSearchSPEGSum L k := by
  rw [lineSearchSPEGSum_def]; exact Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (hL i).le

/-- Strict positivity of `lineSearchSPEGSum L k` for `1 ≤ k` when `0 < L i` for all `i`. -/
theorem lineSearchSPEGSum_pos {L : ℕ → ℝ} (hL : ∀ k, 0 < L k) {k : ℕ} (hk : 1 ≤ k) :
    0 < lineSearchSPEGSum L k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [Nat.add_comm 1 m, lineSearchSPEGSum_succ]
  have := lineSearchSPEGSum_nonneg hL m; have : 0 < (L m)⁻¹ := inv_pos.mpr (hL m); linarith

private lemma lineSearchSPEG_s_terms_eq (f₀ f₁ fh c₀ c₁ ch : H) {m r s D : ℝ} (hmr : m + r ≠ 0) :
    (D * (m + 1) ^ 2 * s / 2) * ‖f₁ + c₁‖ ^ 2 - (D * m ^ 2 * s / 2) * ‖f₀ + c₀‖ ^ 2 +
        (D ^ 2 * (2 * m + r + 1) / 2) * ‖f₁ + c₁‖ ^ 2 -
        D * (m + r) ^ 2 * s * ⟪f₁ + c₁, fh + c₁⟫_ℝ + D * m * (m + r) * s * ⟪f₀, fh + c₁⟫_ℝ +
        D * m ^ 2 * s * ⟪c₀, f₀⟫_ℝ + D * m * (m + r) * s * ⟪c₀, ch⟫_ℝ =
      -(D / 2) * ((r - 1) * s - D) * (2 * m + r + 1) * ‖f₁ + c₁‖ ^ 2 -
        (D * s / 2) * ‖(m + r) • ch - m • c₀‖ ^ 2 +
        (D * s / 2) * ((m + r) ^ 2 * ‖f₁ - fh‖ ^ 2 -
          (m + r) ^ 2 * ‖(m / (m + r)) • f₀ - fh - c₁‖ ^ 2 + (m + r) ^ 2 * ‖ch‖ ^ 2) := by
  have h3 : ‖(m + r) • ch - m • c₀‖ ^ 2 =
      (m + r) ^ 2 * ‖ch‖ ^ 2 - 2 * ((m + r) * m) * ⟪ch, c₀⟫_ℝ + m ^ 2 * ‖c₀‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]; ring
  have h5 : ‖(m / (m + r)) • f₀ - fh - c₁‖ ^ 2 =
      (m / (m + r)) ^ 2 * ‖f₀‖ ^ 2 - 2 * (m / (m + r)) * ⟪f₀, fh + c₁⟫_ℝ +
        (‖fh‖ ^ 2 + 2 * ⟪fh, c₁⟫_ℝ + ‖c₁‖ ^ 2) := by
    rw [sub_sub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, norm_add_sq_real]; ring
  have h6 : ⟪f₁ + c₁, fh + c₁⟫_ℝ = ⟪f₁, fh⟫_ℝ + ⟪f₁, c₁⟫_ℝ + ⟪fh, c₁⟫_ℝ + ‖c₁‖ ^ 2 := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_comm c₁ fh]; ring
  rw [norm_add_sq_real f₁ c₁, norm_add_sq_real f₀ c₀, h3, norm_sub_sq_real f₁ fh, h5, h6,
    inner_add_right f₀ fh c₁, real_inner_comm c₀ f₀, real_inner_comm c₀ ch]
  field_simp [hmr]; ring

private lemma lineSearchSPEG_lyap_diff_alg (z₀ z₁ zh c₀ c₁ ch u₀ u₁ f₀ f₁ fh z_star : H)
    {m r s D : ℝ} (hr0 : r ≠ 0) (hmr : m + r ≠ 0) (hu₁ : u₁ = u₀ - (D / r) • (f₁ + c₁))
    (hrel_a : m • (z₁ - z₀) = r • (u₀ - z₁) - ((m + r) * s) • (fh + c₁))
    (hrel_b : r • (z₀ - u₀) = -((m + r) • (z₁ - z₀)) - ((m + r) * s) • (fh + c₁))
    (hzh_rel : z₁ + s • (fh + c₁) = zh + ((m * s) / (m + r)) • f₀ + s • ch) :
    ((D * (m + 1) ^ 2 * s / 2) * ‖f₁ + c₁‖ ^ 2 + D * r * (m + 1) * ⟪f₁ + c₁, z₁ - u₁⟫_ℝ +
        ((r ^ 3 - r ^ 2) / 2) * ‖u₁ - z_star‖ ^ 2) -
      ((D * m ^ 2 * s / 2) * ‖f₀ + c₀‖ ^ 2 + D * r * m * ⟪f₀ + c₀, z₀ - u₀⟫_ℝ +
        ((r ^ 3 - r ^ 2) / 2) * ‖u₀ - z_star‖ ^ 2) =
    -(D / 2) * ((r - 1) * s - D) * (2 * m + r + 1) * ‖f₁ + c₁‖ ^ 2 -
      (D * s / 2) * ‖(m + r) • ch - m • c₀‖ ^ 2 +
      (D * s / 2) * ((m + r) ^ 2 * ‖f₁ - fh‖ ^ 2 -
        (m + r) ^ 2 * ‖(m / (m + r)) • f₀ - fh - c₁‖ ^ 2 + (m + r) ^ 2 * ‖ch‖ ^ 2) -
      D * r * (r - 1) * ⟪f₁ + c₁, z₁ - z_star⟫_ℝ - D * m * (m + r) * ⟪f₁ - f₀, z₁ - z₀⟫_ℝ -
      D * m * (m + r) * ⟪c₁, z₁ - z₀⟫_ℝ + D * m * (m + r) * ⟪c₀, zh - z₀⟫_ℝ := by
  let T₁ : H := f₁ + c₁; let T₀ : H := f₀ + c₀
  have hz₁u₀ : r * ⟪T₁, z₁ - u₀⟫_ℝ = -m * ⟪T₁, z₁ - z₀⟫_ℝ - (m + r) * s * ⟪T₁, fh + c₁⟫_ℝ := by
    have hr_mul : r • (z₁ - u₀) = -m • (z₁ - z₀) - ((m + r) * s) • (fh + c₁) := by
      calc r • (z₁ - u₀) = -(r • (u₀ - z₁)) := by rw [← smul_neg, neg_sub]
        _ = -(m • (z₁ - z₀) + ((m + r) * s) • (fh + c₁)) := by rw [hrel_a]; abel
        _ = _ := by rw [neg_smul]; abel
    have h := congrArg (⟪T₁, ·⟫_ℝ) hr_mul
    simp only [inner_sub_right, real_inner_smul_right, neg_smul, inner_neg_right] at h ⊢; linarith
  have hz₀u₀ : r * ⟪T₀, z₀ - u₀⟫_ℝ =
      -(m + r) * ⟪T₀, z₁ - z₀⟫_ℝ - (m + r) * s * ⟪T₀, fh + c₁⟫_ℝ := by
    have h := congrArg (⟪T₀, ·⟫_ℝ) hrel_b
    simp only [inner_sub_right, real_inner_smul_right, inner_neg_right] at h ⊢; linarith
  have hcombine_u : D * r * (m + 1) * ⟪T₁, z₁ - u₁⟫_ℝ - D * r * m * ⟪T₀, z₀ - u₀⟫_ℝ +
        ((r ^ 3 - r ^ 2) / 2) * (‖u₁ - z_star‖ ^ 2 - ‖u₀ - z_star‖ ^ 2) =
      (D ^ 2 * (2 * m + r + 1) / 2) * ‖T₁‖ ^ 2 - D * r * (r - 1) * ⟪T₁, z₁ - z_star⟫_ℝ -
        D * m * (m + r) * ⟪T₁ - T₀, z₁ - z₀⟫_ℝ -
        D * (m + r) ^ 2 * s * ⟪T₁, fh + c₁⟫_ℝ + D * m * (m + r) * s * ⟪T₀, fh + c₁⟫_ℝ := by
    rw [show ((r ^ 3 - r ^ 2) / 2) * (‖u₁ - z_star‖ ^ 2 - ‖u₀ - z_star‖ ^ 2) =
        -D * r * (r - 1) * ⟪T₁, u₀ - z_star⟫_ℝ + (D ^ 2 * (r - 1) / 2) * ‖T₁‖ ^ 2 by
        rw [show u₁ - z_star = (u₀ - z_star) - (D / r) • T₁ by rw [hu₁]; abel, norm_sub_sq_real,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
          real_inner_comm (u₀ - z_star) T₁]; field_simp [hr0]; ring,
      show ⟪T₁, z₁ - u₁⟫_ℝ = ⟪T₁, z₁ - u₀⟫_ℝ + (D / r) * ‖T₁‖ ^ 2 by
        rw [show z₁ - u₁ = (z₁ - u₀) + (D / r) • T₁ by rw [hu₁]; abel, inner_add_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq],
      show ⟪T₁, u₀ - z_star⟫_ℝ = ⟪T₁, z₁ - z_star⟫_ℝ - ⟪T₁, z₁ - u₀⟫_ℝ by
        rw [show u₀ - z_star = (z₁ - z_star) - (z₁ - u₀) by abel, inner_sub_right],
      show D * r * (m + 1) * (⟪T₁, z₁ - u₀⟫_ℝ + (D / r) * ‖T₁‖ ^ 2) -
          D * r * m * ⟪T₀, z₀ - u₀⟫_ℝ +
          (-D * r * (r - 1) * (⟪T₁, z₁ - z_star⟫_ℝ - ⟪T₁, z₁ - u₀⟫_ℝ) +
            (D ^ 2 * (r - 1) / 2) * ‖T₁‖ ^ 2) =
        D * (m + r) * (r * ⟪T₁, z₁ - u₀⟫_ℝ) - D * m * (r * ⟪T₀, z₀ - u₀⟫_ℝ) +
          (D ^ 2 * (2 * m + r + 1) / 2) * ‖T₁‖ ^ 2 - D * r * (r - 1) * ⟪T₁, z₁ - z_star⟫_ℝ by
        field_simp [hr0]; ring,
      hz₁u₀, hz₀u₀, inner_sub_left]; ring
  have hT_split : -D * m * (m + r) * ⟪T₁ - T₀, z₁ - z₀⟫_ℝ +
        D * m * (m + r) * s * ⟪T₀, fh + c₁⟫_ℝ =
      -D * m * (m + r) * ⟪f₁ - f₀, z₁ - z₀⟫_ℝ - D * m * (m + r) * ⟪c₁, z₁ - z₀⟫_ℝ +
        D * m * (m + r) * ⟪c₀, zh - z₀⟫_ℝ + D * m * (m + r) * s * ⟪f₀, fh + c₁⟫_ℝ +
        D * m ^ 2 * s * ⟪c₀, f₀⟫_ℝ + D * m * (m + r) * s * ⟪c₀, ch⟫_ℝ := by
    have hzh : zh - z₀ = (z₁ - z₀) + s • (fh + c₁) - ((m * s) / (m + r)) • f₀ - s • ch := by
      calc zh - z₀ = (zh + ((m * s) / (m + r)) • f₀ + s • ch) - ((m * s) / (m + r)) • f₀ -
            s • ch - z₀ := by abel
        _ = (z₁ + s • (fh + c₁)) - ((m * s) / (m + r)) • f₀ - s • ch - z₀ := by rw [← hzh_rel]
        _ = _ := by abel
    have hc0 : ⟪c₀, zh - z₀⟫_ℝ = ⟪c₀, z₁ - z₀⟫_ℝ + s * ⟪c₀, fh + c₁⟫_ℝ -
        ((m * s) / (m + r)) * ⟪c₀, f₀⟫_ℝ - s * ⟪c₀, ch⟫_ℝ := by
      rw [hzh, inner_sub_right, inner_sub_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right]
    rw [show ⟪T₁ - T₀, z₁ - z₀⟫_ℝ = ⟪f₁ - f₀, z₁ - z₀⟫_ℝ + ⟪c₁, z₁ - z₀⟫_ℝ - ⟪c₀, z₁ - z₀⟫_ℝ by
        rw [show T₁ - T₀ = (f₁ - f₀) + c₁ - c₀ by dsimp [T₁, T₀]; abel, inner_sub_left,
          inner_add_left],
      inner_add_left f₀ c₀ (fh + c₁), hc0]; field_simp [hmr]; ring
  have hs_eq := lineSearchSPEG_s_terms_eq f₀ f₁ fh c₀ c₁ ch (s := s) (D := D) hmr
  dsimp [T₁, T₀] at hcombine_u hT_split
  rw [show ((D * (m + 1) ^ 2 * s / 2) * ‖f₁ + c₁‖ ^ 2 + D * r * (m + 1) * ⟪f₁ + c₁, z₁ - u₁⟫_ℝ +
        ((r ^ 3 - r ^ 2) / 2) * ‖u₁ - z_star‖ ^ 2) -
      ((D * m ^ 2 * s / 2) * ‖f₀ + c₀‖ ^ 2 + D * r * m * ⟪f₀ + c₀, z₀ - u₀⟫_ℝ +
        ((r ^ 3 - r ^ 2) / 2) * ‖u₀ - z_star‖ ^ 2) =
      ((D * (m + 1) ^ 2 * s / 2) * ‖f₁ + c₁‖ ^ 2 - (D * m ^ 2 * s / 2) * ‖f₀ + c₀‖ ^ 2) +
        (D * r * (m + 1) * ⟪f₁ + c₁, z₁ - u₁⟫_ℝ - D * r * m * ⟪f₀ + c₀, z₀ - u₀⟫_ℝ +
          ((r ^ 3 - r ^ 2) / 2) * (‖u₁ - z_star‖ ^ 2 - ‖u₀ - z_star‖ ^ 2)) by ring,
    hcombine_u]
  linear_combination hT_split + hs_eq

/-- One-step Lyapunov descent inequality for line-search SPEG+ under the repaired step-size
schedule `α k = r * (L k)⁻¹ / (lineSearchSPEGSum L k + r * (L k)⁻¹)`. -/
theorem lineSearchSPEG_lyap_diff_le [CompleteSpace H] {F : H → H} {C : Set H} {α L : ℕ → ℝ}
    {r D : ℝ} {z₀ z_star : H} (hF_mono : IsMonotoneOperator F) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hr : 1 < r) (hD_pos : 0 < D)
    (hL : ∀ k, 0 < L k) (hα : ∀ k, α k = r * (L k)⁻¹ / (lineSearchSPEGSum L k + r * (L k)⁻¹))
    (hlip : ∀ k, ‖F (lineSearchSPEGZ F C α L r D z₀ (k + 1)) -
        F (lineSearchSPEGZHalf F C α L r D z₀ k)‖ ≤
      L k * ‖lineSearchSPEGZ F C α L r D z₀ (k + 1) - lineSearchSPEGZHalf F C α L r D z₀ k‖)
    (hz : z_star ∈ zeroSet (opAdd (ofFun F) (convexNormalCone C))) (k : ℕ) :
    lineSearchSPEGLyap F C α L r D z₀ z_star (k + 1) -
        lineSearchSPEGLyap F C α L r D z₀ z_star k ≤
      -(D * (2 * (r - 1) - D) * (2 * L k * lineSearchSPEGSum L k + r + 1) / (8 * (L k) ^ 2)) *
        ‖F (lineSearchSPEGZ F C α L r D z₀ (k + 1)) +
          lineSearchSPEGCTilde F C α L r D z₀ (k + 1)‖ ^ 2 := by
  set z := lineSearchSPEGZ F C α L r D z₀; set c := lineSearchSPEGCTilde F C α L r D z₀
  set u := lineSearchSPEGU F C α L r D z₀; set zT := lineSearchSPEGZTilde F C α L r D z₀
  set zH := lineSearchSPEGZHalf F C α L r D z₀; set cH := lineSearchSPEGCHalfTilde F C α L r D z₀
  have hLk_pos : 0 < L k := hL k; have hLk_ne : L k ≠ 0 := hLk_pos.ne'
  have hr0 : r ≠ 0 := by linarith
  have hsig_nonneg : 0 ≤ lineSearchSPEGSum L k := lineSearchSPEGSum_nonneg hL k
  let s : ℝ := (L k)⁻¹; let m : ℝ := L k * lineSearchSPEGSum L k
  let Dp : ℝ := D / (2 * L k); let Q : ℝ := lineSearchSPEGSum L k + r * (L k)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr hLk_pos; have hQ_pos : 0 < Q := by dsimp [Q]; positivity
  have hmr_eq : m + r = L k * Q := by dsimp [m, Q]; field_simp [hLk_ne]
  have hmr_pos : 0 < m + r := by rw [hmr_eq]; positivity
  have h1mα : 1 - α k = m / (m + r) := by
    rw [hα k, ← div_self hQ_pos.ne', ← sub_div,
      show Q - r * (L k)⁻¹ = lineSearchSPEGSum L k by dsimp [Q]; ring, hmr_eq]
    dsimp [m]; field_simp [hLk_ne, hQ_pos.ne']
  have hα_eq : α k = r / (m + r) := by
    rw [hα k, hmr_eq]; dsimp [Q]; field_simp [hLk_ne, hQ_pos.ne']
  have hz1_eq : z (k + 1) = zT k - s • (F (zH k) + c (k + 1)) := by
    have hc1 := congrArg (s • ·) (lineSearchSPEGCTilde_succ F C α L r D z₀ k)
    dsimp [s] at hc1 ⊢; rw [smul_sub, smul_smul, inv_mul_cancel₀ hLk_ne, one_smul] at hc1
    rw [smul_add, hc1]; abel
  have hzh_rel : z (k + 1) + s • (F (zH k) + c (k + 1)) =
      zH k + ((m * s) / (m + r)) • F (z k) + s • cH k := by
    have hch := congrArg (s • ·) (lineSearchSPEGCHalfTilde_def F C α L r D z₀ k)
    dsimp [s] at hch ⊢; rw [smul_smul, inv_mul_cancel₀ hLk_ne, one_smul] at hch
    rw [hz1_eq, show zH k = zT k - ((m * s) / (m + r)) • F (z k) - s • cH k by
      rw [← show (1 - α k) * (1 / L k) = (m * (L k)⁻¹) / (m + r) by rw [h1mα]; ring, hch]; abel]
    abel
  have hrel_a : m • (z (k + 1) - z k) =
      r • (u k - z (k + 1)) - ((m + r) * s) • (F (zH k) + c (k + 1)) := by
    have hz_scaled := congrArg ((m + r) • ·) hz1_eq; dsimp [zT] at hz_scaled
    rw [lineSearchSPEGZTilde_def, smul_sub, smul_add, smul_smul, smul_smul, smul_smul, h1mα,
      hα_eq, mul_div_cancel₀ _ hmr_pos.ne', mul_div_cancel₀ _ hmr_pos.ne', add_smul] at hz_scaled
    calc m • (z (k + 1) - z k) =
          (m • z (k + 1) + r • z (k + 1)) - r • z (k + 1) - m • z k := by rw [smul_sub]; abel
      _ = (m • z k + r • u k - ((m + r) * s) • (F (zH k) + c (k + 1))) -
            r • z (k + 1) - m • z k := by rw [hz_scaled]
      _ = _ := by rw [smul_sub]; abel
  have hrel_b : r • (z k - u k) =
      -((m + r) • (z (k + 1) - z k)) - ((m + r) * s) • (F (zH k) + c (k + 1)) := by
    calc r • (z k - u k) = -(m • (z (k + 1) - z k) + ((m + r) * s) • (F (zH k) + c (k + 1))) -
          r • (z (k + 1) - z k) := by rw [hrel_a]; module
      _ = -((m + r) • (z (k + 1) - z k)) - ((m + r) * s) • (F (zH k) + c (k + 1)) := by
          rw [add_smul]; abel
  have halg := lineSearchSPEG_lyap_diff_alg (z k) (z (k + 1)) (zH k) (c k) (c (k + 1)) (cH k)
    (u k) (u (k + 1)) (F (z k)) (F (z (k + 1))) (F (zH k)) z_star hr0 hmr_pos.ne'
    (by dsimp [u, Dp]; rw [lineSearchSPEGU_succ,
      show D / (2 * r * L k) = D / (2 * L k) / r by ring])
    hrel_a hrel_b hzh_rel
  rw [show lineSearchSPEGLyap F C α L r D z₀ z_star (k + 1) -
        lineSearchSPEGLyap F C α L r D z₀ z_star k =
      ((Dp * (m + 1) ^ 2 * s / 2) * ‖F (z (k + 1)) + c (k + 1)‖ ^ 2 +
        Dp * r * (m + 1) * ⟪F (z (k + 1)) + c (k + 1), z (k + 1) - u (k + 1)⟫_ℝ +
        ((r ^ 3 - r ^ 2) / 2) * ‖u (k + 1) - z_star‖ ^ 2) -
      ((Dp * m ^ 2 * s / 2) * ‖F (z k) + c k‖ ^ 2 + Dp * r * m * ⟪F (z k) + c k, z k - u k⟫_ℝ +
        ((r ^ 3 - r ^ 2) / 2) * ‖u k - z_star‖ ^ 2) by
      rw [lineSearchSPEGLyap_def, lineSearchSPEGLyap_def, lineSearchSPEGSum_succ,
        show Dp * (m + 1) ^ 2 * s / 2 = (D / 4) * (lineSearchSPEGSum L k + (L k)⁻¹) ^ 2 by
          dsimp [Dp, m, s]; field_simp [hLk_ne]; ring,
        show Dp * r * (m + 1) = (D * r / 2) * (lineSearchSPEGSum L k + (L k)⁻¹) by
          dsimp [Dp, m]; field_simp [hLk_ne],
        show Dp * m ^ 2 * s / 2 = (D / 4) * (lineSearchSPEGSum L k) ^ 2 by
          dsimp [Dp, m, s]; field_simp [hLk_ne]; ring,
        show Dp * r * m = (D * r / 2) * lineSearchSPEGSum L k by
          dsimp [Dp, m]; field_simp [hLk_ne]],
    halg, show -(Dp / 2) * ((r - 1) * s - Dp) * (2 * m + r + 1) =
    -(D * (2 * (r - 1) - D) * (2 * L k * lineSearchSPEGSum L k + r + 1) / (8 * (L k) ^ 2)) by
    dsimp [Dp, m, s]; field_simp [hLk_ne]; ring]
  have hinner_ch : 0 ≤ ⟪cH k, zH k - z (k + 1)⟫_ℝ := by
    have hle := (mem_convexNormalCone_iff.mp
      (lineSearchSPEGCHalfTilde_mem hC_ne hC_closed hC_conv F α hL r D z₀ k)).2 _
      (lineSearchSPEGZ_mem_succ hC_ne hC_closed hC_conv F α L r D z₀ k)
    rw [← neg_sub (z (k + 1)), inner_neg_right]; linarith only [hle]
  have hproj :
      ‖z (k + 1) - zH k‖ ^ 2 ≤ ‖z (k + 1) - zH k - s • cH k‖ ^ 2 - s ^ 2 * ‖cH k‖ ^ 2 := by
    rw [norm_sub_sq_real (z (k + 1) - zH k) (s • cH k), norm_smul, Real.norm_of_nonneg hs_pos.le,
      mul_pow, real_inner_smul_right, show z (k + 1) - zH k = -(zH k - z (k + 1)) by abel,
      inner_neg_left, real_inner_comm]; nlinarith only [hs_pos, hinner_ch]
  rw [show z (k + 1) - zH k - s • cH k =
      s • ((m / (m + r)) • F (z k) - F (zH k) - c (k + 1)) by
      have h1 : z (k + 1) - zH k =
          s • ((m / (m + r)) • F (z k) + cH k - F (zH k) - c (k + 1)) := by
        calc z (k + 1) - zH k = (z (k + 1) + s • (F (zH k) + c (k + 1))) -
              s • (F (zH k) + c (k + 1)) - zH k := by abel
          _ = (zH k + ((m * s) / (m + r)) • F (z k) + s • cH k) -
                s • (F (zH k) + c (k + 1)) - zH k := by rw [hzh_rel]
          _ = s • ((m / (m + r)) • F (z k) + cH k - F (zH k) - c (k + 1)) := by
              rw [show (m * s) / (m + r) = s * (m / (m + r)) by ring, mul_smul]; module
      rw [h1]; module,
    norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow] at hproj
  have hlip_sq := pow_le_pow_left₀ (norm_nonneg _) (hlip k) 2; rw [mul_pow] at hlip_sq
  have hlip_err : ‖F (z (k + 1)) - F (zH k)‖ ^ 2 ≤
      ‖(m / (m + r)) • F (z k) - F (zH k) - c (k + 1)‖ ^ 2 - ‖cH k‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hproj (sq_nonneg (L k))
    have hLs : (L k) ^ 2 * s ^ 2 = 1 := by dsimp [s]; field_simp [hLk_ne]
    nlinarith only [hlip_sq, hmul, hLs]
  have hDp_pos : 0 < Dp := by dsimp [Dp]; positivity
  have ht1 : (Dp * s / 2) * ((m + r) ^ 2 * ‖F (z (k + 1)) - F (zH k)‖ ^ 2 -
      (m + r) ^ 2 * ‖(m / (m + r)) • F (z k) - F (zH k) - c (k + 1)‖ ^ 2 +
      (m + r) ^ 2 * ‖cH k‖ ^ 2) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    have hmul := mul_le_mul_of_nonneg_left hlip_err (sq_nonneg (m + r)); linarith only [hmul]
  have ht0 : -(Dp * s / 2) * ‖(m + r) • cH k - m • c k‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith only [show 0 < Dp * s / 2 by positivity])
      (sq_nonneg _)
  have hgap_nonneg : 0 ≤ ⟪F (z (k + 1)) + c (k + 1), z (k + 1) - z_star⟫_ℝ := by
    have hle := (isSetMonotone_iff.mp (isSetMonotone_opAdd (isSetMonotone_ofFun_iff.mpr hF_mono)
        (isSetMonotone_convexNormalCone C)))
      (lineSearchSPEGTildeT_mem_succ hC_ne hC_closed hC_conv F α hL r D z₀ k)
      (mem_zeroSet_iff.mp hz)
    rw [sub_zero, real_inner_comm] at hle; exact hle
  have ht2 : -Dp * r * (r - 1) * ⟪F (z (k + 1)) + c (k + 1), z (k + 1) - z_star⟫_ℝ ≤ 0 := by
    have h0 : 0 ≤ Dp * r * (r - 1) := by have : 0 < r - 1 := sub_pos.mpr hr; positivity
    nlinarith only [h0, hgap_nonneg]
  have hm_nonneg : 0 ≤ m := by dsimp [m]; positivity
  have ht3 : -Dp * m * (m + r) * ⟪F (z (k + 1)) - F (z k), z (k + 1) - z k⟫_ℝ ≤ 0 := by
    have hF_diff := isMonotoneOperator_iff.mp hF_mono (z (k + 1)) (z k)
    have h0 : 0 ≤ Dp * m * (m + r) := by positivity
    nlinarith only [h0, hF_diff]
  have ht4 : -Dp * m * (m + r) * ⟪c (k + 1), z (k + 1) - z k⟫_ℝ ≤ 0 := by
    cases k with | zero => simp [m] | succ k' =>
      have hle := (mem_convexNormalCone_iff.mp
        (lineSearchSPEGCTilde_mem_succ hC_ne hC_closed hC_conv F α hL r D z₀ (k' + 1))).2 _
        (lineSearchSPEGZ_mem_succ hC_ne hC_closed hC_conv F α L r D z₀ k')
      have hneg : 0 ≤ ⟪c (k' + 1 + 1), z (k' + 1 + 1) - z (k' + 1)⟫_ℝ := by
        dsimp [c, z]; rw [← neg_sub (lineSearchSPEGZ F C α L r D z₀ (k' + 1)), inner_neg_right]
        linarith only [hle]
      have h0 : 0 ≤ Dp * m * (m + r) := by positivity
      nlinarith only [h0, hneg]
  have ht5 : Dp * m * (m + r) * ⟪c k, zH k - z k⟫_ℝ ≤ 0 := by
    cases k with | zero => simp [m] | succ k' =>
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        ((mem_convexNormalCone_iff.mp
          (lineSearchSPEGCTilde_mem_succ hC_ne hC_closed hC_conv F α hL r D z₀ k')).2 _
          (lineSearchSPEGZHalf_mem hC_ne hC_closed hC_conv F α L r D z₀ (k' + 1)))
  linarith only [ht0, ht1, ht2, ht3, ht4, ht5]

/-- Decomposition of `lineSearchSPEGLyap` into three nonnegative terms when `1 < r`,
`0 < D ≤ 2 * (r - 1)`, and `z_star ∈ zeroSet (opAdd (ofFun F) (convexNormalCone C))`. -/
theorem lineSearchSPEGLyap_decomp (F : H → H) (C : Set H) (α L : ℕ → ℝ) {r : ℝ} (hr : 1 < r)
    (D : ℝ) (z₀ z_star : H) (k : ℕ) :
    lineSearchSPEGLyap F C α L r D z₀ z_star k =
      ((2 * (r - 1) * D - D ^ 2) / (8 * (r - 1))) * (lineSearchSPEGSum L k) ^ 2 *
          ‖F (lineSearchSPEGZ F C α L r D z₀ k) + lineSearchSPEGCTilde F C α L r D z₀ k‖ ^ 2 +
        (D * r / 2) * lineSearchSPEGSum L k *
          ⟪F (lineSearchSPEGZ F C α L r D z₀ k) + lineSearchSPEGCTilde F C α L r D z₀ k,
            lineSearchSPEGZ F C α L r D z₀ k - z_star⟫_ℝ +
        (1 / 2 : ℝ) * ‖(D / (2 * Real.sqrt (r - 1)) * lineSearchSPEGSum L k) •
          (F (lineSearchSPEGZ F C α L r D z₀ k) + lineSearchSPEGCTilde F C α L r D z₀ k) -
          Real.sqrt (r ^ 3 - r ^ 2) • (lineSearchSPEGU F C α L r D z₀ k - z_star)‖ ^ 2 := by
  set z := lineSearchSPEGZ F C α L r D z₀; set c := lineSearchSPEGCTilde F C α L r D z₀
  set u := lineSearchSPEGU F C α L r D z₀
  have hr1 : 0 < r - 1 := sub_pos.mpr hr; have hr3 : 0 ≤ r ^ 3 - r ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (r ^ 3 - r ^ 2) = r * Real.sqrt (r - 1) := by
    rw [show r ^ 3 - r ^ 2 = r ^ 2 * (r - 1) by ring, Real.sqrt_mul (sq_nonneg r),
      Real.sqrt_sq (by linarith)]
  rw [lineSearchSPEGLyap_def,
    norm_sub_sq_real ((D / (2 * Real.sqrt (r - 1)) * lineSearchSPEGSum L k) • _)
      (Real.sqrt (r ^ 3 - r ^ 2) • _),
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    mul_pow, sq_abs, Real.sq_sqrt hr3, real_inner_smul_left, real_inner_smul_right, mul_pow,
    div_pow, mul_pow, Real.sq_sqrt hr1.le, hsqrt,
    show ⟪F (z k) + c k, z k - u k⟫_ℝ =
      ⟪F (z k) + c k, z k - z_star⟫_ℝ - ⟪F (z k) + c k, u k - z_star⟫_ℝ by
      rw [show z k - u k = (z k - z_star) - (u k - z_star) by abel, inner_sub_right]]
  field_simp [hr1.ne', (Real.sqrt_pos.mpr hr1).ne']; ring

/-- Repaired convergence rates for line-search SPEG+: both the `O(1 / (∑ 1/(2 L_i))^2)` squared
operator-residual rate and the `O(1 / (D ∑ L_i⁻¹))` restricted gap bound (removing the extra `r`
factor in the gap denominator). -/
theorem lineSearchSPEG_rate [CompleteSpace H] {F : H → H} {C : Set H} {α L : ℕ → ℝ} {r D : ℝ}
    {z₀ : H} (hF_mono : IsMonotoneOperator F) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hr : 1 < r) (hD_pos : 0 < D) (hD_lt : D < 2 * (r - 1))
    (hL : ∀ k, 0 < L k) (hα : ∀ k, α k = r * (L k)⁻¹ / (lineSearchSPEGSum L k + r * (L k)⁻¹))
    (hlip : ∀ k, ‖F (lineSearchSPEGZ F C α L r D z₀ (k + 1)) -
        F (lineSearchSPEGZHalf F C α L r D z₀ k)‖ ≤
      L k * ‖lineSearchSPEGZ F C α L r D z₀ (k + 1) - lineSearchSPEGZHalf F C α L r D z₀ k‖)
    (hz_ne : (zeroSet (opAdd (ofFun F) (convexNormalCone C))).Nonempty) :
    (∀ {k : ℕ}, 1 ≤ k → 0 < ∑ i ∈ Finset.range k, 1 / (2 * L i) ∧
      infDist 0 (opAdd (ofFun F) (convexNormalCone C) (lineSearchSPEGZ F C α L r D z₀ k)) ^ 2 ≤
        (r ^ 2 * (r - 1) ^ 2 /
          ((2 * (r - 1) * D - D ^ 2) * (∑ i ∈ Finset.range k, 1 / (2 * L i)) ^ 2)) *
          infDist z₀ (zeroSet (opAdd (ofFun F) (convexNormalCone C))) ^ 2) ∧
    (∀ {k : ℕ}, 1 ≤ k → ∀ z_star ∈ zeroSet (opAdd (ofFun F) (convexNormalCone C)),
      ⟪F (lineSearchSPEGZ F C α L r D z₀ k) + lineSearchSPEGCTilde F C α L r D z₀ k,
        lineSearchSPEGZ F C α L r D z₀ k - z_star⟫_ℝ ≤
        ((r ^ 2 - r) / (D * ∑ i ∈ Finset.range k, (L i)⁻¹)) * ‖z₀ - z_star‖ ^ 2) := by
  set z := lineSearchSPEGZ F C α L r D z₀; set c := lineSearchSPEGCTilde F C α L r D z₀
  set u := lineSearchSPEGU F C α L r D z₀
  have hr1 : 0 < r - 1 := sub_pos.mpr hr; have hr_pos : 0 < r := by linarith
  have hnum_pos : 0 < 2 * (r - 1) * D - D ^ 2 := by nlinarith
  have hmono_op : IsSetMonotone (opAdd (ofFun F) (convexNormalCone C)) :=
    isSetMonotone_opAdd (isSetMonotone_ofFun_iff.mpr hF_mono) (isSetMonotone_convexNormalCone C)
  have hlyap_le0 : ∀ (z_star : H)
      (hz : z_star ∈ zeroSet (opAdd (ofFun F) (convexNormalCone C))) (k : ℕ),
      lineSearchSPEGLyap F C α L r D z₀ z_star k ≤ ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 :=
    fun z_star hz k ↦ by
      have hanti : Antitone (lineSearchSPEGLyap F C α L r D z₀ z_star) :=
          antitone_nat_of_succ_le fun j ↦ by
        have hd :=
          lineSearchSPEG_lyap_diff_le hF_mono hC_ne hC_closed hC_conv hr hD_pos hL hα hlip hz j
        have := hL j; have := lineSearchSPEGSum_nonneg hL j
        have hdec : 0 ≤ (D * (2 * (r - 1) - D) * (2 * L j * lineSearchSPEGSum L j + r + 1) /
            (8 * (L j) ^ 2)) * ‖F (z (j + 1)) + c (j + 1)‖ ^ 2 := by positivity
        linarith
      simpa [lineSearchSPEGLyap_zero] using hanti (Nat.zero_le k)
  have hsum_half : ∀ k : ℕ, ∑ i ∈ Finset.range k, 1 / (2 * L i) = lineSearchSPEGSum L k / 2 :=
    fun k ↦ by
      rw [lineSearchSPEGSum_def, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨fun {k} hk ↦ ?_, fun {k} hk z_star hz ↦ ?_⟩
  · have hsig_pos := lineSearchSPEGSum_pos hL hk; rw [hsum_half]; refine ⟨by positivity, ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [Nat.add_comm 1 m] at hsig_pos ⊢
    refine le_mul_infDist_sq_of_forall_mem hz_ne (by positivity) fun z_star hz ↦ ?_
    have hle := (lineSearchSPEGLyap_decomp F C α L hr D z₀ z_star (m + 1)).symm.trans_le
      (hlyap_le0 z_star hz (m + 1))
    have hgap_nonneg : 0 ≤ ⟪F (z (m + 1)) + c (m + 1), z (m + 1) - z_star⟫_ℝ := by
      have h1 := (isSetMonotone_iff.mp hmono_op)
        (lineSearchSPEGTildeT_mem_succ hC_ne hC_closed hC_conv F α hL r D z₀ m)
        (mem_zeroSet_iff.mp hz)
      rw [sub_zero, real_inner_comm] at h1; exact h1
    have hrem1 := mul_nonneg (show 0 ≤ (D * r / 2) * lineSearchSPEGSum L (m + 1) by positivity)
      hgap_nonneg
    have hrem2 : 0 ≤ (1 / 2 : ℝ) * ‖(D / (2 * Real.sqrt (r - 1)) * lineSearchSPEGSum L (m + 1)) •
        (F (z (m + 1)) + c (m + 1)) - Real.sqrt (r ^ 3 - r ^ 2) • (u (m + 1) - z_star)‖ ^ 2 := by
      positivity
    have hnorm_le : ((2 * (r - 1) * D - D ^ 2) / (8 * (r - 1))) *
        (lineSearchSPEGSum L (m + 1)) ^ 2 * ‖F (z (m + 1)) + c (m + 1)‖ ^ 2 ≤
        ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 := by linarith
    have hden_pos : 0 < (2 * (r - 1) * D - D ^ 2) * (lineSearchSPEGSum L (m + 1)) ^ 2 := by
      positivity
    have hscaled : ((2 * (r - 1) * D - D ^ 2) * (lineSearchSPEGSum L (m + 1)) ^ 2 /
        (8 * (r - 1))) * infDist 0 (opAdd (ofFun F) (convexNormalCone C) (z (m + 1))) ^ 2 ≤
        ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 := by
      have h1 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ infDist_nonneg
          (infDist_zero_opAdd_le_norm (F := F)
            (lineSearchSPEGCTilde_mem_succ hC_ne hC_closed hC_conv F α hL r D z₀ m)) 2)
        (show 0 ≤ ((2 * (r - 1) * D - D ^ 2) / (8 * (r - 1))) *
          (lineSearchSPEGSum L (m + 1)) ^ 2 by positivity)).trans hnorm_le
      rwa [show ((2 * (r - 1) * D - D ^ 2) / (8 * (r - 1))) *
          (lineSearchSPEGSum L (m + 1)) ^ 2 =
        (2 * (r - 1) * D - D ^ 2) * (lineSearchSPEGSum L (m + 1)) ^ 2 /
          (8 * (r - 1)) by ring] at h1
    rw [← le_div_iff₀' (div_pos hden_pos (by positivity))] at hscaled; refine hscaled.trans_eq ?_
    generalize lineSearchSPEGSum L (m + 1) = S at hden_pos hsig_pos ⊢
    generalize infDist 0 (opAdd (ofFun F) (convexNormalCone C) (z (m + 1))) = I
    field_simp [hden_pos.ne', hr1.ne', hsig_pos.ne']; ring
  · have hsig_pos := lineSearchSPEGSum_pos hL hk; rw [← lineSearchSPEGSum_def]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [Nat.add_comm 1 m] at hsig_pos ⊢
    have hle := (lineSearchSPEGLyap_decomp F C α L hr D z₀ z_star (m + 1)).symm.trans_le
      (hlyap_le0 z_star hz (m + 1))
    have hrem1 : 0 ≤ ((2 * (r - 1) * D - D ^ 2) / (8 * (r - 1))) *
        (lineSearchSPEGSum L (m + 1)) ^ 2 * ‖F (z (m + 1)) + c (m + 1)‖ ^ 2 := by positivity
    have hrem2 : 0 ≤ (1 / 2 : ℝ) * ‖(D / (2 * Real.sqrt (r - 1)) * lineSearchSPEGSum L (m + 1)) •
        (F (z (m + 1)) + c (m + 1)) - Real.sqrt (r ^ 3 - r ^ 2) • (u (m + 1) - z_star)‖ ^ 2 := by
      positivity
    have hgap_scaled : ((D * r / 2) * lineSearchSPEGSum L (m + 1)) *
        ⟪F (z (m + 1)) + c (m + 1), z (m + 1) - z_star⟫_ℝ ≤
        ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 := by linarith
    have hc_pos : 0 < (D * r / 2) * lineSearchSPEGSum L (m + 1) := by positivity
    rw [← le_div_iff₀' hc_pos] at hgap_scaled; refine hgap_scaled.trans_eq ?_
    generalize lineSearchSPEGSum L (m + 1) = S at hc_pos hsig_pos ⊢
    field_simp [hc_pos.ne', hD_pos.ne', hr_pos.ne', hsig_pos.ne']

/-- Counterexample showing literal `∑_{i=0}^{k-1} L_i^{-1} + r L_k` (`r L_k` instead of
`r L_k⁻¹`) in `coro:linesearchspeg+` fails on `ℝ`, `C = Set.univ`, `F x = x / 10`,
`L _ = 1 / 10`, `r = 2`, `D = 1`, `z₀ = 1` at `k = 1` (`9801 / 100 > 4 / 25`). -/
theorem lineSearchSPEG_alpha_denom_counterexample :
    ∃ (F : ℝ → ℝ) (C : Set ℝ) (α L : ℕ → ℝ) (r D z₀ : ℝ),
      IsMonotoneOperator F ∧ C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      1 < r ∧ 0 < D ∧ D < 2 * (r - 1) ∧ (∀ k, 0 < L k) ∧
      (∀ k, α k = r * (L k)⁻¹ / (lineSearchSPEGSum L k + r * L k)) ∧
      (∀ k, ‖F (lineSearchSPEGZ F C α L r D z₀ (k + 1)) -
          F (lineSearchSPEGZHalf F C α L r D z₀ k)‖ ≤
        L k * ‖lineSearchSPEGZ F C α L r D z₀ (k + 1) - lineSearchSPEGZHalf F C α L r D z₀ k‖) ∧
      (zeroSet (opAdd (ofFun F) (convexNormalCone C))).Nonempty ∧
      (r ^ 2 * (r - 1) ^ 2 /
          ((2 * (r - 1) * D - D ^ 2) * (∑ i ∈ Finset.range 1, 1 / (2 * L i)) ^ 2)) *
          infDist z₀ (zeroSet (opAdd (ofFun F) (convexNormalCone C))) ^ 2 <
        infDist 0 (opAdd (ofFun F) (convexNormalCone C)
          (lineSearchSPEGZ F C α L r D z₀ 1)) ^ 2 := by
  let F : ℝ → ℝ := fun x ↦ x / 10; let C : Set ℝ := Set.univ; let L : ℕ → ℝ := fun _ ↦ 1 / 10
  let r : ℝ := 2; let D : ℝ := 1; let z₀ : ℝ := 1
  let α : ℕ → ℝ := fun k ↦ r * (L k)⁻¹ / (lineSearchSPEGSum L k + r * L k)
  have hproj : ∀ y : ℝ, nearestPointProj C y = y := fun y ↦
    nearestPointProj_of_mem (Set.mem_univ y)
  have hα0 : α 0 = 100 := by dsimp [α, r, L]; rw [lineSearchSPEGSum_zero]; norm_num
  have hzH0 : lineSearchSPEGZHalf F C α L r D z₀ 0 = 100 := by
    rw [lineSearchSPEGZHalf_def, hproj, lineSearchSPEGZTilde_def, lineSearchSPEGZ_zero,
      lineSearchSPEGU_zero, hα0]; dsimp [F, L, z₀]; norm_num
  have hz1 : lineSearchSPEGZ F C α L r D z₀ 1 = -99 := by
    rw [lineSearchSPEGZ_succ, hproj, lineSearchSPEGZTilde_def, lineSearchSPEGZ_zero,
      lineSearchSPEGU_zero, hzH0, hα0]; dsimp [F, L, z₀]; norm_num
  have hzer : zeroSet (opAdd (ofFun F) (convexNormalCone C)) = {0} := by
    ext x; simp only [mem_zeroSet_iff, mem_opAdd_iff, mem_ofFun_iff, C, convexNormalCone_univ,
      Set.mem_singleton_iff, exists_eq_left, add_zero, F]
    exact ⟨fun h ↦ by linarith, fun h ↦ by rw [h]; norm_num⟩
  have hop1 : opAdd (ofFun F) (convexNormalCone C) (lineSearchSPEGZ F C α L r D z₀ 1) =
      {-99 / 10} := by
    ext y; rw [hz1]; simp only [mem_opAdd_iff, mem_ofFun_iff, C, convexNormalCone_univ,
      Set.mem_singleton_iff, exists_eq_left, add_zero, F]; norm_num; exact eq_comm
  refine ⟨F, C, α, L, r, D, z₀, ?_, Set.univ_nonempty, isClosed_univ, convex_univ,
    by norm_num, by norm_num, by norm_num, fun _ ↦ by norm_num, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · rw [isMonotoneOperator_iff]; intro x y; dsimp [F]; simp only [conj_trivial]
    nlinarith [sq_nonneg (x - y)]
  · intro k; dsimp [F, L]; rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    ring_nf; exact le_rfl
  · rw [hzer]; exact Set.singleton_nonempty 0
  · rw [hzer, hop1, infDist_singleton, infDist_singleton, Finset.sum_range_one]
    dsimp [r, D, L, z₀]; rw [dist_zero_left, Real.dist_eq, Real.norm_eq_abs]; norm_num

/-- Counterexample showing literal gap denominator `D * r * ∑_{i=0}^{k-1} L_i^{-1}` (extra `r`) in
`coro:linesearchspeg+` fails on `ℝ`, `C = Set.univ`, `F = id`, `r = 20`, `D = 37`, `L 0 = 1`,
`L 1 = L 2 = 10`, `z₀ = 1`, `z_star = 0` at `k = 3` (`529322049 / 961000000 > 95 / 222`). -/
theorem lineSearchSPEG_gap_extra_r_counterexample :
    ∃ (F : ℝ → ℝ) (C : Set ℝ) (α L : ℕ → ℝ) (r D z₀ z_star : ℝ),
      IsMonotoneOperator F ∧ C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      1 < r ∧ 0 < D ∧ D < 2 * (r - 1) ∧ (∀ k, 0 < L k) ∧
      (∀ k, α k = r * (L k)⁻¹ / (lineSearchSPEGSum L k + r * (L k)⁻¹)) ∧
      (∀ k, ‖F (lineSearchSPEGZ F C α L r D z₀ (k + 1)) -
          F (lineSearchSPEGZHalf F C α L r D z₀ k)‖ ≤
        L k * ‖lineSearchSPEGZ F C α L r D z₀ (k + 1) - lineSearchSPEGZHalf F C α L r D z₀ k‖) ∧
      z_star ∈ zeroSet (opAdd (ofFun F) (convexNormalCone C)) ∧
      ((r ^ 2 - r) / (D * r * ∑ i ∈ Finset.range 3, (L i)⁻¹)) * ‖z₀ - z_star‖ ^ 2 <
        ⟪F (lineSearchSPEGZ F C α L r D z₀ 3) + lineSearchSPEGCTilde F C α L r D z₀ 3,
          lineSearchSPEGZ F C α L r D z₀ 3 - z_star⟫_ℝ := by
  let F : ℝ → ℝ := id; let C : Set ℝ := Set.univ
  let L : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 10
  let r : ℝ := 20; let D : ℝ := 37; let z₀ : ℝ := 1
  let α : ℕ → ℝ := fun k ↦ r * (L k)⁻¹ / (lineSearchSPEGSum L k + r * (L k)⁻¹)
  have hproj : ∀ y : ℝ, nearestPointProj C y = y := fun y ↦
    nearestPointProj_of_mem (Set.mem_univ y)
  have hsig1 : lineSearchSPEGSum L 1 = 1 := by
    rw [lineSearchSPEGSum_succ, lineSearchSPEGSum_zero]; dsimp [L]; norm_num
  have hsig2 : lineSearchSPEGSum L 2 = 11 / 10 := by
    change lineSearchSPEGSum L (1 + 1) = 11 / 10
    rw [lineSearchSPEGSum_succ, hsig1]; dsimp [L]; norm_num
  have hsig3 : ∑ i ∈ Finset.range 3, (L i)⁻¹ = 6 / 5 := by
    rw [← lineSearchSPEGSum_def]; change lineSearchSPEGSum L (2 + 1) = 6 / 5
    rw [lineSearchSPEGSum_succ, hsig2]; dsimp [L]; norm_num
  have hα0 : α 0 = 1 := by dsimp [α, r, L]; rw [lineSearchSPEGSum_zero]; norm_num
  have hα1 : α 1 = 2 / 3 := by dsimp [α, r, L]; rw [hsig1]; norm_num
  have hα2 : α 2 = 20 / 31 := by dsimp [α, r, L]; rw [hsig2]; norm_num
  have hz1 : lineSearchSPEGZ F C α L r D z₀ 1 = 0 := by
    rw [lineSearchSPEGZ_succ, hproj, lineSearchSPEGZHalf_def, hproj, lineSearchSPEGZTilde_def,
      lineSearchSPEGZ_zero, lineSearchSPEGU_zero, hα0]; dsimp [F, L, z₀]; norm_num
  have hc1 : lineSearchSPEGCTilde F C α L r D z₀ 1 = 0 := by
    rw [lineSearchSPEGCTilde_succ, lineSearchSPEGZHalf_def, hproj, lineSearchSPEGZTilde_def,
      lineSearchSPEGZ_zero, lineSearchSPEGU_zero, hz1, hα0]; dsimp [F, L, z₀]; norm_num
  have hu1 : lineSearchSPEGU F C α L r D z₀ 1 = 1 := by
    rw [lineSearchSPEGU_succ, lineSearchSPEGU_zero, hz1, hc1]; dsimp [F, L, r, D, z₀]; norm_num
  have hz2 : lineSearchSPEGZ F C α L r D z₀ 2 = 3 / 5 := by
    change lineSearchSPEGZ F C α L r D z₀ (1 + 1) = 3 / 5; rw [lineSearchSPEGZ_succ, hproj,
      lineSearchSPEGZHalf_def, hproj, lineSearchSPEGZTilde_def, hz1, hu1, hα1]; dsimp [F, L]
    norm_num
  have hc2 : lineSearchSPEGCTilde F C α L r D z₀ 2 = 0 := by
    change lineSearchSPEGCTilde F C α L r D z₀ (1 + 1) = 0; rw [lineSearchSPEGCTilde_succ,
      lineSearchSPEGZHalf_def, hproj, lineSearchSPEGZTilde_def, hz1, hu1, hz2, hα1]; dsimp [F, L]
    norm_num
  have hu2 : lineSearchSPEGU F C α L r D z₀ 2 = 1889 / 2000 := by
    change lineSearchSPEGU F C α L r D z₀ (1 + 1) = 1889 / 2000
    rw [lineSearchSPEGU_succ, hu1, hz2, hc2]; dsimp [F, L, r, D]; norm_num
  have hz3 : lineSearchSPEGZ F C α L r D z₀ 3 = 23007 / 31000 := by
    change lineSearchSPEGZ F C α L r D z₀ (2 + 1) = 23007 / 31000
    rw [lineSearchSPEGZ_succ, hproj, lineSearchSPEGZHalf_def, hproj, lineSearchSPEGZTilde_def,
      hz2, hu2, hα2]; dsimp [F, L]; norm_num
  have hc3 : lineSearchSPEGCTilde F C α L r D z₀ 3 = 0 := by
    change lineSearchSPEGCTilde F C α L r D z₀ (2 + 1) = 0; rw [lineSearchSPEGCTilde_succ,
      lineSearchSPEGZHalf_def, hproj, lineSearchSPEGZTilde_def, hz2, hu2, hz3, hα2]; dsimp [F, L]
    norm_num
  refine ⟨F, C, α, L, r, D, z₀, 0, ?_, Set.univ_nonempty, isClosed_univ, convex_univ,
    by norm_num, by norm_num, by norm_num,
    fun k ↦ by dsimp [L]; split_ifs <;> norm_num, fun _ ↦ rfl,
    fun k ↦ by
      change |id (lineSearchSPEGZ F C α L r D z₀ (k + 1)) -
          id (lineSearchSPEGZHalf F C α L r D z₀ k)| ≤
        L k * |lineSearchSPEGZ F C α L r D z₀ (k + 1) -
          lineSearchSPEGZHalf F C α L r D z₀ k|
      simp only [id_eq]
      exact le_mul_of_one_le_left (abs_nonneg _) (by dsimp [L]; split_ifs <;> norm_num),
    by rw [mem_zeroSet_iff, mem_opAdd_iff]; exact ⟨0, rfl, 0, by simp [C], by simp⟩, ?_⟩
  · rw [isMonotoneOperator_iff]; intro x y; dsimp [F]; simp only [conj_trivial]
    exact mul_self_nonneg (x - y)
  · rw [hz3, hc3, hsig3]; dsimp [F, r, D, z₀]; simp only [add_zero, sub_zero, conj_trivial]
    norm_num

end LineSearchSPEG

section NonVacuity

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for `planarSpiralOp (-1 / 3) (2√2 / 3)`
with `G = ofFun 0`, `L_k = 1`, `ρ_k = -1 / 3`, `r = 2`, `D = 1 / 6`, `z_star = 0`: `F` is not
monotone, is `(1 / 3)`-cohypomonotone, and satisfies `lineSearchSEG_lyap_diff_le` and
`lineSearchSEG_star_rate` with rate `5184 / (11 * k^2)`. -/
theorem lineSearchSEG_planarSpiral_witness :
    let H2 := EuclideanSpace ℝ (Fin 2)
    let F : H2 → H2 := planarSpiralOp (-1 / 3) (2 * Real.sqrt 2 / 3)
    let G : H2 → Set H2 := ofFun 0; let L : ℕ → ℝ := fun _ ↦ 1
    let ρ : ℕ → ℝ := fun _ ↦ -1 / 3; let r : ℝ := 2; let D : ℝ := 1 / 6
    let z₀ : H2 := WithLp.toLp 2 ![1, 0]
    let α : ℕ → ℝ := fun k ↦
      r * (1 / (2 * L k) + ρ k) / (lineSearchSEGSum L ρ k + r * (1 / (2 * L k) + ρ k))
    ¬ IsSetMonotone (ofFun F) ∧ IsSetCohypomonotone (1 / 3) (ofFun F) ∧
      (0 : H2) ∈ zeroSet (opAdd (ofFun F) G) ∧
      (∀ k, lineSearchSEGLyap F G α L ρ r D z₀ 0 (k + 1) -
            lineSearchSEGLyap F G α L ρ r D z₀ 0 k ≤
          -(D / 2) * (1 / (2 * L k) + ρ k) * (r - 1 - D / 2) *
            ((r - 1) * (1 / (2 * L k) + ρ k) + 2 * lineSearchSEGSum L ρ (k + 1)) *
            ‖F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
              lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)‖ ^ 2) ∧
      ∀ {k : ℕ}, 1 ≤ k →
        infDist 0 (opAdd (ofFun F) G (lineSearchSEGZ F G α L ρ r D z₀ k)) ^ 2 ≤
          (5184 / (11 * (k : ℝ) ^ 2)) * ‖z₀ - 0‖ ^ 2 := by
  intro H2 F G L ρ r D z₀ α
  set z := lineSearchSEGZ F G α L ρ r D z₀; set g := lineSearchSEGGtilde F G α L ρ r D z₀
  have hab : (-1 / 3 : ℝ) ^ 2 + (2 * Real.sqrt 2 / 3) ^ 2 = 1 := by
    linear_combination (4 / 9 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hF_norm : ∀ x y : H2, ‖F x - F y‖ = ‖x - y‖ := fun x y ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      dsimp [F]; rw [← planarSpiralOp_sub, norm_sq_planarSpiralOp, hab, one_mul]
  have hF_inner : ∀ x y : H2, ⟪F x - F y, x - y⟫_ℝ = (-1 / 3) * ‖F x - F y‖ ^ 2 := fun x y ↦ by
    rw [hF_norm]; dsimp [F]; rw [← planarSpiralOp_sub, inner_planarSpiralOp_self]
  have hF0 : F 0 = 0 := planarSpiralOp_zero _ _
  have hG_max : IsMaximalMonotone G := isMaximalMonotone_zero
  have hL_pos : ∀ k, 0 < L k := fun _ ↦ by dsimp [L]; norm_num
  have hρ_gt : ∀ k, -(1 / (2 * L k)) < ρ k := fun _ ↦ by dsimp [L, ρ]; norm_num
  have hGtilde0 : ∀ k, g k = 0 := fun k ↦ match k with
    | 0 => lineSearchSEGGtilde_zero F G α L ρ r D z₀
    | m + 1 => mem_ofFun_iff.mp (lineSearchSEGGtilde_mem_succ (F := F) hG_max α hL_pos ρ r D z₀ m)
  have hcom : ∀ k, ρ k * ‖(F (z (k + 1)) + g (k + 1)) - (F (z k) + g k)‖ ^ 2 ≤
      ⟪(F (z (k + 1)) + g (k + 1)) - (F (z k) + g k), z (k + 1) - z k⟫_ℝ := fun k ↦ by
    rw [hGtilde0, hGtilde0, add_zero, add_zero, hF_inner]
  have hlip : ∀ k, ‖F (z (k + 1)) - F (lineSearchSEGZHalf F G α L ρ r D z₀ k)‖ ≤
      L k * ‖z (k + 1) - lineSearchSEGZHalf F G α L ρ r D z₀ k‖ := fun k ↦ by
    rw [hF_norm]; dsimp [L]; rw [one_mul]
  have hstar : ∀ k, ρ k * ‖F (z (k + 1)) + g (k + 1)‖ ^ 2 ≤
      ⟪F (z (k + 1)) + g (k + 1), z (k + 1) - 0⟫_ℝ := fun k ↦ by
    rw [hGtilde0, add_zero]; have h1 := hF_inner (z (k + 1)) 0
    rw [hF0, sub_zero] at h1; exact h1.ge
  have hcohypo : IsSetCohypomonotone (1 / 3) (ofFun F) := by
    have h := isSetCohypomonotone_planarSpiralOp (a := -1 / 3) (b := 2 * Real.sqrt 2 / 3)
      (by linarith)
    rwa [show -(-1 / 3 : ℝ) / ((-1 / 3) ^ 2 + (2 * Real.sqrt 2 / 3) ^ 2) = 1 / 3 by
      rw [hab]; norm_num] at h
  have hsig_eq : ∀ k : ℕ, lineSearchSEGSum L ρ k = (k : ℝ) / 6 := fun k ↦ by
    induction k with | zero => simp | succ m ih =>
      rw [lineSearchSEGSum_succ, ih]; push_cast; dsimp [L, ρ]; ring
  refine ⟨not_isSetMonotone_planarSpiralOp (by norm_num), hcohypo,
    by rw [mem_zeroSet_iff, mem_opAdd_iff]; exact ⟨F 0, rfl, 0, rfl, by simp [hF0]⟩,
    fun k ↦ by
      have h0 := lineSearchSEG_lyap_diff_le (α := α) (by norm_num : (1 : ℝ) < r)
        (by norm_num : (0 : ℝ) < D) (by norm_num : D < 2 * (r - 1)) hL_pos hρ_gt monotone_const
        (fun _ ↦ rfl) hcom hlip (0 : H2) k
      have hrem : D * (r ^ 2 - r) * (1 / (2 * L k) + ρ k) *
          (ρ k * ‖F (z (k + 1)) + g (k + 1)‖ ^ 2 -
            ⟪F (z (k + 1)) + g (k + 1), z (k + 1) - 0⟫_ℝ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (by dsimp [D, r, L, ρ]; norm_num) (sub_nonpos.mpr (hstar k))
      linarith,
    fun {k} hk ↦ ?_⟩
  obtain ⟨_, hbound⟩ := lineSearchSEG_star_rate hG_max (α := α) (by norm_num : (1 : ℝ) < r)
    (by norm_num : (0 : ℝ) < D) (by norm_num : D < 2 * (r - 1)) hL_pos hρ_gt monotone_const
    (fun _ ↦ rfl) hcom hlip hstar hk
  refine hbound.trans_eq ?_; rw [hsig_eq k]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp [r, D]; field_simp [hk_ne]; ring

end NonVacuity

end Papers.arxiv_2406_10793

end
