module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan V. Truong, "On Generalization Error
   Bounds for Transformers" ("On Generalisation Error Bounds for Transformers"),
   arXiv:2410.11500 (IT2026_Transformerv6.tex; metadata v1),
   https://arxiv.org/abs/2410.11500. Original paper copyright (c) 2026 Lan V. Truong,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11500.Defs

/-!
# Rank-Dependent Covering Number Bounds for Linear Function Classes

Formalization of Section III (and Appendices A–B) of Lan V. Truong,
*"On Generalization Error Bounds for Transformers"* (`arXiv:2410.11500v1`,
`IT2026_Transformerv6.tex`), under standard Lean axioms:

1. **Subspace-constrained operator-norm covering (`thm_main0_sample`, `thm_main0`)**:
   metric-entropy bound
   $\log N_\infty(\mathcal{F}^{(2 \to 2)}, \varepsilon, n, \|\cdot\|_2) \le
   r_w d \log(1 + 2 B_w B_x / \varepsilon)$ for $W \in \mathbb{R}^{k \times d}$ with
   $\mathrm{col}(W) \subseteq V_W$ ($\dim V_W = r_w$) and $\|W\|_{2 \to 2} \le B_w$ over $\ell_2$
   input balls of radius $B_x$.
2. **Maurey sparsification and subspace $(2,1)$-norm covering (`lem_maurey`,
   `subspaceL21LinearClass_empSupCoveringNumber_eq`,
   `subspaceL21LinearClass_empVecL2CoveringNumber_eq`,
   `subspaceL21LinearClass_worstCaseEmpSupL1CoveringNumber_eq`, `thm_main1_empVecL2`,
   `thm_main1_empSup`, `thm_main1_worstCase`, `thm_main1_worstCase_quadratic`)**: Hilbert-space
   Maurey sparsification, exact Appendix A orthonormal-column reduction to $r_w \times d$
   matrices, and sharp repaired empirical $L_2(\hat{P}_x)$ and $L_\infty(\hat{P}_x)$ covering
   bounds for $\mathcal{F}^{(2,1)}$ over $\ell_1$ input balls of radius $B_x$.
3. **Combined subspace entropy bounds and small-scale cutoff (`lem_aux2`, `lem_aux2_quadratic`,
   `lem_small_epsilon_cutoff`, `lem_small_epsilon_rank_entropy`,
   `lem_small_epsilon_rank_entropy_at_cutoff`, `lem_small_epsilon_rank_entropy_repaired`)**:
   minimum of the operator-norm volumetric bound and the sharp Maurey $(2,1)$-norm bound for
   $\varepsilon \le 2 B_x B_w$, together with explicit small-$\varepsilon$ dominance cutoffs.
4. **Rank-constrained covering bounds (`thm_main0b_sample`, `thm_main0b`, `lem_aux2b`,
   `lem_aux2b_quadratic`, `lem_small_epsilon_rank_entropyb`,
   `lem_small_epsilon_rank_entropyb_at_cutoff`, `lem_small_epsilon_rank_entropyb_repaired`)**:
   metric-entropy bound
   $\log N_\infty(\mathcal{F}_*^{(2 \to 2)}, \varepsilon, n, \|\cdot\|_2) \le
   r_w(d + k - r_w) \log(1331 B_x B_w / \varepsilon)$ for $\mathrm{rank}(W) \le r_w$, sharp
   repaired combined bounds for $\mathcal{F}_*^{(2,1)}$, and small-scale dominance cutoffs.

## Main declarations

- `Papers.«arxiv-2410.11500».thm_main0_sample`, `Papers.«arxiv-2410.11500».thm_main0`.
- `Papers.«arxiv-2410.11500».lem_maurey`,
  `Papers.«arxiv-2410.11500».subspaceL21LinearClass_empSupCoveringNumber_eq`,
  `Papers.«arxiv-2410.11500».subspaceL21LinearClass_empVecL2CoveringNumber_eq`,
  `Papers.«arxiv-2410.11500».subspaceL21LinearClass_worstCaseEmpSupL1CoveringNumber_eq`,
  `Papers.«arxiv-2410.11500».thm_main1_empVecL2`, `Papers.«arxiv-2410.11500».thm_main1_empSup`,
  `Papers.«arxiv-2410.11500».thm_main1_worstCase`,
  `Papers.«arxiv-2410.11500».thm_main1_worstCase_quadratic`.
- `Papers.«arxiv-2410.11500».lem_aux2`, `Papers.«arxiv-2410.11500».lem_aux2_quadratic`,
  `Papers.«arxiv-2410.11500».lem_small_epsilon_cutoff`,
  `Papers.«arxiv-2410.11500».lem_small_epsilon_rank_entropy`,
  `Papers.«arxiv-2410.11500».lem_small_epsilon_rank_entropy_at_cutoff`,
  `Papers.«arxiv-2410.11500».lem_small_epsilon_rank_entropy_repaired`.
- `Papers.«arxiv-2410.11500».thm_main0b_sample`, `Papers.«arxiv-2410.11500».thm_main0b`,
  `Papers.«arxiv-2410.11500».lem_aux2b`, `Papers.«arxiv-2410.11500».lem_aux2b_quadratic`,
  `Papers.«arxiv-2410.11500».lem_small_epsilon_rank_entropyb`,
  `Papers.«arxiv-2410.11500».lem_small_epsilon_rank_entropyb_at_cutoff`,
  `Papers.«arxiv-2410.11500».lem_small_epsilon_rank_entropyb_repaired`.

## Source correspondence

- `IT2026_Transformerv6.tex`:
  - Section III-A (`\label{thm:main0}`): `thm_main0_sample`, `thm_main0`.
  - Section III-A (`\label{lem:maurey}`): `lem_maurey`.
  - Section III-A & Appendix A (`\label{thm:main1}`):
    `subspaceL21LinearClass_empSupCoveringNumber_eq`,
    `subspaceL21LinearClass_empVecL2CoveringNumber_eq`,
    `subspaceL21LinearClass_worstCaseEmpSupL1CoveringNumber_eq`,
    `thm_main1_empVecL2`, `thm_main1_empSup`, `thm_main1_worstCase`,
    `thm_main1_worstCase_quadratic`.
  - Section III-A (`\label{lem:aux2}`): `lem_aux2`, `lem_aux2_quadratic`.
  - Section III-A & Appendix B (`\label{lem:small-epsilon-rank-entropy}`):
    `lem_small_epsilon_cutoff`, `lem_small_epsilon_rank_entropy`,
    `lem_small_epsilon_rank_entropy_at_cutoff`, `lem_small_epsilon_rank_entropy_repaired`.
  - Section III-B (`\label{thm:main0b}`): `thm_main0b_sample`, `thm_main0b`.
  - Section III-B (`\label{lem:aux2b}`): `lem_aux2b`, `lem_aux2b_quadratic`.
  - Section III-B (`\label{lem:small-epsilon-rank-entropyb}`):
    `lem_small_epsilon_rank_entropyb`, `lem_small_epsilon_rank_entropyb_at_cutoff`,
    `lem_small_epsilon_rank_entropyb_repaired`.

## Formalization Notes

See `Papers/arxiv-2410.11500/README.md` (`## Formalization Notes`) for compiled-source
discrepancies documented with counterexamples and sharp repaired statements (`thm:main1`,
`lem:aux2`, `lem:aux2b`, and `lem:small-epsilon-rank-entropyb`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_11500

/-! ### Private Helpers -/

section Helpers

private lemma zero_mem_subspaceOpMatrixClass {k d : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) {Bw : ℝ} (hBw : 0 ≤ Bw) :
    (0 : Matrix (Fin k) (Fin d) ℝ) ∈ subspaceOpMatrixClass k d V Bw := by
  open scoped Matrix.Norms.L2Operator in
  rw [subspaceOpMatrixClass_def]
  refine ⟨fun _ ↦ ?_, ?_⟩
  · have h0 : WithLp.toLp 2 (fun _ : Fin k ↦ (0 : ℝ)) = (0 : EuclideanSpace ℝ (Fin k)) := rfl
    simp [h0]
  · simpa [l2OpNorm_def] using hBw

private lemma zero_mem_subspaceOpLinearClass {k d : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) {Bw : ℝ} (hBw : 0 ≤ Bw) :
    (0 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin k)) ∈ subspaceOpLinearClass k d V Bw := by
  rw [subspaceOpLinearClass_def]
  refine ⟨0, zero_mem_subspaceOpMatrixClass V hBw, ?_⟩
  ext x i
  simp [linearMapOfMatrix_apply]

private lemma zero_mem_subspaceL21MatrixClass {k d : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) {Bw : ℝ} (hBw : 0 ≤ Bw) :
    (0 : Matrix (Fin k) (Fin d) ℝ) ∈ subspaceL21MatrixClass k d V Bw := by
  rw [subspaceL21MatrixClass_def]
  refine ⟨fun _ ↦ ?_, ?_⟩
  · have h0 : WithLp.toLp 2 (fun _ : Fin k ↦ (0 : ℝ)) = (0 : EuclideanSpace ℝ (Fin k)) := rfl
    simp [h0]
  · rw [colL2L1Norm_def, Matrix.colL2L1Norm_zero]
    exact hBw

private lemma zero_mem_subspaceL21LinearClass {k d : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) {Bw : ℝ} (hBw : 0 ≤ Bw) :
    (0 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin k)) ∈ subspaceL21LinearClass k d V Bw := by
  rw [subspaceL21LinearClass_def]
  refine ⟨0, zero_mem_subspaceL21MatrixClass V hBw, ?_⟩
  ext x i
  simp [linearMapOfMatrix_apply]

private lemma zero_mem_rankOpMatrixClass {k d r_w : ℕ} {Bw : ℝ} (hBw : 0 ≤ Bw) :
    (0 : Matrix (Fin k) (Fin d) ℝ) ∈ rankOpMatrixClass k d r_w Bw := by
  open scoped Matrix.Norms.L2Operator in
  rw [rankOpMatrixClass_def]
  refine ⟨by simp, ?_⟩
  simpa [l2OpNorm_def] using hBw

private lemma zero_mem_rankOpLinearClass {k d r_w : ℕ} {Bw : ℝ} (hBw : 0 ≤ Bw) :
    (0 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin k)) ∈ rankOpLinearClass k d r_w Bw := by
  rw [rankOpLinearClass_def]
  refine ⟨0, zero_mem_rankOpMatrixClass hBw, ?_⟩
  ext x i
  simp [linearMapOfMatrix_apply]

private lemma zero_mem_rankL21MatrixClass {k d r_w : ℕ} {Bw : ℝ} (hBw : 0 ≤ Bw) :
    (0 : Matrix (Fin k) (Fin d) ℝ) ∈ rankL21MatrixClass k d r_w Bw := by
  rw [rankL21MatrixClass_def]
  refine ⟨by simp, ?_⟩
  rw [colL2L1Norm_def, Matrix.colL2L1Norm_zero]
  exact hBw

private lemma zero_mem_rankL21LinearClass {k d r_w : ℕ} {Bw : ℝ} (hBw : 0 ≤ Bw) :
    (0 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin k)) ∈ rankL21LinearClass k d r_w Bw := by
  rw [rankL21LinearClass_def]
  refine ⟨0, zero_mem_rankL21MatrixClass hBw, ?_⟩
  ext x i
  simp [linearMapOfMatrix_apply]

private lemma empSupCoveringNumber_pos_of_zero_mem {k d n : ℕ}
    {ℱ : Set ((Fin d → ℝ) → EuclideanSpace ℝ (Fin k))}
    (h0 : (0 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin k)) ∈ ℱ)
    (ε : ℝ) (x : Fin n → (Fin d → ℝ)) :
    0 < empSupCoveringNumber ℱ ε x := by
  rw [empSupCoveringNumber_def, ProbabilityTheory.empSupCoveringNumber_pos_iff]
  exact ⟨0, h0⟩

private lemma log_toReal_le_of_le_nat {N : ℕ∞} {M : ℕ} (hN_le : N ≤ (M : ℕ∞)) {R : ℝ}
    (hM_log : Real.log (M : ℝ) ≤ R) :
    Real.log (N : ℝ≥0∞).toReal ≤ R := by
  rcases eq_or_lt_of_le (bot_le : (0 : ℕ∞) ≤ N) with hzero | hpos
  · rw [← hzero]
    simp only [bot_eq_zero', ENat.toENNReal_zero, ENNReal.toReal_zero, Real.log_zero]
    rcases eq_or_ne M 0 with rfl | hM_ne
    · simpa using hM_log
    · exact (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hM_ne)).trans hM_log
  · have hN_ge1 : (1 : ℕ∞) ≤ N := Order.one_le_iff_pos.mpr hpos
    have hN_ne_top : N ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top M) hN_le
    have hreal_ge1 : (1 : ℝ) ≤ (N : ℝ≥0∞).toReal := by
      have h1 := ENNReal.toReal_mono (ENat.toENNReal_ne_top.mpr hN_ne_top)
        (ENat.toENNReal_mono hN_ge1)
      rwa [ENat.toENNReal_one, ENNReal.toReal_one] at h1
    have hreal_le : (N : ℝ≥0∞).toReal ≤ (M : ℝ) := by
      have h2 := ENNReal.toReal_mono (ENat.toENNReal_ne_top.mpr (ENat.natCast_ne_top M))
        (ENat.toENNReal_mono hN_le)
      rwa [ENat.toENNReal_coe M, ENNReal.toReal_natCast] at h2
    exact (Real.log_le_log (zero_lt_one.trans_le hreal_ge1) hreal_le).trans hM_log

private lemma log_toReal_le_mul_log_of_le_pow {N : ℕ∞} {m t : ℕ}
    (hle : N ≤ (((m + 1) ^ t : ℕ) : ℕ∞)) :
    Real.log (N : ℝ≥0∞).toReal ≤ (t : ℝ) * Real.log ((m : ℝ) + 1) := by
  refine log_toReal_le_of_le_nat hle ?_
  rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.log_pow]

private lemma log_toReal_mono_of_pos_of_lt_top {A B : ℕ∞} (hA : 0 < A) (hAB : A ≤ B)
    (hB : B < ⊤) :
    Real.log (A : ℝ≥0∞).toReal ≤ Real.log (B : ℝ≥0∞).toReal := by
  have hA_ne : A ≠ ⊤ := (hAB.trans_lt hB).ne
  have hA1 : (1 : ℝ) ≤ (A : ℝ≥0∞).toReal := by
    have h1 := ENNReal.toReal_mono (ENat.toENNReal_ne_top.mpr hA_ne)
      (ENat.toENNReal_mono (Order.one_le_iff_pos.mpr hA))
    rwa [ENat.toENNReal_one, ENNReal.toReal_one] at h1
  have hAB_real : (A : ℝ≥0∞).toReal ≤ (B : ℝ≥0∞).toReal :=
    ENNReal.toReal_mono (ENat.toENNReal_ne_top.mpr hB.ne) (ENat.toENNReal_mono hAB)
  exact Real.log_le_log (zero_lt_one.trans_le hA1) hAB_real

private lemma log_iSup_covering_le {α : Type*} {P : α → Prop}
    {f : α → ℕ∞} {M : ℕ} (hf_le : ∀ a, P a → f a ≤ (M : ℕ∞))
    {R : ℝ} (hM_log : Real.log (M : ℝ) ≤ R) :
    Real.log ((⨆ (a : α) (_ : P a), f a : ℕ∞) : ℝ≥0∞).toReal ≤ R :=
  log_toReal_le_of_le_nat (iSup₂_le hf_le) hM_log

open scoped Matrix.Norms.L2Operator in
private lemma empSupCoveringNumber_linearMapOfMatrix_le {k d n : ℕ}
    {S : Set (Matrix (Fin k) (Fin d) ℝ)}
    {Bx ε : ℝ} (hBx : 0 ≤ Bx) (hε : 0 < ε)
    (x : Fin n → (Fin d → ℝ)) (hx : ∀ i : Fin n, vecL2Norm (x i) ≤ Bx) :
    (Bx = 0 → empSupCoveringNumber (linearMapOfMatrix '' S) ε x ≤ 1) ∧
    (0 < Bx → empSupCoveringNumber (linearMapOfMatrix '' S) ε x ≤
      Metric.coveringNumber ⟨ε / Bx, div_nonneg hε.le hBx⟩ S) := by
  constructor
  · intro hBx0
    subst hBx0
    have hx0 : ∀ i : Fin n, x i = 0 := fun i ↦ by
      have hle : vecL2Norm (x i) ≤ 0 := hx i
      rw [vecL2Norm_def] at hle
      have heq0 : ‖WithLp.toLp 2 (x i)‖ = 0 := le_antisymm hle (norm_nonneg _)
      exact congrArg WithLp.ofLp (norm_eq_zero.mp heq0)
    rw [empSupCoveringNumber_def]
    refine (ProbabilityTheory.empSupCoveringNumber_le_of_net
      ({0} : Finset (Fin n → EuclideanSpace ℝ (Fin k))) ?_).trans_eq (by simp)
    rintro _ ⟨W, _, rfl⟩
    refine ⟨0, Finset.mem_singleton_self 0, fun i ↦ ?_⟩
    rw [hx0 i, Pi.zero_apply, sub_zero, linearMapOfMatrix_def, Matrix.mulVec_zero,
      WithLp.toLp_zero, norm_zero]
    exact le_max_right ε 0
  · intro hBx_pos
    let δ : ℝ≥0 := ⟨ε / Bx, div_nonneg hε.le hBx⟩
    by_cases htop : Metric.coveringNumber δ S = ⊤
    · rw [htop]
      exact le_top
    · obtain ⟨C_mat, _, _, hC_cov, hC_card⟩ :=
        Metric.exists_set_encard_eq_coveringNumber htop
      let Ψ : Matrix (Fin k) (Fin d) ℝ → (Fin n → EuclideanSpace ℝ (Fin k)) :=
        fun W i ↦ linearMapOfMatrix W (x i)
      have himg_eq : (fun f i ↦ f (x i)) '' (linearMapOfMatrix '' S) = Ψ '' S := by
        ext v
        simp only [Set.mem_image, Ψ]
        constructor
        · rintro ⟨_, ⟨W, hW, rfl⟩, rfl⟩
          exact ⟨W, hW, rfl⟩
        · rintro ⟨W, hW, rfl⟩
          exact ⟨linearMapOfMatrix W, ⟨W, hW, rfl⟩, rfl⟩
      have hcov_img : Metric.IsCover (Real.toNNReal ε) (Ψ '' S) (Ψ '' C_mat) := by
        rintro _ ⟨W, hWS, rfl⟩
        obtain ⟨W', hW'C, hd⟩ := hC_cov hWS
        refine ⟨Ψ W', Set.mem_image_of_mem Ψ hW'C, ?_⟩
        change edist (Ψ W) (Ψ W') ≤ (Real.toNNReal ε : ℝ≥0∞)
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _), Real.coe_toNNReal ε hε.le]
        have hW_dist : ‖W - W'‖ ≤ ε / Bx := by
          change edist W W' ≤ (δ : ℝ≥0∞) at hd
          rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg δ), dist_eq_norm] at hd
          exact hd
        refine (dist_pi_le_iff hε.le).mpr fun i ↦ ?_
        rw [dist_eq_norm]
        have hdiff : Ψ W i - Ψ W' i =
            WithLp.toLp 2 ((W - W') *ᵥ (WithLp.toLp 2 (x i)).ofLp) := by
          ext r
          simp [Ψ, linearMapOfMatrix_apply, Matrix.sub_mulVec]
        rw [hdiff]
        calc ‖WithLp.toLp 2 ((W - W') *ᵥ (WithLp.toLp 2 (x i)).ofLp)‖
            ≤ ‖W - W'‖ * ‖WithLp.toLp 2 (x i)‖ :=
              (W - W').l2_opNorm_mulVec (WithLp.toLp 2 (x i))
          _ = ‖W - W'‖ * vecL2Norm (x i) := by rw [vecL2Norm_def]
          _ ≤ (ε / Bx) * Bx := mul_le_mul hW_dist (hx i) (vecL2Norm_nonneg _) (by positivity)
          _ = ε := div_mul_cancel₀ ε hBx_pos.ne'
      rw [empSupCoveringNumber_def, ProbabilityTheory.empSupCoveringNumber_def, himg_eq]
      exact (hcov_img.externalCoveringNumber_le_encard.trans
        (Set.encard_image_le Ψ C_mat)).trans_eq hC_card

private lemma empSupCoveringNumber_lt_top_of_bdd {α : Type*} {n : ℕ} {ℱ : Set (α → ℝ)}
    {x : Fin n → α} {c_x : ℝ} (hc : 0 < c_x)
    (hbdd : ∀ f ∈ ℱ, ∀ i : Fin n, |f (x i)| ≤ c_x)
    {ε : ℝ} (hε : 0 < ε) : ProbabilityTheory.empSupCoveringNumber ℱ ε x < ⊤ := by
  have hr_ne : Real.toNNReal ε ≠ 0 := by
    intro h0
    have hcoe : (Real.toNNReal ε : ℝ) = 0 := congrArg NNReal.toReal h0
    rw [Real.coe_toNNReal ε hε.le] at hcoe
    linarith
  have hsub : (fun f i ↦ f (x i)) '' ℱ ⊆ Metric.closedBall (0 : Fin n → ℝ) c_x := by
    rintro _ ⟨f, hf, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg hc.le).mpr fun i ↦ ?_
    simpa [Real.norm_eq_abs] using hbdd f hf i
  have htb : TotallyBounded ((fun f i ↦ f (x i)) '' ℱ) :=
    (isCompact_closedBall (0 : Fin n → ℝ) c_x).totallyBounded.subset hsub
  obtain ⟨N, _, hN_fin, hN_cov⟩ := Metric.exists_finite_isCover_of_totallyBounded hr_ne htb
  rw [ProbabilityTheory.empSupCoveringNumber_def]
  exact hN_cov.externalCoveringNumber_le_encard.trans_lt (Set.encard_lt_top_iff.mpr hN_fin)

private lemma empVecL2CoveringNumber_image_le_of_lipschitzOne {α : Type*} {r k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin k)} (hφ : LipschitzWith 1 φ)
    (ℱ : Set (α → EuclideanSpace ℝ (Fin r))) (ε : ℝ) (x : Fin n → α) :
    ProbabilityTheory.empVecL2CoveringNumber ((φ ∘ ·) '' ℱ) ε x ≤
      ProbabilityTheory.empVecL2CoveringNumber ℱ ε x := by
  classical
  rw [ProbabilityTheory.empVecL2CoveringNumber_def, ProbabilityTheory.empVecL2CoveringNumber_def]
  refine le_iInf₂ fun C hC ↦ ?_
  let C' : Finset (Fin n → EuclideanSpace ℝ (Fin k)) := C.image (fun c i ↦ φ (c i))
  refine (iInf₂_le C' ?_).trans (ENat.natCast_le_natCast.mpr Finset.card_image_le)
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨c, hc, hbd⟩ := hC f hf
  refine ⟨fun i ↦ φ (c i), Finset.mem_image_of_mem _ hc, ?_⟩
  have hsum : ∑ i : Fin n, ‖φ (f (x i)) - φ (c i)‖ ^ 2 ≤ ∑ i : Fin n, ‖f (x i) - c i‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdist : ‖φ (f (x i)) - φ (c i)‖ ≤ ‖f (x i) - c i‖ := by
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hφ.dist_le_mul (f (x i)) (c i)
    exact pow_le_pow_left₀ (norm_nonneg _) hdist 2
  rw [Fintype.card_fin]
  rw [Fintype.card_fin] at hbd
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))).trans hbd

private lemma lipschitzWith_one_orthonormalCols_mulVec {k r : ℕ} {U : Matrix (Fin k) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) :
    LipschitzWith 1 (fun z : EuclideanSpace ℝ (Fin r) ↦ WithLp.toLp 2 (U *ᵥ z.ofLp)) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hdiff : WithLp.toLp 2 (U *ᵥ z₁.ofLp) - WithLp.toLp 2 (U *ᵥ z₂.ofLp) =
      WithLp.toLp 2 (U *ᵥ (z₁ - z₂).ofLp) := by
    ext i
    simp [Matrix.mulVec_sub]
  rw [hdiff, Matrix.norm_toLp2_orthonormalCols_mulVec hU (z₁ - z₂).ofLp]

private lemma lipschitzWith_one_orthonormalCols_transpose_mulVec {k r : ℕ}
    {U : Matrix (Fin k) (Fin r) ℝ} (hU : U.IsOrthonormalCols) :
    LipschitzWith 1 (fun y : EuclideanSpace ℝ (Fin k) ↦ WithLp.toLp 2 (Uᵀ *ᵥ y.ofLp)) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hdiff : WithLp.toLp 2 (Uᵀ *ᵥ y₁.ofLp) - WithLp.toLp 2 (Uᵀ *ᵥ y₂.ofLp) =
      WithLp.toLp 2 (Uᵀ *ᵥ (y₁ - y₂).ofLp) := by
    ext i
    simp [Matrix.mulVec_sub]
  rw [hdiff]
  let y : EuclideanSpace ℝ (Fin k) := y₁ - y₂
  let z : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (Uᵀ *ᵥ y.ofLp)
  change ‖z‖ ≤ ‖y‖
  have hsq : ‖z‖ ^ 2 ≤ ‖y‖ * ‖z‖ := by
    have hinner : ‖z‖ ^ 2 = ⟪y, WithLp.toLp 2 (U *ᵥ (Uᵀ *ᵥ y.ofLp))⟫_ℝ := by
      rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
      simp only [z, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
      calc ∑ i : Fin r, (Uᵀ *ᵥ y.ofLp) i ^ 2
          = ∑ i : Fin r, (∑ l : Fin k, U l i * y.ofLp l) * (Uᵀ *ᵥ y.ofLp) i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [sq, Matrix.mulVec, dotProduct]
            simp [Matrix.transpose_apply]
        _ = ∑ l : Fin k, (∑ i : Fin r, U l i * (Uᵀ *ᵥ y.ofLp) i) * y.ofLp l := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            ring
        _ = ∑ l : Fin k, (WithLp.toLp 2 (U *ᵥ (Uᵀ *ᵥ y.ofLp))) l * y l := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            simp [Matrix.mulVec, dotProduct]
    calc ‖z‖ ^ 2
        = ⟪y, WithLp.toLp 2 (U *ᵥ (Uᵀ *ᵥ y.ofLp))⟫_ℝ := hinner
      _ ≤ ‖y‖ * ‖WithLp.toLp 2 (U *ᵥ (Uᵀ *ᵥ y.ofLp))‖ := real_inner_le_norm _ _
      _ = ‖y‖ * ‖z‖ := by
          rw [Matrix.norm_toLp2_orthonormalCols_mulVec hU (Uᵀ *ᵥ y.ofLp)]
  nlinarith [norm_nonneg z, norm_nonneg y]

end Helpers

/-! ### 1. Subspace-Constrained Operator-Norm Covering (`thm:main0`) -/

section SubspaceOpCovering

open scoped Matrix.Norms.L2Operator in
private lemma subspaceOpLinearClass_covering_nat {k d r_w : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (hr : Module.finrank ℝ V = r_w)
    {Bw Bx ε : ℝ} (hBw : 0 ≤ Bw) (hBx : 0 ≤ Bx) (hε : 0 < ε) :
    ∃ M : ℕ,
      (∀ (n : ℕ) (x : Fin n → (Fin d → ℝ)), (∀ i : Fin n, vecL2Norm (x i) ≤ Bx) →
        empSupCoveringNumber (subspaceOpLinearClass k d V Bw) ε x ≤ (M : ℕ∞)) ∧
      Real.log (M : ℝ) ≤ (r_w * d : ℝ) * Real.log (1 + 2 * Bw * Bx / ε) := by
  rcases eq_or_lt_of_le hBx with hBx0 | hBx_pos
  · subst hBx0
    refine ⟨1, fun n x hx ↦ ?_, by simp⟩
    rw [subspaceOpLinearClass_def]
    simpa using (empSupCoveringNumber_linearMapOfMatrix_le le_rfl hε x hx).1 rfl
  · let δ : ℝ≥0 := ⟨ε / Bx, div_nonneg hε.le hBx⟩
    have hδ_pos : 0 < δ := by
      change (0 : ℝ) < ε / Bx
      positivity
    have hmat_eq : subspaceOpMatrixClass k d V Bw =
        {W : Matrix (Fin k) (Fin d) ℝ |
          (∀ j : Fin d, WithLp.toLp 2 (fun i : Fin k ↦ W i j) ∈ V) ∧ ‖W‖ ≤ Bw} := by
      ext W
      simp only [subspaceOpMatrixClass_def, Set.mem_ofPred_eq, l2OpNorm_def]
    let M : ℕ := Nat.floor ((2 * Bw / (ε / Bx) + 1) ^ (r_w * d))
    have hmat_cov : Metric.coveringNumber δ (subspaceOpMatrixClass k d V Bw) ≤ (M : ℕ∞) := by
      have hcov := Matrix.coveringNumber_subspace_l2Op_le (d := Fin d) V hr hBw hδ_pos
      have hδ_coe : (δ : ℝ) = ε / Bx := rfl
      rw [Fintype.card_fin, hδ_coe] at hcov
      rwa [hmat_eq]
    have hbase_eq : 2 * Bw / (ε / Bx) + 1 = 1 + 2 * Bw * Bx / ε := by
      field_simp [hBx_pos.ne', hε.ne']
      ring
    have hbase_pos : 0 < 1 + 2 * Bw * Bx / ε := by positivity
    have hM_ge1 : 1 ≤ M := by
      have h1 : ((1 : ℕ) : ℝ) ≤ (2 * Bw / (ε / Bx) + 1) ^ (r_w * d) := by
        rw [Nat.cast_one, hbase_eq]
        exact one_le_pow₀ (by linarith [show 0 ≤ 2 * Bw * Bx / ε by positivity])
      exact Nat.le_floor h1
    refine ⟨M, fun n x hx ↦ ?_, ?_⟩
    · rw [subspaceOpLinearClass_def]
      exact ((empSupCoveringNumber_linearMapOfMatrix_le hBx hε x hx).2 hBx_pos).trans hmat_cov
    · have hfl_le : (M : ℝ) ≤ (1 + 2 * Bw * Bx / ε) ^ (r_w * d) := by
        dsimp only [M]
        rw [hbase_eq]
        exact Nat.floor_le (by positivity)
      calc Real.log (M : ℝ)
          ≤ Real.log ((1 + 2 * Bw * Bx / ε) ^ (r_w * d)) :=
            Real.log_le_log (Nat.cast_pos.mpr hM_ge1) hfl_le
        _ = ((r_w * d : ℕ) : ℝ) * Real.log (1 + 2 * Bw * Bx / ε) := Real.log_pow _ _
        _ = (r_w * d : ℝ) * Real.log (1 + 2 * Bw * Bx / ε) := by rw [Nat.cast_mul]

/-- Sample-restricted empirical $L_\infty$ metric-entropy bound for subspace-constrained linear
maps $x \mapsto W x$ with $\mathrm{col}(W) \subseteq V_W$ ($\dim V_W = r_w$) and
$\|W\|_{2 \to 2} \le B_w$ on samples satisfying $\|x_i\|_2 \le B_x$. -/
theorem thm_main0_sample {k d r_w n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (hr : Module.finrank ℝ V = r_w)
    {Bw Bx ε : ℝ} (hBw : 0 ≤ Bw) (hBx : 0 ≤ Bx) (hε : 0 < ε)
    (x : Fin n → (Fin d → ℝ)) (hx : ∀ i : Fin n, vecL2Norm (x i) ≤ Bx) :
    Real.log (empSupCoveringNumber (subspaceOpLinearClass k d V Bw) ε x : ℝ≥0∞).toReal ≤
      (r_w * d : ℝ) * Real.log (1 + 2 * Bw * Bx / ε) := by
  obtain ⟨M, hM_cov, hM_log⟩ := subspaceOpLinearClass_covering_nat (d := d) V hr hBw hBx hε
  exact log_toReal_le_of_le_nat (hM_cov n x hx) hM_log

/-- Worst-case empirical $L_\infty$ metric-entropy bound for subspace-constrained linear maps
$x \mapsto W x$ over all samples of size $n$ in the closed $\ell_2$ ball of radius $B_x$. -/
theorem thm_main0 {k d r_w : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (hr : Module.finrank ℝ V = r_w)
    {Bw Bx ε : ℝ} (hBw : 0 ≤ Bw) (hBx : 0 ≤ Bx) (hε : 0 < ε) (n : ℕ) :
    Real.log (worstCaseEmpSupCoveringNumber (subspaceOpLinearClass k d V Bw) ε Bx n :
      ℝ≥0∞).toReal ≤ (r_w * d : ℝ) * Real.log (1 + 2 * Bw * Bx / ε) := by
  obtain ⟨M, hM_cov, hM_log⟩ := subspaceOpLinearClass_covering_nat (d := d) V hr hBw hBx hε
  rw [worstCaseEmpSupCoveringNumber_def]
  exact log_iSup_covering_le (hM_cov n) hM_log

end SubspaceOpCovering

/-! ### 2. Maurey Sparsification and Subspace $(2,1)$-Norm Covering (`lem:maurey`, `thm:main1`) -/

section MaureyAndSubspaceL21

/-- **Maurey's sparsification lemma**: any sub-convex combination $\sum_{j=1}^d w_j g_j$
($w_j \ge 0$, $\sum_{j=1}^d w_j \le 1$, $\|g_j\| \le b$) in a real inner product space $H$ is
approximated for every $t \ge 1$ by $t^{-1} \sum_{j=1}^d k_j g_j$ ($k_j \in \mathbb{N}$,
$\sum_{j=1}^d k_j \le t$) within squared distance
$\bigl((\sum_{j=1}^d w_j) b^2 - \|\sum_{j=1}^d w_j g_j\|^2\bigr) / t$. -/
theorem lem_maurey {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ} (g : Fin d → H) (w : Fin d → ℝ) {b : ℝ} (t : ℕ)
    (ht : 1 ≤ t) (hb : 0 ≤ b) (hw_nonneg : ∀ j : Fin d, 0 ≤ w j)
    (hw_sum : ∑ j : Fin d, w j ≤ 1) (hg_norm : ∀ j : Fin d, ‖g j‖ ≤ b) :
    ∃ k : Fin d → ℕ, ∑ j : Fin d, k j ≤ t ∧
      ‖(∑ j : Fin d, w j • g j) - (t : ℝ)⁻¹ • ∑ j : Fin d, (k j : ℝ) • g j‖ ^ 2 ≤
        ((∑ j : Fin d, w j) * b ^ 2 - ‖∑ j : Fin d, w j • g j‖ ^ 2) / (t : ℝ) := by
  classical
  obtain ⟨y, _, k, hk_sum, rfl, hsq⟩ := ProbabilityTheory.maurey_sparsification
    Finset.univ g w b t ht hb (fun j _ ↦ hw_nonneg j) hw_sum (fun j _ ↦ hg_norm j)
  exact ⟨k, hk_sum, hsq⟩

private lemma subspaceL21LinearClass_image_representations {k d r_w : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (hr : Module.finrank ℝ V = r_w) (Bw : ℝ) :
    ∃ (U : Matrix (Fin k) (Fin r_w) ℝ),
      U.IsOrthonormalCols ∧
      let φ : EuclideanSpace ℝ (Fin r_w) → EuclideanSpace ℝ (Fin k) :=
        fun z ↦ WithLp.toLp 2 (U *ᵥ z.ofLp)
      let ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin r_w) :=
        fun y ↦ WithLp.toLp 2 (Uᵀ *ᵥ y.ofLp)
      subspaceL21LinearClass k d V Bw = (φ ∘ ·) '' rankL21LinearClass r_w d r_w Bw ∧
      rankL21LinearClass r_w d r_w Bw = (ψ ∘ ·) '' subspaceL21LinearClass k d V Bw := by
  obtain ⟨U, hU, hfac, hcol⟩ := Matrix.exists_orthonormalCols_factorization (d := Fin d) V hr
  refine ⟨U, hU, ?_, ?_⟩
  · rw [subspaceL21LinearClass_def, rankL21LinearClass_def]
    ext f
    simp only [Set.mem_image]
    constructor
    · rintro ⟨W, hW, rfl⟩
      rw [subspaceL21MatrixClass_def] at hW
      obtain ⟨hWcol, hW21⟩ := hW
      obtain ⟨hWeq, _, hU21⟩ := hfac W hWcol
      refine ⟨linearMapOfMatrix (Uᵀ * W), ⟨Uᵀ * W, ?_, rfl⟩, ?_⟩
      · rw [rankL21MatrixClass_def]
        refine ⟨(Uᵀ * W).rank_le_card_nonzeroRowFinset.trans
          (by simpa using (Uᵀ * W).card_nonzeroRowFinset_le), ?_⟩
        rw [colL2L1Norm_def, hU21, ← colL2L1Norm_def]
        exact hW21
      · ext x i
        simp only [Function.comp_apply, linearMapOfMatrix_def, WithLp.ofLp_toLp,
          Matrix.mulVec_mulVec, ← hWeq]
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      rw [rankL21MatrixClass_def] at hA
      refine ⟨U * A, ?_, ?_⟩
      · rw [subspaceL21MatrixClass_def]
        refine ⟨hcol A, ?_⟩
        rw [colL2L1Norm_def, Matrix.colL2L1Norm_orthonormalCols_mul hU A, ← colL2L1Norm_def]
        exact hA.2
      · ext x i
        simp only [Function.comp_apply, linearMapOfMatrix_def, WithLp.ofLp_toLp,
          Matrix.mulVec_mulVec]
  · have hgram : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp hU
    rw [subspaceL21LinearClass_def, rankL21LinearClass_def]
    ext g
    simp only [Set.mem_image]
    constructor
    · rintro ⟨A, hA, rfl⟩
      rw [rankL21MatrixClass_def] at hA
      refine ⟨linearMapOfMatrix (U * A), ⟨U * A, ?_, rfl⟩, ?_⟩
      · rw [subspaceL21MatrixClass_def]
        refine ⟨hcol A, ?_⟩
        rw [colL2L1Norm_def, Matrix.colL2L1Norm_orthonormalCols_mul hU A, ← colL2L1Norm_def]
        exact hA.2
      · ext x l
        simp only [Function.comp_apply, linearMapOfMatrix_def, WithLp.ofLp_toLp]
        rw [← Matrix.mulVec_mulVec x U A, Matrix.mulVec_mulVec (A *ᵥ x) Uᵀ U,
          hgram, Matrix.one_mulVec]
    · rintro ⟨_, ⟨W, hW, rfl⟩, rfl⟩
      rw [subspaceL21MatrixClass_def] at hW
      obtain ⟨hWcol, hW21⟩ := hW
      obtain ⟨_, _, hU21⟩ := hfac W hWcol
      refine ⟨Uᵀ * W, ?_, ?_⟩
      · rw [rankL21MatrixClass_def]
        refine ⟨(Uᵀ * W).rank_le_card_nonzeroRowFinset.trans
          (by simpa using (Uᵀ * W).card_nonzeroRowFinset_le), ?_⟩
        rw [colL2L1Norm_def, hU21, ← colL2L1Norm_def]
        exact hW21
      · ext x l
        simp only [Function.comp_apply, linearMapOfMatrix_def, WithLp.ofLp_toLp,
          Matrix.mulVec_mulVec]

/-- Orthonormal-column reduction of empirical $L_\infty$ covering numbers for subspace-constrained
$(2,1)$-norm linear classes to the $r_w \times d$ matrix class $\mathcal{F}_*^{(2,1)}(r_w)$. -/
theorem subspaceL21LinearClass_empSupCoveringNumber_eq {k d r_w n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (hr : Module.finrank ℝ V = r_w)
    (Bw ε : ℝ) (x : Fin n → (Fin d → ℝ)) :
    empSupCoveringNumber (subspaceL21LinearClass k d V Bw) ε x =
      empSupCoveringNumber (rankL21LinearClass r_w d r_w Bw) ε x := by
  obtain ⟨U, hU, hsub1, hsub2⟩ := subspaceL21LinearClass_image_representations (d := d) V hr Bw
  let φ : EuclideanSpace ℝ (Fin r_w) → EuclideanSpace ℝ (Fin k) :=
    fun z ↦ WithLp.toLp 2 (U *ᵥ z.ofLp)
  let ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin r_w) :=
    fun y ↦ WithLp.toLp 2 (Uᵀ *ᵥ y.ofLp)
  have hφ : LipschitzWith 1 φ := lipschitzWith_one_orthonormalCols_mulVec hU
  have hψ : LipschitzWith 1 ψ := lipschitzWith_one_orthonormalCols_transpose_mulVec hU
  rw [empSupCoveringNumber_def, empSupCoveringNumber_def]
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [hsub1]
    simpa only [NNReal.coe_one, one_mul] using
      ProbabilityTheory.empSupCoveringNumber_image_le_of_lipschitz hφ
        (rankL21LinearClass r_w d r_w Bw) ε x
  · conv_lhs => rw [hsub2]
    simpa only [NNReal.coe_one, one_mul] using
      ProbabilityTheory.empSupCoveringNumber_image_le_of_lipschitz hψ
        (subspaceL21LinearClass k d V Bw) ε x

/-- Orthonormal-column reduction of empirical vector $L_2(\hat{P}_x)$ covering numbers for
subspace-constrained $(2,1)$-norm linear classes. -/
theorem subspaceL21LinearClass_empVecL2CoveringNumber_eq {k d r_w n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (hr : Module.finrank ℝ V = r_w)
    (Bw ε : ℝ) (x : Fin n → (Fin d → ℝ)) :
    empVecL2CoveringNumber (subspaceL21LinearClass k d V Bw) ε x =
      empVecL2CoveringNumber (rankL21LinearClass r_w d r_w Bw) ε x := by
  obtain ⟨U, hU, hsub1, hsub2⟩ := subspaceL21LinearClass_image_representations (d := d) V hr Bw
  let φ : EuclideanSpace ℝ (Fin r_w) → EuclideanSpace ℝ (Fin k) :=
    fun z ↦ WithLp.toLp 2 (U *ᵥ z.ofLp)
  let ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin r_w) :=
    fun y ↦ WithLp.toLp 2 (Uᵀ *ᵥ y.ofLp)
  have hφ : LipschitzWith 1 φ := lipschitzWith_one_orthonormalCols_mulVec hU
  have hψ : LipschitzWith 1 ψ := lipschitzWith_one_orthonormalCols_transpose_mulVec hU
  rw [empVecL2CoveringNumber_def, empVecL2CoveringNumber_def]
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [hsub1]
    exact empVecL2CoveringNumber_image_le_of_lipschitzOne hφ (rankL21LinearClass r_w d r_w Bw) ε x
  · conv_lhs => rw [hsub2]
    exact empVecL2CoveringNumber_image_le_of_lipschitzOne hψ (subspaceL21LinearClass k d V Bw) ε x

/-- Orthonormal-column reduction of worst-case $\ell_1$-ball empirical $L_\infty$ covering numbers
for subspace-constrained $(2,1)$-norm linear classes. -/
theorem subspaceL21LinearClass_worstCaseEmpSupL1CoveringNumber_eq {k d r_w : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (hr : Module.finrank ℝ V = r_w)
    (Bw ε Bx : ℝ) (n : ℕ) :
    worstCaseEmpSupL1CoveringNumber (subspaceL21LinearClass k d V Bw) ε Bx n =
      worstCaseEmpSupL1CoveringNumber (rankL21LinearClass r_w d r_w Bw) ε Bx n := by
  rw [worstCaseEmpSupL1CoveringNumber_def, worstCaseEmpSupL1CoveringNumber_def]
  simp_rw [subspaceL21LinearClass_empSupCoveringNumber_eq V hr Bw ε]

private lemma signed_l1_weights_spec {r d : ℕ} (hr : 1 ≤ r) {Bw : ℝ} (hBw : 0 < Bw)
    (A : Matrix (Fin r) (Fin d) ℝ) (hA : colL2L1Norm A ≤ Bw) :
    let M_scale : ℝ := √(r : ℝ) * Bw
    let w : Bool × (Fin r × Fin d) → ℝ := fun p ↦
      if p.1 then max (A p.2.1 p.2.2) 0 / M_scale else max (-A p.2.1 p.2.2) 0 / M_scale
    (∀ p, 0 ≤ w p) ∧ (∑ p, w p ≤ 1) ∧
    (∀ l j, w (true, (l, j)) - w (false, (l, j)) = A l j / M_scale) := by
  intro M_scale w
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.zero_lt_of_ne_zero (by omega))
  have hsqrt_pos : 0 < √(r : ℝ) := Real.sqrt_pos.mpr hr_pos
  have hM_pos : 0 < M_scale := by positivity
  refine ⟨fun p ↦ by dsimp only [w]; cases p.1 <;> positivity, ?_, fun l j ↦ ?_⟩
  · have hpair : ∀ (l : Fin r) (j : Fin d),
        w (true, (l, j)) + w (false, (l, j)) = |A l j| / M_scale := fun l j ↦ by
      dsimp only [w]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← add_div]
      congr 1
      rcases le_total 0 (A l j) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]
    have hsum_eq : ∑ p : Bool × (Fin r × Fin d), w p = A.entryL1Norm / M_scale := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp_rw [Fintype.sum_prod_type]
      rw [← Finset.sum_add_distrib]
      simp_rw [← Finset.sum_add_distrib, hpair, ← Finset.sum_div, Matrix.entryL1Norm_def]
    rw [hsum_eq, div_le_one hM_pos]
    have hentry := A.entryL1Norm_le_sqrt_card_mul_colL2L1Norm
    rw [Fintype.card_fin, ← colL2L1Norm_def] at hentry
    exact hentry.trans (mul_le_mul_of_nonneg_left hA hsqrt_pos.le)
  · dsimp only [w]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← sub_div]
    congr 1
    rcases le_total 0 (A l j) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

/-- Sharp repaired empirical vector $L_2(\hat{P}_x)$ metric-entropy bound for
$\mathcal{F}^{(2,1)}$ over $\ell_1$ input balls of radius $B_x$. -/
theorem thm_main1_empVecL2 {k d r_w n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (hr : Module.finrank ℝ V = r_w)
    (hrw : 1 ≤ r_w) (hn : 1 ≤ n) {Bw Bx ε : ℝ} (hBw : 0 < Bw) (hBx : 0 < Bx) (hε : 0 < ε)
    (x : Fin n → (Fin d → ℝ)) (hx : ∀ i : Fin n, vecL1Norm (x i) ≤ Bx) :
    Real.log (empVecL2CoveringNumber (subspaceL21LinearClass k d V Bw) ε x : ℝ≥0∞).toReal ≤
      (Nat.ceil (r_w * Bw ^ 2 * Bx ^ 2 / ε ^ 2) : ℝ) * Real.log (2 * (r_w * d : ℝ) + 1) := by
  rw [subspaceL21LinearClass_empVecL2CoveringNumber_eq V hr, empVecL2CoveringNumber_def]
  have hn_pos : 0 < n := Nat.zero_lt_of_ne_zero (by omega)
  have hrw_pos : (0 : ℝ) < r_w := Nat.cast_pos.mpr (Nat.zero_lt_of_ne_zero (by omega))
  have hsqrt_pos : 0 < √(r_w : ℝ) := Real.sqrt_pos.mpr hrw_pos
  let B : ℝ := √(r_w : ℝ) * Bw * Bx
  have hB : 0 < B := by positivity
  let s : Finset (Bool × (Fin r_w × Fin d)) := Finset.univ
  let sign : Bool → ℝ := fun b ↦ if b then 1 else -1
  let Φ : Bool × (Fin r_w × Fin d) → (Fin d → ℝ) → EuclideanSpace ℝ (Fin r_w) :=
    fun p z ↦ (sign p.1 * √(r_w : ℝ) * Bw * z p.2.2) • EuclideanSpace.single p.2.1 (1 : ℝ)
  have hsingle_norm : ∀ l : Fin r_w, ‖EuclideanSpace.single l (1 : ℝ)‖ = 1 := fun l ↦ by
    have hsq : ‖EuclideanSpace.single l (1 : ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Finset.sum_ite_eq']
    nlinarith [norm_nonneg (EuclideanSpace.single l (1 : ℝ))]
  have hΦ : ∀ p ∈ s, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Φ p (x i)‖ ^ 2 ≤ B ^ 2 := by
    intro p _
    have hpt : ∀ i : Fin n, ‖Φ p (x i)‖ ≤ B := fun i ↦ by
      dsimp only [Φ]
      rw [norm_smul, Real.norm_eq_abs, hsingle_norm, mul_one]
      have hsign : |sign p.1| = 1 := by cases p.1 <;> norm_num [sign]
      have habs : |sign p.1 * √(r_w : ℝ) * Bw * x i p.2.2| =
          √(r_w : ℝ) * Bw * |x i p.2.2| := by
        rw [abs_mul, abs_mul, abs_mul, hsign, one_mul, abs_of_pos hsqrt_pos, abs_of_pos hBw]
      rw [habs]
      have hxi : |x i p.2.2| ≤ Bx := by
        have hle := Finset.single_le_sum (f := fun j : Fin d ↦ |x i j|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p.2.2)
        rw [← vecL1Norm_def] at hle
        exact hle.trans (hx i)
      calc √(r_w : ℝ) * Bw * |x i p.2.2|
          ≤ √(r_w : ℝ) * Bw * Bx := mul_le_mul_of_nonneg_left hxi (by positivity)
        _ = B := rfl
    have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Φ p (x i)‖ ^ 2
        ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, B ^ 2 := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hpt i) 2)
          (inv_nonneg.mpr hn_real.le)
      _ = B ^ 2 := by simp [hn_real.ne']
  have hℱ : rankL21LinearClass r_w d r_w Bw ⊆
      {f | ∃ w : Bool × (Fin r_w × Fin d) → ℝ,
        (∀ p ∈ s, 0 ≤ w p) ∧ (∑ p ∈ s, w p ≤ 1) ∧
        ∀ i : Fin n, f (x i) = ∑ p ∈ s, w p • Φ p (x i)} := by
    rw [rankL21LinearClass_def]
    rintro _ ⟨A, hA, rfl⟩
    rw [rankL21MatrixClass_def] at hA
    obtain ⟨hw_nn, hw_sum, hw_diff⟩ := signed_l1_weights_spec hrw hBw A hA.2
    let M_scale : ℝ := √(r_w : ℝ) * Bw
    let w : Bool × (Fin r_w × Fin d) → ℝ := fun p ↦
      if p.1 then max (A p.2.1 p.2.2) 0 / M_scale else max (-A p.2.1 p.2.2) 0 / M_scale
    refine ⟨w, fun p _ ↦ hw_nn p, hw_sum, fun i ↦ ?_⟩
    have hcoord : ∀ (l : Fin r_w) (j : Fin d),
        w (true, (l, j)) • Φ (true, (l, j)) (x i) +
          w (false, (l, j)) • Φ (false, (l, j)) (x i) =
        (A l j * x i j) • EuclideanSpace.single l (1 : ℝ) := fun l j ↦ by
      simp only [Φ, sign, ↓reduceIte, Bool.false_eq_true, smul_smul, ← add_smul]
      congr 1
      have hd := hw_diff l j
      dsimp only [M_scale] at hd
      calc w (true, (l, j)) * (1 * √(r_w : ℝ) * Bw * x i j) +
            w (false, (l, j)) * (-1 * √(r_w : ℝ) * Bw * x i j)
          = (w (true, (l, j)) - w (false, (l, j))) * (√(r_w : ℝ) * Bw * x i j) := by ring
        _ = (A l j / (√(r_w : ℝ) * Bw)) * (√(r_w : ℝ) * Bw * x i j) := by rw [hd]
        _ = A l j * x i j := by field_simp [hsqrt_pos.ne', hBw.ne']
    have hsum_vec : ∑ p ∈ s, w p • Φ p (x i) =
        ∑ l : Fin r_w, ((A *ᵥ x i) l) • EuclideanSpace.single l (1 : ℝ) := by
      dsimp only [s]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp_rw [Fintype.sum_prod_type]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      simp_rw [hcoord l, ← Finset.sum_smul]
      rfl
    rw [hsum_vec]
    ext l₀
    simp [linearMapOfMatrix_apply, Finset.sum_apply, Pi.single_apply]
  have hbound := ProbabilityTheory.log_empVecL2CoveringNumber_l1Hull_le
    (by simpa only [Fintype.card_fin] using hn_pos) hB hε s Φ x
    (by simpa only [Fintype.card_fin] using hΦ) hℱ
  have hB_sq : B ^ 2 / ε ^ 2 = (r_w : ℝ) * Bw ^ 2 * Bx ^ 2 / ε ^ 2 := by
    dsimp only [B]
    rw [mul_pow, mul_pow, Real.sq_sqrt hrw_pos.le]
  have hcard : (s.card : ℝ) + 1 = 2 * (r_w * d : ℝ) + 1 := by
    have hc : s.card = 2 * (r_w * d) := by
      simp [s, Fintype.card_prod]
    rw [hc]
    push_cast
    ring
  rwa [hB_sq, hcard] at hbound

private lemma empSupCoveringNumber_rankL21_diag_le_pow {r d n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    {Bw Bx ε : ℝ} (hBw : 0 < Bw) (hBx : 0 < Bx) (hε : 0 < ε)
    (x : Fin n → (Fin d → ℝ)) (hx : ∀ i : Fin n, vecL1Norm (x i) ≤ Bx) :
    empSupCoveringNumber (rankL21LinearClass r d r Bw) ε x ≤
      (((2 * (r * d) + 1) ^ (Nat.floor (2 * (r : ℝ) ^ 2 * Bw ^ 2 * Bx ^ 2 *
        Real.log (2 * (r * n : ℝ)) / ε ^ 2) + 1) : ℕ) : ℕ∞) := by
  classical
  have hr_pos : 0 < r := Nat.zero_lt_of_ne_zero (by omega)
  have hn_pos : 0 < n := Nat.zero_lt_of_ne_zero (by omega)
  have hm_pos : 0 < r * n := Nat.mul_pos hr_pos hn_pos
  have hr_real : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  have hsqrt_pos : 0 < √(r : ℝ) := Real.sqrt_pos.mpr hr_real
  let e_idx : Fin (r * n) ≃ Fin n × Fin r :=
    finProdFinEquiv.symm.trans (Equiv.prodComm (Fin r) (Fin n))
  let y : Fin (r * n) → (Fin d → ℝ) × Fin r := fun idx ↦ (x (e_idx idx).1, (e_idx idx).2)
  let toScalar : Matrix (Fin r) (Fin d) ℝ → (Fin d → ℝ) × Fin r → ℝ :=
    fun A q ↦ √(r : ℝ) * (A *ᵥ q.1) q.2
  let 𝒢 : Set ((Fin d → ℝ) × Fin r → ℝ) := toScalar '' rankL21MatrixClass r d r Bw
  have h𝒢_lt_top : ProbabilityTheory.empSupCoveringNumber 𝒢 ε y < ⊤ := by
    refine empSupCoveringNumber_lt_top_of_bdd (c_x := √(r : ℝ) * Bw * Bx) (by positivity) ?_ hε
    rintro _ ⟨A, hA, rfl⟩ idx
    rw [rankL21MatrixClass_def] at hA
    dsimp only [toScalar, y]
    rw [abs_mul, abs_of_pos hsqrt_pos]
    have hcoord : |(A *ᵥ x (e_idx idx).1) (e_idx idx).2| ≤ vecL2Norm (A *ᵥ x (e_idx idx).1) := by
      rw [vecL2Norm_def]
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (WithLp.toLp 2 (A *ᵥ x (e_idx idx).1)) (e_idx idx).2
    have hmul : vecL2Norm (A *ᵥ x (e_idx idx).1) ≤ Bw * Bx :=
      (vecL2Norm_mulVec_le_colL2L1Norm_mul_vecL1Norm A _).trans
        (mul_le_mul hA.2 (hx _) (vecL1Norm_nonneg _) hBw.le)
    calc √(r : ℝ) * |(A *ᵥ x (e_idx idx).1) (e_idx idx).2|
        ≤ √(r : ℝ) * (Bw * Bx) := mul_le_mul_of_nonneg_left (hcoord.trans hmul) hsqrt_pos.le
      _ = √(r : ℝ) * Bw * Bx := by ring
  have hcov_le : empSupCoveringNumber (rankL21LinearClass r d r Bw) ε x ≤
      ProbabilityTheory.empSupCoveringNumber 𝒢 ε y := by
    let N : ℕ := (ProbabilityTheory.empSupCoveringNumber 𝒢 ε y).toNat
    have hN_coe : (N : ℕ∞) = ProbabilityTheory.empSupCoveringNumber 𝒢 ε y :=
      ENat.natCast_toNat h𝒢_lt_top.ne
    obtain ⟨C_scal, hC_card, hC_net⟩ :=
      (ProbabilityTheory.empSupCoveringNumber_le_iff 𝒢 ε y N).mp hN_coe.ge
    let unstack : (Fin (r * n) → ℝ) → (Fin n → EuclideanSpace ℝ (Fin r)) :=
      fun c i ↦ WithLp.toLp 2 (fun l : Fin r ↦ (√(r : ℝ))⁻¹ * c (e_idx.symm (i, l)))
    let C_vec : Finset (Fin n → EuclideanSpace ℝ (Fin r)) := C_scal.image unstack
    rw [empSupCoveringNumber_def]
    refine (ProbabilityTheory.empSupCoveringNumber_le_of_net C_vec ?_).trans
      ((ENat.natCast_le_natCast.mpr (Finset.card_image_le.trans hC_card)).trans_eq hN_coe)
    rw [rankL21LinearClass_def]
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨c, hc, hpt⟩ := hC_net (toScalar A) ⟨A, hA, rfl⟩
    refine ⟨unstack c, Finset.mem_image_of_mem unstack hc, fun i ↦ ?_⟩
    rw [max_eq_left hε.le]
    refine le_of_sq_le_sq ?_ hε.le
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ l : Fin r,
        ‖(linearMapOfMatrix A (x i) - unstack c i).ofLp l‖ ^ 2 ≤ (r : ℝ)⁻¹ * ε ^ 2 := fun l ↦ by
      rw [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply, linearMapOfMatrix_apply]
      have hrew : (A *ᵥ x i) l - (unstack c i).ofLp l =
          (√(r : ℝ))⁻¹ * (toScalar A (y (e_idx.symm (i, l))) - c (e_idx.symm (i, l))) := by
        simp only [unstack, toScalar, y, Equiv.apply_symm_apply]
        field_simp [hsqrt_pos.ne']
      rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hsqrt_pos), mul_pow, inv_pow,
        Real.sq_sqrt hr_real.le]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hr_real.le)
      have hidx := hpt (e_idx.symm (i, l))
      rw [Real.norm_eq_abs, max_eq_left hε.le] at hidx
      exact pow_le_pow_left₀ (abs_nonneg _) hidx 2
    calc ∑ l : Fin r, ‖(linearMapOfMatrix A (x i) - unstack c i).ofLp l‖ ^ 2
        ≤ ∑ _l : Fin r, (r : ℝ)⁻¹ * ε ^ 2 := Finset.sum_le_sum fun l _ ↦ hcoord l
      _ = (r : ℝ) * ((r : ℝ)⁻¹ * ε ^ 2) := by simp
      _ = ε ^ 2 := mul_inv_cancel_left₀ hr_real.ne' (ε ^ 2)
  let B : ℝ := (r : ℝ) * Bw * Bx
  have hB : 0 < B := by positivity
  let s : Finset (Bool × (Fin r × Fin d)) := Finset.univ
  let sign : Bool → ℝ := fun b ↦ if b then 1 else -1
  let Φ : Bool × (Fin r × Fin d) → (Fin d → ℝ) × Fin r → ℝ :=
    fun p q ↦ if p.2.1 = q.2 then sign p.1 * (r : ℝ) * Bw * q.1 p.2.2 else 0
  have hΦ : ∀ p ∈ s, ∀ idx : Fin (r * n), |Φ p (y idx)| ≤ B := by
    intro p _ idx
    dsimp only [Φ, y]
    split_ifs with heq
    · have hsign : |sign p.1| = 1 := by cases p.1 <;> norm_num [sign]
      have habs : |sign p.1 * (r : ℝ) * Bw * x (e_idx idx).1 p.2.2| =
          (r : ℝ) * Bw * |x (e_idx idx).1 p.2.2| := by
        rw [abs_mul, abs_mul, abs_mul, hsign, one_mul, abs_of_pos hr_real, abs_of_pos hBw]
      rw [habs]
      have hxi : |x (e_idx idx).1 p.2.2| ≤ Bx := by
        have hle := Finset.single_le_sum (f := fun j : Fin d ↦ |x (e_idx idx).1 j|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p.2.2)
        rw [← vecL1Norm_def] at hle
        exact hle.trans (hx _)
      calc (r : ℝ) * Bw * |x (e_idx idx).1 p.2.2|
          ≤ (r : ℝ) * Bw * Bx := mul_le_mul_of_nonneg_left hxi (by positivity)
        _ = B := rfl
    · rw [abs_zero]
      exact hB.le
  have h𝒢_sub : 𝒢 ⊆
      {g | ∃ w : Bool × (Fin r × Fin d) → ℝ,
        (∀ p ∈ s, 0 ≤ w p) ∧ (∑ p ∈ s, w p ≤ 1) ∧
        ∀ idx : Fin (r * n), g (y idx) = ∑ p ∈ s, w p * Φ p (y idx)} := by
    rintro _ ⟨A, hA, rfl⟩
    rw [rankL21MatrixClass_def] at hA
    obtain ⟨hw_nn, hw_sum, hw_diff⟩ := signed_l1_weights_spec hr hBw A hA.2
    let M_scale : ℝ := √(r : ℝ) * Bw
    let w : Bool × (Fin r × Fin d) → ℝ := fun p ↦
      if p.1 then max (A p.2.1 p.2.2) 0 / M_scale else max (-A p.2.1 p.2.2) 0 / M_scale
    refine ⟨w, fun p _ ↦ hw_nn p, hw_sum, fun idx ↦ ?_⟩
    let q := y idx
    have hterm : ∀ (l : Fin r) (j : Fin d),
        w (true, (l, j)) * Φ (true, (l, j)) q + w (false, (l, j)) * Φ (false, (l, j)) q =
          if l = q.2 then √(r : ℝ) * (A l j * q.1 j) else 0 := fun l j ↦ by
      simp only [Φ, sign, ↓reduceIte, Bool.false_eq_true]
      split_ifs with heq
      · have hd := hw_diff l j
        dsimp only [M_scale] at hd
        have hr_sq : (r : ℝ) = √(r : ℝ) * √(r : ℝ) := (Real.mul_self_sqrt hr_real.le).symm
        calc w (true, (l, j)) * (1 * (r : ℝ) * Bw * q.1 j) +
              w (false, (l, j)) * (-1 * (r : ℝ) * Bw * q.1 j)
            = (w (true, (l, j)) - w (false, (l, j))) * ((r : ℝ) * Bw * q.1 j) := by ring
          _ = (A l j / (√(r : ℝ) * Bw)) * ((√(r : ℝ) * √(r : ℝ)) * Bw * q.1 j) := by
              rw [hd, ← hr_sq]
          _ = √(r : ℝ) * (A l j * q.1 j) := by field_simp [hsqrt_pos.ne', hBw.ne']
      · ring
    change toScalar A q = ∑ p ∈ s, w p * Φ p q
    dsimp only [s]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp_rw [Fintype.sum_prod_type]
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ l : Fin r,
        (∑ j : Fin d, w (true, (l, j)) * Φ (true, (l, j)) q) +
          (∑ j : Fin d, w (false, (l, j)) * Φ (false, (l, j)) q) =
        if l = q.2 then √(r : ℝ) * (A *ᵥ q.1) l else 0 := fun l ↦ by
      rw [← Finset.sum_add_distrib]
      simp_rw [hterm l]
      split_ifs with heq
      · simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
      · simp
    simp_rw [hinner]
    rw [Finset.sum_ite_eq']
    simp [toScalar]
  have hlog_bd := ProbabilityTheory.log_empSupCoveringNumber_l1Hull_le
    (by simpa only [Fintype.card_fin] using hm_pos) hB hε s Φ y hΦ h𝒢_sub
  rw [Fintype.card_fin] at hlog_bd
  let t : ℕ := Nat.floor (2 * (r : ℝ) ^ 2 * Bw ^ 2 * Bx ^ 2 *
    Real.log (2 * (r * n : ℝ)) / ε ^ 2) + 1
  have hlog_eq : Real.log (ProbabilityTheory.empSupCoveringNumber 𝒢 ε y : ℝ≥0∞).toReal ≤
      (t : ℝ) * Real.log (2 * (r * d : ℝ) + 1) := by
    have hB_eq : 2 * B ^ 2 * Real.log (2 * ((r * n : ℕ) : ℝ)) / ε ^ 2 =
        2 * (r : ℝ) ^ 2 * Bw ^ 2 * Bx ^ 2 * Real.log (2 * (r * n : ℝ)) / ε ^ 2 := by
      dsimp only [B]
      rw [Nat.cast_mul]
      ring
    have hcard : (s.card : ℝ) + 1 = 2 * (r * d : ℝ) + 1 := by
      have hc : s.card = 2 * (r * d) := by
        simp [s, Fintype.card_prod]
      rw [hc]
      push_cast
      ring
    simpa only [hB_eq, hcard, t] using hlog_bd
  have h𝒢_pos : 0 < ProbabilityTheory.empSupCoveringNumber 𝒢 ε y := by
    rw [ProbabilityTheory.empSupCoveringNumber_pos_iff]
    exact ⟨toScalar 0, 0, zero_mem_rankL21MatrixClass hBw.le, rfl⟩
  let N : ℕ := (ProbabilityTheory.empSupCoveringNumber 𝒢 ε y).toNat
  have hN_coe : (N : ℕ∞) = ProbabilityTheory.empSupCoveringNumber 𝒢 ε y :=
    ENat.natCast_toNat h𝒢_lt_top.ne
  have hN_pos : 0 < N := by
    by_contra h0
    have hz : N = 0 := by omega
    rw [hz, Nat.cast_zero] at hN_coe
    exact h𝒢_pos.ne hN_coe
  have hreal_eq : (ProbabilityTheory.empSupCoveringNumber 𝒢 ε y : ℝ≥0∞).toReal = (N : ℝ) := by
    rw [← hN_coe, ENat.toENNReal_coe, ENNReal.toReal_natCast]
  rw [hreal_eq] at hlog_eq
  have hpow_eq : (t : ℝ) * Real.log (2 * (r * d : ℝ) + 1) =
      Real.log (((2 * (r * d) + 1) ^ t : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    rfl
  rw [hpow_eq] at hlog_eq
  have hpow_pos : (0 : ℝ) < (((2 * (r * d) + 1) ^ t : ℕ) : ℝ) := by positivity
  have hN_le : N ≤ (2 * (r * d) + 1) ^ t :=
    Nat.cast_le.mp ((Real.log_le_log_iff (Nat.cast_pos.mpr hN_pos) hpow_pos).mp hlog_eq)
  exact hcov_le.trans ((hN_coe.symm).trans_le (ENat.natCast_le_natCast.mpr hN_le))

/-- Sharp repaired sample-restricted empirical $L_\infty$ metric-entropy bound for
$\mathcal{F}^{(2,1)}$ over $\ell_1$ input balls of radius $B_x$. -/
theorem thm_main1_empSup {k d r_w n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (hr : Module.finrank ℝ V = r_w)
    (hrw : 1 ≤ r_w) (hn : 1 ≤ n) {Bw Bx ε : ℝ} (hBw : 0 < Bw) (hBx : 0 < Bx) (hε : 0 < ε)
    (x : Fin n → (Fin d → ℝ)) (hx : ∀ i : Fin n, vecL1Norm (x i) ≤ Bx) :
    Real.log (empSupCoveringNumber (subspaceL21LinearClass k d V Bw) ε x : ℝ≥0∞).toReal ≤
      ((Nat.floor (2 * (r_w : ℝ) ^ 2 * Bw ^ 2 * Bx ^ 2 * Real.log (2 * (r_w * n : ℝ)) /
        ε ^ 2) + 1 : ℕ) : ℝ) * Real.log (2 * (r_w * d : ℝ) + 1) := by
  rw [subspaceL21LinearClass_empSupCoveringNumber_eq V hr]
  have hcov := empSupCoveringNumber_rankL21_diag_le_pow hrw hn hBw hBx hε x hx
  have hlog := log_toReal_le_mul_log_of_le_pow hcov
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hlog

/-- Sharp repaired worst-case empirical $L_\infty$ metric-entropy bound for
$\mathcal{F}^{(2,1)}$ over all samples of size $n$ in the closed $\ell_1$ ball of radius $B_x$. -/
theorem thm_main1_worstCase {k d r_w n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (hr : Module.finrank ℝ V = r_w)
    (hrw : 1 ≤ r_w) (hn : 1 ≤ n) {Bw Bx ε : ℝ} (hBw : 0 < Bw) (hBx : 0 < Bx) (hε : 0 < ε) :
    Real.log (worstCaseEmpSupL1CoveringNumber (subspaceL21LinearClass k d V Bw) ε Bx n :
      ℝ≥0∞).toReal ≤
      ((Nat.floor (2 * (r_w : ℝ) ^ 2 * Bw ^ 2 * Bx ^ 2 * Real.log (2 * (r_w * n : ℝ)) /
        ε ^ 2) + 1 : ℕ) : ℝ) * Real.log (2 * (r_w * d : ℝ) + 1) := by
  rw [subspaceL21LinearClass_worstCaseEmpSupL1CoveringNumber_eq V hr,
    worstCaseEmpSupL1CoveringNumber_def]
  let t : ℕ := Nat.floor (2 * (r_w : ℝ) ^ 2 * Bw ^ 2 * Bx ^ 2 *
    Real.log (2 * (r_w * n : ℝ)) / ε ^ 2) + 1
  have hM_log : Real.log (((2 * (r_w * d) + 1) ^ t : ℕ) : ℝ) ≤
      (t : ℝ) * Real.log (2 * (r_w * d : ℝ) + 1) := by
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_one,
      Real.log_pow]
  exact log_iSup_covering_le
    (fun x hx ↦ empSupCoveringNumber_rankL21_diag_le_pow hrw hn hBw hBx hε x hx)
    hM_log

/-- Quadratic-scale worst-case empirical $L_\infty$ metric-entropy bound for $\mathcal{F}^{(2,1)}$
valid for all $0 < \varepsilon \le 2 B_x B_w$. -/
theorem thm_main1_worstCase_quadratic {k d r_w n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (hr : Module.finrank ℝ V = r_w)
    (hrw : 1 ≤ r_w) (hn : 1 ≤ n) {Bw Bx ε : ℝ} (hBw : 0 < Bw) (hBx : 0 < Bx) (hε : 0 < ε)
    (hε_le : ε ≤ 2 * Bx * Bw) :
    Real.log (worstCaseEmpSupL1CoveringNumber (subspaceL21LinearClass k d V Bw) ε Bx n :
      ℝ≥0∞).toReal ≤
      (Bw * Bx * Real.sqrt ((2 * (r_w : ℝ) ^ 2 * Real.log (2 * (r_w * n : ℝ)) + 4) *
        Real.log (2 * (r_w * d : ℝ) + 1))) ^ 2 / ε ^ 2 := by
  refine (thm_main1_worstCase V hr hrw hn hBw hBx hε).trans ?_
  have hrw_real : (1 : ℝ) ≤ r_w := Nat.one_le_cast.mpr hrw
  have hn_real : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hlog_rn : 0 ≤ Real.log (2 * (r_w * n : ℝ)) :=
    Real.log_nonneg (by nlinarith)
  have hlog_rd : 0 ≤ Real.log (2 * (r_w * d : ℝ) + 1) :=
    Real.log_nonneg (by linarith [show 0 ≤ 2 * (r_w * d : ℝ) by positivity])
  have hrad_nn : 0 ≤ (2 * (r_w : ℝ) ^ 2 * Real.log (2 * (r_w * n : ℝ)) + 4) *
      Real.log (2 * (r_w * d : ℝ) + 1) := by positivity
  let X : ℝ := 2 * (r_w : ℝ) ^ 2 * Bw ^ 2 * Bx ^ 2 * Real.log (2 * (r_w * n : ℝ)) / ε ^ 2
  have hX_nn : 0 ≤ X := by dsimp only [X]; positivity
  have hfl : ((Nat.floor X + 1 : ℕ) : ℝ) ≤ X + 4 * Bw ^ 2 * Bx ^ 2 / ε ^ 2 := by
    rw [Nat.cast_add, Nat.cast_one]
    have h1 : (1 : ℝ) ≤ 4 * Bw ^ 2 * Bx ^ 2 / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε)]
      have hsq : ε ^ 2 ≤ (2 * Bx * Bw) ^ 2 := pow_le_pow_left₀ hε.le hε_le 2
      linarith [show (2 * Bx * Bw) ^ 2 = 4 * Bw ^ 2 * Bx ^ 2 by ring]
    linarith [Nat.floor_le hX_nn]
  calc ((Nat.floor X + 1 : ℕ) : ℝ) * Real.log (2 * (r_w * d : ℝ) + 1)
      ≤ (X + 4 * Bw ^ 2 * Bx ^ 2 / ε ^ 2) * Real.log (2 * (r_w * d : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hfl hlog_rd
    _ = (Bw * Bx * Real.sqrt ((2 * (r_w : ℝ) ^ 2 * Real.log (2 * (r_w * n : ℝ)) + 4) *
          Real.log (2 * (r_w * d : ℝ) + 1))) ^ 2 / ε ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hrad_nn]
        dsimp only [X]
        ring

end MaureyAndSubspaceL21

/-! ### 3. Combined Subspace Entropy Bounds and Small-Scale Cutoff
(`lem:aux2`, `lem:small-epsilon-rank-entropy`) -/

section SubspaceCombinedAndCutoff

/-- Sharp repaired combined metric-entropy bound for $\mathcal{F}^{(2,1)}$ taking the minimum of
the operator-norm volumetric bound and the Maurey $(2,1)$-norm bound for
$0 < \varepsilon \le 2 B_x B_w$. -/
theorem lem_aux2 {k d r_w n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (hr : Module.finrank ℝ V = r_w)
    (hrw : 1 ≤ r_w) (hn : 1 ≤ n) {Bw Bx ε : ℝ} (hBw : 0 < Bw) (hBx : 0 < Bx) (hε : 0 < ε)
    (hε_le : ε ≤ 2 * Bx * Bw) :
    Real.log (worstCaseEmpSupL1CoveringNumber (subspaceL21LinearClass k d V Bw) ε Bx n :
      ℝ≥0∞).toReal ≤
      min (((r_w * d : ℝ) / 2) * Real.log (16 * Bx ^ 2 * Bw ^ 2 / ε ^ 2))
        (((Nat.floor (2 * (r_w : ℝ) ^ 2 * Bw ^ 2 * Bx ^ 2 * Real.log (2 * (r_w * n : ℝ)) /
          ε ^ 2) + 1 : ℕ) : ℝ) * Real.log (2 * (r_w * d : ℝ) + 1)) := by
  refine le_min ?_ (thm_main1_worstCase V hr hrw hn hBw hBx hε)
  have hsub_class := subspaceL21LinearClass_subset_subspaceOpLinearClass k d V Bw
  have hle_op : worstCaseEmpSupL1CoveringNumber (subspaceL21LinearClass k d V Bw) ε Bx n ≤
      worstCaseEmpSupCoveringNumber (subspaceOpLinearClass k d V Bw) ε Bx n := by
    rw [worstCaseEmpSupL1CoveringNumber_def, worstCaseEmpSupCoveringNumber_def]
    refine iSup₂_le fun x hx ↦ ?_
    have hx2 : ∀ i : Fin n, vecL2Norm (x i) ≤ Bx :=
      fun i ↦ (vecL2Norm_le_vecL1Norm (x i)).trans (hx i)
    refine le_iSup₂_of_le x hx2 ?_
    rw [empSupCoveringNumber_def, empSupCoveringNumber_def]
    exact ProbabilityTheory.empSupCoveringNumber_mono_set hsub_class ε x
  have h0f : (0 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin k)) ∈ subspaceL21LinearClass k d V Bw :=
    zero_mem_subspaceL21LinearClass V hBw.le
  have hx0 : ∀ i : Fin n, vecL1Norm ((0 : Fin n → (Fin d → ℝ)) i) ≤ Bx := fun _ ↦ by
    rw [Pi.zero_apply, vecL1Norm_def]
    simpa using hBx.le
  have hpos_l1 : 0 < worstCaseEmpSupL1CoveringNumber (subspaceL21LinearClass k d V Bw) ε Bx n := by
    rw [worstCaseEmpSupL1CoveringNumber_def]
    exact (empSupCoveringNumber_pos_of_zero_mem h0f ε 0).trans_le
      (le_iSup₂ (f := fun (x : Fin n → (Fin d → ℝ)) (_ : ∀ i, vecL1Norm (x i) ≤ Bx) ↦
        empSupCoveringNumber (subspaceL21LinearClass k d V Bw) ε x) 0 hx0)
  obtain ⟨M, hM_cov, _⟩ :=
    subspaceOpLinearClass_covering_nat (d := d) V hr hBw.le hBx.le hε
  have hlt_top : worstCaseEmpSupCoveringNumber (subspaceOpLinearClass k d V Bw) ε Bx n < ⊤ := by
    rw [worstCaseEmpSupCoveringNumber_def]
    exact (iSup₂_le (hM_cov n)).trans_lt (ENat.natCast_lt_top M)
  have hlog_mono := log_toReal_mono_of_pos_of_lt_top hpos_l1 hle_op hlt_top
  refine (hlog_mono.trans (thm_main0 V hr hBw.le hBx.le hε n)).trans ?_
  have h1_le : 1 ≤ 2 * Bw * Bx / ε := by
    rw [one_le_div hε]
    linarith [show 2 * Bw * Bx = 2 * Bx * Bw by ring]
  have harg_le : 1 + 2 * Bw * Bx / ε ≤ 4 * Bx * Bw / ε := by
    calc 1 + 2 * Bw * Bx / ε
        ≤ 2 * Bw * Bx / ε + 2 * Bw * Bx / ε := add_le_add_left h1_le _
      _ = 4 * Bx * Bw / ε := by ring
  have hlog_le : Real.log (1 + 2 * Bw * Bx / ε) ≤ Real.log (4 * Bx * Bw / ε) :=
    Real.log_le_log (by positivity) harg_le
  have hlog_sq : 2 * Real.log (4 * Bx * Bw / ε) = Real.log (16 * Bx ^ 2 * Bw ^ 2 / ε ^ 2) := by
    rw [show (2 : ℝ) * Real.log (4 * Bx * Bw / ε) =
      ((2 : ℕ) : ℝ) * Real.log (4 * Bx * Bw / ε) by norm_num, ← Real.log_pow]
    congr 1
    ring
  calc (r_w * d : ℝ) * Real.log (1 + 2 * Bw * Bx / ε)
      ≤ (r_w * d : ℝ) * Real.log (4 * Bx * Bw / ε) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = ((r_w * d : ℝ) / 2) * (2 * Real.log (4 * Bx * Bw / ε)) := by ring
    _ = ((r_w * d : ℝ) / 2) * Real.log (16 * Bx ^ 2 * Bw ^ 2 / ε ^ 2) := by rw [hlog_sq]

/-- Quadratic-scale combined metric-entropy bound for $\mathcal{F}^{(2,1)}$ ready for direct
substitution into the dyadic Dudley entropy integral. -/
theorem lem_aux2_quadratic {k d r_w n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (hr : Module.finrank ℝ V = r_w)
    (hrw : 1 ≤ r_w) (hn : 1 ≤ n) {Bw Bx ε : ℝ} (hBw : 0 < Bw) (hBx : 0 < Bx) (hε : 0 < ε)
    (hε_le : ε ≤ 2 * Bx * Bw) :
    Real.log (worstCaseEmpSupL1CoveringNumber (subspaceL21LinearClass k d V Bw) ε Bx n :
      ℝ≥0∞).toReal ≤
      min (((r_w * d : ℝ) / 2) * Real.log (16 * Bx ^ 2 * Bw ^ 2 / ε ^ 2))
        ((Bw * Bx * Real.sqrt ((2 * (r_w : ℝ) ^ 2 * Real.log (2 * (r_w * n : ℝ)) + 4) *
          Real.log (2 * (r_w * d : ℝ) + 1))) ^ 2 / ε ^ 2) :=
  le_min ((lem_aux2 V hr hrw hn hBw hBx hε hε_le).trans (min_le_left _ _))
    (thm_main1_worstCase_quadratic V hr hrw hn hBw hBx hε hε_le)

/-- General small-scale dominance cutoff: for any positive constants $a, b, q, c > 0$, there
exists $\varepsilon_0 \in (0, c]$ such that $a \log(b / \varepsilon^2) < q^2 / \varepsilon^2$ for
every $0 < \varepsilon \le \varepsilon_0$. -/
theorem lem_small_epsilon_cutoff {a b q cap : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) (hcap : 0 < cap) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ cap ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → a * Real.log (b / ε ^ 2) < q ^ 2 / ε ^ 2 := by
  have hsqrt_b : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  let ε₀ : ℝ := min cap (q ^ 2 / (2 * a * Real.sqrt b))
  refine ⟨ε₀, lt_min hcap (by positivity), min_le_left _ _, fun ε hε0 hε ↦ ?_⟩
  have hu_pos : 0 < Real.sqrt b / ε := div_pos hsqrt_b hε0
  have hu_sq : (Real.sqrt b / ε) ^ 2 = b / ε ^ 2 := by
    rw [div_pow, Real.sq_sqrt hb.le]
  have hlog_u : Real.log (Real.sqrt b / ε) < Real.sqrt b / ε := by
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  have hlog_eq : Real.log (b / ε ^ 2) = 2 * Real.log (Real.sqrt b / ε) := by
    rw [← hu_sq, Real.log_pow]
    ring
  have hmul_lt : a * ε ^ 2 * Real.log (b / ε ^ 2) < q ^ 2 := by
    have h1 : a * ε ^ 2 * Real.log (b / ε ^ 2) < a * ε ^ 2 * (2 * (Real.sqrt b / ε)) := by
      rw [hlog_eq]
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlog_u zero_lt_two) (by positivity)
    have h2 : a * ε ^ 2 * (2 * (Real.sqrt b / ε)) = 2 * a * Real.sqrt b * ε := by
      field_simp [hε0.ne']
    have h3 : 2 * a * Real.sqrt b * ε ≤ q ^ 2 := by
      have hε_bound : ε ≤ q ^ 2 / (2 * a * Real.sqrt b) := hε.trans (min_le_right _ _)
      exact (le_div_iff₀' (by positivity)).mp hε_bound
    linarith
  rw [lt_div_iff₀ (sq_pos_of_pos hε0)]
  linarith [show a * Real.log (b / ε ^ 2) * ε ^ 2 = a * ε ^ 2 * Real.log (b / ε ^ 2) by ring]

/-- Small-$\varepsilon$ dominance cutoff between the subspace operator-norm entropy bound and the
nominal $\log(r_w d)$ scale when $r_w d > 1$. -/
theorem lem_small_epsilon_rank_entropy {r_w d : ℕ} (hrd : 1 < r_w * d)
    {Bx Bw : ℝ} (hBx : 0 < Bx) (hBw : 0 < Bw) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ min (2 * Bx * Bw) (Bx / 2) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ((r_w * d : ℝ) / 2) * Real.log (16 * Bx ^ 2 * Bw ^ 2 / ε ^ 2) <
          (Bw ^ 2 * Bx ^ 2 / ε ^ 2) * Real.log (r_w * d : ℝ) := by
  have hrd_real : (1 : ℝ) < r_w * d := by
    have h1 : (1 : ℝ) < ((r_w * d : ℕ) : ℝ) := Nat.one_lt_cast.mpr hrd
    simpa only [Nat.cast_mul] using h1
  have hlog_pos : 0 < Real.log (r_w * d : ℝ) := Real.log_pos hrd_real
  let q : ℝ := Bw * Bx * Real.sqrt (Real.log (r_w * d : ℝ))
  obtain ⟨ε₀, hε₀_pos, hε₀_le, hlt⟩ := lem_small_epsilon_cutoff
    (a := (r_w * d : ℝ) / 2) (b := 16 * Bx ^ 2 * Bw ^ 2) (q := q)
    (cap := min (2 * Bx * Bw) (Bx / 2))
    (by positivity) (by positivity) (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨ε₀, hε₀_pos, hε₀_le, fun ε hε0 hε ↦ (hlt ε hε0 hε).trans_eq ?_⟩
  dsimp only [q]
  rw [mul_pow, mul_pow, Real.sq_sqrt hlog_pos.le]
  ring

/-- Rearranged cutoff inequality at $\varepsilon = \varepsilon_0$ for
`lem_small_epsilon_rank_entropy`. -/
theorem lem_small_epsilon_rank_entropy_at_cutoff {r_w d : ℕ}
    {Bx Bw ε₀ : ℝ} (hBx : 0 < Bx) (hBw : 0 < Bw) (hε₀ : 0 < ε₀)
    (hlt : ((r_w * d : ℝ) / 2) * Real.log (16 * Bx ^ 2 * Bw ^ 2 / ε₀ ^ 2) <
      (Bw ^ 2 * Bx ^ 2 / ε₀ ^ 2) * Real.log (r_w * d : ℝ)) :
    ((r_w * d : ℝ) * ε₀ ^ 2 / (2 * Bx ^ 2 * Bw ^ 2)) *
      Real.log (16 * Bx ^ 2 * Bw ^ 2 / ε₀ ^ 2) < Real.log (r_w * d : ℝ) := by
  have hmul := mul_lt_mul_of_pos_left hlt
    (div_pos (sq_pos_of_pos hε₀) (mul_pos (sq_pos_of_pos hBw) (sq_pos_of_pos hBx)))
  have hlhs : (ε₀ ^ 2 / (Bw ^ 2 * Bx ^ 2)) *
      (((r_w * d : ℝ) / 2) * Real.log (16 * Bx ^ 2 * Bw ^ 2 / ε₀ ^ 2)) =
      ((r_w * d : ℝ) * ε₀ ^ 2 / (2 * Bx ^ 2 * Bw ^ 2)) *
        Real.log (16 * Bx ^ 2 * Bw ^ 2 / ε₀ ^ 2) := by
    field_simp [hBx.ne', hBw.ne', hε₀.ne']
  have hrhs : (ε₀ ^ 2 / (Bw ^ 2 * Bx ^ 2)) *
      ((Bw ^ 2 * Bx ^ 2 / ε₀ ^ 2) * Real.log (r_w * d : ℝ)) = Real.log (r_w * d : ℝ) := by
    field_simp [hBx.ne', hBw.ne', hε₀.ne']
  linarith

/-- Small-$\varepsilon$ dominance cutoff for the sharp repaired subspace $(2,1)$ scale
$q_{\mathrm{sub}}$. -/
theorem lem_small_epsilon_rank_entropy_repaired {r_w d n : ℕ}
    (hrw : 1 ≤ r_w) (hd : 1 ≤ d) (hn : 1 ≤ n) {Bx Bw : ℝ} (hBx : 0 < Bx) (hBw : 0 < Bw) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ min (2 * Bx * Bw) (Bx / 2) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ((r_w * d : ℝ) / 2) * Real.log (16 * Bx ^ 2 * Bw ^ 2 / ε ^ 2) <
          (Bw * Bx * Real.sqrt ((2 * (r_w : ℝ) ^ 2 * Real.log (2 * (r_w * n : ℝ)) + 4) *
            Real.log (2 * (r_w * d : ℝ) + 1))) ^ 2 / ε ^ 2 := by
  have hrw_real : (1 : ℝ) ≤ r_w := Nat.one_le_cast.mpr hrw
  have hd_real : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hn_real : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hlog_rn : 0 ≤ Real.log (2 * (r_w * n : ℝ)) := Real.log_nonneg (by nlinarith)
  have hlog_rd : 0 < Real.log (2 * (r_w * d : ℝ) + 1) := Real.log_pos (by nlinarith)
  have hsqrt_pos : 0 < Real.sqrt ((2 * (r_w : ℝ) ^ 2 * Real.log (2 * (r_w * n : ℝ)) + 4) *
      Real.log (2 * (r_w * d : ℝ) + 1)) := Real.sqrt_pos.mpr (by positivity)
  exact lem_small_epsilon_cutoff
    (a := (r_w * d : ℝ) / 2) (b := 16 * Bx ^ 2 * Bw ^ 2)
    (q := Bw * Bx * Real.sqrt ((2 * (r_w : ℝ) ^ 2 * Real.log (2 * (r_w * n : ℝ)) + 4) *
      Real.log (2 * (r_w * d : ℝ) + 1)))
    (cap := min (2 * Bx * Bw) (Bx / 2))
    (by positivity) (by positivity) (by positivity) (lt_min (by positivity) (by positivity))

end SubspaceCombinedAndCutoff

/-! ### 4. Rank-Constrained Covering Bounds
(`thm:main0b`, `lem:aux2b`, `lem:small-epsilon-rank-entropyb`) -/

section RankCovering

open scoped Matrix.Norms.L2Operator in
private lemma rankOpLinearClass_covering_le_mat {k d r_w : ℕ}
    (hrw : 1 ≤ r_w) (hrd : r_w ≤ d) (hrk : r_w ≤ k)
    {Bw Bx ε : ℝ} (hBw : 0 < Bw) (hBx : 0 ≤ Bx) (hε : 0 < ε) (hε_le : ε ≤ Bx * Bw) :
    ∃ K : ℕ∞, K < ⊤ ∧
      (∀ (n : ℕ) (x : Fin n → (Fin d → ℝ)), (∀ i : Fin n, vecL2Norm (x i) ≤ Bx) →
        empSupCoveringNumber (rankOpLinearClass k d r_w Bw) ε x ≤ K) ∧
      Real.log (K : ℝ≥0∞).toReal ≤
        (r_w * (d + k - r_w) : ℝ) * Real.log (1331 * Bx * Bw / ε) := by
  have hBx_pos : 0 < Bx := lt_of_le_of_ne hBx (by rintro rfl; linarith)
  let δ : ℝ := ε / Bx
  have hδ0 : 0 < δ := div_pos hε hBx_pos
  have hδ : δ ≤ Bw := (div_le_iff₀ hBx_pos).mpr (by simpa [mul_comm] using hε_le)
  let S_mat : Set (Matrix (Fin k) (Fin d) ℝ) :=
    {W : Matrix (Fin k) (Fin d) ℝ | W.rank ≤ r_w ∧ ‖W‖ ≤ Bw}
  have hmat_eq : rankOpMatrixClass k d r_w Bw = S_mat := by
    ext W
    simp only [rankOpMatrixClass_def, S_mat, Set.mem_ofPred_eq, l2OpNorm_def]
  let K : ℕ∞ := Metric.coveringNumber ⟨δ, hδ0.le⟩ S_mat
  have hK_lt_top : K < ⊤ :=
    (Matrix.coveringNumber_rank_le_l2Op_le (k := Fin k) (d := Fin d) hrw
      (by simpa only [Fintype.card_fin] using hrd)
      (by simpa only [Fintype.card_fin] using hrk) hBw hδ0 hδ).trans_lt
      (ENat.natCast_lt_top _)
  have harg_eq : 1331 * Bw / δ = 1331 * Bx * Bw / ε := by
    dsimp only [δ]
    field_simp [hBx_pos.ne', hε.ne']
  have hK_log : Real.log (K : ℝ≥0∞).toReal ≤
      (r_w * (d + k - r_w) : ℝ) * Real.log (1331 * Bx * Bw / ε) := by
    rw [← harg_eq]
    simpa only [Fintype.card_fin] using
      Matrix.log_coveringNumber_rank_le_l2Op_le (k := Fin k) (d := Fin d) hrw
        (by simpa only [Fintype.card_fin] using hrd)
        (by simpa only [Fintype.card_fin] using hrk) hBw hδ0 hδ
  refine ⟨K, hK_lt_top, fun n x hx ↦ ?_, hK_log⟩
  rw [rankOpLinearClass_def]
  have hδ_eq : (⟨ε / Bx, div_nonneg hε.le hBx⟩ : ℝ≥0) = ⟨δ, hδ0.le⟩ := rfl
  simpa only [hδ_eq, hmat_eq] using
    (empSupCoveringNumber_linearMapOfMatrix_le hBx hε x hx).2 hBx_pos

/-- Sample-restricted empirical $L_\infty$ metric-entropy bound for rank-constrained linear maps
$x \mapsto W x$ with $\mathrm{rank}(W) \le r_w$ and $\|W\|_{2 \to 2} \le B_w$ when
$0 < \varepsilon \le B_x B_w$. -/
theorem thm_main0b_sample {k d r_w n : ℕ}
    (hrw : 1 ≤ r_w) (hrd : r_w ≤ d) (hrk : r_w ≤ k)
    {Bw Bx ε : ℝ} (hBw : 0 < Bw) (hBx : 0 ≤ Bx) (hε : 0 < ε) (hε_le : ε ≤ Bx * Bw)
    (x : Fin n → (Fin d → ℝ)) (hx : ∀ i : Fin n, vecL2Norm (x i) ≤ Bx) :
    Real.log (empSupCoveringNumber (rankOpLinearClass k d r_w Bw) ε x : ℝ≥0∞).toReal ≤
      (r_w * (d + k - r_w) : ℝ) * Real.log (1331 * Bx * Bw / ε) := by
  obtain ⟨K, hK_lt_top, hcov, hK_log⟩ :=
    rankOpLinearClass_covering_le_mat hrw hrd hrk hBw hBx hε hε_le
  have h0f : (0 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin k)) ∈ rankOpLinearClass k d r_w Bw :=
    zero_mem_rankOpLinearClass hBw.le
  exact (log_toReal_mono_of_pos_of_lt_top
    (empSupCoveringNumber_pos_of_zero_mem h0f ε x) (hcov n x hx) hK_lt_top).trans hK_log

/-- Worst-case empirical $L_\infty$ metric-entropy bound for rank-constrained linear maps
$x \mapsto W x$ over all samples of size $n$ in the closed $\ell_2$ ball of radius $B_x$. -/
theorem thm_main0b {k d r_w : ℕ}
    (hrw : 1 ≤ r_w) (hrd : r_w ≤ d) (hrk : r_w ≤ k)
    {Bw Bx ε : ℝ} (hBw : 0 < Bw) (hBx : 0 ≤ Bx) (hε : 0 < ε) (hε_le : ε ≤ Bx * Bw) (n : ℕ) :
    Real.log (worstCaseEmpSupCoveringNumber (rankOpLinearClass k d r_w Bw) ε Bx n :
      ℝ≥0∞).toReal ≤ (r_w * (d + k - r_w) : ℝ) * Real.log (1331 * Bx * Bw / ε) := by
  obtain ⟨K, hK_lt_top, hcov, hK_log⟩ :=
    rankOpLinearClass_covering_le_mat hrw hrd hrk hBw hBx hε hε_le
  have h0f : (0 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin k)) ∈ rankOpLinearClass k d r_w Bw :=
    zero_mem_rankOpLinearClass hBw.le
  have hx0 : ∀ i : Fin n, vecL2Norm ((0 : Fin n → (Fin d → ℝ)) i) ≤ Bx := fun _ ↦ by
    rw [Pi.zero_apply, vecL2Norm_def, WithLp.toLp_zero, norm_zero]
    exact hBx
  rw [worstCaseEmpSupCoveringNumber_def]
  have hpos : 0 < ⨆ (x : Fin n → (Fin d → ℝ)) (_ : ∀ i, vecL2Norm (x i) ≤ Bx),
      empSupCoveringNumber (rankOpLinearClass k d r_w Bw) ε x :=
    (empSupCoveringNumber_pos_of_zero_mem h0f ε 0).trans_le
      (le_iSup₂ (f := fun (x : Fin n → (Fin d → ℝ)) (_ : ∀ i, vecL2Norm (x i) ≤ Bx) ↦
        empSupCoveringNumber (rankOpLinearClass k d r_w Bw) ε x) 0 hx0)
  exact (log_toReal_mono_of_pos_of_lt_top hpos (iSup₂_le (hcov n)) hK_lt_top).trans hK_log

/-- Sharp repaired combined metric-entropy bound for $\mathcal{F}_*^{(2,1)}$ taking the minimum
of the rank-constrained operator-norm volumetric bound and the Maurey $(2,1)$-norm bound for
$0 < \varepsilon \le B_x B_w$. -/
theorem lem_aux2b {k d r_w n : ℕ}
    (hrw : 1 ≤ r_w) (hrd : r_w ≤ d) (hrk : r_w ≤ k) (hn : 1 ≤ n)
    {Bw Bx ε : ℝ} (hBw : 0 < Bw) (hBx : 0 < Bx) (hε : 0 < ε) (hε_le : ε ≤ Bx * Bw) :
    Real.log (worstCaseEmpSupL1CoveringNumber (rankL21LinearClass k d r_w Bw) ε Bx n :
      ℝ≥0∞).toReal ≤
      min (((r_w * (d + k - r_w) : ℝ) / 2) * Real.log (1331 ^ 2 * Bx ^ 2 * Bw ^ 2 / ε ^ 2))
        (((Nat.floor (2 * (k : ℝ) ^ 2 * Bw ^ 2 * Bx ^ 2 * Real.log (2 * (k * n : ℝ)) /
          ε ^ 2) + 1 : ℕ) : ℝ) * Real.log (2 * (k * d : ℝ) + 1)) := by
  have h0f : (0 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin k)) ∈ rankL21LinearClass k d r_w Bw :=
    zero_mem_rankL21LinearClass hBw.le
  have hx0 : ∀ i : Fin n, vecL1Norm ((0 : Fin n → (Fin d → ℝ)) i) ≤ Bx := fun _ ↦ by
    rw [Pi.zero_apply, vecL1Norm_def]
    simpa using hBx.le
  have hpos_l1 : 0 < worstCaseEmpSupL1CoveringNumber (rankL21LinearClass k d r_w Bw) ε Bx n := by
    rw [worstCaseEmpSupL1CoveringNumber_def]
    exact (empSupCoveringNumber_pos_of_zero_mem h0f ε 0).trans_le
      (le_iSup₂ (f := fun (x : Fin n → (Fin d → ℝ)) (_ : ∀ i, vecL1Norm (x i) ≤ Bx) ↦
        empSupCoveringNumber (rankL21LinearClass k d r_w Bw) ε x) 0 hx0)
  refine le_min ?_ ?_
  · have hsub_class := rankL21LinearClass_subset_rankOpLinearClass k d r_w Bw
    have hle_op : worstCaseEmpSupL1CoveringNumber (rankL21LinearClass k d r_w Bw) ε Bx n ≤
        worstCaseEmpSupCoveringNumber (rankOpLinearClass k d r_w Bw) ε Bx n := by
      rw [worstCaseEmpSupL1CoveringNumber_def, worstCaseEmpSupCoveringNumber_def]
      refine iSup₂_le fun x hx ↦ ?_
      have hx2 : ∀ i : Fin n, vecL2Norm (x i) ≤ Bx :=
        fun i ↦ (vecL2Norm_le_vecL1Norm (x i)).trans (hx i)
      refine le_iSup₂_of_le x hx2 ?_
      rw [empSupCoveringNumber_def, empSupCoveringNumber_def]
      exact ProbabilityTheory.empSupCoveringNumber_mono_set hsub_class ε x
    obtain ⟨K, hK_lt_top, hcov, _⟩ :=
      rankOpLinearClass_covering_le_mat hrw hrd hrk hBw hBx.le hε hε_le
    have hlt_top : worstCaseEmpSupCoveringNumber (rankOpLinearClass k d r_w Bw) ε Bx n < ⊤ := by
      rw [worstCaseEmpSupCoveringNumber_def]
      exact (iSup₂_le (hcov n)).trans_lt hK_lt_top
    have hlog_mono := log_toReal_mono_of_pos_of_lt_top hpos_l1 hle_op hlt_top
    refine (hlog_mono.trans (thm_main0b hrw hrd hrk hBw hBx.le hε hε_le n)).trans_eq ?_
    have hlog_sq : 2 * Real.log (1331 * Bx * Bw / ε) =
        Real.log (1331 ^ 2 * Bx ^ 2 * Bw ^ 2 / ε ^ 2) := by
      rw [show (2 : ℝ) * Real.log (1331 * Bx * Bw / ε) =
        ((2 : ℕ) : ℝ) * Real.log (1331 * Bx * Bw / ε) by norm_num, ← Real.log_pow]
      congr 1
      ring
    calc (r_w * (d + k - r_w) : ℝ) * Real.log (1331 * Bx * Bw / ε)
        = ((r_w * (d + k - r_w) : ℝ) / 2) * (2 * Real.log (1331 * Bx * Bw / ε)) := by ring
      _ = ((r_w * (d + k - r_w) : ℝ) / 2) *
            Real.log (1331 ^ 2 * Bx ^ 2 * Bw ^ 2 / ε ^ 2) := by rw [hlog_sq]
  · have hk1 : 1 ≤ k := hrw.trans hrk
    have hsub_rank : rankL21LinearClass k d r_w Bw ⊆ rankL21LinearClass k d k Bw := by
      rw [rankL21LinearClass_def, rankL21LinearClass_def]
      rintro _ ⟨W, hW, rfl⟩
      rw [rankL21MatrixClass_def] at hW
      refine ⟨W, ?_, rfl⟩
      rw [rankL21MatrixClass_def]
      exact ⟨hW.1.trans hrk, hW.2⟩
    let t : ℕ := Nat.floor (2 * (k : ℝ) ^ 2 * Bw ^ 2 * Bx ^ 2 *
      Real.log (2 * (k * n : ℝ)) / ε ^ 2) + 1
    have hcov_le : ∀ x : Fin n → (Fin d → ℝ), (∀ i : Fin n, vecL1Norm (x i) ≤ Bx) →
        empSupCoveringNumber (rankL21LinearClass k d r_w Bw) ε x ≤
          (((2 * (k * d) + 1) ^ t : ℕ) : ℕ∞) := by
      intro x hx
      have hmono : empSupCoveringNumber (rankL21LinearClass k d r_w Bw) ε x ≤
          empSupCoveringNumber (rankL21LinearClass k d k Bw) ε x := by
        rw [empSupCoveringNumber_def, empSupCoveringNumber_def]
        exact ProbabilityTheory.empSupCoveringNumber_mono_set hsub_rank ε x
      exact hmono.trans (empSupCoveringNumber_rankL21_diag_le_pow hk1 hn hBw hBx hε x hx)
    have hM_log : Real.log (((2 * (k * d) + 1) ^ t : ℕ) : ℝ) ≤
        (t : ℝ) * Real.log (2 * (k * d : ℝ) + 1) := by
      rw [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_one,
        Real.log_pow]
    rw [worstCaseEmpSupL1CoveringNumber_def]
    exact log_iSup_covering_le hcov_le hM_log

/-- Quadratic-scale combined metric-entropy bound for $\mathcal{F}_*^{(2,1)}$ ready for direct
substitution into the dyadic Dudley entropy integral. -/
theorem lem_aux2b_quadratic {k d r_w n : ℕ}
    (hrw : 1 ≤ r_w) (hrd : r_w ≤ d) (hrk : r_w ≤ k) (hn : 1 ≤ n)
    {Bw Bx ε : ℝ} (hBw : 0 < Bw) (hBx : 0 < Bx) (hε : 0 < ε) (hε_le : ε ≤ Bx * Bw) :
    Real.log (worstCaseEmpSupL1CoveringNumber (rankL21LinearClass k d r_w Bw) ε Bx n :
      ℝ≥0∞).toReal ≤
      min (((r_w * (d + k - r_w) : ℝ) / 2) * Real.log (1331 ^ 2 * Bx ^ 2 * Bw ^ 2 / ε ^ 2))
        ((Bw * Bx * Real.sqrt ((2 * (k : ℝ) ^ 2 * Real.log (2 * (k * n : ℝ)) + 1) *
          Real.log (2 * (k * d : ℝ) + 1))) ^ 2 / ε ^ 2) := by
  have hbase := lem_aux2b hrw hrd hrk hn hBw hBx hε hε_le
  refine le_min (hbase.trans (min_le_left _ _)) ((hbase.trans (min_le_right _ _)).trans ?_)
  have hk_real : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (hrw.trans hrk)
  have hn_real : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hlog_kn : 0 ≤ Real.log (2 * (k * n : ℝ)) := Real.log_nonneg (by nlinarith)
  have hlog_kd : 0 ≤ Real.log (2 * (k * d : ℝ) + 1) :=
    Real.log_nonneg (by linarith [show 0 ≤ 2 * (k * d : ℝ) by positivity])
  have hrad_nn : 0 ≤ (2 * (k : ℝ) ^ 2 * Real.log (2 * (k * n : ℝ)) + 1) *
      Real.log (2 * (k * d : ℝ) + 1) := by positivity
  let X : ℝ := 2 * (k : ℝ) ^ 2 * Bw ^ 2 * Bx ^ 2 * Real.log (2 * (k * n : ℝ)) / ε ^ 2
  have hX_nn : 0 ≤ X := by dsimp only [X]; positivity
  have hfl : ((Nat.floor X + 1 : ℕ) : ℝ) ≤ X + Bw ^ 2 * Bx ^ 2 / ε ^ 2 := by
    rw [Nat.cast_add, Nat.cast_one]
    have h1 : (1 : ℝ) ≤ Bw ^ 2 * Bx ^ 2 / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε)]
      have hsq : ε ^ 2 ≤ (Bx * Bw) ^ 2 := pow_le_pow_left₀ hε.le hε_le 2
      linarith [show (Bx * Bw) ^ 2 = Bw ^ 2 * Bx ^ 2 by ring]
    linarith [Nat.floor_le hX_nn]
  calc ((Nat.floor X + 1 : ℕ) : ℝ) * Real.log (2 * (k * d : ℝ) + 1)
      ≤ (X + Bw ^ 2 * Bx ^ 2 / ε ^ 2) * Real.log (2 * (k * d : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hfl hlog_kd
    _ = (Bw * Bx * Real.sqrt ((2 * (k : ℝ) ^ 2 * Real.log (2 * (k * n : ℝ)) + 1) *
          Real.log (2 * (k * d : ℝ) + 1))) ^ 2 / ε ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hrad_nn]
        dsimp only [X]
        ring

/-- Small-$\varepsilon$ dominance cutoff between the rank-constrained operator-norm entropy bound
and the nominal $\log(k d)$ scale when $k d > 1$. -/
theorem lem_small_epsilon_rank_entropyb {k d r_w : ℕ}
    (hkd : 1 < k * d) (hrw : 1 ≤ r_w) (hrd : r_w ≤ d) (hrk : r_w ≤ k)
    {Bx Bw C : ℝ} (hBx : 0 < Bx) (hBw : 0 < Bw) (hC : 0 < C) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ min (Bx * Bw) (Bx / 2) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ((r_w * (d + k - r_w) : ℝ) / 2) * Real.log (C ^ 2 * Bx ^ 2 * Bw ^ 2 / ε ^ 2) <
          (Bw ^ 2 * Bx ^ 2 / ε ^ 2) * Real.log (k * d : ℝ) := by
  have hkd_real : (1 : ℝ) < k * d := by
    have h1 : (1 : ℝ) < ((k * d : ℕ) : ℝ) := Nat.one_lt_cast.mpr hkd
    simpa only [Nat.cast_mul] using h1
  have hlog_pos : 0 < Real.log (k * d : ℝ) := Real.log_pos hkd_real
  have hrw_pos : (0 : ℝ) < r_w := Nat.cast_pos.mpr (Nat.zero_lt_of_ne_zero (by omega))
  have hdim_pos : (0 : ℝ) < (d : ℝ) + (k : ℝ) - (r_w : ℝ) := by
    have h1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (hrw.trans hrd)
    have h2 : (r_w : ℝ) ≤ k := Nat.cast_le.mpr hrk
    linarith
  let q : ℝ := Bw * Bx * Real.sqrt (Real.log (k * d : ℝ))
  obtain ⟨ε₀, hε₀_pos, hε₀_le, hlt⟩ := lem_small_epsilon_cutoff
    (a := (r_w * (d + k - r_w) : ℝ) / 2) (b := C ^ 2 * Bx ^ 2 * Bw ^ 2) (q := q)
    (cap := min (Bx * Bw) (Bx / 2))
    (by positivity) (by positivity) (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨ε₀, hε₀_pos, hε₀_le, fun ε hε0 hε ↦ (hlt ε hε0 hε).trans_eq ?_⟩
  dsimp only [q]
  rw [mul_pow, mul_pow, Real.sq_sqrt hlog_pos.le]
  ring

/-- Rearranged cutoff inequality at $\varepsilon = \varepsilon_0$ for
`lem_small_epsilon_rank_entropyb`. -/
theorem lem_small_epsilon_rank_entropyb_at_cutoff {k d r_w : ℕ}
    {Bx Bw C ε₀ : ℝ} (hBx : 0 < Bx) (hBw : 0 < Bw) (hε₀ : 0 < ε₀)
    (hlt : ((r_w * (d + k - r_w) : ℝ) / 2) * Real.log (C ^ 2 * Bx ^ 2 * Bw ^ 2 / ε₀ ^ 2) <
      (Bw ^ 2 * Bx ^ 2 / ε₀ ^ 2) * Real.log (k * d : ℝ)) :
    ((r_w * (d + k - r_w) : ℝ) * ε₀ ^ 2 / (2 * Bw ^ 2 * Bx ^ 2)) *
      Real.log (C ^ 2 * Bx ^ 2 * Bw ^ 2 / ε₀ ^ 2) < Real.log (k * d : ℝ) := by
  have hmul := mul_lt_mul_of_pos_left hlt
    (div_pos (sq_pos_of_pos hε₀) (mul_pos (sq_pos_of_pos hBw) (sq_pos_of_pos hBx)))
  have hlhs : (ε₀ ^ 2 / (Bw ^ 2 * Bx ^ 2)) *
      (((r_w * (d + k - r_w) : ℝ) / 2) * Real.log (C ^ 2 * Bx ^ 2 * Bw ^ 2 / ε₀ ^ 2)) =
      ((r_w * (d + k - r_w) : ℝ) * ε₀ ^ 2 / (2 * Bw ^ 2 * Bx ^ 2)) *
        Real.log (C ^ 2 * Bx ^ 2 * Bw ^ 2 / ε₀ ^ 2) := by
    field_simp [hBx.ne', hBw.ne', hε₀.ne']
  have hrhs : (ε₀ ^ 2 / (Bw ^ 2 * Bx ^ 2)) *
      ((Bw ^ 2 * Bx ^ 2 / ε₀ ^ 2) * Real.log (k * d : ℝ)) = Real.log (k * d : ℝ) := by
    field_simp [hBx.ne', hBw.ne', hε₀.ne']
  linarith

/-- Small-$\varepsilon$ dominance cutoff for the sharp repaired rank-constrained $(2,1)$ scale
$q_{\mathrm{rank}}$. -/
theorem lem_small_epsilon_rank_entropyb_repaired {k d r_w n : ℕ}
    (hrw : 1 ≤ r_w) (hrd : r_w ≤ d) (hrk : r_w ≤ k) (hn : 1 ≤ n)
    {Bx Bw C : ℝ} (hBx : 0 < Bx) (hBw : 0 < Bw) (hC : 0 < C) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ min (Bx * Bw) (Bx / 2) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ((r_w * (d + k - r_w) : ℝ) / 2) * Real.log (C ^ 2 * Bx ^ 2 * Bw ^ 2 / ε ^ 2) <
          (Bw * Bx * Real.sqrt ((2 * (k : ℝ) ^ 2 * Real.log (2 * (k * n : ℝ)) + 1) *
            Real.log (2 * (k * d : ℝ) + 1))) ^ 2 / ε ^ 2 := by
  have hk_real : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (hrw.trans hrk)
  have hd_real : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (hrw.trans hrd)
  have hn_real : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hrw_pos : (0 : ℝ) < r_w := Nat.cast_pos.mpr (Nat.zero_lt_of_ne_zero (by omega))
  have hdim_pos : (0 : ℝ) < (d : ℝ) + (k : ℝ) - (r_w : ℝ) := by
    have h2 : (r_w : ℝ) ≤ k := Nat.cast_le.mpr hrk
    linarith
  have hlog_kn : 0 ≤ Real.log (2 * (k * n : ℝ)) := Real.log_nonneg (by nlinarith)
  have hlog_kd : 0 < Real.log (2 * (k * d : ℝ) + 1) := Real.log_pos (by nlinarith)
  have hsqrt_pos : 0 < Real.sqrt ((2 * (k : ℝ) ^ 2 * Real.log (2 * (k * n : ℝ)) + 1) *
      Real.log (2 * (k * d : ℝ) + 1)) := Real.sqrt_pos.mpr (by positivity)
  exact lem_small_epsilon_cutoff
    (a := (r_w * (d + k - r_w) : ℝ) / 2) (b := C ^ 2 * Bx ^ 2 * Bw ^ 2)
    (q := Bw * Bx * Real.sqrt ((2 * (k : ℝ) ^ 2 * Real.log (2 * (k * n : ℝ)) + 1) *
      Real.log (2 * (k * d : ℝ) + 1)))
    (cap := min (Bx * Bw) (Bx / 2))
    (by positivity) (by positivity) (by positivity) (lt_min (by positivity) (by positivity))

end RankCovering

end Papers.arxiv_2410_11500
