module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Insha Ullah, A. H. Welsh, "On the effect of
   noise on fitting linear regression models", arXiv:2408.07914 (v1),
   https://arxiv.org/abs/2408.07914. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07914.StochasticOrder

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Ridge Regression Approximation and Normalized Noise Rates

Formalization under standard Lean axioms of Section 3.5 of Insha Ullah and A. H. Welsh, *On the
effect of noise on fitting linear regression models* (`arXiv:2408.07914v1`, `JASA-v3.tex`,
`\label{thrm_kobak}`, lines 652–670), plus Erratum 2 for unbounded $\|\boldsymbol{\beta}_0\|$:
`gram_centered_seq1_isBigOInProb`, `theorem_3_4_seq1`, `theorem_3_4_seq1_const_d0`,
`theorem_3_4_seq2`, `theorem_3_4_seq2_const_n0`, `kobak_seq1_normalized`,
`kobak_seq2_neg_ridge_normalized`, `kobak_seq2_normalized`, and
`erratum2_theorem_3_4_unbounded_beta0_counterexample`. When $d_0 / d \to \delta \in [0, 1)$,
`JASA-v3.tex` omits boundedness of $\|\boldsymbol{\beta}_0\|$; `theorem_3_4_seq1` assumes
eventual boundedness of $\|\boldsymbol{\beta}_0\|$, and Erratum 2 refutes the unguarded claim.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2408_07914

/-! ### 1. Private helpers -/

private abbrev clm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  M.toEuclideanLin.toContinuousLinearMap

private lemma clm_smul {m n : ℕ} (c : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    clm (c • M) = c • clm M := toContinuousLinearMap_smul c M

private lemma rpow_half_sq_nat (d : ℕ) : ((d : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (d : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]; norm_num

private lemma rpow_neg_half_sq_nat {d : ℕ} (hd : 0 < (d : ℝ)) :
    ((d : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (d : ℝ)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]; norm_num [Real.rpow_neg_one]

private lemma mp_seq1_X (n₀ : ℕ) (d₀ : ℕ → ℕ) (σ : ℝ) (d : ℕ) :
    MeasurePreserving Prod.fst (trainMeasureSeq1 n₀ (d₀ d) d σ)
      (TauCeti.Probability.stdGaussianMatrix n₀ (d₀ d)) := by
  rw [trainMeasureSeq1_def]; exact measurePreserving_fst

private lemma mp_seq1_Z (n₀ : ℕ) (d₀ : ℕ → ℕ) (σ : ℝ) (d : ℕ) :
    MeasurePreserving (Prod.fst ∘ Prod.snd) (trainMeasureSeq1 n₀ (d₀ d) d σ)
      (TauCeti.Probability.stdGaussianMatrix n₀ (d - d₀ d)) := by
  rw [trainMeasureSeq1_def]; exact measurePreserving_fst.comp measurePreserving_snd

private lemma mp_seq2_W_T (d₀ : ℕ) (σ : ℝ) (n₀ : ℕ → ℕ) (n : ℕ) :
    MeasurePreserving (Matrix.transpose ∘ Prod.fst ∘ Prod.snd)
      (trainMeasureSeq2 (n₀ n) d₀ n σ) (TauCeti.Probability.stdGaussianMatrix d₀ (n - n₀ n)) := by
  refine (⟨measurable_matrix_transpose,
    TauCeti.Probability.map_transpose_stdGaussianMatrix (n - n₀ n) d₀⟩ :
      MeasurePreserving Matrix.transpose _ _).comp ?_
  rw [trainMeasureSeq2_def]; exact measurePreserving_fst.comp measurePreserving_snd

private lemma isUnit_posSemidef_add_gram {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ} {m : ℝ}
    (hA : A.PosSemidef) (hm : 0 < m) (hB : ‖clm (B - m • 1)‖ ≤ m / 2) : IsUnit (A + B).det := by
  rw [show A + B = A + m • 1 + (B - m • 1) by abel]
  exact (isUnit_det_and_opNorm_inv_le_of_posSemidef_add_smul_add hA hm hB).1

private lemma isBigOInProb_inv_posSemidef_add_smul {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsFiniteMeasure (P k)] {k₀ : ℕ}
    (A : ∀ k, Ω k → Matrix (Fin k₀) (Fin k₀) ℝ) (hA : ∀ k ω, (A k ω).PosSemidef)
    (c r : ℕ → ℝ) {B : ℝ} (hB : 0 < B)
    (hev : ∀ᶠ k in atTop, 0 < c k ∧ 0 < r k ∧ (c k)⁻¹ ≤ B * r k) :
    IsBigOInProbabilityAt atTop P (fun k ω ↦ ‖clm (A k ω + c k • 1)⁻¹‖) r := by
  refine isBigOInProb_of_event_le (G := fun _ ↦ Set.univ) (B := B) hB (by simp)
    (hev.mono fun k ⟨hc, hr, hle⟩ ω _ ↦ ?_)
  rw [abs_of_pos hr]
  exact (isUnit_det_and_opNorm_inv_le_of_posSemidef_add_smul (hA k ω) hc).2.trans hle

private lemma isBigOInProb_of_event_abs_le {ι : Type*} {Ω : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)} [∀ k, IsFiniteMeasure (P k)]
    {l : Filter ι} {X Y : ∀ k, Ω k → ℝ} {r : ι → ℝ} {G : ∀ k, Set (Ω k)}
    (htail : Tendsto (fun k ↦ (P k).real (G k)ᶜ) l (nhds 0))
    (hY : IsBigOInProbabilityAt l P Y r)
    (hbdd : ∀ᶠ k in l, ∀ ω ∈ G k, |X k ω| ≤ |Y k ω|) :
    IsBigOInProbabilityAt l P X r := by
  classical
  rw [isBigOInProbabilityAt_iff] at hY ⊢; intro ε hε
  rcases hY (ε / 2) (half_pos hε) with ⟨C, hC, hCev⟩
  refine ⟨C, hC, ?_⟩
  filter_upwards [(tendsto_order.mp htail).2 (ε / 2) (half_pos hε), hCev, hbdd] with k hk_lt
    hk_C hk_bdd
  have hsub : {ω | C * |r k| < |X k ω|} ⊆ (G k)ᶜ ∪ {ω | C * |r k| < |Y k ω|} := fun ω hω ↦
    if hmem : ω ∈ G k then Or.inr (lt_of_lt_of_le hω (hk_bdd ω hmem)) else Or.inl hmem
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans <|
    (measureReal_union_le _ _).trans ((add_le_add hk_lt.le hk_C).trans_eq (add_halves ε))

/-! ### 2. Unnormalized noise as ridge regularization -/

section UnnormalizedRidgeApproximation

/-- Sample Gram concentration in Sequence I: when $d_0 / d \to \delta \in [0, 1)$,
$(d - d_0)^{-1} \mathbf{Z} \mathbf{Z}^T - \mathbf{I}_{n_0} = O_p((d - d_0)^{-1/2})$. -/
theorem gram_centered_seq1_isBigOInProb {n₀ : ℕ} (σ : ℝ) {d₀ : ℕ → ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ ∧ δ < 1)
    (hd₀ : Tendsto (fun d : ℕ ↦ (d₀ d : ℝ) / (d : ℝ)) atTop (nhds δ)) :
    IsBigOInProbabilityAt atTop (fun d ↦ trainMeasureSeq1 n₀ (d₀ d) d σ)
      (fun d ω ↦
        ‖(((d - d₀ d : ℕ) : ℝ)⁻¹ • (ω.2.1 * ω.2.1ᵀ) - 1).toEuclideanLin.toContinuousLinearMap‖)
      (fun d ↦ ((d - d₀ d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨hc, hev, _⟩ := eventually_ratio_bounds hδ.2 hd₀ n₀
  refine isBigOInProb_comp_mp _ (fun d (Z : Matrix (Fin n₀) (Fin (d - d₀ d)) ℝ) ↦
      clm (((d - d₀ d : ℕ) : ℝ)⁻¹ • (Z * Zᵀ) - 1)) (mp_seq1_Z n₀ d₀ σ)
    (fun d ↦ (continuous_opNorm_toEuclideanLin.comp (((continuous_const_smul
      (((d - d₀ d : ℕ) : ℝ)⁻¹)).comp (continuous_id.matrix_mul
        continuous_id.matrix_transpose)).sub continuous_const)).measurable) ?_
  refine isBigOInProb_of_tail_sq _ (M := 8 * (n₀ : ℝ) ^ 2) (by positivity)
    (hev.mono fun _ hd ↦ Real.rpow_pos_of_pos
      (lt_of_lt_of_le (mul_pos hc (Nat.cast_pos.mpr hd.2.2)) hd.2.1) _) ?_
  filter_upwards [hev] with d hd t ht
  let m := d - d₀ d
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (mul_pos hc (Nat.cast_pos.mpr hd.2.2)) hd.2.1
  have hsub : {Z : Matrix (Fin n₀) (Fin m) ℝ | t ≤ ‖clm ((m : ℝ)⁻¹ • (Z * Zᵀ) - 1)‖} ⊆
      {Z | (m : ℝ) * t ≤ ‖clm (Z * Zᵀ - (m : ℝ) • 1)‖} := fun Z hZ ↦ by
    rw [Set.mem_ofPred_eq, show (m : ℝ)⁻¹ • (Z * Zᵀ) - (1 : Matrix (Fin n₀) (Fin n₀) ℝ) =
      (m : ℝ)⁻¹ • (Z * Zᵀ - (m : ℝ) • 1) by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul],
      clm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)] at hZ
    exact (le_inv_mul_iff₀ hm_pos).mp hZ
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans <|
    (measureReal_opNorm_centered_rowGram_ge_le n₀ m (mul_pos hm_pos ht)).trans_eq ?_
  rw [rpow_neg_half_sq_nat hm_pos]; field_simp [hm_pos.ne', ht.ne']

private lemma unnorm_resolvent_isBigO {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsFiniteMeasure (P k)] {k₀ : ℕ}
    (A : ∀ k, Ω k → Matrix (Fin k₀) (Fin k₀) ℝ) (hA : ∀ k ω, (A k ω).PosSemidef)
    {r₀ : ℕ → ℕ} {δ : ℝ} (hδ1 : δ < 1)
    (hr₀ : Tendsto (fun k : ℕ ↦ (r₀ k : ℝ) / (k : ℝ)) atTop (nhds δ))
    (φ : ∀ k, Ω k → Matrix (Fin k₀) (Fin (k - r₀ k)) ℝ)
    (hmp : ∀ k, MeasurePreserving (φ k) (P k)
      (TauCeti.Probability.stdGaussianMatrix k₀ (k - r₀ k))) :
    Tendsto (fun k ↦ (P k).real {ω | ‖clm (φ k ω * (φ k ω)ᵀ - ((k - r₀ k : ℕ) : ℝ) • 1)‖ ≤
      ((k - r₀ k : ℕ) : ℝ) / 2}ᶜ) atTop (nhds 0) ∧
    IsBigOInProbabilityAt atTop P (fun k ω ↦ ‖clm (A k ω + φ k ω * (φ k ω)ᵀ)⁻¹‖)
      (fun k ↦ (k : ℝ) ^ (-1 : ℝ)) ∧
    IsBigOInProbabilityAt atTop P (fun k ω ↦ ‖clm ((A k ω + φ k ω * (φ k ω)ᵀ)⁻¹ *
      (((k - r₀ k : ℕ) : ℝ) • 1 - φ k ω * (φ k ω)ᵀ) *
      (A k ω + ((k - r₀ k : ℕ) : ℝ) • 1)⁻¹)‖) (fun k ↦ (k : ℝ) ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨hc, hev, hm_top⟩ := eventually_ratio_bounds hδ1 hr₀ k₀
  have hk_pos : ∀ᶠ k : ℕ in atTop, (0 : ℝ) < (k : ℝ) := hev.mono fun _ h ↦ Nat.cast_pos.mpr h.2.2
  have htail := tail_comp_mp_to_zero φ (fun k ↦ {Z : Matrix (Fin k₀) (Fin (k - r₀ k)) ℝ |
      ‖clm (Z * Zᵀ - ((k - r₀ k : ℕ) : ℝ) • 1)‖ ≤ ((k - r₀ k : ℕ) : ℝ) / 2}) hmp
    (fun _ ↦ (measurableSet_le (measurable_rowGram_norm _) measurable_const).compl)
    (tail_centered_rowGram_zero k₀ (fun k ↦ k - r₀ k) (hev.mono fun _ hk ↦
      half_pos (lt_of_lt_of_le (mul_pos hc (Nat.cast_pos.mpr hk.2.2)) hk.2.1))
      ((tendsto_const_nhds (x := (4 : ℝ)).div_atTop hm_top).congr' (hev.mono fun k hk ↦ by
        have hm := lt_of_lt_of_le (mul_pos hc (Nat.cast_pos.mpr hk.2.2)) hk.2.1
        field_simp [hm.ne']; ring)))
  have hinv1 : IsBigOInProbabilityAt atTop P (fun k ω ↦ ‖clm (A k ω + φ k ω * (φ k ω)ᵀ)⁻¹‖)
      (fun k ↦ (k : ℝ) ^ (-1 : ℝ)) := by
    refine isBigOInProb_of_event_le (B := 2 / ((1 - δ) / 2)) (div_pos zero_lt_two hc) htail
      (hev.mono fun k hk ω hω ↦ ?_)
    have hm := lt_of_lt_of_le (mul_pos hc (Nat.cast_pos.mpr hk.2.2)) hk.2.1
    have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk.2.2
    rw [Real.rpow_neg_one, abs_of_pos (inv_pos.mpr hkp),
      show A k ω + φ k ω * (φ k ω)ᵀ = A k ω + ((k - r₀ k : ℕ) : ℝ) • 1 +
        (φ k ω * (φ k ω)ᵀ - ((k - r₀ k : ℕ) : ℝ) • 1) by abel]
    exact (isUnit_det_and_opNorm_inv_le_of_posSemidef_add_smul_add
      (hA k ω) hm hω).2.trans (inv_rate_bound_of_ge hc hkp hm hk.2.1 2 zero_le_two)
  have hmid := isBigOInProb_neg_centered_rowGram k₀ (fun k ↦ k - r₀ k) φ hmp
    (hk_pos.mono fun _ hk ↦ Real.rpow_pos_of_pos hk _)
    (Eventually.of_forall fun k ↦ by rw [rpow_half_sq_nat]; exact Nat.cast_le.mpr (Nat.sub_le k _))
  have hinv2 := isBigOInProb_inv_posSemidef_add_smul (P := P) A hA (fun k ↦ ((k - r₀ k : ℕ) : ℝ))
    (fun k ↦ (k : ℝ) ^ (-1 : ℝ)) (B := 1 / ((1 - δ) / 2)) (div_pos one_pos hc)
    (hev.mono fun k hk ↦ by
      have hm := lt_of_lt_of_le (mul_pos hc (Nat.cast_pos.mpr hk.2.2)) hk.2.1
      have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk.2.2
      refine ⟨hm, Real.rpow_pos_of_pos hkp _, ?_⟩
      simpa [Real.rpow_neg_one, one_div] using inv_rate_bound_of_ge hc hkp hm hk.2.1 1 zero_le_one)
  exact ⟨htail, hinv1, congr_rate_rpow₃ hk_pos (by norm_num) (isBigOInProb_of_mul₃_le _ hinv1 hmid
    hinv2 (Eventually.of_forall fun _ _ ↦ opNorm_toContinuousLinearMap_mul₃_le _ _ _))⟩

/-- Sequence I stochastic ridge-approximation rates ($d_0 / d \to \delta \in [0, 1)$, eventually
bounded $\|\boldsymbol{\beta}_0\|$): $\mathbf{L}^{(d)}(d - d_0) = O_p(d^{-3/2})$,
$\|\hat{\boldsymbol{\beta}}^{(d)}_{d_0} - \hat{\boldsymbol{\beta}}_{d - d_0}\| = O_p(d^{-1})$,
and $\|\hat{\boldsymbol{\beta}}^{(d)}_{-d_0}\| = O_p(d^{-1/2})$. -/
theorem theorem_3_4_seq1 {n₀ : ℕ} (σ : ℝ) {d₀ : ℕ → ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ ∧ δ < 1)
    (hd₀ : Tendsto (fun d : ℕ ↦ (d₀ d : ℝ) / (d : ℝ)) atTop (nhds δ))
    (β₀ : ∀ d, EuclideanSpace ℝ (Fin (d₀ d))) (hβ : ∃ B : ℝ, ∀ᶠ d in atTop, ‖β₀ d‖ ≤ B) :
    let P₁ := fun d ↦ trainMeasureSeq1 n₀ (d₀ d) d σ
    IsBigOInProbabilityAt atTop P₁
      (fun d ω ↦
        ‖(resolventDiffSeq1 ω.1 ω.2.1 ((d - d₀ d : ℕ) : ℝ)).toEuclideanLin.toContinuousLinearMap‖)
      (fun d ↦ ((d : ℝ)) ^ (-(3 / 2 : ℝ))) ∧
    IsBigOInProbabilityAt atTop P₁
      (fun d ω ↦ ‖estimatorSeq1Signal ω.1 ω.2.1 (responseVec ω.1 (β₀ d) ω.2.2) -
        ridgeEstimator ω.1 (responseVec ω.1 (β₀ d) ω.2.2) ((d - d₀ d : ℕ) : ℝ)‖)
      (fun d ↦ ((d : ℝ))⁻¹) ∧
    IsBigOInProbabilityAt atTop P₁
      (fun d ω ↦ ‖estimatorSeq1Noise ω.1 ω.2.1 (responseVec ω.1 (β₀ d) ω.2.2)‖)
      (fun d ↦ ((d : ℝ)) ^ (-(1 / 2 : ℝ))) := by
  intro P₁
  obtain ⟨hc, hev, _⟩ := eventually_ratio_bounds hδ.2 hd₀ n₀
  have hd_pos : ∀ᶠ d : ℕ in atTop, (0 : ℝ) < (d : ℝ) := hev.mono fun _ h ↦ Nat.cast_pos.mpr h.2.2
  obtain ⟨htail, hinv1, hL0⟩ := unnorm_resolvent_isBigO (P := P₁)
    (fun _ ω ↦ ω.1 * ω.1ᵀ) (fun _ ω ↦ posSemidef_mul_transpose ω.1) hδ.2 hd₀
    (fun _ ω ↦ ω.2.1) (mp_seq1_Z n₀ d₀ σ)
  have hL : IsBigOInProbabilityAt atTop P₁
      (fun d ω ↦ ‖clm (resolventDiffSeq1 ω.1 ω.2.1 ((d - d₀ d : ℕ) : ℝ))‖)
      (fun d ↦ (d : ℝ) ^ (-(3 / 2 : ℝ))) := by simp_rw [resolventDiffSeq1_def]; exact hL0
  have hXt := isBigOInProb_opNorm_transpose_row (P := P₁) n₀ d₀ (fun _ ω ↦ ω.1)
    (mp_seq1_X n₀ d₀ σ) (hd_pos.mono fun _ hd ↦ Real.rpow_pos_of_pos hd _)
    (hev.mono fun _ hd ↦ by
      rw [rpow_half_sq_nat]; exact Nat.cast_le.mpr ((le_max_left _ _).trans hd.1.le))
  have hZt := isBigOInProb_opNorm_transpose_row (P := P₁) n₀ (fun d ↦ d - d₀ d)
    (fun _ ω ↦ ω.2.1) (mp_seq1_Z n₀ d₀ σ) (hd_pos.mono fun _ hd ↦ Real.rpow_pos_of_pos hd _)
    (Eventually.of_forall fun d ↦ by rw [rpow_half_sq_nat]; exact Nat.cast_le.mpr (Nat.sub_le d _))
  have hy : IsBigOInProbabilityAt atTop P₁ (fun d ω ↦ ‖responseVec ω.1 (β₀ d) ω.2.2‖)
      (fun d ↦ (d : ℝ) ^ (0 : ℝ)) :=
    isBigOInProb_congr_rate (isBigOInProb_responseVec_seq1 (n₀ := n₀) σ d₀ β₀ hβ)
      ⟨1, one_pos, Eventually.of_forall fun _ ↦ by simp⟩
  have hsig : IsBigOInProbabilityAt atTop P₁
      (fun d ω ↦ ‖estimatorSeq1Signal ω.1 ω.2.1 (responseVec ω.1 (β₀ d) ω.2.2) -
        ridgeEstimator ω.1 (responseVec ω.1 (β₀ d) ω.2.2) ((d - d₀ d : ℕ) : ℝ)‖)
      (fun d ↦ ((d : ℝ))⁻¹) := by
    refine isBigOInProb_of_event_abs_le htail (((hXt.mul hL).mul hy).mono (C := 1)
      (hd_pos.mono fun d hd ↦ by
        rw [one_mul, abs_of_pos (by positivity), abs_of_pos (inv_pos.mpr hd),
          ← Real.rpow_add hd, ← Real.rpow_add hd,
          show (1 / 2 : ℝ) + -(3 / 2 : ℝ) + (0 : ℝ) = -1 by norm_num, Real.rpow_neg_one]))
      (hev.mono fun d hd ω hω ↦ ?_)
    have hm := lt_of_lt_of_le (mul_pos hc (Nat.cast_pos.mpr hd.2.2)) hd.2.1
    rw [estimatorSeq1Signal_sub_ridgeEstimator ω.1 ω.2.1 _ hd.1 hm
      (isUnit_posSemidef_add_gram (posSemidef_mul_transpose ω.1) hm hω),
      abs_norm, abs_of_nonneg (by positivity)]
    exact norm_mul_toEuclideanLin_le₃ _ _ _
  have hnoise : IsBigOInProbabilityAt atTop P₁
      (fun d ω ↦ ‖estimatorSeq1Noise ω.1 ω.2.1 (responseVec ω.1 (β₀ d) ω.2.2)‖)
      (fun d ↦ ((d : ℝ)) ^ (-(1 / 2 : ℝ))) := by
    refine isBigOInProb_of_event_abs_le (G := fun _ ↦ Set.univ) (by simp)
      (((hZt.mul hinv1).mul hy).mono (C := 1) (hd_pos.mono fun d hd ↦ by
        rw [one_mul, abs_of_pos (by positivity), abs_of_pos (Real.rpow_pos_of_pos hd _),
          ← Real.rpow_add hd, ← Real.rpow_add hd,
          show (1 / 2 : ℝ) + (-1 : ℝ) + (0 : ℝ) = -(1 / 2 : ℝ) by norm_num]))
      (hev.mono fun d hd ω _ ↦ ?_)
    rw [estimatorSeq1Noise_eq_of_gt ω.1 ω.2.1 _ hd.1, abs_norm, abs_of_nonneg (by positivity)]
    exact norm_mul_toEuclideanLin_le₃ _ _ _
  exact ⟨hL, hsig, hnoise⟩

/-- Specialization of `theorem_3_4_seq1` to fixed $d_0$ and constant $\boldsymbol{\beta}_0$. -/
theorem theorem_3_4_seq1_const_d0 (n₀ d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    let P₁ := fun d ↦ trainMeasureSeq1 n₀ d₀ d σ
    IsBigOInProbabilityAt atTop P₁
      (fun d ω ↦
        ‖(resolventDiffSeq1 ω.1 ω.2.1 ((d - d₀ : ℕ) : ℝ)).toEuclideanLin.toContinuousLinearMap‖)
      (fun d ↦ ((d : ℝ)) ^ (-(3 / 2 : ℝ))) ∧
    IsBigOInProbabilityAt atTop P₁
      (fun d ω ↦ ‖estimatorSeq1Signal ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2) -
        ridgeEstimator ω.1 (responseVec ω.1 β₀ ω.2.2) ((d - d₀ : ℕ) : ℝ)‖)
      (fun d ↦ ((d : ℝ))⁻¹) ∧
    IsBigOInProbabilityAt atTop P₁
      (fun _ ω ↦ ‖estimatorSeq1Noise ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)‖)
      (fun d ↦ ((d : ℝ)) ^ (-(1 / 2 : ℝ))) :=
  theorem_3_4_seq1 (n₀ := n₀) (d₀ := fun _ ↦ d₀) σ ⟨le_rfl, zero_lt_one⟩
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    (fun _ ↦ β₀) ⟨‖β₀‖, Eventually.of_forall fun _ ↦ le_rfl⟩

/-- Sequence II stochastic ridge-approximation rates ($n_0 / n \to \nu \in [0, 1)$):
$\mathbf{L}_{(n)}(n - n_0) = O_p(n^{-3/2})$ and
$\|\hat{\boldsymbol{\beta}}_{(n)} - \hat{\boldsymbol{\beta}}_{(n_0), n - n_0}\| = O_p(n^{-1/2})$. -/
theorem theorem_3_4_seq2 {d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ)
    {n₀ : ℕ → ℕ} {ν : ℝ} (hν : 0 ≤ ν ∧ ν < 1)
    (hn₀ : Tendsto (fun n : ℕ ↦ (n₀ n : ℝ) / (n : ℝ)) atTop (nhds ν)) :
    let P₂ := fun n ↦ trainMeasureSeq2 (n₀ n) d₀ n σ
    IsBigOInProbabilityAt atTop P₂
      (fun n ω ↦
        ‖(resolventDiffSeq2 ω.1 ω.2.1 ((n - n₀ n : ℕ) : ℝ)).toEuclideanLin.toContinuousLinearMap‖)
      (fun n ↦ ((n : ℝ)) ^ (-(3 / 2 : ℝ))) ∧
    IsBigOInProbabilityAt atTop P₂
      (fun n ω ↦ ‖estimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2) -
        ridgeEstimator ω.1 (responseVec ω.1 β₀ ω.2.2) ((n - n₀ n : ℕ) : ℝ)‖)
      (fun n ↦ ((n : ℝ)) ^ (-(1 / 2 : ℝ))) := by
  intro P₂
  obtain ⟨hc, hev, _⟩ := eventually_ratio_bounds hν.2 hn₀ d₀
  have hn_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (n : ℝ) := hev.mono fun _ h ↦ Nat.cast_pos.mpr h.2.2
  obtain ⟨htail0, _, hL0⟩ := unnorm_resolvent_isBigO (P := P₂)
    (fun _ ω ↦ ω.1ᵀ * ω.1) (fun _ ω ↦ posSemidef_transpose_mul ω.1) hν.2 hn₀
    (fun _ ω ↦ ω.2.1ᵀ) (mp_seq2_W_T d₀ σ n₀)
  have htail : Tendsto (fun n ↦ (P₂ n).real
      {ω | ‖clm (ω.2.1ᵀ * ω.2.1 - ((n - n₀ n : ℕ) : ℝ) • 1)‖ ≤ ((n - n₀ n : ℕ) : ℝ) / 2}ᶜ)
      atTop (nhds 0) := by simp_rw [Matrix.transpose_transpose] at htail0; exact htail0
  have hL : IsBigOInProbabilityAt atTop P₂
      (fun n ω ↦ ‖clm (resolventDiffSeq2 ω.1 ω.2.1 ((n - n₀ n : ℕ) : ℝ))‖)
      (fun n ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    simp_rw [resolventDiffSeq2_def, Matrix.transpose_transpose] at hL0 ⊢; exact hL0
  have hXty : IsBigOInProbabilityAt atTop P₂
      (fun _ ω ↦ ‖ω.1ᵀ.toEuclideanLin (responseVec ω.1 β₀ ω.2.2)‖)
      (fun n ↦ (n : ℝ) ^ (1 : ℝ)) :=
    isBigOInProb_congr_rate (isBigOInProb_xty_seq2 β₀ σ hn_pos (hev.mono fun n hn ↦ by
      have h0 : (n₀ n : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_left _ _).trans hn.1.le)
      have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn.2.2
      exact ⟨by nlinarith, h0⟩)) ⟨1, one_pos, Eventually.of_forall fun _ ↦ by simp⟩
  have hdiff : IsBigOInProbabilityAt atTop P₂
      (fun n ω ↦ ‖estimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2) -
        ridgeEstimator ω.1 (responseVec ω.1 β₀ ω.2.2) ((n - n₀ n : ℕ) : ℝ)‖)
      (fun n ↦ ((n : ℝ)) ^ (-(1 / 2 : ℝ))) := by
    have hprod := isBigOInProb_of_mul_le _ _ (fun n ω ↦ (resolventDiffSeq2 ω.1 ω.2.1
      ((n - n₀ n : ℕ) : ℝ) * ω.1ᵀ).toEuclideanLin (responseVec ω.1 β₀ ω.2.2))
      hL hXty (Eventually.of_forall fun _ _ ↦ norm_mul_toEuclideanLin_le _ _ _)
    refine isBigOInProb_of_event_dom htail (congr_rate_rpow₂ hn_pos (by norm_num) hprod)
      (hev.mono fun n hn ω hω ↦ ?_)
    have hm := lt_of_lt_of_le (mul_pos hc (Nat.cast_pos.mpr hn.2.2)) hn.2.1
    rw [estimatorSeq2_sub_ridgeEstimator ω.1 ω.2.1 _ hn.1 hm
      (isUnit_posSemidef_add_gram (posSemidef_transpose_mul ω.1) hm hω)]
  exact ⟨hL, hdiff⟩

/-- Specialization of `theorem_3_4_seq2` to fixed $n_0$ ($\nu = 0$). -/
theorem theorem_3_4_seq2_const_n0 (n₀ d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    let P₂ := fun n ↦ trainMeasureSeq2 n₀ d₀ n σ
    IsBigOInProbabilityAt atTop P₂
      (fun n ω ↦
        ‖(resolventDiffSeq2 ω.1 ω.2.1 ((n - n₀ : ℕ) : ℝ)).toEuclideanLin.toContinuousLinearMap‖)
      (fun n ↦ ((n : ℝ)) ^ (-(3 / 2 : ℝ))) ∧
    IsBigOInProbabilityAt atTop P₂
      (fun n ω ↦ ‖estimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2) -
        ridgeEstimator ω.1 (responseVec ω.1 β₀ ω.2.2) ((n - n₀ : ℕ) : ℝ)‖)
      (fun n ↦ ((n : ℝ)) ^ (-(1 / 2 : ℝ))) :=
  theorem_3_4_seq2 β₀ σ ⟨le_rfl, zero_lt_one⟩
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

end UnnormalizedRidgeApproximation

/-! ### 3. Normalized-noise stochastic rates -/

section NormalizedNoiseRates

private lemma scaled_rowGram_eq {p m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    (Z : Matrix (Fin p) (Fin m) ℝ) :
    (Real.sqrt (lam / (m : ℝ)) • Z) * (Real.sqrt (lam / (m : ℝ)) • Z)ᵀ - lam • 1 =
      (lam / (m : ℝ)) • (Z * Zᵀ - (m : ℝ) • 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
    Real.sq_sqrt (div_nonneg hlam hm_pos.le), smul_sub, smul_smul, div_mul_cancel₀ _ hm_pos.ne']

private lemma scaled_resolvent_isBigO {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsFiniteMeasure (P k)] {p : ℕ}
    (A : ∀ k, Ω k → Matrix (Fin p) (Fin p) ℝ) (hA : ∀ k ω, (A k ω).PosSemidef)
    (m : ℕ → ℕ) (φ : ∀ k, Ω k → Matrix (Fin p) (Fin (m k)) ℝ)
    (hmp : ∀ k, MeasurePreserving (φ k) (P k) (TauCeti.Probability.stdGaussianMatrix p (m k)))
    (hm_pos : ∀ᶠ k in atTop, 0 < m k) (hm_top : Tendsto (fun k ↦ (m k : ℝ)) atTop atTop)
    (s r : ℕ → ℝ) (shift lam : ℝ) {B : ℝ} (hlam : 0 < lam) (hsum : 0 < shift + lam)
    (hB : 0 < B) (hs : ∀ᶠ k in atTop, 0 < s k) (hr : ∀ᶠ k in atTop, 0 < r k)
    (hm_le : ∀ᶠ k in atTop, (m k : ℝ) ≤ (s k) ^ 2)
    (hbd : ∀ᶠ k in atTop, lam * s k / (m k : ℝ) ≤ B * r k) :
    let Φ := fun k ω ↦ Real.sqrt (lam / (m k : ℝ)) • φ k ω
    Tendsto (fun k ↦ (P k).real
      {ω | ‖clm (Φ k ω * (Φ k ω)ᵀ - lam • 1)‖ ≤ (shift + lam) / 2}ᶜ) atTop (nhds 0) ∧
    IsBigOInProbabilityAt atTop P (fun k ω ↦ ‖clm (A k ω + Φ k ω * (Φ k ω)ᵀ + shift • 1)⁻¹‖)
      (fun _ ↦ (1 : ℝ)) ∧
    IsBigOInProbabilityAt atTop P (fun k ω ↦ ‖clm ((A k ω + Φ k ω * (Φ k ω)ᵀ + shift • 1)⁻¹ *
      (lam • 1 - Φ k ω * (Φ k ω)ᵀ) * (A k ω + (shift + lam) • 1)⁻¹)‖) r := by
  intro Φ
  have htail : Tendsto (fun k ↦ (P k).real
      {ω | ‖clm (Φ k ω * (Φ k ω)ᵀ - lam • 1)‖ ≤ (shift + lam) / 2}ᶜ) atTop (nhds 0) := by
    let α := (shift + lam) / (2 * lam); have hα : 0 < α := by dsimp [α]; positivity
    refine tail_comp_mp_to_zero φ (fun k ↦ {Z : Matrix (Fin p) (Fin (m k)) ℝ |
        ‖clm ((Real.sqrt (lam / (m k : ℝ)) • Z) * (Real.sqrt (lam / (m k : ℝ)) • Z)ᵀ - lam • 1)‖ ≤
          (shift + lam) / 2}) hmp (fun k ↦ (measurableSet_le ((measurable_rowGram_norm lam).comp
        (continuous_const_smul (Real.sqrt (lam / (m k : ℝ)))).measurable)
        measurable_const).compl) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tail_centered_rowGram_zero p m (thr := fun k ↦ α * (m k : ℝ))
        (hm_pos.mono fun _ hk ↦ mul_pos hα (Nat.cast_pos.mpr hk))
        ((tendsto_const_nhds (x := 1 / α ^ 2).div_atTop hm_top).congr' (hm_pos.mono fun k hk ↦ by
          have hkp : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr hk; field_simp [hkp.ne', hα.ne'])))
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (hm_pos.mono fun k hk ↦ ?_)
    have hkp : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr hk
    refine measureReal_mono (fun Z hZ ↦ ?_) (measure_ne_top _ _)
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, scaled_rowGram_eq hk hlam.le Z,
      clm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hlam.le hkp.le)] at hZ
    have h1 : (shift + lam) * (m k : ℝ) / 2 < lam * ‖clm (Z * Zᵀ - (m k : ℝ) • 1)‖ := by
      have := mul_lt_mul_of_pos_right hZ hkp
      rwa [mul_right_comm, div_mul_cancel₀ _ hkp.ne', div_mul_eq_mul_div] at this
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]; dsimp [α]
    rw [div_mul_eq_mul_div, div_lt_iff₀' (by positivity : (0 : ℝ) < 2 * lam)]; linarith
  have hinv1 : IsBigOInProbabilityAt atTop P
      (fun k ω ↦ ‖clm (A k ω + Φ k ω * (Φ k ω)ᵀ + shift • 1)⁻¹‖) (fun _ ↦ (1 : ℝ)) := by
    refine isBigOInProb_of_event_le (B := 2 / (shift + lam)) (div_pos zero_lt_two hsum) htail
      (hm_pos.mono fun k _ ω hω ↦ ?_)
    rw [abs_of_pos one_pos, mul_one,
      show A k ω + Φ k ω * (Φ k ω)ᵀ + shift • 1 =
        A k ω + (shift + lam) • 1 + (Φ k ω * (Φ k ω)ᵀ - lam • 1) by rw [add_smul]; abel]
    exact (isUnit_det_and_opNorm_inv_le_of_posSemidef_add_smul_add (hA k ω) hsum hω).2
  have hsc : IsBigOInProbabilityAt atTop P (fun k _ ↦ ‖lam / (m k : ℝ)‖)
      (fun k ↦ r k / s k) := by
    refine isBigOInProb_of_event_le (G := fun _ ↦ Set.univ) (B := B) hB (by simp)
      (hm_pos.and (hs.and (hr.and hbd)) |>.mono fun k ⟨_, hsk, hrk, hk⟩ _ _ ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg hlam.le (Nat.cast_nonneg _)),
      abs_of_pos (div_pos hrk hsk), mul_div_assoc', le_div_iff₀ hsk]; rwa [div_mul_eq_mul_div]
  have hmid : IsBigOInProbabilityAt atTop P
      (fun k ω ↦ ‖clm (lam • 1 - Φ k ω * (Φ k ω)ᵀ)‖) r := by
    refine isBigOInProb_congr_rate (isBigOInProb_of_mul_le _ _ _ hsc
      (isBigOInProb_neg_centered_rowGram p m φ hmp hs hm_le) (hm_pos.mono fun k hk ω ↦ ?_))
      ⟨1, one_pos, hs.and hr |>.mono fun k ⟨hsk, hrk⟩ ↦ by
        rw [one_mul, div_mul_cancel₀ _ hsk.ne', abs_of_pos hrk]⟩
    rw [show lam • 1 - Φ k ω * (Φ k ω)ᵀ = (lam / (m k : ℝ)) • ((m k : ℝ) • 1 - φ k ω * (φ k ω)ᵀ)
        by rw [← neg_sub _ (lam • 1), scaled_rowGram_eq hk hlam.le (φ k ω), ← smul_neg, neg_sub],
      clm_smul, norm_smul]
  have hinv2 := isBigOInProb_inv_posSemidef_add_smul (P := P) A hA (fun _ ↦ shift + lam)
    (fun _ ↦ (1 : ℝ)) (inv_pos.mpr hsum)
    (Eventually.of_forall fun _ ↦ ⟨hsum, one_pos, by rw [mul_one]⟩)
  exact ⟨htail, hinv1, isBigOInProb_congr_rate (isBigOInProb_of_mul₃_le _ hinv1 hmid hinv2
    (Eventually.of_forall fun _ _ ↦ opNorm_toContinuousLinearMap_mul₃_le _ _ _))
    ⟨1, one_pos, Eventually.of_forall fun _ ↦ by simp⟩⟩

/-- Normalized-noise Sequence I rates with $\tilde{\mathbf{Z}} = \sqrt{\lambda_z / (d - d_0)}\,
\mathbf{Z}$ ($\lambda_z > 0$, fixed $n_0, d_0$): $\mathbf{L}^{(d)}(\lambda_z)$ and
$\|\hat{\boldsymbol{\beta}}^{(d)}_{d_0} - \hat{\boldsymbol{\beta}}_{\lambda_z}\|$ are
$O_p((d - d_0)^{-1/2})$, and $\|\hat{\boldsymbol{\beta}}^{(d)}_{-d_0}\| = O_p(1)$. -/
theorem kobak_seq1_normalized (n₀ d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ)
    {lam_z : ℝ} (hlam_z : 0 < lam_z) :
    let P₁ := fun d ↦ trainMeasureSeq1 n₀ d₀ d σ
    let Zt := fun d (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ) ↦
      Real.sqrt (lam_z / ((d - d₀ : ℕ) : ℝ)) • Z
    IsBigOInProbabilityAt atTop P₁
      (fun d ω ↦
        ‖(resolventDiffSeq1 ω.1 (Zt d ω.2.1) lam_z).toEuclideanLin.toContinuousLinearMap‖)
      (fun d ↦ ((d - d₀ : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    IsBigOInProbabilityAt atTop P₁
      (fun d ω ↦ ‖estimatorSeq1Signal ω.1 (Zt d ω.2.1) (responseVec ω.1 β₀ ω.2.2) -
        ridgeEstimator ω.1 (responseVec ω.1 β₀ ω.2.2) lam_z‖)
      (fun d ↦ ((d - d₀ : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    IsBigOInProbabilityAt atTop P₁
      (fun d ω ↦ ‖estimatorSeq1Noise ω.1 (Zt d ω.2.1) (responseVec ω.1 β₀ ω.2.2)‖)
      (fun _ ↦ (1 : ℝ)) := by
  intro P₁ Zt
  obtain ⟨_, hev, hm_top⟩ := eventually_ratio_bounds (d₀ := fun _ ↦ d₀) zero_lt_one
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) n₀
  have hm_pos : ∀ᶠ d in atTop, 0 < d - d₀ :=
    hev.mono fun _ hd ↦ Nat.sub_pos_of_lt ((le_max_left _ _).trans_lt hd.1)
  have hmp_ev : ∀ᶠ d in atTop, (0 : ℝ) < ((d - d₀ : ℕ) : ℝ) :=
    hm_pos.mono fun _ h ↦ Nat.cast_pos.mpr h
  obtain ⟨htail, hinv1, hL0⟩ := scaled_resolvent_isBigO (P := P₁) (fun _ ω ↦ ω.1 * ω.1ᵀ)
    (fun _ ω ↦ posSemidef_mul_transpose ω.1) (fun d ↦ d - d₀) (fun _ ω ↦ ω.2.1)
    (mp_seq1_Z n₀ (fun _ ↦ d₀) σ) hm_pos hm_top
    (fun d ↦ ((d - d₀ : ℕ) : ℝ) ^ (1 / 2 : ℝ)) (fun d ↦ ((d - d₀ : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
    0 lam_z hlam_z (by rw [zero_add]; exact hlam_z) hlam_z
    (hmp_ev.mono fun _ h ↦ Real.rpow_pos_of_pos h _)
    (hmp_ev.mono fun _ h ↦ Real.rpow_pos_of_pos h _)
    (Eventually.of_forall fun d ↦ by rw [rpow_half_sq_nat])
    (hmp_ev.mono fun d hd ↦ by rw [mul_div_assoc, ← Real.rpow_sub_one hd.ne']; norm_num)
  rw [zero_add] at htail; simp only [zero_smul, add_zero] at hinv1
  have hL : IsBigOInProbabilityAt atTop P₁
      (fun d ω ↦ ‖clm (resolventDiffSeq1 ω.1 (Zt d ω.2.1) lam_z)‖)
      (fun d ↦ ((d - d₀ : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
    simp_rw [resolventDiffSeq1_def, zero_smul, add_zero, zero_add] at hL0 ⊢; exact hL0
  have hXt : IsBigOInProbabilityAt atTop P₁ (fun _ ω ↦ ‖clm ω.1ᵀ‖) (fun _ ↦ (1 : ℝ)) :=
    isBigOInProb_congr_rate (isBigOInProb_opNorm_transpose_row (P := P₁) n₀ (fun _ ↦ d₀)
      (fun _ ω ↦ ω.1) (mp_seq1_X n₀ (fun _ ↦ d₀) σ) (r := fun _ ↦ (d₀ : ℝ) + 1)
      (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun _ ↦ by nlinarith))
      ⟨(d₀ : ℝ) + 1, by positivity, Eventually.of_forall fun _ ↦ by
        rw [abs_of_pos (by positivity), abs_of_pos one_pos, mul_one]⟩
  have hZt : IsBigOInProbabilityAt atTop P₁ (fun d ω ↦ ‖clm (Zt d ω.2.1)ᵀ‖) (fun _ ↦ (1 : ℝ)) := by
    have h : IsBigOInProbabilityAt atTop P₁ (fun d ω ↦ ‖‖clm (Zt d ω.2.1)ᵀ‖‖) (fun _ ↦ (1 : ℝ))
      := by
      refine isBigOInProb_comp_mp (P := P₁) (fun _ ω ↦ ω.2.1) (fun d Z ↦ ‖clm (Zt d Z)ᵀ‖)
        (mp_seq1_Z n₀ (fun _ ↦ d₀) σ) (fun d ↦ ((continuous_opNorm_toEuclideanLin.comp
          ((continuous_const_smul _).comp continuous_id).matrix_transpose).norm).measurable) ?_
      refine isBigOInProb_of_tail_sq _ (M := (n₀ : ℝ) * lam_z) (by positivity)
        (Eventually.of_forall fun _ ↦ one_pos) (hmp_ev.mono fun d hd t ht ↦ ?_)
      have hc : 0 < Real.sqrt (lam_z / ((d - d₀ : ℕ) : ℝ)) :=
        Real.sqrt_pos.mpr (div_pos hlam_z hd)
      have hsub : {Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ | t ≤ ‖‖clm (Zt d Z)ᵀ‖‖} ⊆
          {Z | t / Real.sqrt (lam_z / ((d - d₀ : ℕ) : ℝ)) ≤ ‖clm Zᵀ‖} := fun Z hZ ↦ by
        rw [Set.mem_ofPred_eq, Real.norm_of_nonneg (norm_nonneg _)] at hZ; dsimp only [Zt] at hZ
        rw [Matrix.transpose_smul, clm_smul, norm_smul, Real.norm_of_nonneg hc.le] at hZ
        exact (div_le_iff₀' hc).mpr hZ
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans
        ((measureReal_opNorm_transpose_ge_le n₀ (d - d₀) (div_pos ht hc)).trans_eq ?_)
      rw [div_pow, Real.sq_sqrt (div_nonneg hlam_z.le hd.le)]
      field_simp [hd.ne', ht.ne', hlam_z.ne']
    simpa only [norm_norm] using h
  have hy := isBigOInProb_responseVec_seq1 (n₀ := n₀) σ (fun _ ↦ d₀) (fun _ ↦ β₀)
    ⟨‖β₀‖, Eventually.of_forall fun _ ↦ le_rfl⟩
  have hsig : IsBigOInProbabilityAt atTop P₁
      (fun d ω ↦ ‖estimatorSeq1Signal ω.1 (Zt d ω.2.1) (responseVec ω.1 β₀ ω.2.2) -
        ridgeEstimator ω.1 (responseVec ω.1 β₀ ω.2.2) lam_z‖)
      (fun d ↦ ((d - d₀ : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
    have hprod := isBigOInProb_of_mul₃_le
      (fun d ω ↦ (ω.1ᵀ * resolventDiffSeq1 ω.1 (Zt d ω.2.1) lam_z).toEuclideanLin
        (responseVec ω.1 β₀ ω.2.2)) hXt hL hy
      (Eventually.of_forall fun _ _ ↦ norm_mul_toEuclideanLin_le₃ _ _ _)
    refine isBigOInProb_of_event_dom htail
      (isBigOInProb_congr_rate hprod ⟨1, one_pos, Eventually.of_forall fun _ ↦ by simp⟩)
      (hev.mono fun d hd ω hω ↦ ?_)
    rw [estimatorSeq1Signal_sub_ridgeEstimator ω.1 (Zt d ω.2.1) _ hd.1 hlam_z
      (isUnit_posSemidef_add_gram (posSemidef_mul_transpose ω.1) hlam_z hω)]
  have hnoise : IsBigOInProbabilityAt atTop P₁
      (fun d ω ↦ ‖estimatorSeq1Noise ω.1 (Zt d ω.2.1) (responseVec ω.1 β₀ ω.2.2)‖)
      (fun _ ↦ (1 : ℝ)) := by
    refine isBigOInProb_of_event_abs_le (G := fun _ ↦ Set.univ) (by simp)
      (((hZt.mul hinv1).mul hy).mono (C := 1) (Eventually.of_forall fun _ ↦ by simp))
      (hev.mono fun d hd ω _ ↦ ?_)
    rw [estimatorSeq1Noise_eq_of_gt ω.1 (Zt d ω.2.1) _ hd.1, abs_norm,
      abs_of_nonneg (by positivity)]
    exact norm_mul_toEuclideanLin_le₃ _ _ _
  exact ⟨hL, hsig, hnoise⟩

/-- Normalized-noise Sequence II rates with penalty shift: for fixed $n_0, d_0$, $\lambda_w > 0$,
$\lambda + \lambda_w > 0$, and $\tilde{\mathbf{W}} = \sqrt{\lambda_w / (n - n_0)}\,\mathbf{W}$,
$\mathbf{L}_{(n)}(\lambda, \lambda + \lambda_w)$ and
$\|\hat{\boldsymbol{\beta}}_{(n), \lambda} - \hat{\boldsymbol{\beta}}_{\lambda + \lambda_w}\|$
are $O_p(n^{-1/2})$ (allowing negative $\lambda \in (-\lambda_w, 0)$). -/
theorem kobak_seq2_neg_ridge_normalized (n₀ d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ)
    {lam lam_w : ℝ} (hlam_w : 0 < lam_w) (hsum : 0 < lam + lam_w) :
    let P₂ := fun n ↦ trainMeasureSeq2 n₀ d₀ n σ
    let Wt := fun n (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) ↦
      Real.sqrt (lam_w / ((n - n₀ : ℕ) : ℝ)) • W
    IsBigOInProbabilityAt atTop P₂
      (fun n ω ↦ ‖(resolventDiffNegRidge ω.1 (Wt n ω.2.1) lam
        (lam + lam_w)).toEuclideanLin.toContinuousLinearMap‖)
      (fun n ↦ ((n : ℝ)) ^ (-(1 / 2 : ℝ))) ∧
    IsBigOInProbabilityAt atTop P₂
      (fun n ω ↦ ‖ridgeEstimatorSeq2 ω.1 (Wt n ω.2.1) (responseVec ω.1 β₀ ω.2.2) lam -
        ridgeEstimator ω.1 (responseVec ω.1 β₀ ω.2.2) (lam + lam_w)‖)
      (fun n ↦ ((n : ℝ)) ^ (-(1 / 2 : ℝ))) := by
  intro P₂ Wt
  obtain ⟨_, hev, hm_top⟩ := eventually_ratio_bounds (d₀ := fun _ ↦ n₀) zero_lt_one
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) d₀
  have hm_pos : ∀ᶠ n in atTop, 0 < n - n₀ :=
    hev.mono fun _ hn ↦ Nat.sub_pos_of_lt ((le_max_left _ _).trans_lt hn.1)
  have hn_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (n : ℝ) := hev.mono fun _ h ↦ Nat.cast_pos.mpr h.2.2
  obtain ⟨htail, _, hL0⟩ := scaled_resolvent_isBigO (P := P₂) (fun _ ω ↦ ω.1ᵀ * ω.1)
    (fun _ ω ↦ posSemidef_transpose_mul ω.1) (fun n ↦ n - n₀) (fun _ ω ↦ ω.2.1ᵀ)
    (mp_seq2_W_T d₀ σ (fun _ ↦ n₀)) hm_pos hm_top (fun n ↦ (n : ℝ) ^ (1 / 2 : ℝ))
    (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) lam lam_w (B := 2 * lam_w) hlam_w hsum (by positivity)
    (hn_pos.mono fun _ h ↦ Real.rpow_pos_of_pos h _)
    (hn_pos.mono fun _ h ↦ Real.rpow_pos_of_pos h _)
    (Eventually.of_forall fun n ↦ by rw [rpow_half_sq_nat]; exact Nat.cast_le.mpr (Nat.sub_le n _))
    (hev.mono fun n hn ↦ by
      have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn.2.2
      refine (div_le_div_of_nonneg_left (mul_nonneg hlam_w.le (Real.rpow_nonneg hnp.le _))
        (half_pos hnp) (by linarith [hn.2.1] : (n : ℝ) / 2 ≤ ((n - n₀ : ℕ) : ℝ))).trans_eq ?_
      rw [div_div_eq_mul_div, mul_comm _ (2 : ℝ), mul_div_assoc, mul_div_assoc,
        ← Real.rpow_sub_one hnp.ne']; norm_num; ring)
  simp_rw [← Matrix.transpose_smul, Matrix.transpose_transpose] at htail hL0
  have hL : IsBigOInProbabilityAt atTop P₂
      (fun n ω ↦ ‖clm (resolventDiffNegRidge ω.1 (Wt n ω.2.1) lam (lam + lam_w))‖)
      (fun n ↦ ((n : ℝ)) ^ (-(1 / 2 : ℝ))) := by
    simp_rw [resolventDiffNegRidge_def, add_sub_cancel_left]; exact hL0
  have hXty : IsBigOInProbabilityAt atTop P₂
      (fun _ ω ↦ ‖ω.1ᵀ.toEuclideanLin (responseVec ω.1 β₀ ω.2.2)‖) (fun _ ↦ (1 : ℝ)) :=
    isBigOInProb_congr_rate
      (isBigOInProb_xty_seq2 (n₀ := fun _ ↦ n₀) (r := fun _ ↦ ((n₀ : ℝ) + 1)) β₀ σ
        (Eventually.of_forall fun _ ↦ by positivity)
        (Eventually.of_forall fun _ ↦ ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) n₀], by linarith⟩))
      ⟨(n₀ : ℝ) + 1, by positivity, Eventually.of_forall fun _ ↦ by
        simp [abs_of_pos (by positivity : (0 : ℝ) < (n₀ : ℝ) + 1)]⟩
  have hdiff : IsBigOInProbabilityAt atTop P₂
      (fun n ω ↦ ‖ridgeEstimatorSeq2 ω.1 (Wt n ω.2.1) (responseVec ω.1 β₀ ω.2.2) lam -
        ridgeEstimator ω.1 (responseVec ω.1 β₀ ω.2.2) (lam + lam_w)‖)
      (fun n ↦ ((n : ℝ)) ^ (-(1 / 2 : ℝ))) := by
    have hprod := isBigOInProb_of_mul_le _ _
      (fun n ω ↦ (resolventDiffNegRidge ω.1 (Wt n ω.2.1) lam (lam + lam_w) * ω.1ᵀ).toEuclideanLin
        (responseVec ω.1 β₀ ω.2.2)) hL hXty
      (Eventually.of_forall fun _ _ ↦ norm_mul_toEuclideanLin_le _ _ _)
    refine isBigOInProb_of_event_dom htail
      (isBigOInProb_congr_rate hprod ⟨1, one_pos, Eventually.of_forall fun _ ↦ by simp⟩)
      (hev.mono fun n hn ω hω ↦ ?_)
    have hXW : IsUnit (ω.1ᵀ * ω.1 + (Wt n ω.2.1)ᵀ * Wt n ω.2.1 + lam • 1).det := by
      rw [show ω.1ᵀ * ω.1 + (Wt n ω.2.1)ᵀ * Wt n ω.2.1 + lam • 1 =
        ω.1ᵀ * ω.1 + (lam + lam_w) • 1 + ((Wt n ω.2.1)ᵀ * Wt n ω.2.1 - lam_w • 1) by
          rw [add_smul]; abel]
      exact (isUnit_det_and_opNorm_inv_le_of_posSemidef_add_smul_add
        (posSemidef_transpose_mul ω.1) hsum hω).1
    rw [ridgeEstimatorSeq2_sub_ridgeEstimator ω.1 (Wt n ω.2.1) _ lam (lam + lam_w)
      ((le_max_left _ _).trans hn.1.le) hXW
      (isUnit_det_and_opNorm_inv_le_of_posSemidef_add_smul (posSemidef_transpose_mul ω.1) hsum).1]
  exact ⟨hL, hdiff⟩

/-- Normalized-noise Sequence II unpenalized OLS rates ($\lambda = 0$): for fixed $n_0, d_0$,
$\lambda_w > 0$, and $\tilde{\mathbf{W}} = \sqrt{\lambda_w / (n - n_0)}\,\mathbf{W}$, both
$\mathbf{L}_{(n)}(\lambda_w)$ and
$\|\hat{\boldsymbol{\beta}}_{(n)} - \hat{\boldsymbol{\beta}}_{\lambda_w}\|$ are
$O_p(n^{-1/2})$. -/
theorem kobak_seq2_normalized (n₀ d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ)
    {lam_w : ℝ} (hlam_w : 0 < lam_w) :
    let P₂ := fun n ↦ trainMeasureSeq2 n₀ d₀ n σ
    let Wt := fun n (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) ↦
      Real.sqrt (lam_w / ((n - n₀ : ℕ) : ℝ)) • W
    IsBigOInProbabilityAt atTop P₂
      (fun n ω ↦ ‖(resolventDiffSeq2 ω.1 (Wt n ω.2.1) lam_w).toEuclideanLin.toContinuousLinearMap‖)
      (fun n ↦ ((n : ℝ)) ^ (-(1 / 2 : ℝ))) ∧
    IsBigOInProbabilityAt atTop P₂
      (fun n ω ↦ ‖estimatorSeq2 ω.1 (Wt n ω.2.1) (responseVec ω.1 β₀ ω.2.2) -
        ridgeEstimator ω.1 (responseVec ω.1 β₀ ω.2.2) lam_w‖)
      (fun n ↦ ((n : ℝ)) ^ (-(1 / 2 : ℝ))) := by
  intro P₂ Wt
  have h0 := kobak_seq2_neg_ridge_normalized n₀ d₀ β₀ σ hlam_w (lam := 0) (by simpa using hlam_w)
  refine ⟨isBigOInProb_of_event_dom (G := fun _ ↦ Set.univ) (by simp) h0.1
    (Eventually.of_forall fun _ _ _ ↦ by
      dsimp only [Wt]; simp_rw [resolventDiffSeq2_def, resolventDiffNegRidge_def, zero_add,
        sub_zero, zero_smul, add_zero]; exact le_rfl),
    isBigOInProb_of_event_dom (G := fun _ ↦ Set.univ) (by simp) h0.2 ?_⟩
  filter_upwards [eventually_gt_atTop (max n₀ d₀)] with n hn ω _
  rw [estimatorSeq2_of_gt ω.1 (Wt n ω.2.1) _ ((le_max_left _ _).trans hn.le)
    ((le_max_right _ _).trans_lt hn),
    ridgeEstimatorSeq2_of_ge ω.1 (Wt n ω.2.1) _ 0 ((le_max_left _ _).trans hn.le)]
  simp

end NormalizedNoiseRates

/-! ### 4. Erratum 2 counterexample: unbounded signal norm in Sequence I -/

section Erratum2Counterexample

private lemma abs_entry_zero_le_opNorm_fin_one (M : Matrix (Fin 1) (Fin 1) ℝ) :
    |M 0 0| ≤ ‖clm M‖ := by
  let u := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hu : ‖u‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [u]
  have hMu : ‖clm M u‖ = |M 0 0| := by
    rw [EuclideanSpace.norm_eq]
    simp [u, clm, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Real.sqrt_sq_eq_abs]
  have h := ContinuousLinearMap.le_opNorm (clm M) u; rwa [hu, mul_one, hMu] at h

private lemma norm_sq_estimatorSeq1Noise_fin_one {d₀ d : ℕ}
    (X : Matrix (Fin 1) (Fin d₀) ℝ) (Z : Matrix (Fin 1) (Fin (d - d₀)) ℝ)
    (y : EuclideanSpace ℝ (Fin 1)) (hd : max d₀ 1 < d) :
    ‖estimatorSeq1Noise X Z y‖ ^ 2 =
      (y 0) ^ 2 * (Z * Zᵀ) 0 0 / ((X * Xᵀ) 0 0 + (Z * Zᵀ) 0 0) ^ 2 := by
  rw [norm_sq_estimatorSeq1Noise_eq X Z y hd, EuclideanSpace.inner_eq_star_dotProduct]
  set v : EuclideanSpace ℝ (Fin 1) := (X * Xᵀ + Z * Zᵀ)⁻¹.toEuclideanLin y
  have hv0 : v 0 = ((X * Xᵀ) 0 0 + (Z * Zᵀ) 0 0)⁻¹ * y 0 := by
    change ((X * Xᵀ + Z * Zᵀ)⁻¹ *ᵥ y.ofLp) 0 = _; simp [Matrix.mulVec, dotProduct, Matrix.add_apply]
  have hZv0 : ((Z * Zᵀ).toEuclideanLin v) 0 = (Z * Zᵀ) 0 0 * v 0 := by
    change ((Z * Zᵀ) *ᵥ v.ofLp) 0 = _; simp [Matrix.mulVec, dotProduct]
  simp only [dotProduct, Fin.sum_univ_one, star_trivial, hZv0, hv0]
  rw [div_eq_mul_inv, ← inv_pow]; ring

private lemma responseVec_single_fin_one {d₀ : ℕ} (hd0 : 0 < d₀) (c : ℝ)
    (X : Matrix (Fin 1) (Fin d₀) ℝ) (e : EuclideanSpace ℝ (Fin 1)) :
    responseVec X (c • EuclideanSpace.single (⟨0, hd0⟩ : Fin d₀) (1 : ℝ)) e 0 =
      c * X 0 ⟨0, hd0⟩ + e 0 := by
  rw [responseVec_apply]; congr 1
  have hdot : (X *ᵥ (c • EuclideanSpace.single (⟨0, hd0⟩ : Fin d₀) (1 : ℝ)).ofLp) 0 =
      ⟪WithLp.toLp 2 (X 0), c • EuclideanSpace.single (⟨0, hd0⟩ : Fin d₀) (1 : ℝ)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hdot, inner_smul_right, EuclideanSpace.inner_single_right]; simp

private lemma integrable_rowGram_fin_one (d₀ : ℕ) :
    Integrable (fun X : Matrix (Fin 1) (Fin d₀) ℝ ↦ (X * Xᵀ) 0 0)
      (TauCeti.Probability.stdGaussianMatrix 1 d₀) := by
  have hent (j : Fin d₀) : MemLp (fun X : Matrix (Fin 1) (Fin d₀) ℝ ↦ X 0 j) 2
      (TauCeti.Probability.stdGaussianMatrix 1 d₀) := by
    simpa [TauCeti.Probability.stdGaussianMatrix_def] using
      TauCeti.Probability.memLp_apply_matrixNormalMeasure (0 : Matrix (Fin 1) (Fin d₀) ℝ) 1 1 0 j 2
  rw [show (fun X : Matrix (Fin 1) (Fin d₀) ℝ ↦ (X * Xᵀ) 0 0) =
      fun X ↦ ∑ j : Fin d₀, (X 0 j) ^ 2 by funext X; simp [Matrix.mul_apply, sq]]
  exact integrable_finsetSum Finset.univ fun j _ ↦ (hent j).integrable_sq

private lemma measureReal_preimage_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {s : Set β} (hs : MeasurableSet s) : μ.real (f ⁻¹' s) = ν.real s := by
  rw [Measure.real, Measure.real, ← hf.map_eq, Measure.map_apply hf.measurable hs]

private lemma tendsto_div_two_div_self :
    Tendsto (fun d : ℕ ↦ ((d / 2 : ℕ) : ℝ) / (d : ℝ)) atTop (nhds (1 / 2 : ℝ)) := by
  have h2 : Tendsto (fun d : ℕ ↦ (2 * (d : ℝ))⁻¹) atTop (nhds 0) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).inv_tendsto_atTop
  have hlim : Tendsto (fun d : ℕ ↦ 1 / 2 - (2 * (d : ℝ))⁻¹) atTop (nhds (1 / 2 : ℝ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop 1] with d hd
  · have hdp : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hmod : (d : ℝ) = 2 * ((d / 2 : ℕ) : ℝ) + ((d % 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod d 2).symm
    have hle : ((d % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast show d % 2 ≤ 1 by omega
    rw [le_div_iff₀ hdp, sub_mul, show (2 * (d : ℝ))⁻¹ * (d : ℝ) = 1 / 2 by field_simp [hdp.ne']]
    linarith
  · have hle : 2 * ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.mul_div_le d 2
    rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]; linarith

private lemma erratum2_bad_probs_lt {d : ℕ} (hd8 : 8 ≤ d) {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hp₀_eq : p₀ = (gaussianReal 0 1).real {x : ℝ | 1 ≤ |x|})
    (hd_p : 256 / p₀ < (d : ℝ)) (hd0 : 0 < d / 2) :
    let P := trainMeasureSeq1 1 (d / 2) d 1; let K := 8 / p₀; let m := d - d / 2
    P.real {ω | 1 ≤ |ω.1 0 ⟨0, hd0⟩|} = p₀ ∧
    P.real {ω | K * (d : ℝ) ≤ (ω.1 * ω.1ᵀ) 0 0} < p₀ / 4 ∧
    P.real {ω | (m : ℝ) / 2 ≤ |(ω.2.1 * ω.2.1ᵀ) 0 0 - (m : ℝ)|} < p₀ / 4 ∧
    P.real {ω | (d : ℝ) ≤ |ω.2.2 0|} < p₀ / 4 := by
  intro P K m
  have hd8r : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd8
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hm_ge : (d : ℝ) / 2 ≤ (m : ℝ) := by
    have h2 : 2 * ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.mul_div_le d 2
    dsimp [m]; rw [Nat.cast_sub (Nat.div_le_self d 2)]; linarith
  have hdp_lt : ∀ {c : ℝ}, c ≤ 64 → c / (d : ℝ) < p₀ / 4 := fun {c} hc ↦ by
    rw [div_lt_div_iff₀ hd_pos zero_lt_four]; have := (div_lt_iff₀ hp₀).mp hd_p; nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hp₀_eq]
    exact measureReal_preimage_mp ((MeasureTheory.measurePreserving_eval
      (μ := fun _ : Fin 1 × Fin (d / 2) ↦ gaussianReal 0 1) (0, ⟨0, hd0⟩)).comp
      ((TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix 1 (d / 2)).comp
        (mp_seq1_X 1 (fun k ↦ k / 2) 1 d))) (s := {x : ℝ | 1 ≤ |x|})
      (measurableSet_le measurable_const continuous_abs.measurable)
  · have hK_pos : 0 < K := by positivity
    have hmk := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun X ↦ by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (integrable_rowGram_fin_one (d / 2)) (K * (d : ℝ))).trans_eq (by
        simpa using TauCeti.Probability.integral_mul_transpose_stdGaussianMatrix 1 (d / 2) 0 0)
    have hle : (TauCeti.Probability.stdGaussianMatrix 1 (d / 2)).real
        {X | K * (d : ℝ) ≤ (X * Xᵀ) 0 0} ≤ 1 / K :=
      ((le_div_iff₀' (mul_pos hK_pos hd_pos)).mpr hmk).trans (by
        have : ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.div_le_self d 2)
        rw [div_le_div_iff₀ (mul_pos hK_pos hd_pos) hK_pos]; nlinarith)
    exact (measureReal_preimage_mp (mp_seq1_X 1 (fun k ↦ k / 2) 1 d)
      (measurableSet_le measurable_const (continuous_apply 0 |>.comp (continuous_apply 0 |>.comp
        (continuous_id.matrix_mul continuous_id.matrix_transpose))).measurable)).symm ▸
      hle.trans_lt (by dsimp [K]; rw [one_div_div]; linarith)
  · have hsub : {Z : Matrix (Fin 1) (Fin m) ℝ | (m : ℝ) / 2 ≤ |(Z * Zᵀ) 0 0 - (m : ℝ)|} ⊆
        {Z | (m : ℝ) / 2 ≤ ‖clm (Z * Zᵀ - (m : ℝ) • 1)‖} := fun Z hZ ↦ by
      have h0 := abs_entry_zero_le_opNorm_fin_one (Z * Zᵀ - (m : ℝ) • 1)
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        at h0; exact hZ.trans h0
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have h32 : 8 * (1 : ℝ) ^ 2 * (m : ℝ) / ((m : ℝ) / 2) ^ 2 ≤ 64 / (d : ℝ) := by
      rw [show 8 * (1 : ℝ) ^ 2 * (m : ℝ) / ((m : ℝ) / 2) ^ 2 = 32 / (m : ℝ) by
        field_simp [hm_pos.ne']; ring, div_le_div_iff₀ hm_pos hd_pos]; linarith
    exact (measureReal_preimage_mp (mp_seq1_Z 1 (fun k ↦ k / 2) 1 d)
      (measurableSet_le measurable_const (continuous_abs.comp ((continuous_apply 0 |>.comp
        (continuous_apply 0 |>.comp (continuous_id.matrix_mul
          continuous_id.matrix_transpose))).sub continuous_const)).measurable)).symm ▸
      ((measureReal_mono hsub (measure_ne_top _ _)).trans
        (measureReal_opNorm_centered_rowGram_ge_le 1 m (half_pos hm_pos))).trans_lt
        (by simpa using h32.trans_lt (hdp_lt le_rfl))
  · have hmp : MeasurePreserving (Prod.snd ∘ Prod.snd) P (noiseVecMeasure 1 1) := by
      dsimp [P]; rw [trainMeasureSeq1_def]; exact measurePreserving_snd.comp measurePreserving_snd
    have hsub : {e : EuclideanSpace ℝ (Fin 1) | (d : ℝ) ≤ |e 0|} ⊆
        {e | (d : ℝ) ^ 2 ≤ ‖(1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin e‖ ^ 2} := fun e he ↦ by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_one, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_one] using pow_le_pow_left₀ hd_pos.le he 2
    have hmk := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      (integrable_norm_toEuclideanLin_sq_noiseVecMeasure 1 (1 : Matrix (Fin 1) (Fin 1) ℝ))
      ((d : ℝ) ^ 2)).trans_eq (by simpa using
        integral_norm_toEuclideanLin_sq_noiseVecMeasure 1 (1 : Matrix (Fin 1) (Fin 1) ℝ))
    exact (measureReal_preimage_mp hmp (measurableSet_le measurable_const
      (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)).measurable)).symm ▸
      (((measureReal_mono hsub (measure_ne_top _ _)).trans
        ((le_div_iff₀' (pow_pos hd_pos 2)).mpr hmk)).trans
        (show 1 / (d : ℝ) ^ 2 ≤ 1 / (d : ℝ) by
          rw [div_le_div_iff₀ (pow_pos hd_pos 2) hd_pos]; nlinarith)).trans_lt
        (hdp_lt (by norm_num))

/-- Counterexample to the unguarded Sequence I noise bound (`thrm_kobak`): with $n_0 = 1$,
$d_0(d) = \lfloor d / 2 \rfloor$, $\delta = 1/2$, $\sigma = 1$, and
$\boldsymbol{\beta}_0^{(d)} = d^3 \mathbf{e}_0$, $d_0(d) / d \to 1/2 \in [0, 1)$ holds while
$\|\hat{\boldsymbol{\beta}}^{(d)}_{-d_0}\| \ne O_p(d^{-1/2})$. -/
theorem erratum2_theorem_3_4_unbounded_beta0_counterexample :
    let d₀ : ℕ → ℕ := fun d ↦ d / 2
    let β₀ : ∀ d, EuclideanSpace ℝ (Fin (d₀ d)) := fun d ↦
      if h : 0 < d₀ d then (d : ℝ) ^ 3 • EuclideanSpace.single (⟨0, h⟩ : Fin (d₀ d)) (1 : ℝ)
      else 0
    (0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧
      Tendsto (fun d : ℕ ↦ (d₀ d : ℝ) / (d : ℝ)) atTop (nhds (1 / 2 : ℝ)) ∧
      Tendsto (fun d : ℕ ↦ ‖β₀ d‖) atTop atTop ∧
      ¬ IsBigOInProbabilityAt atTop (fun d ↦ trainMeasureSeq1 1 (d₀ d) d 1)
          (fun d ω ↦ ‖estimatorSeq1Noise ω.1 ω.2.1 (responseVec ω.1 (β₀ d) ω.2.2)‖)
          (fun d ↦ (d : ℝ) ^ (-(1 / 2 : ℝ))) := by
  intro d₀ β₀
  have hnorm_top : Tendsto (fun d : ℕ ↦ ‖β₀ d‖) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 2] with d hd
    have hd0 : 0 < d₀ d := Nat.div_pos hd zero_lt_two
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hs : ‖EuclideanSpace.single (⟨0, hd0⟩ : Fin (d₀ d)) (1 : ℝ)‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp
    simp only [β₀, hd0, ↓reduceDIte, norm_smul, hs, mul_one,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 3)]
    nlinarith [sq_nonneg ((d : ℝ) - 1)]
  refine ⟨by norm_num, tendsto_div_two_div_self, hnorm_top, fun hbig ↦ ?_⟩
  let P := fun d ↦ trainMeasureSeq1 1 (d₀ d) d 1
  let p₀ : ℝ := (gaussianReal 0 1).real {x : ℝ | 1 ≤ |x|}
  have hp₀ : 0 < p₀ := TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
    (l := (1 : EReal)) (r := (⊤ : EReal)) (EReal.coe_lt_top 1) fun x hx ↦ by
      rw [Set.mem_preimage, Set.mem_Ioo] at hx
      exact (by exact_mod_cast hx.1 : (1 : ℝ) < x).le.trans (le_abs_self x)
  let K : ℝ := 8 / p₀
  rcases (isBigOInProbabilityAt_iff.mp hbig) (p₀ / 4) (by positivity) with ⟨C, _, hCev⟩
  simp only [abs_norm] at hCev
  have hev := (eventually_ge_atTop 8).and ((tendsto_natCast_atTop_atTop.eventually_gt_atTop
    (256 / p₀)).and (tendsto_natCast_atTop_atTop.eventually_gt_atTop (16 * (K + 2) ^ 2 * C ^ 2)))
  obtain ⟨d, ⟨hd8, hd_p, hd_C⟩, hd_big⟩ := (hev.and hCev).exists
  have hd0 : 0 < d₀ d := Nat.div_pos (by omega) zero_lt_two
  have hd8r : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd8
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  let m := d - d₀ d
  have hm_ge : (d : ℝ) / 2 ≤ (m : ℝ) := by
    have h2 : 2 * (d₀ d : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.mul_div_le d 2
    dsimp [m]; rw [Nat.cast_sub (Nat.div_le_self d 2)]; linarith
  have hm_le : (m : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.sub_le d (d₀ d))
  let Ω := Matrix (Fin 1) (Fin (d₀ d)) ℝ × Matrix (Fin 1) (Fin m) ℝ × EuclideanSpace ℝ (Fin 1)
  let A : Set Ω := {ω | 1 ≤ |ω.1 0 ⟨0, hd0⟩|}
  let B₁ : Set Ω := {ω | K * (d : ℝ) ≤ (ω.1 * ω.1ᵀ) 0 0}
  let B₂ : Set Ω := {ω | (m : ℝ) / 2 ≤ |(ω.2.1 * ω.2.1ᵀ) 0 0 - (m : ℝ)|}
  let B₃ : Set Ω := {ω | (d : ℝ) ≤ |ω.2.2 0|}
  let G := A \ (B₁ ∪ (B₂ ∪ B₃))
  obtain ⟨hPA, hPB₁, hPB₂, hPB₃⟩ := erratum2_bad_probs_lt hd8 hp₀ rfl hd_p hd0
  have hPG : p₀ / 4 < (P d).real G := by
    have h1 := (measureReal_mono (fun ω hω ↦ if hb : ω ∈ B₁ ∪ (B₂ ∪ B₃) then Or.inr hb else
      Or.inl ⟨hω, hb⟩ : A ⊆ G ∪ (B₁ ∪ (B₂ ∪ B₃))) (measure_ne_top (P d) _)).trans
      (measureReal_union_le G (B₁ ∪ (B₂ ∪ B₃)))
    linarith [hPA, hPB₁, hPB₂, hPB₃, (measureReal_union_le (μ := P d) B₁ (B₂ ∪ B₃)).trans
      (add_le_add le_rfl (measureReal_union_le (μ := P d) B₂ B₃))]
  have hG_sub : G ⊆ {ω | C * |(d : ℝ) ^ (-(1 / 2 : ℝ))| <
      ‖estimatorSeq1Noise ω.1 ω.2.1 (responseVec ω.1 (β₀ d) ω.2.2)‖} := by
    rintro ⟨X, Z, e⟩ ⟨hA, hnotB⟩
    rw [Set.mem_union, Set.mem_union, not_or, not_or] at hnotB
    rcases hnotB with ⟨hB₁, hB₂, hB₃⟩
    simp only [A, B₁, B₂, B₃, Set.mem_ofPred_eq, not_le] at hA hB₁ hB₂ hB₃
    have hy0 : (d : ℝ) ^ 3 / 2 ≤ |responseVec X (β₀ d) e 0| := by
      rw [show β₀ d = (d : ℝ) ^ 3 • EuclideanSpace.single (⟨0, hd0⟩ : Fin (d₀ d)) (1 : ℝ) by
        simp only [β₀, hd0, ↓reduceDIte], responseVec_single_fin_one hd0]
      have htri := abs_sub_abs_le_abs_sub ((d : ℝ) ^ 3 * X 0 ⟨0, hd0⟩) (-e 0)
      rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_nonneg (by positivity)] at htri
      have hX0 := le_mul_of_one_le_right (by positivity : 0 ≤ (d : ℝ) ^ 3) hA
      nlinarith [show (4 : ℝ) ≤ (d : ℝ) ^ 2 by nlinarith]
    have hsX_nn : 0 ≤ (X * Xᵀ) 0 0 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsZ_gt : (d : ℝ) / 4 < (Z * Zᵀ) 0 0 := by linarith [(abs_lt.mp hB₂).1]
    have hden_pos : 0 < (X * Xᵀ) 0 0 + (Z * Zᵀ) 0 0 := by linarith
    have hden_le : (X * Xᵀ) 0 0 + (Z * Zᵀ) 0 0 ≤ (K + 2) * (d : ℝ) := by
      linarith [(abs_lt.mp hB₂).2]
    have hsq_lb : (d : ℝ) ^ 5 / (16 * (K + 2) ^ 2) ≤
        ‖estimatorSeq1Noise X Z (responseVec X (β₀ d) e)‖ ^ 2 := by
      rw [norm_sq_estimatorSeq1Noise_fin_one X Z _ (by dsimp [d₀]; omega)]
      have hnum := mul_le_mul ((pow_le_pow_left₀ (by positivity) hy0 2).trans_eq (sq_abs _))
        hsZ_gt.le (by positivity) (sq_nonneg _)
      have hK2 : K + 2 ≠ 0 := by positivity
      exact (show (d : ℝ) ^ 5 / (16 * (K + 2) ^ 2) = ((d : ℝ) ^ 3 / 2) ^ 2 * ((d : ℝ) / 4) /
          ((K + 2) * (d : ℝ)) ^ 2 by field_simp [hd_pos.ne', hK2]; ring).trans_le
        (div_le_div₀ (mul_nonneg (sq_nonneg _) ((div_nonneg hd_pos.le (by norm_num)).trans
          hsZ_gt.le)) hnum (pow_pos hden_pos 2) (pow_le_pow_left₀ hden_pos.le hden_le 2))
    have hr_sq : (C * |(d : ℝ) ^ (-(1 / 2 : ℝ))|) ^ 2 < (d : ℝ) ^ 5 / (16 * (K + 2) ^ 2) := by
      rw [mul_pow, sq_abs, rpow_neg_half_sq_nat hd_pos, ← div_eq_mul_inv,
        div_lt_div_iff₀ hd_pos (by positivity)]
      have h6 : (d : ℝ) ≤ (d : ℝ) ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith [mul_pos (by positivity : 0 < 16 * (K + 2) ^ 2) (sub_pos.mpr hd_C)]
    rw [Set.mem_ofPred_eq]; by_contra hnot_lt
    exact not_le_of_gt (hr_sq.trans_le hsq_lb)
      (pow_le_pow_left₀ (norm_nonneg _) (not_lt.mp hnot_lt) 2)
  exact absurd (hPG.trans_le ((measureReal_mono hG_sub (measure_ne_top _ _)).trans hd_big))
    (lt_irrefl _)

end Erratum2Counterexample

end Papers.arxiv_2408_07914

end
