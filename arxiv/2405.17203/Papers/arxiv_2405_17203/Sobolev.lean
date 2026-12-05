module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang, "Multivariate Mond-Pecaric
   Method with Applications to Hypercomplex Function Sobolev Embedding", arXiv:2405.17203,
   https://arxiv.org/abs/2405.17203. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2405_17203.Defs
public import Papers.arxiv_2405_17203.Ratio

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-!
# Hypercomplex Sobolev Inequalities and Embeddings for arXiv:2405.17203

Formalizes Section 5 ("Applications") of Shih-Yu Chang, *Multivariate Mond-Pecaric Method with
Applications to Hypercomplex Function Sobolev Embedding* (`arXiv:2405.17203v2`), establishing the
hypercomplex Sobolev inequalities and embeddings under standard Lean axioms:

## Main declarations

- `jointSpectrum_subset_pi_spectrum`: inclusion of `CStarAlgebra.jointSpectrum X` in the product
  `×_i spectrum ℝ (X i)`.
- `lemma_C_p_div_q`: Lemma `lma: C p/q` comparing `h(X)` with `h(X)^{p/q}` on the joint spectrum.
- `lemma_C_p_q`, `lemma_C_p_q_box`: Lemma `lma: C p q` dominating `|f|^p` by `|f'|^q` on product
  spectra and hyperrectangles.
- `sobolev_ineq_hypercomplex_uniform`, `sobolev_ineq_hypercomplex`: Theorem
  `thm: Sobolev Inequality for Hypercomplex Function` (with `C₁` uniform in `A`, `Φ`, `w`, while
  necessarily depending on `f`, `m_b`, `M_b`, `p`, `q`).
- `lebesgueSpaceLp`, `sobolevSpaceW1q`, `sobolevMeanSpaceW1q`: hypercomplex function spaces
  `L^p_Φ`, `W^{1,q}_Φ`, and `\bar{W}^{1,q}_Φ`.
- `sobolev_embedding_W1q_subset_Lp`, `sobolev_mean_operator_bound`,
  `sobolev_embedding_mean_W1q_subset_Lp`: Sobolev embeddings into `lebesgueSpaceLp`.
- `sobolev_ineq_hypercomplex_mean_uniform`, `sobolev_ineq_hypercomplex_mean`: Theorem
  `thm: Sobolev Inequality for Hypercomplex Function mean` via `ratio_pos`.
- `sobolev_nonvacuity_witness`: non-scalar witness on `EuclideanSpace ℂ (Fin 2)` verifying joint
  satisfiability of all Sobolev inequalities, spaces, and embeddings.

## Source correspondence

Formalizes Section 5 ("Applications") of
`MultivariateMP_Linear_v2.tex` (`arXiv:2405.17203v2`):
- `lma: C p/q`: `lemma_C_p_div_q`, `jointSpectrum_subset_pi_spectrum`.
- `lma: C p q`: `lemma_C_p_q`, `lemma_C_p_q_box`.
- `thm: Sobolev Inequality for Hypercomplex Function` and `W^{1,q}_Φ ⊂ L^p_Φ`:
  `sobolev_ineq_hypercomplex_uniform`, `sobolev_ineq_hypercomplex`, `lebesgueSpaceLp`,
  `sobolevSpaceW1q`, `sobolev_embedding_W1q_subset_Lp`.
- `thm: Sobolev Inequality for Hypercomplex Function mean` and `\bar{W}^{1,q}_Φ ⊂ L^p_Φ`:
  `sobolev_ineq_hypercomplex_mean_uniform`, `sobolev_ineq_hypercomplex_mean`,
  `sobolevMeanSpaceW1q`, `sobolev_mean_operator_bound`, `sobolev_embedding_mean_W1q_subset_Lp`.

Note: Includes pairwise commutativity (`hX_comm`, `hA_comm`, `hB_comm`), constants `C₁`, `C₂`,
`C₃` depending on `(f, m_b, M_b, p, q)` and uniform in `(A, Φ, w)`, and an amended auxiliary
exponent step in `sobolev_ineq_hypercomplex_mean_uniform` (see `README.md#formalization-notes` and
`Counterexamples.lean`).
-/

public section

namespace Papers.arxiv_2405_17203

section SpectralLemmas

private lemma sobolev_exponents {m : ℕ} (hm : 1 < m) {p q : ℝ} (hp1 : 1 < p)
    (hpm : p < (m : ℝ)) (hq : q = (m : ℝ) * p / ((m : ℝ) - p)) :
    0 < p ∧ 0 < q ∧ p < q ∧ 1 < q ∧
      1 / p ∈ Set.Icc (0 : ℝ) 1 ∧ 1 / q ∈ Set.Icc (0 : ℝ) 1 := by
  have hmp_pos : 0 < (m : ℝ) - p := sub_pos.mpr hpm
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hq_pos : 0 < q := by rw [hq]; positivity
  have hp_lt_q : p < q := by
    rw [hq, lt_div_iff₀ hmp_pos]
    nlinarith
  have hq_gt1 : 1 < q := hp1.trans hp_lt_q
  refine ⟨hp_pos, hq_pos, hp_lt_q, hq_gt1, ?_, ?_⟩
  · exact ⟨by positivity, div_le_one_of_le₀ hp1.le hp_pos.le⟩
  · exact ⟨by positivity, div_le_one_of_le₀ hq_gt1.le hq_pos.le⟩

/-- The joint spectrum of pairwise commuting self-adjoint elements `X : ι → A` is contained in
the Cartesian product `×_i spectrum ℝ (X i)`. -/
theorem jointSpectrum_subset_pi_spectrum {A ι : Type*} [CStarAlgebra A] {X : ι → A}
    (hX_sa : ∀ i, IsSelfAdjoint (X i)) :
    CStarAlgebra.jointSpectrum X ⊆ Set.pi Set.univ fun i ↦ spectrum ℝ (X i) := by
  let _ : IsClosed (CStarAlgebra.commSubalgebra X : Set A) :=
    CStarAlgebra.isClosed_commSubalgebra X
  rw [CStarAlgebra.jointSpectrum_def]
  rintro x ⟨φ, rfl⟩ i _
  have hmem_sub : φ ⟨X i, CStarAlgebra.mem_commSubalgebra X i⟩ ∈
      spectrum ℂ (⟨X i, CStarAlgebra.mem_commSubalgebra X i⟩ : CStarAlgebra.commSubalgebra X) :=
    AlgHom.apply_mem_spectrum φ _
  rw [StarSubalgebra.spectrum_eq (CStarAlgebra.commSubalgebra X)] at hmem_sub
  have hre : φ ⟨X i, CStarAlgebra.mem_commSubalgebra X i⟩ =
      ((φ ⟨X i, CStarAlgebra.mem_commSubalgebra X i⟩).re : ℂ) :=
    (hX_sa i).mem_spectrum_eq_re hmem_sub
  rw [CStarAlgebra.jointEval_apply, ← (hX_sa i).coe_mem_spectrum_complex, ← hre]
  exact hmem_sub

private lemma nontrivial_clm_of_nontrivial {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] : Nontrivial (H →L[ℂ] H) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨⟨1, 0, fun h10 ↦ hv ?_⟩⟩
  simpa using DFunLike.congr_fun h10 v

/-- For a continuous strictly positive multivariate function `h` on the Cartesian product of the
spectra of commuting self-adjoint operators `X₁, ..., Xₙ`, there exists `C₂ > 0` such that
`C₂ • jointCfc h X ≤ (jointCfc h X) ^ (p / q)` whenever `1 < m`, `1 < p < m`, and
`q = m * p / (m - p)`. -/
theorem lemma_C_p_div_q {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] {n m : ℕ} (hm : 1 < m) {p q : ℝ} (hp1 : 1 < p)
    (hpm : p < (m : ℝ)) (hq : q = (m : ℝ) * p / ((m : ℝ) - p))
    {X : Fin n → (H →L[ℂ] H)} (hX_sa : ∀ i, IsSelfAdjoint (X i))
    (hX_comm : ∀ i₁ i₂, Commute (X i₁) (X i₂)) {h : (Fin n → ℝ) → ℝ}
    (hh_cont : ContinuousOn h (Set.pi Set.univ fun i ↦ spectrum ℝ (X i)))
    (hh_pos : ∀ x ∈ Set.pi Set.univ fun i ↦ spectrum ℝ (X i), 0 < h x) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      C₂ • CStarAlgebra.jointCfc h X ≤ (CStarAlgebra.jointCfc h X) ^ (p / q) := by
  let _ : Nontrivial (H →L[ℂ] H) := nontrivial_clm_of_nontrivial
  obtain ⟨hp_pos, hq_pos, hp_lt_q, _, _, _⟩ := sobolev_exponents hm hp1 hpm hq
  let S : Set (Fin n → ℝ) := Set.pi Set.univ fun i ↦ spectrum ℝ (X i)
  have hS_cpct : IsCompact S :=
    isCompact_univ_pi fun i ↦ ContinuousFunctionalCalculus.isCompact_spectrum (X i)
  have hne_coord : ∀ i : Fin n, ∃ t : ℝ, t ∈ spectrum ℝ (X i) :=
    fun i ↦ ContinuousFunctionalCalculus.spectrum_nonempty (X i) (hX_sa i)
  choose x₀ hx₀ using hne_coord
  have hS_ne : S.Nonempty := ⟨x₀, fun i _ ↦ hx₀ i⟩
  have hexp_cont : ContinuousOn (fun x ↦ (h x) ^ ((p - q) / q)) S :=
    hh_cont.rpow_const fun x hx ↦ Or.inl (hh_pos x hx).ne'
  obtain ⟨xmin, hxmin_mem, hxmin_min⟩ := hS_cpct.exists_isMinOn hS_ne hexp_cont
  let μ : ℝ := (h xmin) ^ ((p - q) / q)
  have hμ_pos : 0 < μ := Real.rpow_pos_of_pos (hh_pos xmin hxmin_mem) _
  refine ⟨μ / 2, half_pos hμ_pos, ?_⟩
  have hsp : CStarAlgebra.jointSpectrum X ⊆ S := jointSpectrum_subset_pi_spectrum hX_sa
  have hh_sp_cont : ContinuousOn h (CStarAlgebra.jointSpectrum X) := hh_cont.mono hsp
  have hh_sp_pos : ∀ x ∈ CStarAlgebra.jointSpectrum X, 0 < h x := fun x hx ↦ hh_pos x (hsp hx)
  have hsmul_eq : (μ / 2) • CStarAlgebra.jointCfc h X =
      CStarAlgebra.jointCfc (fun x ↦ (μ / 2) * h x) X :=
    (CStarAlgebra.jointCfc_smul (μ / 2) hX_sa hX_comm hh_sp_cont).symm
  have hrpow_eq : (CStarAlgebra.jointCfc h X) ^ (p / q) =
      CStarAlgebra.jointCfc (fun x ↦ (h x) ^ (p / q)) X :=
    CStarAlgebra.rpow_jointCfc (p / q) hX_sa hX_comm hh_sp_cont hh_sp_pos
  rw [hsmul_eq, hrpow_eq]
  refine CStarAlgebra.jointCfc_mono hX_sa hX_comm (continuousOn_const.mul hh_sp_cont)
    (hh_sp_cont.rpow_const fun x hx ↦ Or.inl (hh_sp_pos x hx).ne') fun x hx ↦ ?_
  have hx_S : x ∈ S := hsp hx
  have hx_pos : 0 < h x := hh_pos x hx_S
  have hC2_le : μ / 2 ≤ (h x) ^ ((p - q) / q) :=
    (half_le_self hμ_pos.le).trans (hxmin_min hx_S)
  calc (μ / 2) * h x
      ≤ (h x) ^ ((p - q) / q) * h x := mul_le_mul_of_nonneg_right hC2_le hx_pos.le
    _ = (h x) ^ ((p - q) / q) * (h x) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = (h x) ^ ((p - q) / q + 1) := (Real.rpow_add hx_pos ((p - q) / q) 1).symm
    _ = (h x) ^ (p / q) := by
        congr 1
        field_simp [hq_pos.ne']
        ring

private lemma lemma_C_p_div_q_single_le {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {T : K →L[ℂ] K} (hT : 0 ≤ T) {R p q : ℝ}
    (hR : 0 < R) (hp : 0 < p) (hpq : p < q) (hTR : T ≤ R • (1 : K →L[ℂ] K)) :
    R ^ (p / q - 1) • T ≤ T ^ (p / q) := by
  have hq : 0 < q := hp.trans hpq
  have hpq_pos : 0 < p / q := div_pos hp hq
  have hpq_lt_one : p / q < 1 := (div_lt_one hq).mpr hpq
  have hT_sa : IsSelfAdjoint T := hT.isSelfAdjoint
  have hsmul_eq : R ^ (p / q - 1) • T = cfc (fun t : ℝ ↦ R ^ (p / q - 1) * t) T := by
    calc R ^ (p / q - 1) • T
        = R ^ (p / q - 1) • cfc (id : ℝ → ℝ) T := by rw [cfc_id ℝ T]
      _ = cfc (fun t : ℝ ↦ R ^ (p / q - 1) * t) T := by
          rw [← cfc_const_mul (R := ℝ) (R ^ (p / q - 1)) id T continuousOn_id]
          rfl
  rw [hsmul_eq, CFC.rpow_eq_cfc_real hT]
  have hf_cont : ContinuousOn (fun t : ℝ ↦ R ^ (p / q - 1) * t) (spectrum ℝ T) :=
    continuousOn_const.mul continuousOn_id
  have hg_cont : ContinuousOn (fun t : ℝ ↦ t ^ (p / q)) (spectrum ℝ T) :=
    (Real.continuous_rpow_const hpq_pos.le).continuousOn
  rw [cfc_le_iff (fun t ↦ R ^ (p / q - 1) * t) (fun t ↦ t ^ (p / q)) T hf_cont hg_cont hT_sa]
  intro t ht
  have ht_nn : 0 ≤ t := (StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) T hT_sa).mp hT t ht
  have ht_le_R : t ≤ R :=
    (ContinuousLinearMap.le_smul_one_iff_spectrum_subset_Iic hT_sa).mp hTR ht
  rcases eq_or_lt_of_le ht_nn with rfl | ht_pos
  · simp [Real.zero_rpow hpq_pos.ne']
  · have hpow_neg : t ^ (1 - p / q) ≤ R ^ (1 - p / q) :=
      Real.rpow_le_rpow ht_pos.le ht_le_R (by linarith)
    have hpow : R ^ (p / q - 1) ≤ t ^ (p / q - 1) := by
      rw [show p / q - 1 = -(1 - p / q) by ring, Real.rpow_neg hR.le, Real.rpow_neg ht_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos _) hpow_neg
    calc R ^ (p / q - 1) * t
        ≤ t ^ (p / q - 1) * t := mul_le_mul_of_nonneg_right hpow ht_pos.le
      _ = t ^ (p / q - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = t ^ (p / q - 1 + 1) := (Real.rpow_add ht_pos (p / q - 1) 1).symm
      _ = t ^ (p / q) := by ring_nf

private lemma rpow_ge_one_le_smul_of_le {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {S : K →L[ℂ] K} (hS : 0 ≤ S) {M r : ℝ}
    (hr : 1 ≤ r) (hSM : S ≤ M • (1 : K →L[ℂ] K)) :
    S ^ r ≤ M ^ (r - 1) • S := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hS_sa : IsSelfAdjoint S := hS.isSelfAdjoint
  have hsmul_eq : M ^ (r - 1) • S = cfc (fun t : ℝ ↦ M ^ (r - 1) * t) S := by
    calc M ^ (r - 1) • S
        = M ^ (r - 1) • cfc (id : ℝ → ℝ) S := by rw [cfc_id ℝ S]
      _ = cfc (fun t : ℝ ↦ M ^ (r - 1) * t) S := by
          rw [← cfc_const_mul (R := ℝ) (M ^ (r - 1)) id S continuousOn_id]
          rfl
  rw [CFC.rpow_eq_cfc_real hS, hsmul_eq]
  have hf_cont : ContinuousOn (fun t : ℝ ↦ t ^ r) (spectrum ℝ S) :=
    (Real.continuous_rpow_const hr_pos.le).continuousOn
  have hg_cont : ContinuousOn (fun t : ℝ ↦ M ^ (r - 1) * t) (spectrum ℝ S) :=
    continuousOn_const.mul continuousOn_id
  rw [cfc_le_iff (fun t ↦ t ^ r) (fun t ↦ M ^ (r - 1) * t) S hf_cont hg_cont hS_sa]
  intro t ht
  have ht_nn : 0 ≤ t := (StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) S hS_sa).mp hS t ht
  have ht_le_M : t ≤ M :=
    (ContinuousLinearMap.le_smul_one_iff_spectrum_subset_Iic hS_sa).mp hSM ht
  rcases eq_or_lt_of_le ht_nn with rfl | ht_pos
  · simp [Real.zero_rpow hr_pos.ne']
  · have hpow : t ^ (r - 1) ≤ M ^ (r - 1) :=
      Real.rpow_le_rpow ht_pos.le ht_le_M (sub_nonneg.mpr hr)
    calc t ^ r
        = t ^ (r - 1 + 1) := by ring_nf
      _ = t ^ (r - 1) * t ^ (1 : ℝ) := Real.rpow_add ht_pos (r - 1) 1
      _ = t ^ (r - 1) * t := by rw [Real.rpow_one]
      _ ≤ M ^ (r - 1) * t := mul_le_mul_of_nonneg_right hpow ht_pos.le

private lemma lemma_C_p_q_on_compact {n : ℕ} {S : Set (Fin n → ℝ)} (hS_cpct : IsCompact S)
    (hS_ne : S.Nonempty) {p q : ℝ} (hp_pos : 0 < p) (hq_pos : 0 < q)
    {f : (Fin n → ℝ) → ℝ} (hf_cont : ContinuousOn f S)
    (hgrad_lb : ∃ δ > 0, ∀ x ∈ S, δ ≤ gradNorm f x) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ lam ∈ S, |f lam| ^ p ≤ C₃ * (gradNorm f lam) ^ q := by
  obtain ⟨δ, hδ_pos, hδ_lb⟩ := hgrad_lb
  have hfp_cont : ContinuousOn (fun x ↦ |f x| ^ p) S :=
    (Real.continuous_rpow_const hp_pos.le).continuousOn.comp hf_cont.abs
      fun _ _ ↦ Set.mem_univ _
  obtain ⟨xmax, hxmax_mem, hxmax_max⟩ := hS_cpct.exists_isMaxOn hS_ne hfp_cont
  let M_f : ℝ := |f xmax| ^ p
  have hMf_nn : 0 ≤ M_f := Real.rpow_nonneg (abs_nonneg _) p
  have hδq_pos : 0 < δ ^ q := Real.rpow_pos_of_pos hδ_pos q
  refine ⟨(M_f + 1) / δ ^ q, div_pos (by linarith) hδq_pos, fun lam hlam ↦ ?_⟩
  have hnum : |f lam| ^ p ≤ M_f + 1 := (hxmax_max hlam).trans (by linarith)
  have hden : δ ^ q ≤ (gradNorm f lam) ^ q :=
    Real.rpow_le_rpow hδ_pos.le (hδ_lb lam hlam) hq_pos.le
  have hmul : (M_f + 1) / δ ^ q * δ ^ q ≤ (M_f + 1) / δ ^ q * (gradNorm f lam) ^ q :=
    mul_le_mul_of_nonneg_left hden (div_pos (by linarith) hδq_pos).le
  calc |f lam| ^ p
      ≤ M_f + 1 := hnum
    _ = (M_f + 1) / δ ^ q * δ ^ q := by field_simp [hδq_pos.ne']
    _ ≤ (M_f + 1) / δ ^ q * (gradNorm f lam) ^ q := hmul

/-- If `f` is continuous on the product spectrum `×_i spectrum ℝ (X i)` and `gradNorm f` is
uniformly bounded below by a positive scalar, then there exists `C₃ > 0` such that
`|f lam|^p ≤ C₃ * (gradNorm f lam)^q` for every `lam` in the product spectrum whenever `1 < m`,
`1 < p < m`, and `q = m * p / (m - p)`. -/
theorem lemma_C_p_q {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] {n m : ℕ} (hm : 1 < m) {p q : ℝ} (hp1 : 1 < p)
    (hpm : p < (m : ℝ)) (hq : q = (m : ℝ) * p / ((m : ℝ) - p))
    {X : Fin n → (H →L[ℂ] H)} (hX_sa : ∀ i, IsSelfAdjoint (X i))
    {f : (Fin n → ℝ) → ℝ} (hf_cont : ContinuousOn f (Set.pi Set.univ fun i ↦ spectrum ℝ (X i)))
    (hgrad_lb : ∃ δ > 0, ∀ x ∈ Set.pi Set.univ fun i ↦ spectrum ℝ (X i), δ ≤ gradNorm f x) :
    ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ lam ∈ Set.pi Set.univ fun i ↦ spectrum ℝ (X i),
        |f lam| ^ p ≤ C₃ * (gradNorm f lam) ^ q := by
  let _ : Nontrivial (H →L[ℂ] H) := nontrivial_clm_of_nontrivial
  obtain ⟨hp_pos, hq_pos, _, _, _, _⟩ := sobolev_exponents hm hp1 hpm hq
  let S : Set (Fin n → ℝ) := Set.pi Set.univ fun i ↦ spectrum ℝ (X i)
  have hS_cpct : IsCompact S :=
    isCompact_univ_pi fun i ↦ ContinuousFunctionalCalculus.isCompact_spectrum (X i)
  have hne_coord : ∀ i : Fin n, ∃ t : ℝ, t ∈ spectrum ℝ (X i) :=
    fun i ↦ ContinuousFunctionalCalculus.spectrum_nonempty (X i) (hX_sa i)
  choose x₀ hx₀ using hne_coord
  have hS_ne : S.Nonempty := ⟨x₀, fun i _ ↦ hx₀ i⟩
  exact lemma_C_p_q_on_compact hS_cpct hS_ne hp_pos hq_pos hf_cont hgrad_lb

/-- Box-domain gradient comparison: if `f` is continuous on `box m_b M_b` and `gradNorm f` is
uniformly bounded below by `δ > 0` on `box m_b M_b`, then there exists `C₃ > 0` such that
`|f lam|^p ≤ C₃ * (gradNorm f lam)^q` holds uniformly on `box m_b M_b` whenever `1 < m`,
`1 < p < m`, and `q = m * p / (m - p)`. -/
theorem lemma_C_p_q_box {n m : ℕ} (hm : 1 < m) {p q : ℝ} (hp1 : 1 < p)
    (hpm : p < (m : ℝ)) (hq : q = (m : ℝ) * p / ((m : ℝ) - p))
    {m_b M_b : Fin n → ℝ} (hmM : ∀ i, m_b i ≤ M_b i)
    {f : (Fin n → ℝ) → ℝ} (hf_cont : ContinuousOn f (box m_b M_b))
    (hgrad_lb : ∃ δ > 0, ∀ x ∈ box m_b M_b, δ ≤ gradNorm f x) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ lam ∈ box m_b M_b, |f lam| ^ p ≤ C₃ * (gradNorm f lam) ^ q := by
  obtain ⟨hp_pos, hq_pos, _, _, _, _⟩ := sobolev_exponents hm hp1 hpm hq
  exact lemma_C_p_q_on_compact (isCompact_box m_b M_b) (box_nonempty hmM)
    hp_pos hq_pos hf_cont hgrad_lb

end SpectralLemmas

section HypercomplexSobolev

private lemma real_smul_map_plm {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (Ψ : (E₁ →L[ℂ] E₁) →ₚ[ℂ] (E₂ →L[ℂ] E₂)) (r : ℝ) (X : E₁ →L[ℂ] E₁) :
    Ψ (r • X) = r • Ψ X := by
  rw [← Complex.coe_smul r X, map_smul, Complex.coe_smul]

private lemma weightedSum_cfcAbs_le {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {n : ℕ} {k : Fin n → ℕ}
    {A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H)} (hA_sa : ∀ i l, IsSelfAdjoint (A i l))
    (hA_comm : ∀ j : (i : Fin n) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂)))
    {m_b M_b : Fin n → ℝ} (hA_spec : ∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m_b i) (M_b i))
    {Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))} (hΦ : ∀ j, Φ j 1 = 1)
    {w : (i : Fin n) → Fin (k i) → ℝ} (hw : ∀ i, IsProbVec (w i))
    {f : (Fin n → ℝ) → ℝ} (hf_cont : ContinuousOn f (box m_b M_b))
    {p R : ℝ} (hp : 0 ≤ p) (hR_bd : ∀ x ∈ box m_b M_b, |f x| ^ p ≤ R) :
    ∑ j : (i : Fin n) → Fin (k i), prodWeight w j •
        Φ j ((CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i))) ^ p) ≤
      R • (1 : K →L[ℂ] K) := by
  have hterm : ∀ j : (i : Fin n) → Fin (k i),
      (CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i))) ^ p ≤ R • (1 : H →L[ℂ] H) := by
    intro j
    let a : Fin n → H →L[ℂ] H := fun i ↦ A i (j i)
    have ha_sa : ∀ i, IsSelfAdjoint (a i) := fun i ↦ hA_sa i (j i)
    have ha_comm : ∀ i₁ i₂, Commute (a i₁) (a i₂) := hA_comm j
    have hsp : CStarAlgebra.jointSpectrum a ⊆ box m_b M_b :=
      jointSpectrum_tuple_subset_box hA_sa hA_spec j
    have habs : CFC.abs (CStarAlgebra.jointCfc f a) =
        CStarAlgebra.jointCfc (fun x ↦ |f x|) a :=
      CStarAlgebra.cfcAbs_jointCfc ha_sa ha_comm (hf_cont.mono hsp)
    have hrpow : (CFC.abs (CStarAlgebra.jointCfc f a)) ^ p =
        CStarAlgebra.jointCfc (fun x ↦ |f x| ^ p) a := by
      rw [habs]
      exact CStarAlgebra.rpow_jointCfc_of_nonneg hp ha_sa ha_comm (hf_cont.abs.mono hsp)
        fun x _ ↦ abs_nonneg (f x)
    have hfp_cont : ContinuousOn (fun x ↦ |f x| ^ p) (CStarAlgebra.jointSpectrum a) :=
      ((Real.continuous_rpow_const hp).continuousOn.comp (hf_cont.abs.mono hsp)
        fun _ _ ↦ Set.mem_univ _).mono Set.Subset.rfl
    rw [hrpow]
    exact CStarAlgebra.jointCfc_le_smul_one ha_sa ha_comm hfp_cont fun x hx ↦ hR_bd x (hsp hx)
  calc ∑ j : (i : Fin n) → Fin (k i),
        prodWeight w j • Φ j ((CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i))) ^ p)
      ≤ ∑ j : (i : Fin n) → Fin (k i), prodWeight w j • (R • (1 : K →L[ℂ] K)) := by
        refine Finset.sum_le_sum fun j _ ↦ smul_le_smul_of_nonneg_left ?_
          (prodWeight_nonneg hw j)
        exact (Φ j).map_le_smul_one (hΦ j) (hterm j)
    _ = (∑ j, prodWeight w j) • (R • (1 : K →L[ℂ] K)) := Finset.sum_smul.symm
    _ = R • (1 : K →L[ℂ] K) := by rw [sum_prodWeight_eq_one hw, one_smul]

/-- Uniform hypercomplex Sobolev inequality: there exists `C₁ > 0` depending on `f`, `m_b`,
`M_b`, `p`, and `q` (and uniform across all admissible commuting self-adjoint operator arrays
`A`, normalized positive linear maps `Φ`, and probability weights `w`) bounding the weighted
`L^p` evaluation by `C₁` times the weighted `L^q` gradient evaluation. -/
theorem sobolev_ineq_hypercomplex_uniform {n m : ℕ} (hm : 1 < m) {p q : ℝ} (hp1 : 1 < p)
    (hpm : p < (m : ℝ)) (hq : q = (m : ℝ) * p / ((m : ℝ) - p))
    {m_b M_b : Fin n → ℝ} (hmM : ∀ i, m_b i < M_b i)
    {f : (Fin n → ℝ) → ℝ} (hf_cont : ContinuousOn f (box m_b M_b))
    (hf_deriv : ∀ i, ContinuousOn (partialDeriv f i) (box m_b M_b))
    (hgrad_lb : ∃ δ > 0, ∀ x ∈ box m_b M_b, δ ≤ gradNorm f x) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        {k : Fin n → ℕ} {A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H)},
        (∀ i l, IsSelfAdjoint (A i l)) →
        (∀ j : (i : Fin n) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂))) →
        (∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m_b i) (M_b i)) →
        ∀ {Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))},
        (∀ j, Φ j 1 = 1) →
        ∀ {w : (i : Fin n) → Fin (k i) → ℝ}, (∀ i, IsProbVec (w i)) →
        (∑ j, prodWeight w j •
            Φ j ((CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i))) ^ p)) ^ (1 / p) ≤
          C₁ • (∑ j, prodWeight w j •
            Φ j ((opAbsDeriv f fun i ↦ A i (j i)) ^ q)) ^ (1 / q) := by
  obtain ⟨hp_pos, hq_pos, hp_lt_q, _, hp_inv_Icc, hq_inv_Icc⟩ :=
    sobolev_exponents hm hp1 hpm hq
  obtain ⟨C₃, hC₃_pos, hC₃⟩ :=
    lemma_C_p_q_box hm hp1 hpm hq (fun i ↦ (hmM i).le) hf_cont hgrad_lb
  have hfp_cont : ContinuousOn (fun x ↦ |f x| ^ p) (box m_b M_b) :=
    (Real.continuous_rpow_const hp_pos.le).continuousOn.comp hf_cont.abs
      fun _ _ ↦ Set.mem_univ _
  let R : ℝ := max (boxMax (fun x ↦ |f x| ^ p) m_b M_b) 1
  have hR_ge1 : 1 ≤ R := le_max_right _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
  have hR_bd : ∀ x ∈ box m_b M_b, |f x| ^ p ≤ R :=
    fun x hx ↦ (le_boxMax hfp_cont hx).trans (le_max_left _ _)
  let R₁ : ℝ := R ^ (1 / p)
  have hR₁_pos : 0 < R₁ := Real.rpow_pos_of_pos hR_pos _
  let C₂ : ℝ := R₁ ^ (p / q - 1)
  have hC₂_pos : 0 < C₂ := Real.rpow_pos_of_pos hR₁_pos _
  let C₁ : ℝ := (C₃ ^ (1 / q)) / C₂
  have hC₁_pos : 0 < C₁ := div_pos (Real.rpow_pos_of_pos hC₃_pos _) hC₂_pos
  refine ⟨C₁, hC₁_pos, fun {H K} _ _ _ _ _ _ {k} {A} hA_sa hA_comm hA_spec {Φ} hΦ {w} hw ↦ ?_⟩
  let T_p : K →L[ℂ] K :=
    ∑ j, prodWeight w j • Φ j ((CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i))) ^ p)
  let T_q : K →L[ℂ] K :=
    ∑ j, prodWeight w j • Φ j ((opAbsDeriv f fun i ↦ A i (j i)) ^ q)
  have hTp_nn : 0 ≤ T_p := Finset.sum_nonneg fun j _ ↦
    smul_nonneg (prodWeight_nonneg hw j) ((Φ j).map_nonneg CFC.rpow_nonneg)
  have hTq_nn : 0 ≤ T_q := Finset.sum_nonneg fun j _ ↦
    smul_nonneg (prodWeight_nonneg hw j) ((Φ j).map_nonneg CFC.rpow_nonneg)
  have hTp_le_Tq : T_p ≤ C₃ • T_q := by
    have hterm_le : ∀ j : (i : Fin n) → Fin (k i),
        (CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i))) ^ p ≤
          C₃ • (opAbsDeriv f fun i ↦ A i (j i)) ^ q := by
      intro j
      let a : Fin n → H →L[ℂ] H := fun i ↦ A i (j i)
      have ha_sa : ∀ i, IsSelfAdjoint (a i) := fun i ↦ hA_sa i (j i)
      have ha_comm : ∀ i₁ i₂, Commute (a i₁) (a i₂) := hA_comm j
      have hsp : CStarAlgebra.jointSpectrum a ⊆ box m_b M_b :=
        jointSpectrum_tuple_subset_box hA_sa hA_spec j
      have habs : CFC.abs (CStarAlgebra.jointCfc f a) =
          CStarAlgebra.jointCfc (fun x ↦ |f x|) a :=
        CStarAlgebra.cfcAbs_jointCfc ha_sa ha_comm (hf_cont.mono hsp)
      have hfp : (CFC.abs (CStarAlgebra.jointCfc f a)) ^ p =
          CStarAlgebra.jointCfc (fun x ↦ |f x| ^ p) a := by
        rw [habs]
        exact CStarAlgebra.rpow_jointCfc_of_nonneg hp_pos.le ha_sa ha_comm (hf_cont.abs.mono hsp)
          fun x _ ↦ abs_nonneg (f x)
      have hderiv : opAbsDeriv f a = CStarAlgebra.jointCfc (gradNorm f) a :=
        opAbsDeriv_eq_jointCfc ha_sa ha_comm fun i ↦ (hf_deriv i).mono hsp
      have hgrad_cont : ContinuousOn (gradNorm f) (CStarAlgebra.jointSpectrum a) :=
        (continuousOn_gradNorm hf_deriv).mono hsp
      have hgq : (opAbsDeriv f a) ^ q =
          CStarAlgebra.jointCfc (fun x ↦ (gradNorm f x) ^ q) a := by
        rw [hderiv]
        exact CStarAlgebra.rpow_jointCfc_of_nonneg hq_pos.le ha_sa ha_comm hgrad_cont
          fun x _ ↦ gradNorm_nonneg f x
      have hgq_cont : ContinuousOn (fun x ↦ (gradNorm f x) ^ q) (CStarAlgebra.jointSpectrum a) :=
        (Real.continuous_rpow_const hq_pos.le).continuousOn.comp hgrad_cont
          fun _ _ ↦ Set.mem_univ _
      rw [hfp, hgq, ← CStarAlgebra.jointCfc_smul C₃ ha_sa ha_comm hgq_cont]
      exact CStarAlgebra.jointCfc_mono ha_sa ha_comm (hfp_cont.mono hsp)
        (continuousOn_const.mul hgq_cont) fun x hx ↦ hC₃ x (hsp hx)
    calc T_p
        ≤ ∑ j : (i : Fin n) → Fin (k i),
            prodWeight w j • (C₃ • Φ j ((opAbsDeriv f fun i ↦ A i (j i)) ^ q)) := by
          refine Finset.sum_le_sum fun j _ ↦ smul_le_smul_of_nonneg_left ?_
            (prodWeight_nonneg hw j)
          simpa only [real_smul_map_plm] using OrderHomClass.mono (Φ j) (hterm_le j)
      _ = C₃ • T_q := by
          simp_rw [smul_comm (prodWeight w _), ← Finset.smul_sum]
          rfl
  have hTp_le_R : T_p ≤ R • (1 : K →L[ℂ] K) :=
    weightedSum_cfcAbs_le hA_sa hA_comm hA_spec hΦ hw hf_cont hp_pos.le hR_bd
  have hpow_q : T_p ^ (1 / q) ≤ (C₃ ^ (1 / q)) • (T_q ^ (1 / q)) := by
    have hmono := CFC.rpow_le_rpow (A := K →L[ℂ] K) hq_inv_Icc hTp_le_Tq
    rwa [rpow_real_smul hC₃_pos.le hq_inv_Icc.1 hTq_nn] at hmono
  have hT1_le_R1 : T_p ^ (1 / p) ≤ R₁ • (1 : K →L[ℂ] K) := by
    have hmono := CFC.rpow_le_rpow (A := K →L[ℂ] K) hp_inv_Icc hTp_le_R
    rwa [rpow_real_smul hR_pos.le hp_inv_Icc.1 (zero_le_one : (0 : K →L[ℂ] K) ≤ 1),
      CFC.one_rpow] at hmono
  have hC2_le : C₂ • (T_p ^ (1 / p)) ≤ (T_p ^ (1 / p)) ^ (p / q) :=
    lemma_C_p_div_q_single_le CFC.rpow_nonneg hR₁_pos hp_pos hp_lt_q hT1_le_R1
  have hrpow_comp : (T_p ^ (1 / p)) ^ (p / q) = T_p ^ (1 / q) := by
    rw [CFC.rpow_rpow_of_exponent_nonneg T_p (1 / p) (p / q) hp_inv_Icc.1 (by positivity) hTp_nn]
    congr 1
    field_simp [hp_pos.ne']
  have hcomb : C₂ • (T_p ^ (1 / p)) ≤ (C₃ ^ (1 / q)) • (T_q ^ (1 / q)) :=
    hC2_le.trans (hrpow_comp ▸ hpow_q)
  have hscaled := smul_le_smul_of_nonneg_left hcomb (inv_pos.mpr hC₂_pos).le
  rw [smul_smul, inv_mul_cancel₀ hC₂_pos.ne', one_smul, smul_smul,
    show C₂⁻¹ * C₃ ^ (1 / q) = C₁ by simp only [C₁, div_eq_inv_mul]] at hscaled
  exact hscaled

/-- Hypercomplex Sobolev inequality for fixed commuting self-adjoint operator arrays `A`,
normalized positive linear maps `Φ`, and probability weights `w`, deduced from
`sobolev_ineq_hypercomplex_uniform`. -/
theorem sobolev_ineq_hypercomplex {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {n : ℕ} {k : Fin n → ℕ} {m : ℕ} (hm : 1 < m) {p q : ℝ} (hp1 : 1 < p)
    (hpm : p < (m : ℝ)) (hq : q = (m : ℝ) * p / ((m : ℝ) - p))
    {A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H)} (hA_sa : ∀ i l, IsSelfAdjoint (A i l))
    (hA_comm : ∀ j : (i : Fin n) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂)))
    {m_b M_b : Fin n → ℝ} (hmM : ∀ i, m_b i < M_b i)
    (hA_spec : ∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m_b i) (M_b i))
    {Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))} (hΦ : ∀ j, Φ j 1 = 1)
    {w : (i : Fin n) → Fin (k i) → ℝ} (hw : ∀ i, IsProbVec (w i))
    {f : (Fin n → ℝ) → ℝ} (hf_cont : ContinuousOn f (box m_b M_b))
    (hf_deriv : ∀ i, ContinuousOn (partialDeriv f i) (box m_b M_b))
    (hgrad_lb : ∃ δ > 0, ∀ x ∈ box m_b M_b, δ ≤ gradNorm f x) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      (∑ j, prodWeight w j •
          Φ j ((CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i))) ^ p)) ^ (1 / p) ≤
        C₁ • (∑ j, prodWeight w j •
          Φ j ((opAbsDeriv f fun i ↦ A i (j i)) ^ q)) ^ (1 / q) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    sobolev_ineq_hypercomplex_uniform hm hp1 hpm hq hmM hf_cont hf_deriv hgrad_lb
  exact ⟨C₁, hC₁_pos, hC₁ hA_sa hA_comm hA_spec hΦ hw⟩

end HypercomplexSobolev

section MeanSobolev

/-- Uniform mean-operator hypercomplex Sobolev inequality: there exists `C₄ > 0` depending on
`f`, `m_b`, `M_b`, `c`, `d`, `p`, and `q` (and uniform across all admissible operator arrays
`A`, normalized positive linear maps `Φ`, and probability weights `w` with commuting `avgOp A Φ w`)
bounding the weighted `L^p` evaluation by `C₄` times the operator gradient mean. -/
theorem sobolev_ineq_hypercomplex_mean_uniform {n m : ℕ} (hm : 1 < m) {p q : ℝ} (hp1 : 1 < p)
    (hpm : p < (m : ℝ)) (hq : q = (m : ℝ) * p / ((m : ℝ) - p))
    {m_b M_b : Fin n → ℝ} (hmM : ∀ i, m_b i < M_b i)
    {f : (Fin n → ℝ) → ℝ} (hf_cont : ContinuousOn f (box m_b M_b))
    (hf_deriv : ∀ i, ContinuousOn (partialDeriv f i) (box m_b M_b))
    {c : Fin n → ℝ} {d : ℝ} (hfc : ∀ x ∈ box m_b M_b, |f x| ^ p ≤ (∑ i, c i * x i) + d)
    (hgrad_pos : ∀ x ∈ box m_b M_b, 0 < (gradNorm f x) ^ q) :
    ∃ C₄ : ℝ, 0 < C₄ ∧
      ∀ {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        {k : Fin n → ℕ} {A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H)},
        (∀ i l, IsSelfAdjoint (A i l)) →
        (∀ j : (i : Fin n) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂))) →
        (∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m_b i) (M_b i)) →
        ∀ {Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))},
        (∀ j, Φ j 1 = 1) →
        ∀ {w : (i : Fin n) → Fin (k i) → ℝ}, (∀ i, IsProbVec (w i)) →
        (∀ i₁ i₂, Commute (avgOp A Φ w i₁) (avgOp A Φ w i₂)) →
        (∑ j, prodWeight w j •
            Φ j ((CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i))) ^ p)) ^ (1 / p) ≤
          C₄ • ((opAbsDeriv f (avgOp A Φ w) ^ q) ^ (1 / q)) := by
  obtain ⟨hp_pos, hq_pos, hp_lt_q, _, hp_inv_Icc, _⟩ := sobolev_exponents hm hp1 hpm hq
  have hfp_cont : ContinuousOn (fun x ↦ |f x| ^ p) (box m_b M_b) :=
    (Real.continuous_rpow_const hp_pos.le).continuousOn.comp hf_cont.abs
      fun _ _ ↦ Set.mem_univ _
  have hgrad_cont : ContinuousOn (gradNorm f) (box m_b M_b) := continuousOn_gradNorm hf_deriv
  have hgq_cont : ContinuousOn (fun x ↦ (gradNorm f x) ^ q) (box m_b M_b) :=
    (Real.continuous_rpow_const hq_pos.le).continuousOn.comp hgrad_cont
      fun _ _ ↦ Set.mem_univ _
  have hrat_cont : ContinuousOn
      (fun x ↦ ((∑ i, c i * x i) + d) / (gradNorm f x) ^ q) (box m_b M_b) :=
    ((continuousOn_linear_sum c (box m_b M_b)).add continuousOn_const).div hgq_cont
      fun x hx ↦ (hgrad_pos x hx).ne'
  obtain ⟨x₀, hx₀⟩ := box_nonempty (fun i ↦ (hmM i).le)
  have hlin_nn : 0 ≤ (∑ i, c i * x₀ i) + d :=
    (Real.rpow_nonneg (abs_nonneg (f x₀)) p).trans (hfc x₀ hx₀)
  have hK_nn : 0 ≤ boxMax (fun x ↦ ((∑ i, c i * x i) + d) / (gradNorm f x) ^ q) m_b M_b :=
    (div_nonneg hlin_nn (hgrad_pos x₀ hx₀).le).trans (le_boxMax hrat_cont hx₀)
  let K_max : ℝ := boxMax (fun x ↦ ((∑ i, c i * x i) + d) / (gradNorm f x) ^ q) m_b M_b
  have hK1_pos : 0 < K_max + 1 := by linarith
  let M_S : ℝ := boxMax (gradNorm f) m_b M_b + 1
  have hMS_ge1 : 1 ≤ M_S := by
    have hgn_nn : 0 ≤ boxMax (gradNorm f) m_b M_b :=
      (gradNorm_nonneg f x₀).trans (le_boxMax hgrad_cont hx₀)
    linarith
  have hMS_pos : 0 < M_S := zero_lt_one.trans_le hMS_ge1
  have hqp_gt1 : 1 < q / p := (one_lt_div hp_pos).mpr hp_lt_q
  let C₄ : ℝ := (K_max + 1) ^ (1 / p) * M_S ^ (q / p - 1)
  have hC₄_pos : 0 < C₄ :=
    mul_pos (Real.rpow_pos_of_pos hK1_pos _) (Real.rpow_pos_of_pos hMS_pos _)
  refine ⟨C₄, hC₄_pos,
    fun {H K} _ _ _ _ _ _ {k} {A} hA_sa hA_comm hA_spec {Φ} hΦ {w} hw hB_comm ↦ ?_⟩
  let B : Fin n → (K →L[ℂ] K) := avgOp A Φ w
  have hB_sa : ∀ i, IsSelfAdjoint (B i) := isSelfAdjoint_avgOp hA_sa Φ w
  have hsp_B : CStarAlgebra.jointSpectrum B ⊆ box m_b M_b :=
    jointSpectrum_avgOp_subset_box hA_sa hA_spec hΦ hw
  have hf_bounds : ∀ x ∈ box m_b M_b,
      (∑ i, (0 : Fin n → ℝ) i * x i) + 0 ≤ |f x| ^ p ∧ |f x| ^ p ≤ (∑ i, c i * x i) + d := by
    intro x hx
    refine ⟨?_, hfc x hx⟩
    simpa only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] using
      Real.rpow_nonneg (abs_nonneg (f x)) p
  have hrat := (ratio_pos hA_sa hA_comm hA_spec hΦ hw hfp_cont hgq_cont hf_bounds
    hB_comm hgrad_pos).1
  have havg_eq : avgEval (fun x ↦ |f x| ^ p) A Φ w =
      ∑ j, prodWeight w j • Φ j ((CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i))) ^ p) := by
    rw [avgEval_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    let a : Fin n → H →L[ℂ] H := fun i ↦ A i (j i)
    have ha_sa : ∀ i, IsSelfAdjoint (a i) := fun i ↦ hA_sa i (j i)
    have ha_comm : ∀ i₁ i₂, Commute (a i₁) (a i₂) := hA_comm j
    have hsp_j : CStarAlgebra.jointSpectrum a ⊆ box m_b M_b :=
      jointSpectrum_tuple_subset_box hA_sa hA_spec j
    have habs : CFC.abs (CStarAlgebra.jointCfc f a) =
        CStarAlgebra.jointCfc (fun x ↦ |f x|) a :=
      CStarAlgebra.cfcAbs_jointCfc ha_sa ha_comm (hf_cont.mono hsp_j)
    rw [habs]
    exact (CStarAlgebra.rpow_jointCfc_of_nonneg hp_pos.le ha_sa ha_comm
      (hf_cont.abs.mono hsp_j) fun x _ ↦ abs_nonneg (f x)).symm
  have hderiv_B : opAbsDeriv f B = CStarAlgebra.jointCfc (gradNorm f) B :=
    opAbsDeriv_eq_jointCfc hB_sa hB_comm fun i ↦ (hf_deriv i).mono hsp_B
  have hgq_B : CStarAlgebra.jointCfc (fun x ↦ (gradNorm f x) ^ q) B = (opAbsDeriv f B) ^ q := by
    rw [hderiv_B]
    exact (CStarAlgebra.rpow_jointCfc_of_nonneg hq_pos.le hB_sa hB_comm (hgrad_cont.mono hsp_B)
      fun x _ ↦ gradNorm_nonneg f x).symm
  rw [havg_eq, hgq_B] at hrat
  have hrat_K1 :
      ∑ j, prodWeight w j • Φ j ((CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i))) ^ p) ≤
        (K_max + 1) • ((opAbsDeriv f B) ^ q) :=
    hrat.trans (smul_le_smul_of_nonneg_right (by linarith) CFC.rpow_nonneg)
  have hpow_p :
      (∑ j, prodWeight w j •
          Φ j ((CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i))) ^ p)) ^ (1 / p) ≤
        ((K_max + 1) ^ (1 / p)) • (((opAbsDeriv f B) ^ q) ^ (1 / p)) := by
    have hmono := CFC.rpow_le_rpow (A := K →L[ℂ] K) hp_inv_Icc hrat_K1
    rwa [rpow_real_smul hK1_pos.le hp_inv_Icc.1 CFC.rpow_nonneg] at hmono
  let S : K →L[ℂ] K := ((opAbsDeriv f B) ^ q) ^ (1 / q)
  have hS_eq : S = opAbsDeriv f B := by
    dsimp [S]
    have hop_nn : 0 ≤ opAbsDeriv f B := by
      rw [hderiv_B]
      exact CStarAlgebra.jointCfc_nonneg fun x _ ↦ gradNorm_nonneg f x
    rw [CFC.rpow_rpow_of_exponent_nonneg (opAbsDeriv f B) q (1 / q) hq_pos.le
      (by positivity) hop_nn, mul_one_div_cancel hq_pos.ne', CFC.rpow_one _ hop_nn]
  have hS_le_MS : S ≤ M_S • (1 : K →L[ℂ] K) := by
    rw [hS_eq, hderiv_B]
    exact CStarAlgebra.jointCfc_le_smul_one hB_sa hB_comm (hgrad_cont.mono hsp_B)
      fun x hx ↦ (le_boxMax hgrad_cont (hsp_B hx)).trans (by linarith)
  have hS_rpow_eq : S ^ (q / p) = ((opAbsDeriv f B) ^ q) ^ (1 / p) := by
    dsimp [S]
    rw [CFC.rpow_rpow_of_exponent_nonneg ((opAbsDeriv f B) ^ q) (1 / q) (q / p)
      (by positivity) (by positivity) CFC.rpow_nonneg]
    congr 1
    field_simp [hq_pos.ne', hp_pos.ne']
  have hS_pow_le : ((opAbsDeriv f B) ^ q) ^ (1 / p) ≤ M_S ^ (q / p - 1) • S := by
    rw [← hS_rpow_eq]
    exact rpow_ge_one_le_smul_of_le CFC.rpow_nonneg hqp_gt1.le hS_le_MS
  have hscale := smul_le_smul_of_nonneg_left hS_pow_le (Real.rpow_nonneg hK1_pos.le (1 / p))
  rw [smul_smul] at hscale
  exact hpow_p.trans hscale

/-- Mean-operator hypercomplex Sobolev inequality for fixed commuting self-adjoint operator
arrays `A`, normalized positive linear maps `Φ`, and probability weights `w` with commuting
`avgOp A Φ w`, deduced from `sobolev_ineq_hypercomplex_mean_uniform`. -/
theorem sobolev_ineq_hypercomplex_mean {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {n : ℕ} {k : Fin n → ℕ} {m : ℕ} (hm : 1 < m) {p q : ℝ} (hp1 : 1 < p)
    (hpm : p < (m : ℝ)) (hq : q = (m : ℝ) * p / ((m : ℝ) - p))
    {A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H)} (hA_sa : ∀ i l, IsSelfAdjoint (A i l))
    (hA_comm : ∀ j : (i : Fin n) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂)))
    {m_b M_b : Fin n → ℝ} (hmM : ∀ i, m_b i < M_b i)
    (hA_spec : ∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m_b i) (M_b i))
    {Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))} (hΦ : ∀ j, Φ j 1 = 1)
    {w : (i : Fin n) → Fin (k i) → ℝ} (hw : ∀ i, IsProbVec (w i))
    (hB_comm : ∀ i₁ i₂, Commute (avgOp A Φ w i₁) (avgOp A Φ w i₂))
    {f : (Fin n → ℝ) → ℝ} (hf_cont : ContinuousOn f (box m_b M_b))
    (hf_deriv : ∀ i, ContinuousOn (partialDeriv f i) (box m_b M_b))
    {c : Fin n → ℝ} {d : ℝ} (hfc : ∀ x ∈ box m_b M_b, |f x| ^ p ≤ (∑ i, c i * x i) + d)
    (hgrad_pos : ∀ x ∈ box m_b M_b, 0 < (gradNorm f x) ^ q) :
    ∃ C₄ : ℝ, 0 < C₄ ∧
      (∑ j, prodWeight w j •
          Φ j ((CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i))) ^ p)) ^ (1 / p) ≤
        C₄ • ((opAbsDeriv f (avgOp A Φ w) ^ q) ^ (1 / q)) := by
  obtain ⟨C₄, hC₄_pos, hC₄⟩ :=
    sobolev_ineq_hypercomplex_mean_uniform hm hp1 hpm hq hmM hf_cont hf_deriv hfc hgrad_pos
  exact ⟨C₄, hC₄_pos, hC₄ hA_sa hA_comm hA_spec hΦ hw hB_comm⟩

end MeanSobolev

section FunctionSpaces

/-- Hypercomplex Lebesgue space `L^p_Φ(× [m_i, M_i])` of functions continuous on `box m_b M_b`
whose `p`-th-order weighted positive-map functional calculus operator is uniformly bounded across
all admissible commuting self-adjoint operator arrays. -/
def lebesgueSpaceLp (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {n : ℕ} {k : Fin n → ℕ}
    (Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)))
    (w : (i : Fin n) → Fin (k i) → ℝ) (m_b M_b : Fin n → ℝ) (p : ℝ) :
    Set ((Fin n → ℝ) → ℝ) :=
  {f | ContinuousOn f (box m_b M_b) ∧
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H),
        (∀ i l, IsSelfAdjoint (A i l)) →
        (∀ j : (i : Fin n) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂))) →
        (∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m_b i) (M_b i)) →
        let L : K →L[ℂ] K :=
          (∑ j, prodWeight w j •
            Φ j ((CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i))) ^ p)) ^ (1 / p)
        IsSelfAdjoint L ∧ 0 ≤ L ∧ L ≤ R • (1 : K →L[ℂ] K)}

/-- Definitional characterization of `lebesgueSpaceLp`. -/
theorem lebesgueSpaceLp_def (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {n : ℕ} {k : Fin n → ℕ}
    (Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)))
    (w : (i : Fin n) → Fin (k i) → ℝ) (m_b M_b : Fin n → ℝ) (p : ℝ) :
    lebesgueSpaceLp H K Φ w m_b M_b p =
      {f | ContinuousOn f (box m_b M_b) ∧
        ∃ R : ℝ, 0 ≤ R ∧
          ∀ A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H),
            (∀ i l, IsSelfAdjoint (A i l)) →
            (∀ j : (i : Fin n) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂))) →
            (∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m_b i) (M_b i)) →
            let L : K →L[ℂ] K :=
              (∑ j, prodWeight w j •
                Φ j ((CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i))) ^ p)) ^ (1 / p)
            IsSelfAdjoint L ∧ 0 ≤ L ∧ L ≤ R • (1 : K →L[ℂ] K)} := by
  rfl

/-- Membership characterization for `lebesgueSpaceLp`. -/
@[simp]
theorem mem_lebesgueSpaceLp_iff (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {n : ℕ} {k : Fin n → ℕ}
    (Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)))
    (w : (i : Fin n) → Fin (k i) → ℝ) (m_b M_b : Fin n → ℝ) (p : ℝ)
    (f : (Fin n → ℝ) → ℝ) :
    f ∈ lebesgueSpaceLp H K Φ w m_b M_b p ↔
      ContinuousOn f (box m_b M_b) ∧
        ∃ R : ℝ, 0 ≤ R ∧
          ∀ A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H),
            (∀ i l, IsSelfAdjoint (A i l)) →
            (∀ j : (i : Fin n) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂))) →
            (∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m_b i) (M_b i)) →
            IsSelfAdjoint ((∑ j, prodWeight w j •
              Φ j ((CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i))) ^ p)) ^ (1 / p)) ∧
            0 ≤ (∑ j, prodWeight w j •
              Φ j ((CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i))) ^ p)) ^ (1 / p) ∧
            (∑ j, prodWeight w j •
              Φ j ((CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i))) ^ p)) ^ (1 / p) ≤
              R • (1 : K →L[ℂ] K) := by
  exact Iff.rfl

/-- Hypercomplex Sobolev space `W^{1,q}_Φ(× [m_i, M_i])` of functions continuous with continuous
partial derivatives and uniformly positive gradient norm on `box m_b M_b` whose `q`-th-order
weighted positive-map operator gradient is uniformly bounded across admissible operator arrays. -/
def sobolevSpaceW1q (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {n : ℕ} {k : Fin n → ℕ}
    (Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)))
    (w : (i : Fin n) → Fin (k i) → ℝ) (m_b M_b : Fin n → ℝ) (q : ℝ) :
    Set ((Fin n → ℝ) → ℝ) :=
  {f | ContinuousOn f (box m_b M_b) ∧
    (∀ i, ContinuousOn (partialDeriv f i) (box m_b M_b)) ∧
    (∃ δ > 0, ∀ x ∈ box m_b M_b, δ ≤ gradNorm f x) ∧
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H),
        (∀ i l, IsSelfAdjoint (A i l)) →
        (∀ j : (i : Fin n) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂))) →
        (∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m_b i) (M_b i)) →
        let W : K →L[ℂ] K :=
          (∑ j, prodWeight w j • Φ j ((opAbsDeriv f fun i ↦ A i (j i)) ^ q)) ^ (1 / q)
        IsSelfAdjoint W ∧ 0 ≤ W ∧ W ≤ R • (1 : K →L[ℂ] K)}

/-- Definitional characterization of `sobolevSpaceW1q`. -/
theorem sobolevSpaceW1q_def (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {n : ℕ} {k : Fin n → ℕ}
    (Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)))
    (w : (i : Fin n) → Fin (k i) → ℝ) (m_b M_b : Fin n → ℝ) (q : ℝ) :
    sobolevSpaceW1q H K Φ w m_b M_b q =
      {f | ContinuousOn f (box m_b M_b) ∧
        (∀ i, ContinuousOn (partialDeriv f i) (box m_b M_b)) ∧
        (∃ δ > 0, ∀ x ∈ box m_b M_b, δ ≤ gradNorm f x) ∧
        ∃ R : ℝ, 0 ≤ R ∧
          ∀ A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H),
            (∀ i l, IsSelfAdjoint (A i l)) →
            (∀ j : (i : Fin n) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂))) →
            (∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m_b i) (M_b i)) →
            let W : K →L[ℂ] K :=
              (∑ j, prodWeight w j • Φ j ((opAbsDeriv f fun i ↦ A i (j i)) ^ q)) ^ (1 / q)
            IsSelfAdjoint W ∧ 0 ≤ W ∧ W ≤ R • (1 : K →L[ℂ] K)} := by
  rfl

/-- Membership characterization for `sobolevSpaceW1q`. -/
@[simp]
theorem mem_sobolevSpaceW1q_iff (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {n : ℕ} {k : Fin n → ℕ}
    (Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)))
    (w : (i : Fin n) → Fin (k i) → ℝ) (m_b M_b : Fin n → ℝ) (q : ℝ)
    (f : (Fin n → ℝ) → ℝ) :
    f ∈ sobolevSpaceW1q H K Φ w m_b M_b q ↔
      ContinuousOn f (box m_b M_b) ∧
        (∀ i, ContinuousOn (partialDeriv f i) (box m_b M_b)) ∧
        (∃ δ > 0, ∀ x ∈ box m_b M_b, δ ≤ gradNorm f x) ∧
        ∃ R : ℝ, 0 ≤ R ∧
          ∀ A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H),
            (∀ i l, IsSelfAdjoint (A i l)) →
            (∀ j : (i : Fin n) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂))) →
            (∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m_b i) (M_b i)) →
            IsSelfAdjoint
              ((∑ j, prodWeight w j • Φ j ((opAbsDeriv f fun i ↦ A i (j i)) ^ q)) ^ (1 / q)) ∧
            0 ≤
              (∑ j, prodWeight w j • Φ j ((opAbsDeriv f fun i ↦ A i (j i)) ^ q)) ^ (1 / q) ∧
            (∑ j, prodWeight w j • Φ j ((opAbsDeriv f fun i ↦ A i (j i)) ^ q)) ^ (1 / q) ≤
              R • (1 : K →L[ℂ] K) := by
  exact Iff.rfl

/-- Hypercomplex Sobolev embedding `W^{1,q}_Φ(× [m_i, M_i]) ⊆ L^p_Φ(× [m_i, M_i])`, proved
directly from `sobolev_ineq_hypercomplex_uniform`. -/
theorem sobolev_embedding_W1q_subset_Lp {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {n : ℕ} {k : Fin n → ℕ} {m : ℕ} (hm : 1 < m) {p q : ℝ} (hp1 : 1 < p)
    (hpm : p < (m : ℝ)) (hq : q = (m : ℝ) * p / ((m : ℝ) - p))
    {Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))} (hΦ : ∀ j, Φ j 1 = 1)
    {w : (i : Fin n) → Fin (k i) → ℝ} (hw : ∀ i, IsProbVec (w i))
    {m_b M_b : Fin n → ℝ} (hmM : ∀ i, m_b i < M_b i) :
    sobolevSpaceW1q H K Φ w m_b M_b q ⊆ lebesgueSpaceLp H K Φ w m_b M_b p := by
  intro f hf
  rcases (mem_sobolevSpaceW1q_iff H K Φ w m_b M_b q f).mp hf with
    ⟨hf_cont, hf_deriv, hgrad_lb, R, hR_nn, hW_bd⟩
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    sobolev_ineq_hypercomplex_uniform hm hp1 hpm hq hmM hf_cont hf_deriv hgrad_lb
  refine (mem_lebesgueSpaceLp_iff H K Φ w m_b M_b p f).mpr
    ⟨hf_cont, C₁ * R, mul_nonneg hC₁_pos.le hR_nn, fun A hA_sa hA_comm hA_spec ↦ ?_⟩
  let L : K →L[ℂ] K :=
    (∑ j, prodWeight w j •
      Φ j ((CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i))) ^ p)) ^ (1 / p)
  let W : K →L[ℂ] K :=
    (∑ j, prodWeight w j • Φ j ((opAbsDeriv f fun i ↦ A i (j i)) ^ q)) ^ (1 / q)
  have hL_nn : 0 ≤ L := CFC.rpow_nonneg
  have hL_sa : IsSelfAdjoint L := hL_nn.isSelfAdjoint
  have hLW : L ≤ C₁ • W := hC₁ hA_sa hA_comm hA_spec hΦ hw
  have hWR : W ≤ R • (1 : K →L[ℂ] K) := (hW_bd A hA_sa hA_comm hA_spec).2.2
  have hLR : L ≤ (C₁ * R) • (1 : K →L[ℂ] K) := by
    calc L ≤ C₁ • W := hLW
      _ ≤ C₁ • (R • (1 : K →L[ℂ] K)) := smul_le_smul_of_nonneg_left hWR hC₁_pos.le
      _ = (C₁ * R) • (1 : K →L[ℂ] K) := smul_smul C₁ R _
  exact ⟨hL_sa, hL_nn, hLR⟩

/-- Mean-operator hypercomplex Sobolev space `\bar{W}^{1,q}_Φ(× [m_i, M_i])` of functions
satisfying linear dominance `|f|^p ≤ ∑ c_i x_i + d`, strict gradient positivity `|f'|^q > 0`, and
uniform operator-mean gradient bounds across admissible arrays with commuting `avgOp A Φ w`. -/
def sobolevMeanSpaceW1q (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {n : ℕ} {k : Fin n → ℕ}
    (Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)))
    (w : (i : Fin n) → Fin (k i) → ℝ) (m_b M_b : Fin n → ℝ) (p q : ℝ) :
    Set ((Fin n → ℝ) → ℝ) :=
  {f | ContinuousOn f (box m_b M_b) ∧
    (∀ i, ContinuousOn (partialDeriv f i) (box m_b M_b)) ∧
    (∀ x ∈ box m_b M_b, 0 < (gradNorm f x) ^ q) ∧
    (∃ (c : Fin n → ℝ) (d : ℝ), ∀ x ∈ box m_b M_b, |f x| ^ p ≤ (∑ i, c i * x i) + d) ∧
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H),
        (∀ i l, IsSelfAdjoint (A i l)) →
        (∀ j : (i : Fin n) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂))) →
        (∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m_b i) (M_b i)) →
        (∀ i₁ i₂, Commute (avgOp A Φ w i₁) (avgOp A Φ w i₂)) →
        let Wbar : K →L[ℂ] K := (opAbsDeriv f (avgOp A Φ w) ^ q) ^ (1 / q)
        IsSelfAdjoint Wbar ∧ 0 ≤ Wbar ∧ Wbar ≤ R • (1 : K →L[ℂ] K)}

/-- Definitional characterization of `sobolevMeanSpaceW1q`. -/
theorem sobolevMeanSpaceW1q_def (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {n : ℕ} {k : Fin n → ℕ}
    (Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)))
    (w : (i : Fin n) → Fin (k i) → ℝ) (m_b M_b : Fin n → ℝ) (p q : ℝ) :
    sobolevMeanSpaceW1q H K Φ w m_b M_b p q =
      {f | ContinuousOn f (box m_b M_b) ∧
        (∀ i, ContinuousOn (partialDeriv f i) (box m_b M_b)) ∧
        (∀ x ∈ box m_b M_b, 0 < (gradNorm f x) ^ q) ∧
        (∃ (c : Fin n → ℝ) (d : ℝ), ∀ x ∈ box m_b M_b, |f x| ^ p ≤ (∑ i, c i * x i) + d) ∧
        ∃ R : ℝ, 0 ≤ R ∧
          ∀ A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H),
            (∀ i l, IsSelfAdjoint (A i l)) →
            (∀ j : (i : Fin n) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂))) →
            (∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m_b i) (M_b i)) →
            (∀ i₁ i₂, Commute (avgOp A Φ w i₁) (avgOp A Φ w i₂)) →
            let Wbar : K →L[ℂ] K := (opAbsDeriv f (avgOp A Φ w) ^ q) ^ (1 / q)
            IsSelfAdjoint Wbar ∧ 0 ≤ Wbar ∧ Wbar ≤ R • (1 : K →L[ℂ] K)} := by
  rfl

/-- Membership characterization for `sobolevMeanSpaceW1q`. -/
@[simp]
theorem mem_sobolevMeanSpaceW1q_iff (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {n : ℕ} {k : Fin n → ℕ}
    (Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)))
    (w : (i : Fin n) → Fin (k i) → ℝ) (m_b M_b : Fin n → ℝ) (p q : ℝ)
    (f : (Fin n → ℝ) → ℝ) :
    f ∈ sobolevMeanSpaceW1q H K Φ w m_b M_b p q ↔
      ContinuousOn f (box m_b M_b) ∧
        (∀ i, ContinuousOn (partialDeriv f i) (box m_b M_b)) ∧
        (∀ x ∈ box m_b M_b, 0 < (gradNorm f x) ^ q) ∧
        (∃ (c : Fin n → ℝ) (d : ℝ), ∀ x ∈ box m_b M_b, |f x| ^ p ≤ (∑ i, c i * x i) + d) ∧
        ∃ R : ℝ, 0 ≤ R ∧
          ∀ A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H),
            (∀ i l, IsSelfAdjoint (A i l)) →
            (∀ j : (i : Fin n) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂))) →
            (∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m_b i) (M_b i)) →
            (∀ i₁ i₂, Commute (avgOp A Φ w i₁) (avgOp A Φ w i₂)) →
            IsSelfAdjoint ((opAbsDeriv f (avgOp A Φ w) ^ q) ^ (1 / q)) ∧
            0 ≤ (opAbsDeriv f (avgOp A Φ w) ^ q) ^ (1 / q) ∧
            (opAbsDeriv f (avgOp A Φ w) ^ q) ^ (1 / q) ≤ R • (1 : K →L[ℂ] K) := by
  exact Iff.rfl

/-- Uniform `L^p_Φ` operator bound on commuting-mean operator arrays for any member of
`sobolevMeanSpaceW1q`, proved directly via `sobolev_ineq_hypercomplex_mean_uniform`. -/
theorem sobolev_mean_operator_bound {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {n : ℕ} {k : Fin n → ℕ} {m : ℕ} (hm : 1 < m) {p q : ℝ} (hp1 : 1 < p)
    (hpm : p < (m : ℝ)) (hq : q = (m : ℝ) * p / ((m : ℝ) - p))
    {Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))} (hΦ : ∀ j, Φ j 1 = 1)
    {w : (i : Fin n) → Fin (k i) → ℝ} (hw : ∀ i, IsProbVec (w i))
    {m_b M_b : Fin n → ℝ} (hmM : ∀ i, m_b i < M_b i) {f : (Fin n → ℝ) → ℝ}
    (hf : f ∈ sobolevMeanSpaceW1q H K Φ w m_b M_b p q) :
    ∃ R' : ℝ, 0 ≤ R' ∧
      ∀ A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H),
        (∀ i l, IsSelfAdjoint (A i l)) →
        (∀ j : (i : Fin n) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂))) →
        (∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m_b i) (M_b i)) →
        (∀ i₁ i₂, Commute (avgOp A Φ w i₁) (avgOp A Φ w i₂)) →
        let L : K →L[ℂ] K :=
          (∑ j, prodWeight w j •
            Φ j ((CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i))) ^ p)) ^ (1 / p)
        IsSelfAdjoint L ∧ 0 ≤ L ∧ L ≤ R' • (1 : K →L[ℂ] K) := by
  rcases (mem_sobolevMeanSpaceW1q_iff H K Φ w m_b M_b p q f).mp hf with
    ⟨hf_cont, hf_deriv, hgrad_pos, ⟨c, d, hfc⟩, R, hR_nn, hWbar_bd⟩
  obtain ⟨C₄, hC₄_pos, hC₄⟩ :=
    sobolev_ineq_hypercomplex_mean_uniform hm hp1 hpm hq hmM hf_cont hf_deriv hfc hgrad_pos
  refine ⟨C₄ * R, mul_nonneg hC₄_pos.le hR_nn,
    fun A hA_sa hA_comm hA_spec hB_comm ↦ ?_⟩
  let L : K →L[ℂ] K :=
    (∑ j, prodWeight w j •
      Φ j ((CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i))) ^ p)) ^ (1 / p)
  have hL_nn : 0 ≤ L := CFC.rpow_nonneg
  have hL_sa : IsSelfAdjoint L := hL_nn.isSelfAdjoint
  have hLWbar : L ≤ C₄ • ((opAbsDeriv f (avgOp A Φ w) ^ q) ^ (1 / q)) :=
    hC₄ hA_sa hA_comm hA_spec hΦ hw hB_comm
  have hWbarR :
      (opAbsDeriv f (avgOp A Φ w) ^ q) ^ (1 / q) ≤ R • (1 : K →L[ℂ] K) :=
    (hWbar_bd A hA_sa hA_comm hA_spec hB_comm).2.2
  have hLR : L ≤ (C₄ * R) • (1 : K →L[ℂ] K) := by
    calc L ≤ C₄ • ((opAbsDeriv f (avgOp A Φ w) ^ q) ^ (1 / q)) := hLWbar
      _ ≤ C₄ • (R • (1 : K →L[ℂ] K)) := smul_le_smul_of_nonneg_left hWbarR hC₄_pos.le
      _ = (C₄ * R) • (1 : K →L[ℂ] K) := smul_smul C₄ R _
  exact ⟨hL_sa, hL_nn, hLR⟩

/-- Hypercomplex Sobolev embedding in terms of operator means:
`\bar{W}^{1,q}_Φ(× [m_i, M_i]) ⊆ L^p_Φ(× [m_i, M_i])`. -/
theorem sobolev_embedding_mean_W1q_subset_Lp {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {n : ℕ} {k : Fin n → ℕ} {p q : ℝ} (hp1 : 1 < p)
    {Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))} (hΦ : ∀ j, Φ j 1 = 1)
    {w : (i : Fin n) → Fin (k i) → ℝ} (hw : ∀ i, IsProbVec (w i))
    {m_b M_b : Fin n → ℝ} (hmM : ∀ i, m_b i < M_b i) :
    sobolevMeanSpaceW1q H K Φ w m_b M_b p q ⊆ lebesgueSpaceLp H K Φ w m_b M_b p := by
  intro f hf
  rcases (mem_sobolevMeanSpaceW1q_iff H K Φ w m_b M_b p q f).mp hf with ⟨hf_cont, _⟩
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hp_inv_Icc : 1 / p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ hp1.le hp_pos.le⟩
  have hfp_cont : ContinuousOn (fun x ↦ |f x| ^ p) (box m_b M_b) :=
    (Real.continuous_rpow_const hp_pos.le).continuousOn.comp hf_cont.abs
      fun _ _ ↦ Set.mem_univ _
  obtain ⟨x₀, hx₀⟩ := box_nonempty (fun i ↦ (hmM i).le)
  let R_p : ℝ := boxMax (fun x ↦ |f x| ^ p) m_b M_b
  have hRp_nn : 0 ≤ R_p :=
    (Real.rpow_nonneg (abs_nonneg (f x₀)) p).trans (le_boxMax hfp_cont hx₀)
  refine (mem_lebesgueSpaceLp_iff H K Φ w m_b M_b p f).mpr
    ⟨hf_cont, R_p ^ (1 / p), Real.rpow_nonneg hRp_nn _, fun A hA_sa hA_comm hA_spec ↦ ?_⟩
  let L : K →L[ℂ] K :=
    (∑ j, prodWeight w j •
      Φ j ((CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i))) ^ p)) ^ (1 / p)
  have hL_nn : 0 ≤ L := CFC.rpow_nonneg
  have hL_sa : IsSelfAdjoint L := hL_nn.isSelfAdjoint
  have hsum_le :
      ∑ j, prodWeight w j • Φ j ((CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i))) ^ p) ≤
        R_p • (1 : K →L[ℂ] K) :=
    weightedSum_cfcAbs_le hA_sa hA_comm hA_spec hΦ hw hf_cont hp_pos.le
      fun x hx ↦ le_boxMax hfp_cont hx
  have hL_le : L ≤ R_p ^ (1 / p) • (1 : K →L[ℂ] K) := by
    have hmono := CFC.rpow_le_rpow (A := K →L[ℂ] K) hp_inv_Icc hsum_le
    rwa [rpow_real_smul hRp_nn hp_inv_Icc.1 (zero_le_one : (0 : K →L[ℂ] K) ≤ 1),
      CFC.one_rpow] at hmono
  exact ⟨hL_sa, hL_nn, hL_le⟩

end FunctionSpaces

section NonVacuityWitness

private noncomputable def sobDiagCLM (d₀ d₁ : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![(d₀ : ℂ) * x 0, (d₁ : ℂ) * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }

@[simp]
private lemma sobDiagCLM_apply (d₀ d₁ : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    sobDiagCLM d₀ d₁ x = WithLp.toLp 2 ![(d₀ : ℂ) * x 0, (d₁ : ℂ) * x 1] := rfl

private lemma isSelfAdjoint_sobDiagCLM (d₀ d₁ : ℝ) : IsSelfAdjoint (sobDiagCLM d₀ d₁) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, sobDiagCLM_apply, PiLp.inner_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

private lemma commute_sobDiagCLM (a₀ a₁ b₀ b₁ : ℝ) :
    Commute (sobDiagCLM a₀ a₁) (sobDiagCLM b₀ b₁) := by
  rw [Commute, SemiconjBy]
  ext x i
  fin_cases i <;> simp [ContinuousLinearMap.mul_def, mul_left_comm]

private lemma re_mul_conj_sob (d : ℝ) (z : ℂ) :
    RCLike.re (z * ((d : ℂ) * starRingEnd ℂ z)) = d * Complex.normSq z := by
  rw [mul_left_comm, Complex.mul_conj, ← Complex.ofReal_mul, RCLike.re_eq_complex_re,
    Complex.ofReal_re]

private lemma sobDiagCLM_nonneg {d₀ d₁ : ℝ} (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) :
    0 ≤ sobDiagCLM d₀ d₁ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨isSelfAdjoint_sobDiagCLM d₀ d₁, fun x ↦ ?_⟩
  simp only [ContinuousLinearMap.reApplyInnerSelf_apply, sobDiagCLM_apply, PiLp.inner_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, map_mul,
    Complex.conj_ofReal, map_add, re_mul_conj_sob]
  exact add_nonneg (mul_nonneg hd₀ (Complex.normSq_nonneg _))
    (mul_nonneg hd₁ (Complex.normSq_nonneg _))

private lemma sobDiagCLM_spectrum_subset {d₀ d₁ m M : ℝ} (hm₀ : m ≤ d₀) (hm₁ : m ≤ d₁)
    (hM₀ : d₀ ≤ M) (hM₁ : d₁ ≤ M) :
    spectrum ℝ (sobDiagCLM d₀ d₁) ⊆ Set.Icc m M := by
  rw [← ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_spectrum_subset_Icc
    (isSelfAdjoint_sobDiagCLM d₀ d₁) m M]
  constructor
  · rw [ContinuousLinearMap.le_def, ← ContinuousLinearMap.nonneg_iff_isPositive]
    have heq : sobDiagCLM d₀ d₁ - m • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) =
        sobDiagCLM (d₀ - m) (d₁ - m) := by
      ext x i
      fin_cases i <;> simp [smul_apply] <;> ring
    rw [heq]
    exact sobDiagCLM_nonneg (sub_nonneg.mpr hm₀) (sub_nonneg.mpr hm₁)
  · rw [ContinuousLinearMap.le_def, ← ContinuousLinearMap.nonneg_iff_isPositive]
    have heq : M • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) - sobDiagCLM d₀ d₁ =
        sobDiagCLM (M - d₀) (M - d₁) := by
      ext x i
      fin_cases i <;> simp [smul_apply] <;> ring
    rw [heq]
    exact sobDiagCLM_nonneg (sub_nonneg.mpr hM₀) (sub_nonneg.mpr hM₁)

private lemma sobDiagCLM_ne_smul_one {d₀ d₁ : ℝ} (hd : d₀ ≠ d₁) (r : ℝ) :
    sobDiagCLM d₀ d₁ ≠ r • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  intro heq
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0)
    (DFunLike.congr_fun heq (WithLp.toLp 2 ![1, 0]))
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1)
    (DFunLike.congr_fun heq (WithLp.toLp 2 ![0, 1]))
  simp only [sobDiagCLM_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_apply, one_apply_eq_self] at h0 h1
  have hr0 : d₀ = r := by
    have := congrArg Complex.re h0
    simpa [Complex.real_smul] using this
  have hr1 : d₁ = r := by
    have := congrArg Complex.re h1
    simpa [Complex.real_smul] using this
  exact hd (hr0.trans hr1.symm)

private def sobPiFinTwoEquiv : ((i : Fin 2) → Fin 2) ≃ Fin 2 × Fin 2 where
  toFun j := (j 0, j 1)
  invFun p := ![p.1, p.2]
  left_inv j := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

private lemma sob_sum_pi_fin_two {M : Type*} [AddCommMonoid M] (g : ((i : Fin 2) → Fin 2) → M) :
    ∑ j : (i : Fin 2) → Fin 2, g j =
      g ![0, 0] + g ![0, 1] + (g ![1, 0] + g ![1, 1]) := by
  calc ∑ j : (i : Fin 2) → Fin 2, g j
      = ∑ p : Fin 2 × Fin 2, g ![p.1, p.2] :=
          Fintype.sum_equiv sobPiFinTwoEquiv g (fun p ↦ g ![p.1, p.2]) fun j ↦
            congrArg g (by ext i; fin_cases i <;> rfl)
    _ = g ![0, 0] + g ![0, 1] + (g ![1, 0] + g ![1, 1]) := by
          rw [← Finset.univ_product_univ, Finset.sum_product]
          simp only [Fin.sum_univ_two]

private noncomputable def sobWitnessA : (i : Fin 2) → Fin 2 →
    (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  ![![sobDiagCLM 1 2, sobDiagCLM (3 / 2) 2], ![sobDiagCLM 1 (3 / 2), sobDiagCLM (3 / 2) (3 / 2)]]

private noncomputable def sobWitnessΦ : ((i : Fin 2) → Fin 2) →
    ((EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →ₚ[ℂ]
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :=
  fun _ ↦ PositiveLinearMap.id ℂ _

private noncomputable def sobWitnessW : Fin 2 → Fin 2 → ℝ := ![![2⁻¹, 2⁻¹], ![3⁻¹, 2 / 3]]

private def sobWitnessM : Fin 2 → ℝ := ![1, 1]

private def sobWitnessU : Fin 2 → ℝ := ![2, 2]

private def sobWitnessF : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + 1

private lemma sobWitnessF_partialDeriv (i : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv sobWitnessF i x = if i = 0 then 1 else 0 := by
  rw [partialDeriv_apply]
  have hf : HasFDerivAt sobWitnessF
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).hasFDerivAt.add_const 1
  rw [hf.fderiv]
  fin_cases i <;> simp

private lemma sobWitnessF_gradNorm (x : Fin 2 → ℝ) : gradNorm sobWitnessF x = 1 := by
  rw [gradNorm_apply, Fin.sum_univ_two, sobWitnessF_partialDeriv 0 x,
    sobWitnessF_partialDeriv 1 x]
  norm_num

/-- Concrete non-scalar non-vacuity witness on `EuclideanSpace ℂ (Fin 2)` verifying joint
satisfiability of `sobolev_ineq_hypercomplex`, `sobolev_ineq_hypercomplex_mean`, and membership in
`sobolevSpaceW1q`, `sobolevMeanSpaceW1q`, and `lebesgueSpaceLp` with `m = 3`, `p = 2`, `q = 6`,
`box ![1, 1] ![2, 2]`, and `f(x) = x 0 + 1`. -/
theorem sobolev_nonvacuity_witness :
    let H := EuclideanSpace ℂ (Fin 2)
    ∃ (m : ℕ) (p q : ℝ)
      (A : (i : Fin 2) → Fin 2 → (H →L[ℂ] H))
      (m_b M_b : Fin 2 → ℝ)
      (Φ : ((i : Fin 2) → Fin 2) → ((H →L[ℂ] H) →ₚ[ℂ] (H →L[ℂ] H)))
      (w : (i : Fin 2) → Fin 2 → ℝ)
      (f : (Fin 2 → ℝ) → ℝ)
      (c : Fin 2 → ℝ) (d : ℝ),
      1 < m ∧ 1 < p ∧ p < (m : ℝ) ∧ q = (m : ℝ) * p / ((m : ℝ) - p) ∧ q = 6 ∧
      (∀ i l, IsSelfAdjoint (A i l)) ∧
      (∀ j : (i : Fin 2) → Fin 2, ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂))) ∧
      (∀ i, m_b i < M_b i) ∧
      (∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m_b i) (M_b i)) ∧
      (∀ j, Φ j 1 = 1) ∧
      (∀ i, IsProbVec (w i)) ∧
      (∀ i₁ i₂, Commute (avgOp A Φ w i₁) (avgOp A Φ w i₂)) ∧
      ContinuousOn f (box m_b M_b) ∧
      (∀ i, ContinuousOn (partialDeriv f i) (box m_b M_b)) ∧
      (∃ δ > 0, ∀ x ∈ box m_b M_b, δ ≤ gradNorm f x) ∧
      (∀ x ∈ box m_b M_b, |f x| ^ p ≤ (∑ i, c i * x i) + d) ∧
      (∀ x ∈ box m_b M_b, 0 < (gradNorm f x) ^ q) ∧
      (∃ C₁ : ℝ, 0 < C₁ ∧
        (∑ j, prodWeight w j •
          Φ j ((CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i))) ^ p)) ^ (1 / p) ≤
        C₁ • (∑ j, prodWeight w j •
          Φ j ((opAbsDeriv f fun i ↦ A i (j i)) ^ q)) ^ (1 / q)) ∧
      (∃ C₄ : ℝ, 0 < C₄ ∧
        (∑ j, prodWeight w j •
          Φ j ((CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i))) ^ p)) ^ (1 / p) ≤
        C₄ • ((opAbsDeriv f (avgOp A Φ w) ^ q) ^ (1 / q))) ∧
      f ∈ sobolevSpaceW1q H H Φ w m_b M_b q ∧
      f ∈ sobolevMeanSpaceW1q H H Φ w m_b M_b p q ∧
      f ∈ lebesgueSpaceLp H H Φ w m_b M_b p ∧
      (∀ r : ℝ, A 0 0 ≠ r • (1 : H →L[ℂ] H)) ∧
      (∀ r : ℝ, avgOp A Φ w 0 ≠ r • (1 : H →L[ℂ] H)) := by
  intro H
  let m : ℕ := 3
  let p : ℝ := 2
  let q : ℝ := (m : ℝ) * p / ((m : ℝ) - p)
  let c : Fin 2 → ℝ := ![0, 0]
  let d : ℝ := 9
  have hm : 1 < m := by norm_num [m]
  have hp1 : 1 < p := by norm_num [p]
  have hpm : p < (m : ℝ) := by norm_num [p, m]
  have hq : q = (m : ℝ) * p / ((m : ℝ) - p) := rfl
  have hq_val : q = 6 := by norm_num [q, m, p]
  have hA_diag : ∀ i l, ∃ d₀ d₁ : ℝ, sobWitnessA i l = sobDiagCLM d₀ d₁ := by
    intro i l
    fin_cases i <;> fin_cases l <;> exact ⟨_, _, rfl⟩
  have hA_sa : ∀ i l, IsSelfAdjoint (sobWitnessA i l) := by
    intro i l
    obtain ⟨d₀, d₁, h⟩ := hA_diag i l
    rw [h]
    exact isSelfAdjoint_sobDiagCLM d₀ d₁
  have hA_comm : ∀ j : (i : Fin 2) → Fin 2, ∀ i₁ i₂,
      Commute (sobWitnessA i₁ (j i₁)) (sobWitnessA i₂ (j i₂)) := by
    intro j i₁ i₂
    obtain ⟨a₀, a₁, ha⟩ := hA_diag i₁ (j i₁)
    obtain ⟨b₀, b₁, hb⟩ := hA_diag i₂ (j i₂)
    rw [ha, hb]
    exact commute_sobDiagCLM a₀ a₁ b₀ b₁
  have hmM : ∀ i, sobWitnessM i < sobWitnessU i := by
    intro i
    fin_cases i <;> norm_num [sobWitnessM, sobWitnessU]
  have hA_spec : ∀ i l,
      spectrum ℝ (sobWitnessA i l) ⊆ Set.Icc (sobWitnessM i) (sobWitnessU i) := by
    intro i l
    fin_cases i <;> fin_cases l <;>
      exact sobDiagCLM_spectrum_subset (by norm_num [sobWitnessM]) (by norm_num [sobWitnessM])
        (by norm_num [sobWitnessU]) (by norm_num [sobWitnessU])
  have hΦ : ∀ j : (i : Fin 2) → Fin 2, sobWitnessΦ j 1 = 1 := fun _ ↦ rfl
  have hw : ∀ i, IsProbVec (sobWitnessW i) := by
    intro i
    rw [isProbVec_iff]
    fin_cases i
    · refine ⟨fun l ↦ by fin_cases l <;> norm_num [sobWitnessW], ?_⟩
      simp [sobWitnessW]
      norm_num
    · refine ⟨fun l ↦ by fin_cases l <;> norm_num [sobWitnessW], ?_⟩
      simp [sobWitnessW]
      norm_num
  have havg0 : avgOp sobWitnessA sobWitnessΦ sobWitnessW 0 = sobDiagCLM (5 / 4) 2 := by
    ext x j
    rw [avgOp_apply, sob_sum_pi_fin_two]
    simp only [prodWeight_apply, Fin.prod_univ_two, sobWitnessW, sobWitnessΦ,
      PositiveLinearMap.id_apply, add_apply, smul_apply]
    fin_cases j <;> simp [sobWitnessA] <;> ring
  have havg1 : avgOp sobWitnessA sobWitnessΦ sobWitnessW 1 = sobDiagCLM (4 / 3) (3 / 2) := by
    ext x j
    rw [avgOp_apply, sob_sum_pi_fin_two]
    simp only [prodWeight_apply, Fin.prod_univ_two, sobWitnessW, sobWitnessΦ,
      PositiveLinearMap.id_apply, add_apply, smul_apply]
    fin_cases j <;> simp [sobWitnessA] <;> ring
  have havg_diag : ∀ i, ∃ d₀ d₁ : ℝ, avgOp sobWitnessA sobWitnessΦ sobWitnessW i =
      sobDiagCLM d₀ d₁ := by
    intro i
    fin_cases i
    · exact ⟨5 / 4, 2, havg0⟩
    · exact ⟨4 / 3, 3 / 2, havg1⟩
  have hB_comm : ∀ i₁ i₂,
      Commute (avgOp sobWitnessA sobWitnessΦ sobWitnessW i₁)
        (avgOp sobWitnessA sobWitnessΦ sobWitnessW i₂) := by
    intro i₁ i₂
    obtain ⟨a₀, a₁, ha⟩ := havg_diag i₁
    obtain ⟨b₀, b₁, hb⟩ := havg_diag i₂
    rw [ha, hb]
    exact commute_sobDiagCLM a₀ a₁ b₀ b₁
  have hf_cont : ContinuousOn sobWitnessF (box sobWitnessM sobWitnessU) :=
    (continuous_apply 0).continuousOn.add continuousOn_const
  have hpd_eq : ∀ i, partialDeriv sobWitnessF i = fun _ ↦ if i = 0 then (1 : ℝ) else 0 :=
    fun i ↦ funext (sobWitnessF_partialDeriv i)
  have hf_deriv : ∀ i,
      ContinuousOn (partialDeriv sobWitnessF i) (box sobWitnessM sobWitnessU) := by
    intro i
    rw [hpd_eq i]
    exact continuousOn_const
  have hgrad_lb : ∃ δ > 0, ∀ x ∈ box sobWitnessM sobWitnessU, δ ≤ gradNorm sobWitnessF x :=
    ⟨1, zero_lt_one, fun x _ ↦ (sobWitnessF_gradNorm x).ge⟩
  have hfc : ∀ x ∈ box sobWitnessM sobWitnessU,
      |sobWitnessF x| ^ p ≤ (∑ i, c i * x i) + d := by
    intro x hx
    rw [mem_box_iff] at hx
    have hx0 := hx 0
    simp only [sobWitnessM, sobWitnessU, Matrix.cons_val_zero] at hx0
    have hsum0 : (∑ i : Fin 2, c i * x i) + d = 9 := by
      simp [Fin.sum_univ_two, c, d]
    rw [hsum0]
    have hfx_pos : 0 ≤ sobWitnessF x := by simp only [sobWitnessF]; linarith
    have hp2 : |sobWitnessF x| ^ p = (sobWitnessF x) ^ 2 := by
      rw [abs_of_nonneg hfx_pos]
      dsimp [p]
      norm_cast
    rw [hp2]
    simp only [sobWitnessF]
    nlinarith [hx0.1, hx0.2]
  have hgrad_pos : ∀ x ∈ box sobWitnessM sobWitnessU, 0 < (gradNorm sobWitnessF x) ^ q := by
    intro x _
    rw [sobWitnessF_gradNorm, Real.one_rpow]
    exact zero_lt_one
  have hineq1 := sobolev_ineq_hypercomplex hm hp1 hpm hq hA_sa hA_comm hmM hA_spec hΦ hw
    hf_cont hf_deriv hgrad_lb
  have hineq2 := sobolev_ineq_hypercomplex_mean hm hp1 hpm hq hA_sa hA_comm hmM hA_spec hΦ hw
    hB_comm hf_cont hf_deriv hfc hgrad_pos
  have hop_one : ∀ a : Fin 2 → (H →L[ℂ] H),
      (∀ i, IsSelfAdjoint (a i)) → (∀ i₁ i₂, Commute (a i₁) (a i₂)) →
      opAbsDeriv sobWitnessF a = 1 := by
    intro a ha_sa ha_comm
    rw [opAbsDeriv_eq_jointCfc ha_sa ha_comm fun i ↦ (by rw [hpd_eq i]; exact continuousOn_const)]
    calc CStarAlgebra.jointCfc (gradNorm sobWitnessF) a
        = CStarAlgebra.jointCfc (1 : (Fin 2 → ℝ) → ℝ) a :=
          CStarAlgebra.jointCfc_congr fun x _ ↦ sobWitnessF_gradNorm x
      _ = 1 := CStarAlgebra.jointCfc_one ha_sa ha_comm
  have hf_W1q : sobWitnessF ∈
      sobolevSpaceW1q H H sobWitnessΦ sobWitnessW sobWitnessM sobWitnessU q := by
    refine (mem_sobolevSpaceW1q_iff H H sobWitnessΦ sobWitnessW sobWitnessM sobWitnessU q
      sobWitnessF).mpr ⟨hf_cont, hf_deriv, hgrad_lb, 1, zero_le_one,
      fun A hA_sa' hA_comm' _ ↦ ?_⟩
    have hW_eq : (∑ j, prodWeight sobWitnessW j •
        sobWitnessΦ j ((opAbsDeriv sobWitnessF fun i ↦ A i (j i)) ^ q)) ^ (1 / q) = 1 := by
      have hterm : ∀ j : (i : Fin 2) → Fin 2,
          sobWitnessΦ j ((opAbsDeriv sobWitnessF fun i ↦ A i (j i)) ^ q) = 1 := by
        intro j
        rw [hop_one (fun i ↦ A i (j i)) (fun i ↦ hA_sa' i (j i)) (hA_comm' j),
          CFC.one_rpow, hΦ j]
      simp_rw [hterm, ← Finset.sum_smul, sum_prodWeight_eq_one hw, one_smul, CFC.one_rpow]
    rw [hW_eq, one_smul]
    exact ⟨IsSelfAdjoint.one _, zero_le_one, le_rfl⟩
  have hf_Wbar1q : sobWitnessF ∈
      sobolevMeanSpaceW1q H H sobWitnessΦ sobWitnessW sobWitnessM sobWitnessU p q := by
    refine (mem_sobolevMeanSpaceW1q_iff H H sobWitnessΦ sobWitnessW sobWitnessM sobWitnessU p q
      sobWitnessF).mpr ⟨hf_cont, hf_deriv, hgrad_pos, ⟨c, d, hfc⟩, 1, zero_le_one,
      fun A hA_sa' _ _ hB_comm' ↦ ?_⟩
    have hWbar_eq :
        (opAbsDeriv sobWitnessF (avgOp A sobWitnessΦ sobWitnessW) ^ q) ^ (1 / q) = 1 := by
      rw [hop_one (avgOp A sobWitnessΦ sobWitnessW) (isSelfAdjoint_avgOp hA_sa' _ _) hB_comm',
        CFC.one_rpow, CFC.one_rpow]
    rw [hWbar_eq, one_smul]
    exact ⟨IsSelfAdjoint.one _, zero_le_one, le_rfl⟩
  have hf_Lp : sobWitnessF ∈
      lebesgueSpaceLp H H sobWitnessΦ sobWitnessW sobWitnessM sobWitnessU p :=
    sobolev_embedding_W1q_subset_Lp hm hp1 hpm hq hΦ hw hmM hf_W1q
  have hA00_nonscalar : ∀ r : ℝ, sobWitnessA 0 0 ≠ r • (1 : H →L[ℂ] H) := by
    simpa [sobWitnessA] using sobDiagCLM_ne_smul_one (by norm_num : (1 : ℝ) ≠ 2)
  have havg0_nonscalar : ∀ r : ℝ,
      avgOp sobWitnessA sobWitnessΦ sobWitnessW 0 ≠ r • (1 : H →L[ℂ] H) := by
    intro r
    rw [havg0]
    exact sobDiagCLM_ne_smul_one (by norm_num : (5 / 4 : ℝ) ≠ 2) r
  exact ⟨m, p, q, sobWitnessA, sobWitnessM, sobWitnessU, sobWitnessΦ, sobWitnessW, sobWitnessF,
    c, d, hm, hp1, hpm, hq, hq_val, hA_sa, hA_comm, hmM, hA_spec, hΦ, hw, hB_comm, hf_cont,
    hf_deriv, hgrad_lb, hfc, hgrad_pos, hineq1, hineq2, hf_W1q, hf_Wbar1q, hf_Lp, hA00_nonscalar,
    havg0_nonscalar⟩

end NonVacuityWitness

end Papers.arxiv_2405_17203
