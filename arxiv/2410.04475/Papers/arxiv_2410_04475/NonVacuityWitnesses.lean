module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziao Qin, Haifan Yin, "Partial
   reciprocity-based precoding matrix prediction in FDD massive MIMO with mobility",
   arXiv:2410.04475 (v1), https://arxiv.org/abs/2410.04475v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04475.ComplexityAnalysis
public import Papers.arxiv_2410_04475.Counterexamples
public import Papers.arxiv_2410_04475.GramPrediction
public import Papers.arxiv_2410_04475.PronyInterpolation
public import Papers.arxiv_2410_04475.WidebandPrediction

/-!
# Intended-Domain Non-Vacuity Witnesses

Constructs explicit non-degenerate intended-domain witnesses on `twoDimDftBasis 2 2` satisfying the
standing hypotheses of the main theorems in `arXiv:2410.04475v1` under standard Lean axioms:
`nondegChannel`, `nondegDftAmp`, `intended_domain_hasPartialReciprocity`,
`intended_domain_isInterpolatedSubframe`, `intended_domain_joint_witness`,
`intended_domain_prony_and_se_witness`, `intended_domain_prony_interpolatedSubframe_witness`, and
`intended_domain_egvpPrcgm_witness`.
-/

public section

namespace Papers.arxiv_2410_04475

open Matrix MeasureTheory
open scoped InnerProductSpace Matrix ComplexConjugate ComplexOrder

private lemma dft22_orthonormal (a b : Fin 2 × Fin 2) : ⟪twoDimDftBasis 2 2 a,
    twoDimDftBasis 2 2 b⟫_ℂ = if a = b then 1 else 0 :=
  orthonormal_iff_ite.mp (twoDimDftBasis 2 2).orthonormal a b

private lemma dirac_unit_integral (f : Unit → ℝ) : ∫ ω, f ω ∂(Measure.dirac ()) = f () := by
  rw [show f = fun _ : Unit ↦ f () from funext fun () ↦ rfl, MeasureTheory.integral_const,
    smul_eq_mul, Measure.real_def, Measure.dirac_apply_of_mem (Set.mem_univ ())]; simp

private lemma unitPhaseAlign_dft22_00 : unitPhaseAlign (twoDimDftBasis 2 2 (0, 0))
    (twoDimDftBasis 2 2 (0, 0)) = twoDimDftBasis 2 2 (0, 0) := by
  rw [unitPhaseAlign_def, phaseShift_apply, dft22_orthonormal (0, 0) (0, 0)]; simp

/-- Non-degenerate `N_r = 2` channel matrix on `twoDimDftBasis 2 2` with distinct simple positive
eigenvalues `χ₀ = 25` and `χ₁ = 100`. -/
noncomputable def nondegChannel (j : Fin 2) : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  if j = 0 then (3 : ℂ) • twoDimDftBasis 2 2 (0, 0) - (8 : ℂ) • twoDimDftBasis 2 2 (1, 0)
  else (4 : ℂ) • twoDimDftBasis 2 2 (0, 0) + (6 : ℂ) • twoDimDftBasis 2 2 (1, 0)

theorem nondegChannel_def (j : Fin 2) :
    nondegChannel j =
      if j = 0 then (3 : ℂ) • twoDimDftBasis 2 2 (0, 0) - (8 : ℂ) • twoDimDftBasis 2 2 (1, 0)
      else (4 : ℂ) • twoDimDftBasis 2 2 (0, 0) + (6 : ℂ) • twoDimDftBasis 2 2 (1, 0) := by rfl

/-- Non-degenerate `N_r = 2` amplitude profile generating `nondegChannel`. -/
def nondegDftAmp (j : Fin 2) (n : Fin 2 × Fin 2) (_ : Fin 1) : ℂ :=
  if n = (0, 0) then (if j = 0 then 3 else 4)
  else if n = (1, 0) then (if j = 0 then -8 else 6)
  else 0

theorem nondegDftAmp_def (j : Fin 2) (n : Fin 2 × Fin 2) (m : Fin 1) :
    nondegDftAmp j n m =
      if n = (0, 0) then (if j = 0 then 3 else 4)
      else if n = (1, 0) then (if j = 0 then -8 else 6)
      else 0 := by rfl

private lemma nondegChannel_zero : nondegChannel 0 =
    (3 : ℂ) • twoDimDftBasis 2 2 (0, 0) - (8 : ℂ) • twoDimDftBasis 2 2 (1, 0) := by
      simp [nondegChannel]

private lemma nondegChannel_one : nondegChannel 1 =
    (4 : ℂ) • twoDimDftBasis 2 2 (0, 0) + (6 : ℂ) • twoDimDftBasis 2 2 (1, 0) := by
      simp [nondegChannel]

private lemma inner_nondegChannel_u0 :
    ∀ j : Fin 2, ⟪nondegChannel j, twoDimDftBasis 2 2 (0, 0)⟫_ℂ = if j = 0 then 3 else 4 :=
  Fin.forall_fin_two.mpr
    ⟨by rw [nondegChannel_zero]; simp only [inner_sub_left, inner_smul_left, dft22_orthonormal,
          Complex.conj_ofNat]; norm_num,
     by rw [nondegChannel_one]; simp only [inner_add_left, inner_smul_left, dft22_orthonormal,
          Complex.conj_ofNat]; norm_num⟩

private lemma inner_nondegChannel_entries :
    ⟪nondegChannel 0, nondegChannel 0⟫_ℂ = 73 ∧ ⟪nondegChannel 1, nondegChannel 1⟫_ℂ = 52 ∧
    ⟪nondegChannel 0, nondegChannel 1⟫_ℂ = -36 ∧ ⟪nondegChannel 1, nondegChannel 0⟫_ℂ = -36 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [nondegChannel_zero, nondegChannel_one, inner_sub_left, inner_sub_right,
        inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, dft22_orthonormal,
        Complex.conj_ofNat]; norm_num

private lemma nondegChannel_gram_eigenvectors :
    ((channelGramMatrix nondegChannel).toEuclideanLin (WithLp.toLp 2 ![3 / 5, 4 / 5]) =
      (25 : ℂ) • (WithLp.toLp 2 ![3 / 5, 4 / 5] : EuclideanSpace ℂ (Fin 2))) ∧
    ((channelGramMatrix nondegChannel).toEuclideanLin (WithLp.toLp 2 ![-4 / 5, 3 / 5]) =
      (100 : ℂ) • (WithLp.toLp 2 ![-4 / 5, 3 / 5] : EuclideanSpace ℂ (Fin 2))) := by
  obtain ⟨h00, h11, h01, h10⟩ := inner_nondegChannel_entries
  refine ⟨?_, ?_⟩ <;>
    · ext i; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, channelGramMatrix_apply]
      revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · rw [h00, h01]; simp; norm_num
      · rw [h10, h11]; simp; norm_num

private lemma nondegChannel_gram_eigenspace_finrank {χ a b : ℂ} (ha : a ≠ 0)
    (heig : (channelGramMatrix nondegChannel).toEuclideanLin (WithLp.toLp 2 ![a, b]) =
      χ • (WithLp.toLp 2 ![a, b] : EuclideanSpace ℂ (Fin 2)))
    (hdet : (73 - χ) * a = 36 * b) :
    Module.finrank ℂ
      (Module.End.eigenspace (channelGramMatrix nondegChannel).toEuclideanLin χ) = 1 := by
  let lam : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![a, b]
  have hlam_ne : lam ≠ 0 := fun h ↦
    ha (by simpa [lam] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h)
  have hspan : ∀ x : EuclideanSpace ℂ (Fin 2),
      (channelGramMatrix nondegChannel).toEuclideanLin x = χ • x → ∃ c : ℂ, x = c • lam := by
    intro x hx
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) hx
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, channelGramMatrix_apply, PiLp.smul_apply, smul_eq_mul] at h0
    rw [inner_nondegChannel_entries.1, inner_nondegChannel_entries.2.2.1] at h0
    refine ⟨x.ofLp 0 / a, ?_⟩
    ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp [lam, div_mul_cancel₀ _ ha]
    · simp only [lam, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
      apply mul_left_cancel₀ (show (36 : ℂ) ≠ 0 by norm_num)
      calc (36 : ℂ) * x.ofLp 1 = (73 - χ) * x.ofLp 0 := by linear_combination -h0
        _ = ((73 - χ) * a) * (x.ofLp 0 / a) := by rw [mul_assoc, mul_div_cancel₀ _ ha]
        _ = (36 * b) * (x.ofLp 0 / a) := by rw [hdet]
        _ = 36 * (x.ofLp 0 / a * b) := by ring
  have heq : Module.End.eigenspace (channelGramMatrix nondegChannel).toEuclideanLin χ =
      Submodule.span ℂ ({lam} : Set (EuclideanSpace ℂ (Fin 2))) :=
    le_antisymm
      (fun x hx ↦ let ⟨c, hc⟩ := hspan x (Module.End.mem_eigenspace_iff.mp hx)
        hc ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton lam)))
      (Submodule.span_le.mpr
        (Set.singleton_subset_iff.mpr (Module.End.mem_eigenspace_iff.mpr heig)))
  rw [heq, finrank_span_singleton hlam_ne]

private lemma nondegChannel_eigenspace_finranks :
    Module.finrank ℂ (Module.End.eigenspace (widebandMatrix nondegChannel).toEuclideanLin 25) = 1 ∧
    Module.finrank ℂ (Module.End.eigenspace (widebandMatrix nondegChannel).toEuclideanLin 100) =
      1 := by
  rw [finrank_eigenspace_widebandMatrix_eq_channelGramMatrix nondegChannel (by norm_num),
    finrank_eigenspace_widebandMatrix_eq_channelGramMatrix nondegChannel (by norm_num)]
  exact ⟨nondegChannel_gram_eigenspace_finrank (by norm_num) nondegChannel_gram_eigenvectors.1
      (by norm_num),
    nondegChannel_gram_eigenspace_finrank (by norm_num) nondegChannel_gram_eigenvectors.2
      (by norm_num)⟩

private lemma nondegChannel_eigenvector_25 :
    (widebandMatrix nondegChannel).toEuclideanLin (twoDimDftBasis 2 2 (0, 0)) =
      (25 : ℂ) • twoDimDftBasis 2 2 (0, 0) := by
  rw [toEuclideanLin_widebandMatrix_apply, Fin.sum_univ_two, inner_nondegChannel_u0 0,
    inner_nondegChannel_u0 1, nondegChannel_zero, nondegChannel_one]
  norm_num; module

private lemma exp_I_mul_one_ne_one : Complex.exp (Complex.I * (1 : ℂ)) ≠ 1 := by
  intro h; obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  have hk_real : (k : ℝ) * (2 * Real.pi) = 1 := by
    have him := congrArg Complex.im hk; simp at him; exact him.symm
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  rcases le_or_gt k 0 with hk0 | hkpos
  · have : (k : ℝ) * (2 * Real.pi) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hk0) (by positivity)
    linarith
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
    nlinarith

private lemma exp_I_mul_neg_one_ne_one : Complex.exp (Complex.I * ((-1 : ℝ) : ℂ)) ≠ 1 := by
  intro h; exact exp_I_mul_one_ne_one <| by
    calc Complex.exp (Complex.I * (1 : ℂ))
      _ = (Complex.exp (Complex.I * ((-1 : ℝ) : ℂ)))⁻¹ := by
          rw [← Complex.exp_neg]; congr 1; push_cast; ring
      _ = 1 := by rw [h, inv_one]

private lemma nondegDftAmp_jadd (j : Fin 2) :
    IsJaddOptimalSupport (Measure.dirac ()) (twoDimDftBasis 2 2)
      (fun _ : Unit ↦ dopplerAmplitude (nondegDftAmp j) (zeroDoppler2x2 j) 0) (1 / 10)
      (singleBinSupport j) := by
  have hnorm_sq : ‖fullDftChannel (twoDimDftBasis 2 2)
      (dopplerAmplitude (nondegDftAmp j) (zeroDoppler2x2 j) 0)‖ ^ 2 =
      if j = 0 then 73 else 52 := by
    rw [norm_sq_fullDftChannel, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    fin_cases j <;> simp [dopplerAmplitude_apply, nondegDftAmp_def, zeroDoppler2x2_def] <;> norm_num
  rw [isJaddOptimalSupport_iff]; refine ⟨?_, fun T hT ↦ ?_⟩
  · rw [isJaddPowerRetaining_iff, dirac_unit_integral, dirac_unit_integral, hnorm_sq,
      norm_sq_truncatedDftChannel, singleBinSupport_def, Finset.sum_singleton]
    fin_cases j <;> simp [dopplerAmplitude_apply, nondegDftAmp_def, zeroDoppler2x2_def] <;> norm_num
  · by_contra! hcard
    obtain rfl : T = ∅ := Finset.card_eq_zero.mp
      (by rw [singleBinSupport_def] at hcard; exact Nat.lt_one_iff.mp hcard)
    rw [isJaddPowerRetaining_iff, dirac_unit_integral, dirac_unit_integral,
      truncatedDftChannel_empty, norm_zero, zero_pow two_ne_zero, hnorm_sq] at hT
    fin_cases j <;> norm_num at hT

/-- Top-level intended-domain witness for `HasPartialReciprocity` on `nondegDftAmp`. -/
theorem intended_domain_hasPartialReciprocity :
    ∀ j : Fin 2, HasPartialReciprocity (nondegDftAmp j) (nondegDftAmp j)
      (zeroDoppler2x2 j) (zeroDoppler2x2 j) 1920 2110 := fun j ↦ by
  rw [hasPartialReciprocity_iff]; exact ⟨fun _ ↦ rfl, fun _ ↦ by simp [zeroDoppler2x2_def]⟩

/-- Top-level witness establishing `IsInterpolatedSubframe 0 10 5 1 ∧ ¬ IsSampleSubframe 0 5 1`. -/
theorem intended_domain_isInterpolatedSubframe :
    IsInterpolatedSubframe 0 10 5 1 ∧ ¬ IsSampleSubframe 0 5 1 := by
  have h : IsInterpolatedSubframe 0 10 5 1 := by
    rw [isInterpolatedSubframe_iff]; refine ⟨by norm_num, by norm_num, by norm_num⟩
  exact ⟨h, not_isSampleSubframe_of_isInterpolatedSubframe h⟩

/-- Joint intended-domain non-vacuity witness on `twoDimDftBasis 2 2` (`N_r = 2`, `P = 2`,
`η = 1 / 10`) verifying reciprocity, JADD support optimality, simple eigenvalues `25 < 100`,
Gram proportionality, calibration equality, and multipath asymptotic hypotheses simultaneously. -/
theorem intended_domain_joint_witness :
    let q := twoDimDftBasis 2 2
    let u₀ := q (0, 0)
    let lam₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]
    let β : Fin 2 → Fin 2 → ℂ := ![ ![3, -8], ![4, 6] ]
    let ψ : Fin 2 → ℝ := ![0, 1]
    let τPhase : Fin 2 → ℝ := ![0, 0]
    (∀ j : Fin 2, HasPartialReciprocity (nondegDftAmp j) (nondegDftAmp j)
      (zeroDoppler2x2 j) (zeroDoppler2x2 j) 1920 2110) ∧
    (∀ j : Fin 2, IsJaddOptimalSupport (Measure.dirac ()) q
      (fun _ : Unit ↦ dopplerAmplitude (nondegDftAmp j) (zeroDoppler2x2 j) 0) (1 / 10)
      (singleBinSupport j)) ∧
    Module.finrank ℂ (Module.End.eigenspace (widebandMatrix nondegChannel).toEuclideanLin 25) =
      1 ∧
    Module.finrank ℂ (Module.End.eigenspace (widebandMatrix nondegChannel).toEuclideanLin 100) =
      1 ∧
    (widebandMatrix nondegChannel).toEuclideanLin u₀ = (25 : ℂ) • u₀ ∧
    (channelGramMatrix nondegChannel).toEuclideanLin lam₀ = (25 : ℂ) • lam₀ ∧
    (∃! δ : ℂ, gramEigenvectorSample nondegChannel lam₀ = δ • u₀) ∧
    calibratedChannelWeight nondegChannel u₀ =
      WithLp.toLp 2 (canonicalChannelWeight nondegChannel 25 u₀) ∧
    (Pairwise fun p₁ p₂ : Fin 2 ↦
      Complex.exp (Complex.I * ((ψ p₂ - ψ p₁ : ℝ) : ℂ)) ≠ 1 ∨
      Complex.exp (Complex.I * ((τPhase p₂ - τPhase p₁ : ℝ) : ℂ)) ≠ 1) ∧
    Module.finrank ℂ (Module.End.eigenspace (asymptoticPathGram β).toEuclideanLin 25) = 1 ∧
    (asymptoticPathGram β).toEuclideanLin ((5 : ℂ)⁻¹ • lam₀) =
      (25 : ℂ) • ((5 : ℂ)⁻¹ • lam₀) ∧
    ‖(5 : ℂ)⁻¹ • lam₀‖ ^ 2 = (25 : ℝ)⁻¹ := by
  intro q u₀ lam₀ β ψ τPhase
  obtain ⟨h00, h11, h01, h10⟩ := inner_nondegChannel_entries
  have hgram_eq : channelGramMatrix nondegChannel = asymptoticPathGram β := by
    ext i j; rw [channelGramMatrix_apply, asymptoticPathGram_apply, Fin.sum_univ_two]
    revert i j; refine Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨by rw [h00]; simp [β]; norm_num, by rw [h01]; simp [β]; norm_num⟩,
       Fin.forall_fin_two.mpr ⟨by rw [h10]; simp [β]; norm_num, by rw [h11]; simp [β]; norm_num⟩⟩
  obtain ⟨hdim_wb25, hdim_wb100⟩ := nondegChannel_eigenspace_finranks
  have hu0_ne : u₀ ≠ 0 := by rw [← norm_ne_zero_iff, q.orthonormal.1 (0, 0)]; exact one_ne_zero
  have huniq := (existsUnique_gramEigenvectorSample_eq_smul (hχ := (by norm_num : (25 : ℂ) ≠ 0))
    hu0_ne hdim_wb25 nondegChannel_eigenvector_25 nondegChannel_gram_eigenvectors.1).2.1
  have hcal := calibratedChannelWeight_eq_canonicalChannelWeight
    (hχ := (by norm_num : (25 : ℂ) ≠ 0)) nondegChannel_eigenvector_25
  have hdist : Pairwise fun p₁ p₂ : Fin 2 ↦
      Complex.exp (Complex.I * ((ψ p₂ - ψ p₁ : ℝ) : ℂ)) ≠ 1 ∨
      Complex.exp (Complex.I * ((τPhase p₂ - τPhase p₁ : ℝ) : ℂ)) ≠ 1 := by
    intro p₁ p₂ hp; refine Or.inl ?_; fin_cases p₁ <;> fin_cases p₂ <;>
      first | exact absurd rfl hp | simpa [ψ] using exp_I_mul_one_ne_one |
        simpa [ψ] using exp_I_mul_neg_one_ne_one
  have hpath_norm : ‖(5 : ℂ)⁻¹ • lam₀‖ ^ 2 = (25 : ℝ)⁻¹ := by
    rw [norm_smul, norm_inv, show ‖(5 : ℂ)‖ = 5 by norm_num, mul_pow,
      show ‖lam₀‖ ^ 2 =
        1 by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [lam₀]; norm_num,
      mul_one]; norm_num
  exact ⟨intended_domain_hasPartialReciprocity, nondegDftAmp_jadd, hdim_wb25, hdim_wb100,
    nondegChannel_eigenvector_25, nondegChannel_gram_eigenvectors.1, huniq, hcal, hdist,
    by rw [← hgram_eq, ← finrank_eigenspace_widebandMatrix_eq_channelGramMatrix nondegChannel
         (by norm_num)]; exact hdim_wb25,
    by rw [← hgram_eq, map_smul, nondegChannel_gram_eigenvectors.1, smul_comm], hpath_norm⟩

private lemma inner_dft22_pair (a b c d : ℝ) :
    ⟪(a : ℂ) • twoDimDftBasis 2 2 (0, 0) + (b : ℂ) • twoDimDftBasis 2 2 (1, 0),
      (c : ℂ) • twoDimDftBasis 2 2 (0, 0) + (d : ℂ) • twoDimDftBasis 2 2 (1, 0)⟫_ℂ =
      ((a * c + b * d : ℝ) : ℂ) := by
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    dft22_orthonormal, Complex.conj_ofReal]; simp; ring

private lemma norm_dft22_pair {a b : ℝ} (h : a * a + b * b = 1) :
    ‖(a : ℂ) • twoDimDftBasis 2 2 (0, 0) + (b : ℂ) • twoDimDftBasis 2 2 (1, 0)‖ = 1 := by
  have hsq : ‖(a : ℂ) • twoDimDftBasis 2 2 (0, 0) + (b : ℂ) • twoDimDftBasis 2 2 (1, 0)‖ ^ 2 =
      1 := by rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_dft22_pair, h]; simp
  nlinarith [norm_nonneg ((a : ℂ) • twoDimDftBasis 2 2 (0, 0) +
    (b : ℂ) • twoDimDftBasis 2 2 (1, 0))]

private lemma prony_two_path_valid :
    Function.Injective (![0, 1] : Fin 2 → ℝ) ∧
    (∀ l : Fin 2, (![0, 1] : Fin 2 → ℝ) l ∈ Set.Ioc (-Real.pi) Real.pi) ∧
    (∀ l : Fin 2, (![2, 3] : Fin 2 → ℂ) l ≠ 0) :=
  ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
   have hpi := Real.two_le_pi; fun l ↦ by fin_cases l <;> exact ⟨by simp; linarith,
     by simp; linarith⟩,
   fun l ↦ by fin_cases l <;> simp⟩

private lemma ezf_pair_pos_sinr (hUser f : Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 2))
    (h00 : ⟪hUser 0, f 0⟫_ℂ ≠ 0) (h11 : ⟪hUser 1, f 1⟫_ℂ ≠ 0) :
    ∀ k : Fin 2, 0 < ezfUserSinr hUser f ![1, 1] k := by
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [ezfUserSinr_def, show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
      Finset.sum_singleton]; simp only [Matrix.cons_val_zero]
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr h00))
      (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))
  · rw [ezfUserSinr_def, show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide,
      Finset.sum_singleton]; simp only [Matrix.cons_val_one]
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr h11))
      (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))

/-- Concrete non-degenerate `L = 2` exponential-weight Prony–Hankel–Vandermonde recovery and
multi-user `K = 2` EZF spectral efficiency phase-invariance witness on `twoDimDftBasis 2 2`. -/
theorem intended_domain_prony_and_se_witness :
    let b : Fin 2 → ℂ := ![2, 3]; let w : Fin 2 → ℝ := ![0, 1]
    let T_svd : ℝ := 5; let t_in : ℝ := 1
    let y : ℕ → ℂ := fun k ↦ scaledExponentialWeight b w T_svd (t_in + (k : ℝ) * T_svd)
    let q := twoDimDftBasis 2 2
    let hUser : Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 2) :=
      ![((3 : ℝ) : ℂ) • q (0, 0) + ((4 : ℝ) : ℂ) • q (1, 0),
        ((5 : ℝ) : ℂ) • q (0, 0) + ((12 : ℝ) : ℂ) • q (1, 0)]
    let fPrecoder : Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 2) :=
      ![((12 / 13 : ℝ) : ℂ) • q (0, 0) + ((-5 / 13 : ℝ) : ℂ) • q (1, 0),
        ((-4 / 5 : ℝ) : ℂ) • q (0, 0) + ((3 / 5 : ℝ) : ℂ) • q (1, 0)]
    let σSq : Fin 2 → ℝ := ![1, 1]
    let δ_bar : Fin 2 → ℂ := ![Complex.exp (Complex.I * 1), Complex.exp (Complex.I * 2)]
    (-(NumericalAnalysis.hankelMatrix 2 y).pinv *ᵥ NumericalAnalysis.hankelTailVec 2 y =
      NumericalAnalysis.pronyCoeffVec (fun l ↦ Complex.exp (Complex.I * (w l : ℂ)))) ∧
    (∀ ζ : ℂ, (Polynomial.X ^ 2 + ∑ k : Fin 2, Polynomial.C
      ((-(NumericalAnalysis.hankelMatrix 2 y).pinv *ᵥ
        NumericalAnalysis.hankelTailVec 2 y) k) * Polynomial.X ^ k.val).IsRoot ζ ↔
      ∃ l : Fin 2, ζ = Complex.exp (Complex.I * (w l : ℂ))) ∧
    (∀ l : Fin 2,
      ((Matrix.vandermonde (fun l' ↦ Complex.exp (Complex.I * (w l' : ℂ)))).transpose⁻¹ *ᵥ
          NumericalAnalysis.hankelInitVec 2 y) l *
        Complex.exp (-Complex.I * ((w l / T_svd : ℝ) : ℂ) * (t_in : ℂ)) = b l) ∧
    (∀ {L₂ : ℕ} {b₂ : Fin L₂ → ℂ} {w₂ : Fin L₂ → ℝ}, L₂ ≤ 2 →
      Function.Injective w₂ → (∀ l, w₂ l ∈ Set.Ioc (-Real.pi) Real.pi) → (∀ l, b₂ l ≠ 0) →
      (∀ k : Fin 4, scaledExponentialWeight b w T_svd (t_in + (k : ℝ) * T_svd) =
        scaledExponentialWeight b₂ w₂ T_svd (t_in + (k : ℝ) * T_svd)) →
      ∀ t_p : ℝ,
        scaledExponentialWeight b w T_svd t_p = scaledExponentialWeight b₂ w₂ T_svd t_p) ∧
    (∀ k : Fin 2, 0 < σSq k ∧ ‖fPrecoder k‖ = 1) ∧
    (∀ k : Fin 2, 0 < ezfUserSinr hUser fPrecoder σSq k) ∧
    0 < ezfSpectralEfficiency hUser fPrecoder σSq ∧
    (∀ j : Fin 2, ‖δ_bar j‖ = 1) ∧
    ezfSpectralEfficiency hUser (fun j ↦ δ_bar j • fPrecoder j) σSq =
      ezfSpectralEfficiency hUser fPrecoder σSq := by
  intro b w T_svd t_in y q hUser fPrecoder σSq δ_bar
  obtain ⟨hw_inj, hw_mem, hb⟩ := prony_two_path_valid
  obtain ⟨h1, h2⟩ := prony_hankel_recovery_of_periodic_samples
    (by norm_num : (0 : ℝ) < 5) hw_inj hw_mem hb (fun _ _ ↦ rfl)
  have hsinr : ∀ k : Fin 2, 0 < ezfUserSinr hUser fPrecoder σSq k := by
    refine ezf_pair_pos_sinr hUser fPrecoder ?_ ?_ <;>
      · dsimp only [hUser, fPrecoder, q]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [inner_dft22_pair]; norm_num
  have hδ : ∀ j : Fin 2, ‖δ_bar j‖ = 1 := Fin.forall_fin_two.mpr
    ⟨by simpa [δ_bar, mul_comm Complex.I] using Complex.norm_exp_ofReal_mul_I 1,
     by simpa [δ_bar, mul_comm Complex.I] using Complex.norm_exp_ofReal_mul_I 2⟩
  refine ⟨h1, h2, fun l ↦ prony_vandermonde_amplitude_recovery (by norm_num : (0 : ℝ) < 5)
      hw_inj hw_mem (fun _ _ ↦ rfl) l, fun hL₂ hw₂_inj hw₂_mem hb₂ hsamples t_p ↦
      scaledExponentialWeight_unique_of_periodic_samples le_rfl hL₂ le_rfl hw_inj hw_mem hb
        hw₂_inj hw₂_mem hb₂ (by norm_num : (0 : ℝ) < 5) hsamples t_p,
    Fin.forall_fin_two.mpr ⟨⟨by simp [σSq], norm_dft22_pair (by norm_num)⟩,
      ⟨by simp [σSq], norm_dft22_pair (by norm_num)⟩⟩,
    hsinr, ?_, hδ, ezfSpectralEfficiency_unit_phase_invariant hUser fPrecoder σSq hδ⟩
  rw [ezfSpectralEfficiency_def, Fin.sum_univ_two]
  exact add_pos (Real.log_pos (by linarith [hsinr 0])) (Real.log_pos (by linarith [hsinr 1]))

/-- Concrete non-degenerate `L = 2` witness for `prony_full_recovery_at_interpolatedSubframe` at
`t_p = 1` (`IsInterpolatedSubframe 0 10 5 1`). -/
theorem intended_domain_prony_interpolatedSubframe_witness :
    let b : Fin 2 → ℂ := ![2, 3]; let w : Fin 2 → ℝ := ![0, 1]
    let T_svd : ℕ := 5; let t_in : ℤ := 0; let t_ed : ℤ := 10; let t_p : ℤ := 1
    let y : ℕ → ℂ := fun k ↦
      scaledExponentialWeight b w T_svd ((t_in : ℝ) + (k : ℝ) * (T_svd : ℝ))
    let b_rec : Fin 2 → ℂ := fun l ↦
      ((Matrix.vandermonde (fun l' ↦ Complex.exp (Complex.I * (w l' : ℂ)))).transpose⁻¹ *ᵥ
          NumericalAnalysis.hankelInitVec 2 y) l *
        Complex.exp (-Complex.I * ((w l / (T_svd : ℝ) : ℝ) : ℂ) * ((t_in : ℝ) : ℂ))
    IsInterpolatedSubframe t_in t_ed T_svd t_p ∧
    scaledExponentialWeight b_rec w T_svd t_p = scaledExponentialWeight b w T_svd t_p := by
  intro b w T_svd t_in t_ed t_p y b_rec
  obtain ⟨hw_inj, hw_mem, hb⟩ := prony_two_path_valid
  have hroots := (prony_hankel_recovery_of_periodic_samples (y := y)
    (by norm_num : (0 : ℝ) < 5) hw_inj hw_mem hb (fun _ _ ↦ rfl)).2
  exact ⟨intended_domain_isInterpolatedSubframe.1,
    prony_full_recovery_at_interpolatedSubframe (by norm_num : 0 < 5) hw_inj hw_mem hb
      (fun _ _ ↦ rfl) hw_inj hw_mem (fun l ↦ (hroots _).mpr ⟨l, rfl⟩) (fun _ ↦ rfl)
      intended_domain_isInterpolatedSubframe.1⟩

private lemma unit_smul_matrices {c : ℂ} (hc : (starRingEnd ℂ) c * c = 1)
    (f : Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    (widebandMatrix (fun j ↦ c • f j)).toEuclideanLin = (widebandMatrix f).toEuclideanLin ∧
    channelGramMatrix (fun j ↦ c • f j) = channelGramMatrix f := by
  refine ⟨?_, ?_⟩
  · ext v i; rw [toEuclideanLin_widebandMatrix_apply, toEuclideanLin_widebandMatrix_apply]
    simp only [inner_smul_left, smul_smul]
    refine congrArg (fun x : EuclideanSpace ℂ (Fin 2 × Fin 2) ↦ x.ofLp i)
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [mul_comm ((starRingEnd ℂ) c), mul_assoc, hc, mul_one]
  · ext j₁ j₂; simp only [channelGramMatrix_apply, inner_smul_left, inner_smul_right]
    rw [← mul_assoc, mul_comm c, hc, one_mul]

private lemma prony_single_path_interp {b₀ : ℂ} (hb₀ : b₀ ≠ 0) :
    let b : Fin 1 → ℂ := fun _ ↦ b₀; let w : Fin 1 → ℝ := fun _ ↦ -1
    let y : ℕ → ℂ := fun k ↦ scaledExponentialWeight b w 5 ((0 : ℤ) + (k : ℝ) * (5 : ℝ))
    let b_prony : Fin 1 → ℂ := fun l ↦
      ((Matrix.vandermonde (fun l' ↦ Complex.exp (Complex.I * (w l' : ℂ)))).transpose⁻¹ *ᵥ
          NumericalAnalysis.hankelInitVec 1 y) l *
        Complex.exp (-Complex.I * ((w l / (5 : ℝ) : ℝ) : ℂ) * ((0 : ℤ) : ℂ))
    scaledExponentialWeight b_prony w 5 (1 : ℤ) = scaledExponentialWeight b w 5 (1 : ℤ) := by
  intro b w y b_prony
  have hw_inj : Function.Injective w := fun x y _ ↦ Fin.ext (by omega)
  have hw_mem : ∀ l, w l ∈ Set.Ioc (-Real.pi) Real.pi :=
    have hpi := Real.two_le_pi; fun _ ↦ ⟨by simp [w]; linarith, by simp [w]; linarith⟩
  have hb : ∀ l, b l ≠ 0 := fun _ ↦ hb₀
  have hroots := (prony_hankel_recovery_of_periodic_samples (y := y)
    (by norm_num : (0 : ℝ) < 5) hw_inj hw_mem hb (fun _ _ ↦ rfl)).2
  exact prony_full_recovery_at_interpolatedSubframe (by norm_num : 0 < 5) hw_inj hw_mem hb
    (fun _ _ ↦ rfl) hw_inj hw_mem (fun l ↦ (hroots _).mpr ⟨l, rfl⟩) (fun _ ↦ rfl)
    intended_domain_isInterpolatedSubframe.1

/-- Concrete time-varying `N_r = 2`, `twoDimDftBasis 2 2`, `T_svd = 5`, `N_svd = 2`, `t_in = 0`,
`t_ed = 10`, `L = ![1, 1]` EGVP-PRCGM prediction system witness verifying `hspec`, `hmodel`,
`hfit`, `egvpPrcgm_interpolated_eigenvector_unique` at `IsInterpolatedSubframe 0 10 5 1`,
`prony_full_recovery_at_interpolatedSubframe`, and EZF spectral efficiency invariance on a
non-degenerate `K = 2` user channel pair. -/
theorem intended_domain_egvpPrcgm_witness :
    let q := twoDimDftBasis 2 2
    let T_svd : ℕ := 5; let N_svd : ℕ := 2; let t_in : ℤ := 0; let t_ed : ℤ := 10
    let L : Fin 2 → ℕ := ![1, 1]
    let h : ℤ → Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 2) := fun t j ↦
      Complex.exp (Complex.I * ((t : ℝ) / 5 : ℝ)) • nondegChannel j
    let lam_tilde : ℤ → EuclideanSpace ℂ (Fin 2) := fun t ↦
      (if t = 0 then (-1 : ℂ) else Complex.I) • WithLp.toLp 2 ![3 / 5, 4 / 5]
    let b : (j : Fin 2) → Fin (L j) → ℂ := fun j _ ↦
      if j = 0 then (3 / 25 : ℂ) else (4 / 25 : ℂ)
    let w : (j : Fin 2) → Fin (L j) → ℝ := fun _ _ ↦ -1
    let b_rec : (j : Fin 2) → Fin (L j) → ℂ := fun j _ ↦
      -(if j = 0 then (3 / 25 : ℂ) else (4 / 25 : ℂ))
    let w_rec : (j : Fin 2) → Fin (L j) → ℝ := fun _ _ ↦ -1
    let hUser : Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 2) :=
      ![((3 : ℝ) : ℂ) • q (0, 0) + ((4 : ℝ) : ℂ) • q (1, 0),
        ((5 : ℝ) : ℂ) • q (0, 0) + ((12 : ℝ) : ℂ) • q (1, 0)]
    let σSq : Fin 2 → ℝ := ![1, 1]
    (∃ ζ_in : ℂ, ‖ζ_in‖ = 1 ∧
      (∀ (j : Fin 2) (t : ℤ), IsSampleSubframe t_in T_svd t → t_in ≤ t →
        t < t_in + (N_svd : ℤ) * (T_svd : ℤ) →
        (calibratedChannelWeight (h t) (unitPhaseAlign (normalizedGramSample (h t) (lam_tilde t))
          (normalizedGramSample (h t_in) (lam_tilde t_in)))).ofLp j =
          ζ_in * scaledExponentialWeight (b j) (w j) T_svd t) ∧
      (∀ t_p : ℤ, IsInterpolatedSubframe t_in t_ed T_svd t_p →
        linearCombChannel nondegChannel
          (fun j ↦ scaledExponentialWeight (b_rec j) (w_rec j) T_svd t_p) =
          ζ_in • linearCombChannel nondegChannel
            (fun j ↦ scaledExponentialWeight (b j) (w j) T_svd t_p)) ∧
      (∀ {K : ℕ} (hUser' : Fin K → EuclideanSpace ℂ (Fin 2 × Fin 2)) (σSq' : Fin K → ℝ)
        (t_p : ℤ), IsInterpolatedSubframe t_in t_ed T_svd t_p →
        ezfSpectralEfficiency hUser' (fun _ : Fin K ↦ linearCombChannel nondegChannel
            (fun j ↦ scaledExponentialWeight (b_rec j) (w_rec j) T_svd t_p)) σSq' =
          ezfSpectralEfficiency hUser' (fun _ : Fin K ↦ linearCombChannel nondegChannel
            (fun j ↦ scaledExponentialWeight (b j) (w j) T_svd t_p)) σSq')) ∧
    IsInterpolatedSubframe t_in t_ed T_svd 1 ∧
    (∃ ζ_in : ℂ, ‖ζ_in‖ = 1 ∧
      linearCombChannel nondegChannel
        (fun j ↦ scaledExponentialWeight (b_rec j) (w_rec j) T_svd (1 : ℤ)) =
        ζ_in • linearCombChannel nondegChannel
          (fun j ↦ scaledExponentialWeight (b j) (w j) T_svd (1 : ℤ))) ∧
    ‖linearCombChannel nondegChannel (fun j ↦ scaledExponentialWeight (b j) (w j) T_svd (1 : ℤ))‖ =
      1 ∧
    (∀ k : Fin 2, 0 < ezfUserSinr hUser (fun _ : Fin 2 ↦ linearCombChannel nondegChannel
      (fun j ↦ scaledExponentialWeight (b j) (w j) T_svd (1 : ℤ))) σSq k) ∧
    0 < ezfSpectralEfficiency hUser (fun _ : Fin 2 ↦ linearCombChannel nondegChannel
      (fun j ↦ scaledExponentialWeight (b j) (w j) T_svd (1 : ℤ))) σSq ∧
    ezfSpectralEfficiency hUser (fun _ : Fin 2 ↦ linearCombChannel nondegChannel
        (fun j ↦ scaledExponentialWeight (b_rec j) (w_rec j) T_svd (1 : ℤ))) σSq =
      ezfSpectralEfficiency hUser (fun _ : Fin 2 ↦ linearCombChannel nondegChannel
        (fun j ↦ scaledExponentialWeight (b j) (w j) T_svd (1 : ℤ))) σSq ∧
    (∀ j : Fin 2,
      let y_j : ℕ → ℂ := fun k ↦
        scaledExponentialWeight (b_rec j) (w_rec j) T_svd ((t_in : ℝ) + (k : ℝ) * (T_svd : ℝ))
      let b_prony : Fin (L j) → ℂ := fun l ↦
        ((Matrix.vandermonde (fun l' ↦ Complex.exp (Complex.I * (w_rec j l' : ℂ)))).transpose⁻¹ *ᵥ
            NumericalAnalysis.hankelInitVec (L j) y_j) l *
          Complex.exp (-Complex.I * ((w_rec j l / (T_svd : ℝ) : ℝ) : ℂ) * ((t_in : ℝ) : ℂ))
      scaledExponentialWeight b_prony (w_rec j) T_svd (1 : ℤ) =
        scaledExponentialWeight (b_rec j) (w_rec j) T_svd (1 : ℤ)) := by
  intro q T_svd N_svd t_in t_ed L h lam_tilde b w b_rec w_rec hUser σSq
  let u₀ := q (0, 0); let lam₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]
  let φ : ℤ → ℂ := fun t ↦ Complex.exp (Complex.I * ((t : ℝ) / 5 : ℝ))
  let α_u : ℤ → ℂ := fun t ↦ if t = 0 then (1 : ℂ) else Complex.I
  let α_lam : ℤ → ℂ := fun t ↦ if t = 0 then (-1 : ℂ) else Complex.I
  let u : ℤ → EuclideanSpace ℂ (Fin 2 × Fin 2) := fun t ↦ α_u t • u₀
  let χ : ℤ → ℝ := fun _ ↦ 25
  have hu0_norm : ‖u₀‖ = 1 := q.orthonormal.1 (0, 0)
  have hlam0_norm : ‖lam₀‖ = 1 := by
    nlinarith [norm_nonneg lam₀, show ‖lam₀‖ ^ 2 = 1 by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [lam₀]; norm_num]
  have hφ_norm (t : ℤ) : ‖φ t‖ = 1 := by
    simpa [φ, mul_comm Complex.I] using Complex.norm_exp_ofReal_mul_I ((t : ℝ) / 5)
  have hm (t : ℤ) := unit_smul_matrices (by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hφ_norm t]; norm_num) nondegChannel
  have hφ_conj (t : ℤ) : (starRingEnd ℂ) (φ t) =
      Complex.exp (Complex.I * ((-1 / 5 : ℝ) : ℂ) * (t : ℂ)) := by
    dsimp only [φ]; rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1; push_cast; ring
  have hα_u (t : ℤ) : ‖α_u t‖ = 1 := by by_cases ht : t = 0 <;> simp [α_u, ht]
  have hα_lam (t : ℤ) : ‖α_lam t‖ = 1 := by by_cases ht : t = 0 <;> simp [α_lam, ht]
  have hspec : ∀ t : ℤ, IsSampleSubframe t_in T_svd t →
      (t = t_in ∨ (t_in ≤ t ∧ t < t_in + (N_svd : ℤ) * (T_svd : ℤ))) →
      0 < χ t ∧ ‖u t‖ = 1 ∧ ‖lam_tilde t‖ = 1 ∧
      Module.finrank ℂ (Module.End.eigenspace (widebandMatrix (h t)).toEuclideanLin (χ t : ℂ)) = 1 ∧
      (widebandMatrix (h t)).toEuclideanLin (u t) = (χ t : ℂ) • u t ∧
      (channelGramMatrix (h t)).toEuclideanLin (lam_tilde t) = (χ t : ℂ) • lam_tilde t :=
    fun t _ _ ↦ ⟨by norm_num, by rw [norm_smul, hα_u t, hu0_norm, mul_one],
      by rw [show lam_tilde t = α_lam t • lam₀ by rfl, norm_smul, hα_lam t, hlam0_norm, mul_one],
      by rw [(hm t).1]; exact nondegChannel_eigenspace_finranks.1,
      by rw [(hm t).1, map_smul, nondegChannel_eigenvector_25, smul_comm]; rfl,
      by rw [(hm t).2, show lam_tilde t = α_lam t • lam₀ by rfl, map_smul,
          nondegChannel_gram_eigenvectors.1, smul_comm]; rfl⟩
  have halign_u (t : ℤ) : unitPhaseAlign (u t) (u t_in) = u₀ := by
    rw [show u t_in = (1 : ℂ) • u₀ by simp [u, t_in, α_u],
      unitPhaseAlign_unit_smul u₀ u₀ (hα_u t) (by simp), one_smul]; exact unitPhaseAlign_dft22_00
  have hscal_eval (j : Fin 2) (t : ℤ) :
      scaledExponentialWeight (b j) (w j) T_svd t =
        (if j = 0 then (3 / 25 : ℂ) else (4 / 25 : ℂ)) *
          Complex.exp (Complex.I * ((-1 / 5 : ℝ) : ℂ) * (t : ℂ)) := by
    revert j; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      · simp only [scaledExponentialWeight_def, exponentialWeight_apply, b, w, T_svd, L,
          Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.isValue, Fin.reduceEq,
          Fin.sum_univ_one]; push_cast; rfl
  have hcan (j : Fin 2) (t : ℤ) :
      canonicalChannelWeight (h t) (χ t : ℂ) (unitPhaseAlign (u t) (u t_in)) j =
        scaledExponentialWeight (b j) (w j) T_svd t := by
    rw [halign_u t, canonicalChannelWeight_apply]
    change (25 : ℂ)⁻¹ * ⟪φ t • nondegChannel j, u₀⟫_ℂ = _
    rw [inner_smul_left, inner_nondegChannel_u0 j, hscal_eval j t, ← hφ_conj t]; split_ifs <;> ring
  have hnorm_sample (t : ℤ) : normalizedGramSample (h t) (lam_tilde t) = (α_lam t * φ t) • u₀ := by
    have hst : gramEigenvectorSample (h t) (lam_tilde t) = (α_lam t * φ t * 5) • u₀ := by
      rw [gramEigenvectorSample_def, linearCombChannel_def, Fin.sum_univ_two]
      simp only [lam_tilde, h, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, nondegChannel_zero, nondegChannel_one]
      change (α_lam t * (3 / 5 : ℂ)) • (φ t • ((3 : ℂ) • u₀ - (8 : ℂ) • q (1, 0))) +
        (α_lam t * (4 / 5 : ℂ)) • (φ t • ((4 : ℂ) • u₀ + (6 : ℂ) • q (1, 0))) = _; module
    rw [normalizedGramSample_def, show ‖gramEigenvectorSample (h t) (lam_tilde t)‖ = 5 by
      rw [hst, norm_smul, norm_mul, norm_mul, hα_lam t, hφ_norm t, hu0_norm]; norm_num,
      hst, smul_smul]; congr 1; push_cast; ring
  have hfit : ∀ (j : Fin 2) (t : ℤ), IsSampleSubframe t_in T_svd t → t_in ≤ t →
      t < t_in + (N_svd : ℤ) * (T_svd : ℤ) →
      scaledExponentialWeight (b_rec j) (w_rec j) T_svd t =
        (calibratedChannelWeight (h t) (unitPhaseAlign (normalizedGramSample (h t) (lam_tilde t))
          (normalizedGramSample (h t_in) (lam_tilde t_in)))).ofLp j := by
    intro j t _ _ _
    rw [show unitPhaseAlign (normalizedGramSample (h t) (lam_tilde t))
        (normalizedGramSample (h t_in) (lam_tilde t_in)) = (-1 : ℂ) • u₀ by
      rw [hnorm_sample t, hnorm_sample t_in, show α_lam t_in * φ t_in = -1 by simp [α_lam, φ, t_in],
        unitPhaseAlign_unit_smul u₀ u₀ (by rw [norm_mul, hα_lam t, hφ_norm t, mul_one])
          (by norm_num : ‖(-1 : ℂ)‖ = 1)]
      exact congrArg ((-1 : ℂ) • ·) unitPhaseAlign_dft22_00,
      calibratedChannelWeight_def, map_smul, ← calibratedChannelWeight_def,
      calibratedChannelWeight_eq_canonicalChannelWeight (hχ := (by norm_num : (25 : ℂ) ≠ 0))
        ((hm t).1 ▸ nondegChannel_eigenvector_25)]
    simp only [PiLp.smul_apply, smul_eq_mul, neg_mul, one_mul,
      show canonicalChannelWeight (h t) 25 u₀ j = scaledExponentialWeight (b j) (w j) T_svd t by
        simpa [χ, halign_u t] using hcan j t, scaledExponentialWeight_def]
    fin_cases j <;> simp [L, b_rec, b, w_rec, w]
  have hw_inj : ∀ j, Function.Injective (w j) := by
    refine Fin.forall_fin_two.mpr ⟨fun x y _ ↦ ?_, fun x y _ ↦ ?_⟩ <;>
      · have hx := x.isLt; have hy := y.isLt
        simp only [L, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy; exact Fin.ext (by omega)
  have hw_mem : ∀ j l, w j l ∈ Set.Ioc (-Real.pi) Real.pi :=
    have hpi := Real.two_le_pi; fun j l ↦ ⟨by simp [w]; linarith, by simp [w]; linarith⟩
  have hb_ne : ∀ j l, b j l ≠ 0 := fun j _ ↦ by fin_cases j <;> simp [b]
  obtain ⟨ζ_in, hζ_in, hcal_samp, hinterp, hezf⟩ := egvpPrcgm_interpolated_eigenvector_unique
    (t_ed := t_ed) (by norm_num : 0 < T_svd) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (Fin.forall_fin_two.mpr ⟨by decide, by decide⟩) hw_inj hw_mem hb_ne hw_inj hw_mem
    (fun j l ↦ neg_ne_zero.mpr (hb_ne j l)) hspec (fun j t _ _ _ ↦ hcan j t) hfit nondegChannel
  have htp : IsInterpolatedSubframe t_in t_ed T_svd 1 := intended_domain_isInterpolatedSubframe.1
  let c₁ : ℂ := Complex.exp (Complex.I * ((-1 / 5 : ℝ) : ℂ) * (1 : ℂ))
  have hc₁_norm : ‖c₁‖ = 1 := by
    simpa [c₁, mul_comm Complex.I] using Complex.norm_exp_ofReal_mul_I (-1 / 5)
  have hf_ref : linearCombChannel nondegChannel
      (fun j ↦ scaledExponentialWeight (b j) (w j) T_svd (1 : ℤ)) = c₁ • u₀ := by
    rw [linearCombChannel_def, Fin.sum_univ_two, hscal_eval 0 1, hscal_eval 1 1,
      nondegChannel_zero, nondegChannel_one]
    dsimp only [u₀, c₁]; simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, Int.cast_one]; module
  have hsinr : ∀ k : Fin 2, 0 < ezfUserSinr hUser (fun _ : Fin 2 ↦ linearCombChannel nondegChannel
      (fun j ↦ scaledExponentialWeight (b j) (w j) T_svd (1 : ℤ))) σSq k := by
    rw [hf_ref]
    refine ezf_pair_pos_sinr hUser (fun _ ↦ c₁ • u₀) ?_ ?_ <;>
      · dsimp only [hUser]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [show u₀ = ((1 : ℝ) : ℂ) • q (0, 0) + ((0 : ℝ) : ℂ) • q (1, 0) by simp [u₀],
          inner_smul_right, inner_dft22_pair]; simp [c₁, Complex.exp_ne_zero]
  exact ⟨⟨ζ_in, hζ_in, hcal_samp, hinterp, hezf⟩, htp, ⟨ζ_in, hζ_in, hinterp 1 htp⟩,
    by rw [hf_ref, norm_smul, hc₁_norm, hu0_norm, mul_one], hsinr,
    by rw [ezfSpectralEfficiency_def, Fin.sum_univ_two]
       exact add_pos (Real.log_pos (by linarith [hsinr 0])) (Real.log_pos (by linarith [hsinr 1])),
    hezf hUser σSq 1 htp, Fin.forall_fin_two.mpr
      ⟨prony_single_path_interp (by norm_num), prony_single_path_interp (by norm_num)⟩⟩

end Papers.arxiv_2410_04475
