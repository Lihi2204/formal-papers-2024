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
public import Papers.arxiv_2410_04475.GramPrediction
public import Papers.arxiv_2410_04475.WidebandPrediction

/-!
# Source Discrepancy Counterexamples

Constructs explicit counterexamples and disproofs on genuine `twoDimDftBasis` carriers for the
discrepancy items in `Papers/arxiv_2410_04475/README.md` (`## Formalization Notes`), under
standard Lean axioms. For intended-domain non-vacuity witnesses, see
`Papers.arxiv_2410_04475.NonVacuityWitnesses`.

## Main declarations

- `Papers.arxiv_2410_04475.theorem1_correlated_counterexample`,
  `Papers.arxiv_2410_04475.not_forall_normalizedSqError_le_one_sub_eta`: explicit `N_r = 2`,
  `twoDimDftBasis 2 2` counterexample at `η = 4 / 5` with error `1 > 1 / 5 = 1 - η` (attaining
  `(tr S / χ) * (1 - η)`), and negated-universal disproof of Theorem 1's literal `1 - η` bound.
- `Papers.arxiv_2410_04475.theorem2_repeated_eigenvalue_counterexample`,
  `Papers.arxiv_2410_04475.theorem2_zero_eigenvalue_counterexample`: explicit `N_r = 2`,
  `twoDimDftBasis 2 2` counterexamples at repeated `χ = 1` and at `χ = 0` where Gram samples fail
  collinearity `δ • u`.
- `Papers.arxiv_2410_04475.calibration_factor_order_counterexample`,
  `Papers.arxiv_2410_04475.complexity_boundary_two_two_counterexample`: explicit counterexample
  showing `U * H⁻¹ ≠ H⁻¹ * U` in Eq. (17) and zero complexity reduction at `(2, 2)`.

## Source correspondence

- `Theorem 1`, `Appendix Theorem 1` (`bare_jrnl.tex:541-547, 813-815`):
  `theorem1_correlated_counterexample`, `not_forall_normalizedSqError_le_one_sub_eta`.
- `Theorem 2`, `Appendix Theorem 2` (`bare_jrnl.tex:604-606, 833-837`):
  `theorem2_repeated_eigenvalue_counterexample`, `theorem2_zero_eigenvalue_counterexample`.
- `channel weight calibarated` (`bare_jrnl.tex:631-635`): `calibration_factor_order_counterexample`.
- Section IV-A boundary (`bare_jrnl.tex:653`): `complexity_boundary_two_two_counterexample`.

## Formalization notes

Constructive counterexamples and disproofs for every formalization note in
`Papers/arxiv_2410_04475/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2410_04475

open Matrix MeasureTheory
open scoped InnerProductSpace Matrix ComplexConjugate ComplexOrder

/-! ### Section 1: Correlated Two-Antenna Counterexample to Theorem 1's `1 - η` Bound -/

/-- Correlated two-antenna DFT amplitude profile on `Fin 2 × Fin 2`: bin `(0, 0)` has common
amplitude `2` and bin `(1, 0)` has opposite signs `±1` across the two receive antennas. -/
def corrDftAmp (j : Fin 2) (n : Fin 2 × Fin 2) (_ : Fin 1) : ℂ :=
  if n = (0, 0) then 2 else if n = (1, 0) then (if j = 0 then 1 else -1) else 0

theorem corrDftAmp_def (j : Fin 2) (n : Fin 2 × Fin 2) (m : Fin 1) :
    corrDftAmp j n m =
      if n = (0, 0) then 2 else if n = (1, 0) then (if j = 0 then 1 else -1) else 0 := by
  rfl

/-- Zero-Doppler profile for stationary deterministic counterexamples. -/
def zeroDoppler2x2 (_ : Fin 2) (_ : Fin 2 × Fin 2) (_ : Fin 1) : ℝ := 0

theorem zeroDoppler2x2_def (j : Fin 2) (n : Fin 2 × Fin 2) (m : Fin 1) :
    zeroDoppler2x2 j n m = 0 := by
  rfl

/-- Single-bin JADD support `{(0, 0)}` (`N_s = 1`, `κ = 1/4`). -/
def singleBinSupport (_ : Fin 2) : Finset (Fin 2 × Fin 2) := {(0, 0)}

theorem singleBinSupport_def (j : Fin 2) :
    singleBinSupport j = {(0, 0)} := by
  rfl

private lemma dft22_orthonormal (a b : Fin 2 × Fin 2) :
    ⟪twoDimDftBasis 2 2 a, twoDimDftBasis 2 2 b⟫_ℂ = if a = b then 1 else 0 :=
  orthonormal_iff_ite.mp (twoDimDftBasis 2 2).orthonormal a b

private lemma dirac_unit_integral (f : Unit → ℝ) :
    ∫ ω, f ω ∂(Measure.dirac ()) = f () := by
  have hfn : f = fun _ : Unit ↦ f () := funext fun () ↦ rfl
  rw [hfn, MeasureTheory.integral_const, smul_eq_mul, Measure.real_def,
    Measure.dirac_apply_of_mem (Set.mem_univ ())]
  simp

/-- Correlated two-antenna counterexample to the literal `1 - η` MSE bound: on
`twoDimDftBasis 2 2` with `HasPartialReciprocity` and `IsJaddOptimalSupport` at `η = 4 / 5`, the
normalized squared error equals `1 > 1 / 5 = 1 - η`, attaining equality in the sharp repaired
bound `(tr S / χ) * (1 - η)`. -/
theorem theorem1_correlated_counterexample :
    let q := twoDimDftBasis 2 2
    let h_full : Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 2) :=
      fun j ↦ fullDftChannel q (dopplerAmplitude (corrDftAmp j) (zeroDoppler2x2 j) 0)
    let h_trunc : Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 2) :=
      fun j ↦ truncatedDftChannel q (singleBinSupport j)
        (dopplerAmplitude (corrDftAmp j) (zeroDoppler2x2 j) 0)
    let u := q (1, 0)
    let χ : ℝ := 2
    let η : ℝ := 4 / 5
    (∀ j : Fin 2, HasPartialReciprocity (corrDftAmp j) (corrDftAmp j)
      (zeroDoppler2x2 j) (zeroDoppler2x2 j) 1920 2110) ∧
    (∀ j : Fin 2, IsJaddOptimalSupport (Measure.dirac ()) q
      (fun _ : Unit ↦ dopplerAmplitude (corrDftAmp j) (zeroDoppler2x2 j) 0) η
      (singleBinSupport j)) ∧
    0 < χ ∧ u ≠ 0 ∧ (widebandMatrix h_full).toEuclideanLin u = (χ : ℂ) • u ∧
    1 - η < normalizedSqError u (linearCombChannel h_trunc
      (canonicalChannelWeight h_full (χ : ℂ) u)) ∧
    normalizedSqError u (linearCombChannel h_trunc
      (canonicalChannelWeight h_full (χ : ℂ) u)) =
      (RCLike.re (channelGramMatrix h_full).trace / χ) * (1 - η) := by
  intro q h_full h_trunc u χ η
  have hrec : ∀ j : Fin 2, HasPartialReciprocity (corrDftAmp j) (corrDftAmp j)
      (zeroDoppler2x2 j) (zeroDoppler2x2 j) 1920 2110 := fun j ↦ by
    rw [hasPartialReciprocity_iff]; exact ⟨fun _ ↦ rfl, fun _ ↦ by simp [zeroDoppler2x2]⟩
  have hfull_eq0 : h_full 0 = (2 : ℂ) • q (0, 0) + q (1, 0) := by
    dsimp only [h_full]
    rw [fullDftChannel_def, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp [dopplerAmplitude_apply, corrDftAmp, zeroDoppler2x2]
  have hfull_eq1 : h_full 1 = (2 : ℂ) • q (0, 0) - q (1, 0) := by
    dsimp only [h_full]
    rw [fullDftChannel_def, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp [dopplerAmplitude_apply, corrDftAmp, zeroDoppler2x2]
    abel_nf
  have htrunc_eq (j : Fin 2) : h_trunc j = (2 : ℂ) • q (0, 0) := by
    dsimp only [h_trunc]
    rw [truncatedDftChannel_def, singleBinSupport, Finset.sum_singleton]
    simp [dopplerAmplitude_apply, corrDftAmp, zeroDoppler2x2]
  have hnorm_full (j : Fin 2) : ‖h_full j‖ ^ 2 = 5 := by
    rw [norm_sq_fullDftChannel, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    fin_cases j <;> simp [dopplerAmplitude_apply, corrDftAmp] <;> norm_num
  have hnorm_trunc (j : Fin 2) : ‖h_trunc j‖ ^ 2 = 4 := by
    rw [norm_sq_truncatedDftChannel, singleBinSupport, Finset.sum_singleton]
    simp [dopplerAmplitude_apply, corrDftAmp]; norm_num
  have hjadd (j : Fin 2) : IsJaddOptimalSupport (Measure.dirac ()) q
      (fun _ : Unit ↦ dopplerAmplitude (corrDftAmp j) (zeroDoppler2x2 j) 0) η
      (singleBinSupport j) := by
    rw [isJaddOptimalSupport_iff]
    refine ⟨?_, fun T hT ↦ ?_⟩
    · rw [isJaddPowerRetaining_iff, dirac_unit_integral, dirac_unit_integral]
      change η * ‖h_full j‖ ^ 2 ≤ ‖h_trunc j‖ ^ 2
      rw [hnorm_full j, hnorm_trunc j]
      dsimp only [η]; norm_num
    · by_contra! hcard
      have hTempty : T = ∅ := Finset.card_eq_zero.mp (by
        have : (singleBinSupport j).card = 1 := rfl
        omega)
      subst hTempty
      rw [isJaddPowerRetaining_iff, dirac_unit_integral, dirac_unit_integral,
        truncatedDftChannel_empty, norm_zero, zero_pow two_ne_zero, hnorm_full j] at hT
      dsimp only [η] at hT
      norm_num at hT
  have hu_norm : ‖u‖ = 1 := q.orthonormal.1 (1, 0)
  have hu_ne : u ≠ 0 := by rw [← norm_ne_zero_iff, hu_norm]; exact one_ne_zero
  have hinner0 : ⟪h_full 0, u⟫_ℂ = 1 := by
    rw [hfull_eq0, inner_add_left, inner_smul_left]
    dsimp only [u]; rw [dft22_orthonormal, dft22_orthonormal]; simp
  have hinner1 : ⟪h_full 1, u⟫_ℂ = -1 := by
    rw [hfull_eq1, inner_sub_left, inner_smul_left]
    dsimp only [u]; rw [dft22_orthonormal, dft22_orthonormal]; simp
  have heig : (widebandMatrix h_full).toEuclideanLin u = (χ : ℂ) • u := by
    rw [toEuclideanLin_widebandMatrix_apply, Fin.sum_univ_two, hinner0, hinner1, hfull_eq0,
      hfull_eq1]
    dsimp only [u, χ]; module
  have hweight0 : canonicalChannelWeight h_full (χ : ℂ) u 0 = (2 : ℂ)⁻¹ := by
    rw [canonicalChannelWeight_apply, hinner0, mul_one]; rfl
  have hweight1 : canonicalChannelWeight h_full (χ : ℂ) u 1 = -(2 : ℂ)⁻¹ := by
    rw [canonicalChannelWeight_apply, hinner1]; dsimp only [χ]; norm_num
  have hcomb_trunc : linearCombChannel h_trunc (canonicalChannelWeight h_full (χ : ℂ) u) = 0 := by
    rw [linearCombChannel_def, Fin.sum_univ_two, hweight0, hweight1, htrunc_eq 0, htrunc_eq 1]
    module
  have hmse : normalizedSqError u (linearCombChannel h_trunc
      (canonicalChannelWeight h_full (χ : ℂ) u)) = 1 := by
    rw [normalizedSqError_apply, hcomb_trunc, sub_zero, hu_norm, one_pow, div_one]
  have htr : RCLike.re (channelGramMatrix h_full).trace = 10 := by
    rw [trace_channelGramMatrix_re, Fin.sum_univ_two, hnorm_full 0, hnorm_full 1]; norm_num
  refine ⟨hrec, hjadd, by norm_num, hu_ne, heig, ?_, ?_⟩
  · rw [hmse]; dsimp only [η]; norm_num
  · rw [hmse, htr]; dsimp only [χ, η]; norm_num

/-- Explicit negated-universal disproof showing that the literal `1 - η` normalized squared
prediction error bound fails for general correlated UE antenna channels under
`HasPartialReciprocity` and `IsJaddOptimalSupport`, proved directly from
`theorem1_correlated_counterexample`. -/
theorem not_forall_normalizedSqError_le_one_sub_eta :
    ¬ ∀ (N_r : ℕ) {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
      (a_u a_d : Fin N_r → ι → Fin 1 → ℂ) (w_u w_d : Fin N_r → ι → Fin 1 → ℝ)
      (f_u f_d : ℝ) (tSample : Ω → ℝ) (η : ℝ) (S : Fin N_r → Finset ι)
      (t χ : ℝ) (u : EuclideanSpace ℂ ι),
      0 < N_r → 0 < f_u → 0 < f_d → 0 < η → η < 1 →
      (∀ j : Fin N_r, HasPartialReciprocity (a_u j) (a_d j) (w_u j) (w_d j) f_u f_d) →
      (∀ j : Fin N_r, IsJaddOptimalSupport μ q
        (fun ω ↦ dopplerAmplitude (a_u j) (w_u j) (tSample ω)) η (S j)) →
      0 < χ → u ≠ 0 → ‖u‖ = 1 →
      (widebandMatrix (fun j ↦
        fullDftChannel q (dopplerAmplitude (a_d j) (w_d j) t))).toEuclideanLin u = (χ : ℂ) • u →
      let h_full := fun j ↦ fullDftChannel q (dopplerAmplitude (a_d j) (w_d j) t)
      let h_trunc := fun j ↦ truncatedDftChannel q (S j) (dopplerAmplitude (a_d j) (w_d j) t)
      normalizedSqError u (linearCombChannel h_trunc (canonicalChannelWeight h_full (χ : ℂ) u)) ≤
        1 - η := by
  intro hforall
  obtain ⟨hrec, hjadd, hχ, hu, heig, hgt, -⟩ := theorem1_correlated_counterexample
  have hle := hforall 2 (Measure.dirac ()) (twoDimDftBasis 2 2) corrDftAmp corrDftAmp
    zeroDoppler2x2 zeroDoppler2x2 1920 2110 (fun _ ↦ 0) (4 / 5) singleBinSupport 0 2
    (twoDimDftBasis 2 2 (1, 0)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hrec hjadd hχ hu ((twoDimDftBasis 2 2).orthonormal.1 (1, 0)) heig
  linarith

/-! ### Section 2: Repeated-Eigenvalue Counterexample to Theorem 2 Without Simplicity -/

/-- Orthogonal two-antenna DFT channels `(q (0,0), q (0,1))` on `twoDimDftBasis 2 2`. -/
noncomputable def orthogonalDftChannels (j : Fin 2) : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  if j = 0 then twoDimDftBasis 2 2 (0, 0) else twoDimDftBasis 2 2 (0, 1)

theorem orthogonalDftChannels_def (j : Fin 2) :
    orthogonalDftChannels j =
      if j = 0 then twoDimDftBasis 2 2 (0, 0) else twoDimDftBasis 2 2 (0, 1) := by
  rfl

private lemma orthogonalDftChannels_zero :
    orthogonalDftChannels 0 = twoDimDftBasis 2 2 (0, 0) := by
  simp [orthogonalDftChannels]

private lemma orthogonalDftChannels_one :
    orthogonalDftChannels 1 = twoDimDftBasis 2 2 (0, 1) := by
  simp [orthogonalDftChannels]

/-- Counterexample showing that strict collinearity `u_{r,g} = δ • u` fails when the nonzero
eigenvalue `χ = 1` of `widebandMatrix h` has multiplicity `2` rather than `1`. -/
theorem theorem2_repeated_eigenvalue_counterexample :
    let u := twoDimDftBasis 2 2 (0, 0)
    let lam_tilde : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
    (widebandMatrix orthogonalDftChannels).toEuclideanLin u = (1 : ℂ) • u ∧
    (channelGramMatrix orthogonalDftChannels).toEuclideanLin lam_tilde = (1 : ℂ) • lam_tilde ∧
    ‖u‖ = 1 ∧ ‖lam_tilde‖ = 1 ∧
    1 < Module.finrank ℂ (Module.End.eigenspace
      (widebandMatrix orthogonalDftChannels).toEuclideanLin 1) ∧
    ¬ ∃ δ : ℂ, gramEigenvectorSample orthogonalDftChannels lam_tilde = δ • u := by
  intro u lam_tilde
  have hgram_eq : channelGramMatrix orthogonalDftChannels = 1 := by
    ext i j
    rw [channelGramMatrix_apply, Matrix.one_apply]
    revert i j
    refine Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · rw [orthogonalDftChannels_zero, dft22_orthonormal]; simp
    · rw [orthogonalDftChannels_zero, orthogonalDftChannels_one, dft22_orthonormal]; simp
    · rw [orthogonalDftChannels_one, orthogonalDftChannels_zero, dft22_orthonormal]; simp
    · rw [orthogonalDftChannels_one, dft22_orthonormal]; simp
  have heig_u : (widebandMatrix orthogonalDftChannels).toEuclideanLin u = (1 : ℂ) • u := by
    rw [toEuclideanLin_widebandMatrix_apply, Fin.sum_univ_two, orthogonalDftChannels_zero,
      orthogonalDftChannels_one]
    dsimp only [u]; rw [dft22_orthonormal, dft22_orthonormal]; simp
  have hlin_id : (1 : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin = LinearMap.id := by
    ext x i; simp [Matrix.toEuclideanLin]
  have heig_lam :
      (channelGramMatrix orthogonalDftChannels).toEuclideanLin lam_tilde = (1 : ℂ) • lam_tilde := by
    rw [hgram_eq, hlin_id, LinearMap.id_apply, one_smul]
  have hnorm_u : ‖u‖ = 1 := (twoDimDftBasis 2 2).orthonormal.1 (0, 0)
  have hnorm_lam : ‖lam_tilde‖ = 1 := by
    have hsq : ‖lam_tilde‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [lam_tilde]
    nlinarith [norm_nonneg lam_tilde]
  have hdim_gram :
      Module.finrank ℂ (Module.End.eigenspace
        (channelGramMatrix orthogonalDftChannels).toEuclideanLin 1) = 2 := by
    have hesp : Module.End.eigenspace
        (channelGramMatrix orthogonalDftChannels).toEuclideanLin 1 = ⊤ := by
      rw [eq_top_iff]; intro x _
      rw [Module.End.mem_eigenspace_iff, hgram_eq, hlin_id, LinearMap.id_apply, one_smul]
    rw [hesp, finrank_top, finrank_euclideanSpace_fin]
  have hdim_wb :
      1 < Module.finrank ℂ (Module.End.eigenspace
        (widebandMatrix orthogonalDftChannels).toEuclideanLin 1) := by
    rw [finrank_eigenspace_widebandMatrix_eq_channelGramMatrix orthogonalDftChannels one_ne_zero,
      hdim_gram]
    norm_num
  have hsample : gramEigenvectorSample orthogonalDftChannels lam_tilde =
      twoDimDftBasis 2 2 (0, 1) := by
    rw [gramEigenvectorSample_def, linearCombChannel_def, Fin.sum_univ_two,
      orthogonalDftChannels_zero, orthogonalDftChannels_one]
    simp [lam_tilde]
  refine ⟨heig_u, heig_lam, hnorm_u, hnorm_lam, hdim_wb, fun ⟨δ, hδ⟩ ↦ ?_⟩
  rw [hsample] at hδ
  have hcontra := congrArg (fun v ↦ ⟪twoDimDftBasis 2 2 (0, 1), v⟫_ℂ) hδ
  rw [inner_smul_right] at hcontra
  dsimp only [u] at hcontra
  rw [dft22_orthonormal, dft22_orthonormal] at hcontra
  simp at hcontra

/-- Counterexample at eigenvalue `χ = 0` (`h 0 = q (0, 0)`, `h 1 = q (0, 0)`): `u = q (1, 0)`
is a unit `0`-eigenvector of `widebandMatrix h` and `lam_zero = !₂[1, -1]` is a nonzero
`0`-eigenvector of `channelGramMatrix h`, yet `gramEigenvectorSample h lam_zero = 0` (so `δ = 0`),
and no `lam_tilde` with `gramEigenvectorSample h lam_tilde ≠ 0` is collinear with `u`. -/
theorem theorem2_zero_eigenvalue_counterexample :
    let q := twoDimDftBasis 2 2
    let h : Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 2) := fun _ ↦ q (0, 0)
    let u := q (1, 0)
    let lam_zero : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, -1]
    u ≠ 0 ∧ ‖u‖ = 1 ∧
    (widebandMatrix h).toEuclideanLin u = (0 : ℂ) • u ∧
    lam_zero ≠ 0 ∧
    (channelGramMatrix h).toEuclideanLin lam_zero = (0 : ℂ) • lam_zero ∧
    gramEigenvectorSample h lam_zero = 0 ∧
    (∀ δ : ℂ, gramEigenvectorSample h lam_zero = δ • u → δ = 0) ∧
    (∀ lam_tilde : EuclideanSpace ℂ (Fin 2), gramEigenvectorSample h lam_tilde ≠ 0 →
      ¬ ∃ δ : ℂ, gramEigenvectorSample h lam_tilde = δ • u) := by
  intro q h u lam_zero
  have hu_norm : ‖u‖ = 1 := q.orthonormal.1 (1, 0)
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu_norm.symm ▸ one_ne_zero)
  have heig_u : (widebandMatrix h).toEuclideanLin u = (0 : ℂ) • u := by
    rw [toEuclideanLin_widebandMatrix_apply, Fin.sum_univ_two]
    dsimp only [h, u]; rw [dft22_orthonormal]; simp
  have hlam_ne : lam_zero ≠ 0 := fun h0 ↦ by
    simpa [lam_zero] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h0
  have hgram_lam : (channelGramMatrix h).toEuclideanLin lam_zero = (0 : ℂ) • lam_zero := by
    ext i; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, channelGramMatrix_apply, zero_smul, PiLp.zero_apply]
    dsimp only [h]; rw [dft22_orthonormal]; simp [lam_zero]
  have hsample_zero : gramEigenvectorSample h lam_zero = 0 := by
    rw [gramEigenvectorSample_def, linearCombChannel_def, Fin.sum_univ_two]; simp [h, lam_zero]
  refine ⟨hu_ne, hu_norm, heig_u, hlam_ne, hgram_lam, hsample_zero,
    fun δ hδ ↦ (smul_eq_zero.mp (hsample_zero ▸ hδ).symm).resolve_right hu_ne, ?_⟩
  intro lam_tilde hne ⟨δ, hδ⟩
  have horth : ⟪u, gramEigenvectorSample h lam_tilde⟫_ℂ = 0 := by
    rw [gramEigenvectorSample_def, linearCombChannel_def, Fin.sum_univ_two, inner_add_right,
      inner_smul_right, inner_smul_right]; dsimp only [h, u]; rw [dft22_orthonormal]; simp
  have hinner_eq : ⟪u, δ • u⟫_ℂ = δ := by
    rw [inner_smul_right]; dsimp only [u]; rw [dft22_orthonormal]; simp
  exact hne (hδ.trans ((hinner_eq.symm.trans (hδ ▸ horth)) ▸ zero_smul ℂ u))

/-! ### Section 3: Calibration Factor Order (`Eq. (17)`) and `(2, 2)` Complexity Boundary -/

/-- Counterexample showing that reversing `H^† * U` to `U * H^†` fails to recover the weight
matrix `Λ` even for a square invertible `2 × 2` channel matrix `H`. -/
theorem calibration_factor_order_counterexample :
    let h : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 1]]
    let lam : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i ≤ j then 1 else 0
    let u : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, 2]]
    channelMatrix u = channelMatrix h * lam ∧
    calibratedWeightMatrix h u = lam ∧
    channelMatrix h * calibratedWeightMatrix h u = channelMatrix u ∧
    channelMatrix u * (channelMatrix h)⁻¹ ≠ lam := by
  intro h lam u
  have hlin_inj : Function.Injective (channelMatrix h).toEuclideanLin := by
    intro x y hxy
    have h0' : x.ofLp 0 = y.ofLp 0 := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, h] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) hxy
    have h1' : x.ofLp 0 + x.ofLp 1 = y.ofLp 0 + y.ofLp 1 := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, h] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 1) hxy
    ext i; revert i
    exact Fin.forall_fin_two.mpr ⟨h0', by linear_combination h1' - h0'⟩
  have hu_comb (r : Fin 2) : u r = linearCombChannel h (fun j ↦ lam j r) := by
    ext i
    fin_cases r <;> fin_cases i <;>
      simp [linearCombChannel_apply, Fin.sum_univ_two, u, h, lam]; norm_num
  have hmat : channelMatrix u = channelMatrix h * lam := by
    have hlam : lam = channelWeightMatrix (fun r j ↦ lam j r) := by
      ext j r; simp [channelWeightMatrix_apply]
    rw [hlam, channelMatrix_eq_mul_channelWeightMatrix_iff]
    exact hu_comb
  have hcal : calibratedWeightMatrix h u = lam := by
    ext j r
    rw [calibratedWeightMatrix_apply, hu_comb r,
      calibratedChannelWeight_linearCombChannel_of_injective hlin_inj]
  have hrec : channelMatrix h * calibratedWeightMatrix h u = channelMatrix u := by
    rw [hcal, hmat]
  have hinv : (channelMatrix h)⁻¹ = Matrix.of fun i j : Fin 2 ↦
      if i = j then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h]
  have hbad : channelMatrix u * (channelMatrix h)⁻¹ ≠ lam := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hinv, u, lam] at h00
  exact ⟨hmat, hcal, hrec, hbad⟩

/-- Exact zero complexity reduction boundary between full-time SVD and EGVP-PRWCM at
`(T_svd, N_svd) = (2, 2)`. -/
theorem complexity_boundary_two_two_counterexample (N_f N_t : ℕ) :
    fullTimeSvdComplexity 2 2 N_f N_t - egvpPrwcmComplexity 2 N_f N_t = 0 := by
  rw [fullTimeSvdComplexity_eq_egvpPrwcmComplexity_two_two, sub_self]

end Papers.arxiv_2410_04475
