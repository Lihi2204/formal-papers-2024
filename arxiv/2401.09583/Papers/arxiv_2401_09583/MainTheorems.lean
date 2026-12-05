module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Konstantos, Pavlos Motakis,
   "Orthogonal factors of operators on the Rosenthal X, spaces and the
   Bourgain-Rosenthal-Schechtman Rωp space", arXiv:2401.09583, https://arxiv.org/abs/2401.09583,
   DOI: https://doi.org/10.1016/j.jfa.2024.110802. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Papers.arxiv_2401_09583.DiagonalReduction
public import Papers.arxiv_2401_09583.RomegaIsomorphism
public import Papers.arxiv_2401_09583.ScalarReduction
public import Papers.arxiv_2401_09583.Section2Recalls

/-!
# Main Theorems and Source Recalls (`arXiv:2401.09583`)

This module proves the climax theorems of Section 6 and the Introduction of `arXiv:2401.09583`
(`R_omega_p.tex:226-234, 1552-1575`), together with explicit 1:1 recalls of every remaining
definition, remark, and theorem from Sections 2, 3, and 6 and joint-hypothesis non-vacuity
witnesses.

## Main declarations

* `Papers.arxiv_2401_09583.crucial_theorem`, `crucial_theorem'`:
  Theorem 6.4 (`\label{crucial theorem}`, `R_omega_p.tex:1552-1556`): every bounded linear
  operator `T : R_ω^{p,0} →L[ℝ] R_ω^{p,0}` (`1 < p < ∞`) is an orthogonal factor with error
  `ε > 0` of `λ₀ • id` for some `λ₀ ∈ convexHull ℝ (romegaDiagSet q T)`.
* `Papers.arxiv_2401_09583.primary_fact_prop`, `primary_fact_prop'`:
  Theorem 6.5 (`\label{primary fact prop}`, `R_omega_p.tex:1559-1575`): for every `0 < ε < 1`
  and `T : R_ω^{p,0} →L[ℝ] R_ω^{p,0}`, either `T` or `id - T` is a
  `(4 / (1 - ε)) * (p^* - 1)^2 * (p^* / 2)^{3/2}`-factor of `id`.
* **Introduction Theorem A** (`intro_theorem_A_xpw`, `intro_theorem_A_xqw`,
  `intro_theorem_A_romegaZero`): for `1 < p < ∞`, `X_{p,w}` (`2 < p`), `X_{q,w}` (`1 < q < 2`),
  and `R_ω^{p,0}` (`1 < p < ∞`) with their standard bases have the factorization property.
* **Introduction Theorem B** (`intro_theorem_B_romegaZero`, `intro_theorem_B_xpw`,
  `intro_theorem_B_xqw`, `intro_theorem_B_romega`): for `1 < p < ∞`, `R_ω^{p,0}`, `X_{p,w}`
  (`2 < p`), `X_{q,w}` (`1 < q < 2`), and `R_ω^p` (`1 < p < ∞`) have the primary factorization
  property.
* Explicit 1:1 recalls of §2 Definition (`311`, martingale difference sequence), §2 Remark (`349`,
  orthogonal factors are `C`-projectional factors), §3 Definitions (`453, 462`), §3 Theorem
  `\label{sr}` (`492`), §6 Remark (`1258`, norm-`1` projection `E`), and joint-hypothesis
  non-vacuity witnesses (`exists_nontrivial_rosenthalWeight_witness`,
  `exists_nontrivial_romegaDiagonal_witness`, `exists_nontrivial_haarDiagonalFin_witness`).

## Source correspondence

Formalizes Section 2 (`R_omega_p.tex:311, 349`), Section 3 (`R_omega_p.tex:453, 462, 492`),
Section 6 (`R_omega_p.tex:1258, 1552-1575`), and Introduction Theorems A and B (`R_omega_p.tex:
226-234`) of `arXiv:2401.09583`.

## Formalization Notes

None for the results formalized in this module. (The `M ≥ N` → `N < M` repair in Section 5
Notation `\label{Random Variables}` / Lemma `\label{lem 4}` (`R_omega_p.tex:815, 954`,
counterexample `BRS.romegaHaarLp_notMem_romegaZeroSubspace_of_eq`) and the missing `m ≤ M`
side-condition in Section 6 Theorem `\label{memonomeno theorem}` (`R_omega_p.tex:1263`,
counterexample `BRS.memonomeno_counterexample`, repaired `BRS.memonomeno_theorem`) are
documented in `Papers/arxiv_2401_09583/README.md` and do not affect
`\label{close to a scalar of id}`, or
Theorems A and B.)
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2401_09583

/-! ### Part 1: Explicit 1:1 recalls of Sections 2, 3, and 6 statements -/

/-- **Section 2 Definition (`R_omega_p.tex:311`)**: a sequence `(d_n)` in `L_p(Ω, 𝒜, μ)` is a
**martingale difference sequence** with respect to a filtration `ℱ` if each `d_n` is
`ℱ_{n+1}`-measurable, integrable, and satisfies `𝔼[d_n | ℱ_n] = 0` a.e. -/
abbrev IsMartingaleDifference {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ → Ω → E) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) : Prop :=
  MeasureTheory.IsMartingaleDifference d ℱ μ

/-- **Section 2 / Remark 4.10 (`R_omega_p.tex:311, 740`)**: the BRS basis sequence
`k ↦ BRS.romegaSeqFun (k + 1)` forms a martingale difference sequence with respect to the natural
filtration `BRS.romegaFiltration` on `[0, 1]`. -/
theorem romegaSeqFun_succ_isMartingaleDifference :
    IsMartingaleDifference (fun n t ↦ BRS.romegaSeqFun (n + 1) t)
      BRS.romegaFiltration (volume : Measure unitInterval) := by
  change MeasureTheory.IsMartingaleDifference (fun n t ↦ BRS.romegaSeqFun (n + 1) t)
    BRS.romegaFiltration volume
  rw [MeasureTheory.isMartingaleDifference_iff]
  refine ⟨fun n ↦ BRS.romegaSeq_martingaleDifference.1 (n + 1), fun n ↦ ?_, fun n ↦ ?_⟩
  · refine Integrable.of_bound
      ((BRS.romegaSeq_martingaleDifference.1 (n + 1)).mono
        (BRS.romegaFiltration.le (n + 1))).aestronglyMeasurable 1
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, BRS.romegaSeqFun_def]
    exact BRS.abs_romegaHaarFun_le_one _ _ t
  · simpa only [Nat.add_sub_cancel] using
      BRS.romegaSeq_martingaleDifference.2 (n + 1) (Nat.succ_pos n)

/-- **Section 2 Remark (`R_omega_p.tex:349`)**: if `X` is `C`-orthogonally complemented in
`Lp ℝ p μ` and `T : X →L[ℝ] X` is an orthogonal factor of `S : X →L[ℝ] X` with error `ε > 0`,
then `T` is a `C`-projectional factor of `S` with error `ε`: there exist `A, B : X →L[ℝ] X`
with `B` an isometric embedding, `A` bounded by `C` (and `A ∘ B = id`), and
`‖A ∘ T ∘ B - S‖ < ε`. -/
theorem isProjectionalFactor_of_isOrthogFactorWithError {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] {C ε : ℝ}
    {X : Submodule ℝ (Lp ℝ p μ)} (hX : IsOrthogComplemented p C X) {T S : X →L[ℝ] X}
    (h : IsOrthogFactorWithError hX ε T S) :
    ∃ A B : X →L[ℝ] X,
      ‖A‖ ≤ C ∧ ‖B‖ ≤ 1 ∧ (∀ x : X, ‖B x‖ = ‖x‖) ∧ A.comp B = ContinuousLinearMap.id ℝ X ∧
      ‖A.comp (T.comp B) - S‖ < ε := by
  rcases h with ⟨j, hj⟩
  let hXj := hX.of_distributionalIso j.isoRange
  let projLM : Lp ℝ p μ →L[ℝ] j.range := LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨hXj.orthogProjLp f, hXj.orthogProjLp_mem f⟩
      map_add' := fun f₁ f₂ ↦ Subtype.ext (map_add hXj.orthogProjLp f₁ f₂)
      map_smul' := fun c f ↦ Subtype.ext (map_smul hXj.orthogProjLp c f) }
    C (fun f ↦ (hXj.orthogProjLp.le_opNorm f).trans
      (mul_le_mul_of_nonneg_right hXj.norm_orthogProjLp_le (norm_nonneg f)))
  let A : X →L[ℝ] X := j.symmRange.comp (projLM.comp X.subtypeL)
  let B : X →L[ℝ] X := j.toContinuousLinearMap
  have hC_pos : 0 < C := hX.isLpBoundedOrthogProj_orthogProjL2.2.1
  have hproj_norm : ‖projLM‖ ≤ C := LinearMap.mkContinuous_norm_le _ hC_pos.le _
  have hA_norm : ‖A‖ ≤ C := by
    calc ‖A‖ ≤ ‖j.symmRange‖ * ‖projLM.comp X.subtypeL‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖projLM‖ * ‖X.subtypeL‖) :=
          mul_le_mul j.norm_symmRange_le (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg _) zero_le_one
      _ ≤ 1 * (C * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul hproj_norm (Submodule.norm_subtypeL_le _) (norm_nonneg _) hC_pos.le)
          zero_le_one
      _ = C := by ring
  have hcomp_eq : ∀ U : X →L[ℝ] X, A.comp (U.comp B) = j.orthogCompress hX U := fun U ↦ by
    ext1 x
    rw [j.orthogCompress_apply]
    rfl
  have hAB : A.comp B = ContinuousLinearMap.id ℝ X := by
    simpa only [ContinuousLinearMap.id_comp] using
      (hcomp_eq (ContinuousLinearMap.id ℝ X)).trans (j.orthogCompress_id hX)
  refine ⟨A, B, hA_norm, j.norm_toContinuousLinearMap_le, fun x ↦ j.norm_map x, hAB, ?_⟩
  rwa [hcomp_eq T]

/-- **Section 3 Definition (`R_omega_p.tex:453`)**: two sequences `(x_n)` and `(y_n)` in normed
spaces are **impartially `C`-equivalent** (`C ≥ 1`) if for all finitely supported scalars `(a_n)`,
`C⁻¹/² ‖∑ a_n y_n‖ ≤ ‖∑ a_n x_n‖ ≤ C¹/² ‖∑ a_n y_n‖`. -/
abbrev AreImpartiallyEquivalent (𝕜 : Type*) {X Y : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] [SeminormedAddCommGroup Y] [Module 𝕜 Y]
    (C : ℝ) (x : ℕ → X) (y : ℕ → Y) : Prop :=
  NormedSpace.AreImpartiallyEquivalent 𝕜 C x y

/-- **Section 3 Definition (`\label{def of sr}`, `R_omega_p.tex:462`)**: an unconditional
Schauder basis `(e_n)` is **strategically reproducible** if player (II) has a strategy producing
tail block sequences `(b_k)` and `(b_k^*)` impartially `C`-equivalent to `(e_k)` and `(e_k^*)`
and biorthogonal (`b_k^*(b_l) = δ_{k,l}`). -/
abbrev IsStrategicallyReproducible {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : UnconditionalSchauderBasis ℕ ℝ X) : Prop :=
  b.IsStrategicallyReproducible

/-- **Section 3 Theorem (`\label{sr}`, `R_omega_p.tex:492`, LMMS 2020)**: every strategically
reproducible unconditional and shrinking Schauder basis of a Banach space has the factorization
property. -/
theorem hasFactorizationProperty_of_isStrategicallyReproducible {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ ℝ X) (hshrink : b.toSchauderBasis.IsShrinking)
    (hsr : IsStrategicallyReproducible b) :
    GeneralSchauderBasis.HasFactorizationProperty b :=
  UnconditionalSchauderBasis.hasFactorizationProperty_of_isStrategicallyReproducible b hshrink hsr

/-- **Section 6 Remark (`R_omega_p.tex:1258`)**: for `1 ≤ p < ∞` and any finite distributional
embedding `j : L_p^{m,0} → Y ≤ L_p[0,1]`, the orthogonal projection `E` onto `Y` has norm `≤ 1` on
`L_p^0[0,1]` (and in particular on `L_p^{M,0}` for `m ≤ M`) because it is a conditional
expectation. -/
theorem norm_finiteHaarProj_le_one_on_lpMeanZero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (m : ℕ) {Y : Submodule ℝ (Lp ℝ p (volume : Measure unitInterval))}
    (j : DistributionalEmbedding p (BRS.lpFinZero p m) Y)
    {f : Lp ℝ p (volume : Measure unitInterval)}
    (hf : f ∈ lpMeanZero p (volume : Measure unitInterval)) :
    ‖(BRS.isOrthogComplemented_lpFinZero p hp m).of_distributionalIso j.isoRange
        |>.orthogProjLp f‖ ≤ ‖f‖ :=
  BRS.norm_orthogProjLp_le_of_mem_lpMeanZero hp m j hf

/-! ### Part 2: Main Section 6 Theorems -/

/-- **Theorem 6.4 (`\label{crucial theorem}`, `R_omega_p.tex:1552-1556`)**: for `1 < p < ∞`,
every bounded linear operator `T : R_ω^{p,0} →L[ℝ] R_ω^{p,0}` is an orthogonal factor with error
`ε > 0` of `λ₀ • id` for some scalar `λ₀` in the convex hull of the diagonal entries
`𝒟(T) = { |I|⁻¹ ⟨h_I^n, T h_I^n⟩ }`. -/
theorem crucial_theorem {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hR0 : IsOrthogComplemented (ENNReal.ofReal p) (BRS.romegaConst p)
      (BRS.romegaZeroSubspace (ENNReal.ofReal p)))
    (T : BRS.romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ]
      BRS.romegaZeroSubspace (ENNReal.ofReal p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ lam₀ ∈ convexHull ℝ (BRS.romegaDiagSet (ENNReal.ofReal (p / (p - 1))) T),
      IsOrthogFactorWithError hR0 ε T
        (lam₀ • ContinuousLinearMap.id ℝ (BRS.romegaZeroSubspace (ENNReal.ofReal p))) := by
  let q := ENNReal.ofReal (p / (p - 1))
  let C := BRS.romegaConst p
  have hC_pos : 0 < C := BRS.romegaConst_pos hp
  have hε₁ : 0 < ε / (2 * C) := div_pos hε (mul_pos two_pos hC_pos)
  have hε₂ : 0 < ε / 2 := half_pos hε
  obtain ⟨R, hR_diag, hR_sub, hTR⟩ := BRS.exists_diag_orthogFactorWithError hp hR0 T hε₁
  obtain ⟨lam₀, hlam₀_R, hRlam⟩ := BRS.exists_scalar_orthogFactorWithError hp hR0 R hR_diag hε₂
  have hlam₀_hull : lam₀ ∈ convexHull ℝ (BRS.romegaDiagSet q T) :=
    convexHull_min
      (hR_sub.trans (BRS.romegaDiagAvgSet_subset_convexHull q T))
      (convex_convexHull ℝ (BRS.romegaDiagSet q T))
      (BRS.romegaDiagAvgSet_subset_convexHull q R hlam₀_R)
  have htrans := orthogFactorWithError_trans hTR hRlam
  have hC_eq : C * (ε / (2 * C)) + ε / 2 = ε := by
    have hCne : C ≠ 0 := hC_pos.ne'
    field_simp
    ring
  rw [hC_eq] at htrans
  exact ⟨lam₀, hlam₀_hull, htrans⟩

/-- **Theorem 6.4 (`\label{crucial theorem}`, unconditional form)**: uses the canonical orthogonal
complementation witness `BRS.isOrthogComplemented_romegaZeroSubspace hp`. -/
theorem crucial_theorem' {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (T : BRS.romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ]
      BRS.romegaZeroSubspace (ENNReal.ofReal p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ lam₀ ∈ convexHull ℝ (BRS.romegaDiagSet (ENNReal.ofReal (p / (p - 1))) T),
      IsOrthogFactorWithError (BRS.isOrthogComplemented_romegaZeroSubspace hp) ε T
        (lam₀ • ContinuousLinearMap.id ℝ (BRS.romegaZeroSubspace (ENNReal.ofReal p))) :=
  crucial_theorem hp (BRS.isOrthogComplemented_romegaZeroSubspace hp) T hε

private lemma isKFactorOfId_of_orthogFactorWithError_smul_id {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (hR0 : IsOrthogComplemented (ENNReal.ofReal p) (BRS.romegaConst p)
      (BRS.romegaZeroSubspace (ENNReal.ofReal p)))
    {S : BRS.romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ]
      BRS.romegaZeroSubspace (ENNReal.ofReal p)}
    {lam ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hlam : 1 / 2 ≤ |lam|)
    (hfactor : IsOrthogFactorWithError hR0 (ε / 2) S
      (lam • ContinuousLinearMap.id ℝ (BRS.romegaZeroSubspace (ENNReal.ofReal p)))) :
    S.IsKFactorOfId
      ((4 / (1 - ε)) * (burkholderPStar p - 1) ^ 2 * (burkholderPStar p / 2) ^ (3 / 2 : ℝ)) := by
  rcases hfactor with ⟨j, hj⟩
  have hlam_pos : 0 < |lam| := lt_of_lt_of_le (by norm_num) hlam
  have hlam_ne : lam ≠ 0 := abs_pos.mp hlam_pos
  let hYj := hR0.of_distributionalIso j.isoRange
  let projLM : Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval) →ₗ[ℝ] j.range :=
    { toFun := fun f ↦ ⟨hYj.orthogProjLp f, hYj.orthogProjLp_mem f⟩
      map_add' := fun f₁ f₂ ↦ Subtype.ext (map_add hYj.orthogProjLp f₁ f₂)
      map_smul' := fun c f ↦ Subtype.ext (map_smul hYj.orthogProjLp c f) }
  have hproj_bd : ∀ f, ‖projLM f‖ ≤ BRS.romegaConst p * ‖f‖ := fun f ↦
    (hYj.orthogProjLp.le_opNorm f).trans
      (mul_le_mul_of_nonneg_right hYj.norm_orthogProjLp_le (norm_nonneg f))
  let P0 := projLM.mkContinuous (BRS.romegaConst p) hproj_bd
  let A := (lam⁻¹ • j.symmRange).comp
    (P0.comp (BRS.romegaZeroSubspace (ENNReal.ofReal p)).subtypeL)
  let B := j.toContinuousLinearMap
  have hP0_sub : ‖P0.comp (BRS.romegaZeroSubspace (ENNReal.ofReal p)).subtypeL‖ ≤
      BRS.romegaConst p :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul (projLM.mkContinuous_norm_le (BRS.romegaConst_pos hp).le hproj_bd)
        (Submodule.norm_subtypeL_le _) (norm_nonneg _)
        (BRS.romegaConst_pos hp).le).trans_eq (mul_one _)
  have hA_norm : ‖A‖ ≤ |lam|⁻¹ * BRS.romegaConst p := by
    calc ‖A‖ ≤ ‖lam⁻¹ • j.symmRange‖ *
            ‖P0.comp (BRS.romegaZeroSubspace (ENNReal.ofReal p)).subtypeL‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (|lam|⁻¹ * 1) * BRS.romegaConst p := by
          gcongr
          rw [norm_smul, Real.norm_eq_abs, abs_inv]
          exact mul_le_mul_of_nonneg_left j.norm_symmRange_le (inv_nonneg.2 (abs_nonneg _))
      _ = |lam|⁻¹ * BRS.romegaConst p := by ring
  have hB_norm : ‖B‖ ≤ 1 := j.norm_toContinuousLinearMap_le
  have hcomp : A.comp (S.comp B) = lam⁻¹ • j.orthogCompress hR0 S := by
    ext x
    simp only [A, B, ContinuousLinearMap.comp_apply, FunLike.coe_smul,
      Pi.smul_apply, Submodule.coe_subtypeL, Submodule.coe_subtype]
    rw [j.orthogCompress_apply]
    rfl
  have hdiff : ‖A.comp (S.comp B) - ContinuousLinearMap.id ℝ _‖ < ε := by
    rw [hcomp]
    have hsmul : lam⁻¹ • j.orthogCompress hR0 S -
        ContinuousLinearMap.id ℝ (BRS.romegaZeroSubspace (ENNReal.ofReal p)) =
        lam⁻¹ • (j.orthogCompress hR0 S -
          lam • ContinuousLinearMap.id ℝ (BRS.romegaZeroSubspace (ENNReal.ofReal p))) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hlam_ne, one_smul]
    rw [hsmul, norm_smul, Real.norm_eq_abs, abs_inv]
    have hinv_le : |lam|⁻¹ ≤ 2 := by
      calc |lam|⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hlam
        _ = 2 := by norm_num
    calc |lam|⁻¹ * ‖j.orthogCompress hR0 S -
          lam • ContinuousLinearMap.id ℝ (BRS.romegaZeroSubspace (ENNReal.ofReal p))‖
        < |lam|⁻¹ * (ε / 2) := mul_lt_mul_of_pos_left hj (inv_pos.2 hlam_pos)
      _ ≤ 2 * (ε / 2) := mul_le_mul_of_nonneg_right hinv_le (half_pos hε0).le
      _ = ε := by ring
  refine (ContinuousLinearMap.isKFactorOfId_of_norm_comp_sub_id_lt hε1 hdiff).mono ?_
  have hinv_le : |lam|⁻¹ ≤ 2 := by
    calc |lam|⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hlam
      _ = 2 := by norm_num
  have hA_bound : ‖A‖ ≤ 2 * BRS.romegaConst p :=
    hA_norm.trans (mul_le_mul_of_nonneg_right hinv_le (BRS.romegaConst_pos hp).le)
  have hAB_bound : ‖A‖ * ‖B‖ ≤ 2 * BRS.romegaConst p :=
    (mul_le_mul hA_bound hB_norm (norm_nonneg B)
      (mul_nonneg zero_le_two (BRS.romegaConst_pos hp).le)).trans_eq (mul_one _)
  calc ‖A‖ * ‖B‖ / (1 - ε)
      ≤ (2 * BRS.romegaConst p) / (1 - ε) :=
        div_le_div_of_nonneg_right hAB_bound (sub_pos.2 hε1).le
    _ = (4 / (1 - ε)) * (burkholderPStar p - 1) ^ 2 * (burkholderPStar p / 2) ^ (3 / 2 : ℝ) := by
        rw [BRS.romegaConst_def, BRS.brsConst_def]; ring

/-- **Theorem 6.5 (`\label{primary fact prop}`, `R_omega_p.tex:1559-1575`)**: for every
`1 < p < ∞`, `T : R_ω^{p,0} →L[ℝ] R_ω^{p,0}`, and `0 < ε < 1`, either `T` or `id - T` is a
`(4 / (1 - ε)) * (p^* - 1)^2 * (p^* / 2)^{3/2}`-factor of the identity on `R_ω^{p,0}`. -/
theorem primary_fact_prop {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hR0 : IsOrthogComplemented (ENNReal.ofReal p) (BRS.romegaConst p)
      (BRS.romegaZeroSubspace (ENNReal.ofReal p)))
    (T : BRS.romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ]
      BRS.romegaZeroSubspace (ENNReal.ofReal p))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    T.IsKFactorOfId
        ((4 / (1 - ε)) * (burkholderPStar p - 1) ^ 2 * (burkholderPStar p / 2) ^ (3 / 2 : ℝ)) ∨
      (ContinuousLinearMap.id ℝ (BRS.romegaZeroSubspace (ENNReal.ofReal p)) - T).IsKFactorOfId
        ((4 / (1 - ε)) * (burkholderPStar p - 1) ^ 2 * (burkholderPStar p / 2) ^ (3 / 2 : ℝ)) := by
  obtain ⟨lam₀, _, hfactor⟩ := crucial_theorem hp hR0 T (half_pos hε0)
  by_cases hlam : 1 / 2 ≤ |lam₀|
  · exact Or.inl (isKFactorOfId_of_orthogFactorWithError_smul_id hp hR0 hε0 hε1 hlam hfactor)
  · push Not at hlam
    have h1lam : 1 / 2 ≤ |1 - lam₀| := by
      have hle := (abs_lt.mp hlam).2
      have hpos : 1 / 2 < 1 - lam₀ := by linarith
      exact le_trans hpos.le (le_abs_self _)
    have hfactor' : IsOrthogFactorWithError hR0 (ε / 2)
        (ContinuousLinearMap.id ℝ (BRS.romegaZeroSubspace (ENNReal.ofReal p)) - T)
        ((1 - lam₀) • ContinuousLinearMap.id ℝ (BRS.romegaZeroSubspace (ENNReal.ofReal p))) := by
      simpa only [sub_smul, one_smul] using orthogFactorWithError_id_sub hfactor
    exact Or.inr (isKFactorOfId_of_orthogFactorWithError_smul_id hp hR0 hε0 hε1 h1lam hfactor')

/-- **Theorem 6.5 (`\label{primary fact prop}`, unconditional form)**: uses
`BRS.isOrthogComplemented_romegaZeroSubspace hp`. -/
theorem primary_fact_prop' {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (T : BRS.romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ]
      BRS.romegaZeroSubspace (ENNReal.ofReal p))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    T.IsKFactorOfId
        ((4 / (1 - ε)) * (burkholderPStar p - 1) ^ 2 * (burkholderPStar p / 2) ^ (3 / 2 : ℝ)) ∨
      (ContinuousLinearMap.id ℝ (BRS.romegaZeroSubspace (ENNReal.ofReal p)) - T).IsKFactorOfId
        ((4 / (1 - ε)) * (burkholderPStar p - 1) ^ 2 * (burkholderPStar p / 2) ^ (3 / 2 : ℝ)) :=
  primary_fact_prop hp (BRS.isOrthogComplemented_romegaZeroSubspace hp) T hε0 hε1

/-! ### Part 3: Introduction Theorems A and B (`R_omega_p.tex:226-234`) -/

/-- **Introduction Theorem A (Case `X_{p,w}`, `2 < p`)**: for every `2 < p < ∞` and `(∗)` weight
`w`, the unit vector basis of `RosenthalXpw p w` has the factorization property. -/
theorem intro_theorem_A_xpw {p : ℝ} (hp : 2 < p) [Fact (1 ≤ p)]
    {w : ℕ → ℝ} (hw : IsRosenthalWeight p w) :
    (RosenthalXpw.unitVectorBasis p w).HasFactorizationProperty :=
  RosenthalXpw.hasFactorizationProperty_unitVectorBasis hp hw

/-- **Introduction Theorem A (Dual case `X_{q,w}`, `1 < q < 2`)**: for every `1 < q < 2` and `(∗)`
weight `w` with respect to `p = q / (q - 1)`, the biorthogonal basis of `RosenthalXqw q w` has the
factorization property. -/
theorem intro_theorem_A_xqw {q : ℝ} (hq₁ : 1 < q) (hq₂ : q < 2)
    [Fact (1 ≤ q / (q - 1))] {w : ℕ → ℝ} (hw : IsRosenthalWeight (q / (q - 1)) w) :
    (RosenthalXqw.dualUnitVectorBasis q hq₁ hq₂ w).HasFactorizationProperty :=
  RosenthalXqw.hasFactorizationProperty_dualUnitVectorBasis hq₁ hq₂ hw

/-- **Introduction Theorem A (Case `R_ω^{p,0}`, `1 < p < ∞`)**: for every `1 < p < ∞`, the
standard martingale-difference Haar basis `BRS.romegaBasis p hp` of `R_ω^{p,0}` has the
factorization property. -/
theorem intro_theorem_A_romegaZero {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    (BRS.romegaBasis p hp).HasFactorizationProperty :=
  BRS.hasFactorizationProperty_romegaBasis hp (BRS.isOrthogComplemented_romegaZeroSubspace hp)

/-- **Introduction Theorem B (Case `R_ω^{p,0}`, `1 < p < ∞`)**: for every `1 < p < ∞`, the
space `R_ω^{p,0}` has the primary factorization property. -/
theorem intro_theorem_B_romegaZero {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    HasPrimaryFactorizationProperty ℝ (BRS.romegaZeroSubspace (ENNReal.ofReal p)) := by
  change NormedSpace.HasPrimaryFactorizationProperty ℝ
    (BRS.romegaZeroSubspace (ENNReal.ofReal p))
  rw [NormedSpace.hasPrimaryFactorizationProperty_iff]
  intro T
  rcases primary_fact_prop' hp T (ε := 1 / 2) (by norm_num) (by norm_num) with hT | hIT
  · exact Or.inl hT.isFactorOfId
  · exact Or.inr hIT.isFactorOfId

/-- **Introduction Theorem B (Case `X_{p,w}`, `2 < p < ∞`)**: for every `2 < p < ∞` and `(∗)`
weight `w`, `RosenthalXpw p w` has the primary factorization property. -/
theorem intro_theorem_B_xpw {p : ℝ} (hp : 2 < p) [Fact (1 ≤ p)]
    {w : ℕ → ℝ} (hw : IsRosenthalWeight p w) :
    HasPrimaryFactorizationProperty ℝ (RosenthalXpw p w) := by
  have _ : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  obtain ⟨eR⟩ := romegaZeroSubspace_equiv_rosenthalXp hp
  let eXp : RosenthalXp p ≃L[ℝ] RosenthalXpw p w :=
    RosenthalXpw.equivOfRosenthalWeight hp (isRosenthalWeight_canonicalRosenthalWeight hp) hw
  exact (intro_theorem_B_romegaZero (by linarith)).of_continuousLinearEquiv (eR.trans eXp)

/-- **Introduction Theorem B (Dual case `X_{q,w}`, `1 < q < 2`)**: for every `1 < q < 2` and `(∗)`
weight `w` with respect to `p = q / (q - 1)`, `RosenthalXqw q w` has the primary factorization
property. -/
theorem intro_theorem_B_xqw {q : ℝ} (hq₁ : 1 < q) (hq₂ : q < 2)
    [Fact (1 ≤ q / (q - 1))] {w : ℕ → ℝ} (hw : IsRosenthalWeight (q / (q - 1)) w) :
    HasPrimaryFactorizationProperty ℝ (RosenthalXqw q w) := by
  let p := q / (q - 1)
  have hp : 2 < p := RosenthalXqw.two_lt_conjExponent hq₁ hq₂
  have _ : Fact (1 ≤ ENNReal.ofReal q) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq₁.le⟩
  obtain ⟨eR⟩ := romegaZeroSubspace_equiv_rosenthalXqw hq₁ hq₂
  let eP : RosenthalXpw p (canonicalRosenthalWeight p) ≃L[ℝ] RosenthalXpw p w :=
    RosenthalXpw.equivOfRosenthalWeight hp (isRosenthalWeight_canonicalRosenthalWeight hp) hw
  let eDual : RosenthalXqw q (canonicalRosenthalWeight p) ≃L[ℝ] RosenthalXqw q w :=
    ContinuousLinearEquiv.equivOfInverse
      (ContinuousLinearMap.precomp ℝ (eP.symm : RosenthalXpw p w →L[ℝ]
        RosenthalXpw p (canonicalRosenthalWeight p)))
      (ContinuousLinearMap.precomp ℝ (eP : RosenthalXpw p (canonicalRosenthalWeight p) →L[ℝ]
        RosenthalXpw p w))
      (fun φ ↦ by ext x; simp) (fun ψ ↦ by ext y; simp)
  exact (intro_theorem_B_romegaZero hq₁).of_continuousLinearEquiv (eR.trans eDual)

/-- **Introduction Theorem B (`R_ω^p`, `1 < p < ∞`)**: via
`romegaSubspace_equiv_romegaZeroSubspace`, the full Bourgain–Rosenthal–Schechtman space `R_ω^p`
also has the primary factorization property for all `1 < p < ∞`. -/
theorem intro_theorem_B_romega {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    HasPrimaryFactorizationProperty ℝ (BRS.romegaSubspace (ENNReal.ofReal p)) := by
  obtain ⟨eR⟩ := romegaSubspace_equiv_romegaZeroSubspace hp
  exact (intro_theorem_B_romegaZero hp).of_continuousLinearEquiv eR.symm

/-- **Introduction Theorem B (`R_ω^{2,0}`, `p = 2`)**: via Hilbert-space equivalence
`R_ω^{2,0} ≃L[ℝ] ℓ_2`, `ℓ_2` (and hence `X_{2}`/`R_ω^{2,0}`) has the primary factorization
property, already covered uniformly for all `1 < p < ∞` by `intro_theorem_B_romegaZero`. -/
theorem intro_theorem_B_l2_of_romegaTwo :
    HasPrimaryFactorizationProperty ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  have hfact : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  obtain ⟨e2⟩ := romegaZeroSubspace_two_equiv_l2
  have h2 : HasPrimaryFactorizationProperty ℝ (BRS.romegaZeroSubspace (ENNReal.ofReal 2)) :=
    intro_theorem_B_romegaZero (p := 2) (by norm_num)
  have hEq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  have hAux : ∀ {r : ℝ≥0∞} [Fact (1 ≤ r)],
      r = 2 → HasPrimaryFactorizationProperty ℝ (BRS.romegaZeroSubspace r) →
      HasPrimaryFactorizationProperty ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
    rintro r _ rfl hR
    exact hR.of_continuousLinearEquiv e2
  exact hAux hEq h2

/-! ### Part 4: Concrete non-vacuity witnesses for paper-local hypotheses -/

/-- **Non-vacuity witness for `IsRosenthalWeight`**: for `p = 3 > 2`, `canonicalRosenthalWeight 3`
satisfies `IsRosenthalWeight 3`, and the canonical nonzero basis vector `e₀` of `RosenthalXpw 3 w`
is nonzero. -/
theorem exists_nontrivial_rosenthalWeight_witness :
    let _ : Fact (1 ≤ (3 : ℝ)) := ⟨by norm_num⟩
    let w := canonicalRosenthalWeight 3
    IsRosenthalWeight 3 w ∧
      (RosenthalXpw.unitVectorBasis 3 w).HasFactorizationProperty ∧
      (RosenthalXpw.unitVectorBasis 3 w 0 : RosenthalXpw 3 w) ≠ 0 := by
  have _ : Fact (1 ≤ (3 : ℝ)) := ⟨by norm_num⟩
  have hw : IsRosenthalWeight 3 (canonicalRosenthalWeight 3) :=
    isRosenthalWeight_canonicalRosenthalWeight (by norm_num)
  have hne : (RosenthalXpw.unitVectorBasis 3 (canonicalRosenthalWeight 3) 0 :
      RosenthalXpw 3 (canonicalRosenthalWeight 3)) ≠ 0 := by
    intro h0
    have hval := congrArg (fun x : RosenthalXpw 3 (canonicalRosenthalWeight 3) ↦ x 0) h0
    simp only [RosenthalXpw.unitVectorBasis_apply, RosenthalXpw.single_apply,
      Pi.single_eq_same, RosenthalXpw.coe_zero, Pi.zero_apply] at hval
    norm_num at hval
  exact ⟨hw, intro_theorem_A_xpw (by norm_num) hw, hne⟩

/-- **Non-vacuity witness for `IsRomegaDiagonal`**: on `R_ω^{2,0}`, the scalar operator `T = 2 • id`
is nonzero (`T ≠ 0`), satisfies `IsRomegaDiagonal T`, has all diagonal entries equal to `2`, and
verifies `crucial_theorem'` with `λ₀ = 2`. -/
theorem exists_nontrivial_romegaDiagonal_witness :
    let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
    let T : BRS.romegaZeroSubspace (ENNReal.ofReal 2) →L[ℝ]
        BRS.romegaZeroSubspace (ENNReal.ofReal 2) :=
      (2 : ℝ) • ContinuousLinearMap.id ℝ _
    T ≠ 0 ∧ BRS.IsRomegaDiagonal T ∧
      (∀ x : BRS.DOmegaIdx,
        BRS.romegaDiagEntry (ENNReal.ofReal (2 / (2 - 1))) T x = 2) ∧
      ∃ lam₀ ∈ convexHull ℝ (BRS.romegaDiagSet (ENNReal.ofReal (2 / (2 - 1))) T),
        lam₀ = 2 ∧ IsOrthogFactorWithError (BRS.isOrthogComplemented_romegaZeroSubspace (p := 2)
          (by norm_num)) (1 / 2) T
          (lam₀ • ContinuousLinearMap.id ℝ (BRS.romegaZeroSubspace (ENNReal.ofReal 2))) := by
  let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  let T : BRS.romegaZeroSubspace (ENNReal.ofReal 2) →L[ℝ]
      BRS.romegaZeroSubspace (ENNReal.ofReal 2) :=
    (2 : ℝ) • ContinuousLinearMap.id ℝ _
  let x₀ : BRS.DOmegaIdx :=
    ⟨1, le_rfl, BRS.DyadicIdx.root, BRS.mem_dyadicUpTo.2 (by norm_num)⟩
  have hT_ne : T ≠ 0 := by
    intro h0
    have hvec : T (BRS.romegaHaarZero (ENNReal.ofReal 2) x₀) = 0 := by rw [h0]; rfl
    have hnorm : ‖T (BRS.romegaHaarZero (ENNReal.ofReal 2) x₀)‖ = 0 := by rw [hvec, norm_zero]
    have hlhs : ‖T (BRS.romegaHaarZero (ENNReal.ofReal 2) x₀)‖ = 2 := by
      simp only [T, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
        norm_smul, Real.norm_ofNat]
      have hrom : ‖BRS.romegaHaarZero (ENNReal.ofReal 2) x₀‖ = 1 := by
        rw [show ‖BRS.romegaHaarZero (ENNReal.ofReal 2) x₀‖ =
            ‖(BRS.romegaZeroSubspace (ENNReal.ofReal 2)).subtype
              (BRS.romegaHaarZero (ENNReal.ofReal 2) x₀)‖ from rfl,
          Submodule.subtype_apply, BRS.coe_romegaHaarZero,
          BRS.norm_romegaHaarLp (by norm_num) ENNReal.ofReal_ne_top]
        simp [x₀, BRS.DyadicIdx.measure_def, BRS.DyadicIdx.root_level]
      rw [hrom, mul_one]
    linarith
  have hT_diag : BRS.IsRomegaDiagonal T := by
    rw [BRS.isRomegaDiagonal_def]
    intro x
    exact ⟨2, by simp [T]⟩
  have hentry : ∀ x : BRS.DOmegaIdx,
      BRS.romegaDiagEntry (ENNReal.ofReal (2 / (2 - 1))) T x = 2 := fun x ↦ by
    rw [BRS.romegaDiagEntry_def]
    simp only [T, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      Submodule.coe_smul, BRS.coe_romegaHaarZero, BRS.lpDualPairing_smul_right,
      BRS.lpDualPairing_romegaHaarLp, true_and, ↓reduceIte]
    rw [mul_left_comm, inv_mul_cancel₀ x.interval.measure_pos.ne', mul_one]
  have hconv : (2 : ℝ) ∈ convexHull ℝ (BRS.romegaDiagSet (ENNReal.ofReal (2 / (2 - 1))) T) := by
    apply subset_convexHull ℝ
    rw [BRS.romegaDiagSet_def]
    exact ⟨x₀, hentry x₀⟩
  have hfac : IsOrthogFactorWithError (BRS.isOrthogComplemented_romegaZeroSubspace (p := 2)
      (by norm_num)) (1 / 2) T
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (BRS.romegaZeroSubspace (ENNReal.ofReal 2))) := by
    let hR0 := BRS.isOrthogComplemented_romegaZeroSubspace (p := 2) (by norm_num)
    refine ⟨DistributionalEmbedding.id _ _, ?_⟩
    have hcomp : (DistributionalEmbedding.id (ENNReal.ofReal 2)
        (BRS.romegaZeroSubspace (ENNReal.ofReal 2))).orthogCompress hR0 T = T := by
      rw [show T = (2 : ℝ) • ContinuousLinearMap.id ℝ _ from rfl]
      ext1 u
      rw [DistributionalEmbedding.orthogCompress_apply]
      have hid := (DistributionalEmbedding.id (ENNReal.ofReal 2)
        (BRS.romegaZeroSubspace (ENNReal.ofReal 2))).orthogCompress_id hR0
      have hu := congrArg (fun f ↦ (2 : ℝ) • f u) hid
      rw [ContinuousLinearMap.id_apply, DistributionalEmbedding.orthogCompress_apply] at hu
      have hproj_smul :
          (hR0.of_distributionalIso (DistributionalEmbedding.id _ _).isoRange).orthogProjLp
            (((2 : ℝ) • ContinuousLinearMap.id ℝ _ u).1) =
          (2 : ℝ) •
            (hR0.of_distributionalIso (DistributionalEmbedding.id _ _).isoRange).orthogProjLp
              ((DistributionalEmbedding.id _ _ u).1) := by
        simp [DistributionalEmbedding.id_apply]
      calc (DistributionalEmbedding.id _ _).symmRange
            ⟨(hR0.of_distributionalIso (DistributionalEmbedding.id _ _).isoRange).orthogProjLp
              (((2 : ℝ) • ContinuousLinearMap.id ℝ _ u).1),
              (hR0.of_distributionalIso (DistributionalEmbedding.id _ _).isoRange).orthogProjLp_mem
                _⟩
          = (DistributionalEmbedding.id _ _).symmRange
              ((2 : ℝ) • ⟨(hR0.of_distributionalIso
                (DistributionalEmbedding.id _ _).isoRange).orthogProjLp
                ((DistributionalEmbedding.id _ _ u).1),
                (hR0.of_distributionalIso
                  (DistributionalEmbedding.id _ _).isoRange).orthogProjLp_mem _⟩) :=
            congrArg (DistributionalEmbedding.id _ _).symmRange (Subtype.ext hproj_smul)
        _ = (2 : ℝ) • ContinuousLinearMap.id ℝ _ u := by
            rw [map_smul]; exact hu
    rw [hcomp, sub_self, norm_zero]
    norm_num
  exact ⟨hT_ne, hT_diag, hentry, 2, hconv, rfl, hfac⟩

/-- **Non-vacuity witness for `memonomeno_theorem`**: for `p = 2`, `m = 1`, `M = 11`, `Γ = 1`,
`ε = 10`, all repaired hypotheses of Theorem `\label{memonomeno theorem}` (including `m ≤ M` and
logarithmic separation) are jointly satisfied by a nonzero diagonal operator `T = id ≠ 0` on
`L_2^{11, 0}`. -/
theorem exists_nontrivial_haarDiagonalFin_witness :
    let m : ℕ := 1; let M : ℕ := 11; let Γ : ℝ := 1; let ε : ℝ := 10; let p : ℝ := 2
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by norm_num⟩
    let T : BRS.lpFinZero (ENNReal.ofReal p) M →L[ℝ] BRS.lpFinZero (ENNReal.ofReal p) M :=
      ContinuousLinearMap.id ℝ _
    (1 < p ∧ 1 ≤ m ∧ m ≤ M ∧ 0 < Γ ∧ 0 < ε ∧
      (m : ℝ) + 6 + (m : ℝ) * (4 * Γ / ε) + 3 * Real.logb 2 m + 2 * Real.logb 2 (Γ / ε) < M ∧
      T ≠ 0 ∧ BRS.IsHaarDiagonalFin (ENNReal.ofReal p) (by omega : 1 ≤ M) T ∧ ‖T‖ ≤ Γ) ∧
      ∃ lam₀ ∈ BRS.diagEntryAvgFin (by omega : 1 ≤ M) T,
        IsOrthogFactorWithError
          (BRS.isOrthogComplemented_lpFinZero (ENNReal.ofReal p) ENNReal.ofReal_ne_top m)
          ((burkholderPStar p - 1) * ε) T
          (lam₀ • ContinuousLinearMap.id ℝ (BRS.lpFinZero (ENNReal.ofReal p) m)) := by
  intro m M Γ ε p _ T
  have hlogb_10 : (0 : ℝ) < Real.logb 2 10 :=
    (Real.lt_logb_iff_rpow_lt one_lt_two (by norm_num)).2 (by norm_num)
  have hM_ineq : (m : ℝ) + 6 + (m : ℝ) * (4 * Γ / ε) + 3 * Real.logb 2 m +
      2 * Real.logb 2 (Γ / ε) < M := by
    simp only [m, M, Γ, ε, Nat.cast_one, Nat.cast_ofNat, one_mul, one_div, Real.logb_one,
      mul_zero, add_zero, Real.logb_inv]
    linarith
  have hT_ne : T ≠ 0 := by
    intro h0
    let I₀ : BRS.DyadicIdx := BRS.DyadicIdx.root
    have hI₀ : I₀ ∈ BRS.dyadicUpTo (M - 1) :=
      BRS.mem_dyadicUpTo.2 (by simp [I₀, BRS.DyadicIdx.root_level])
    let v := BRS.haarLpFinZero (ENNReal.ofReal p) (by omega : 1 ≤ M) I₀ hI₀
    have hv : T v = 0 := by rw [h0]; rfl
    have hv1 : T v = v := rfl
    have hnorm : ‖v‖ = 0 := by rw [← hv1, hv, norm_zero]
    change ‖I₀.haarLp (ENNReal.ofReal p)‖ = 0 at hnorm
    rw [BRS.DyadicIdx.haarLp_norm (by norm_num) ENNReal.ofReal_ne_top] at hnorm
    simp [I₀, BRS.DyadicIdx.measure_def, BRS.DyadicIdx.root_level] at hnorm
  have hT_diag : BRS.IsHaarDiagonalFin (ENNReal.ofReal p) (by omega : 1 ≤ M) T :=
    fun I hI ↦ ⟨1, by simp [T]⟩
  have hT_norm : ‖T‖ ≤ Γ :=
    (ContinuousLinearMap.norm_id_le (E := BRS.lpFinZero (ENNReal.ofReal p) M)).trans (by norm_num)
  obtain ⟨lam₀, hlam₀, hfac⟩ := BRS.memonomeno_theorem (by norm_num : 1 < p)
    (by omega : 1 ≤ m) (by omega : m ≤ M) (by norm_num : 0 < Γ) (by norm_num : 0 < ε)
    hM_ineq T hT_diag hT_norm
  exact ⟨⟨by norm_num, by omega, by omega, by norm_num, by norm_num, hM_ineq, hT_ne, hT_diag,
    hT_norm⟩, lam₀, hlam₀, hfac⟩

end Papers.arxiv_2401_09583
