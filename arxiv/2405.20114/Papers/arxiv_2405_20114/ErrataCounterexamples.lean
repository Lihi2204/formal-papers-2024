module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yuan Gao, Sebastian U.
   Stich, "Towards Faster Decentralized Stochastic Optimization with Communication Compression",
   arXiv:2405.20114 (v1), https://arxiv.org/abs/2405.20114. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20114.MotefLyapunov
public import Papers.arxiv_2405_20114.MotefVRLyapunov
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Genuine-Carrier Counterexamples to Statement Discrepancies in `arXiv:2405.20114v1`

Formalization in Lean with standard Lean axioms of non-degenerate two-client (`n = 2`)
genuine-carrier counterexamples under all standing and local assumptions for each of the seven
mathematical discrepancies identified in `arXiv:2405.20114v1`.

In the compiled LaTeX source (`arXiv_new.tex` + `macros.tex` lines 87 and 91, which share the
`lemma` counter between `lemma` and `remark`), `\label{lem:descent_lyapunov_beerm}` compiles as
Lemma 1, the three unlabelled remarks in Section 3 compile as Remarks 2–4, `\label{lem:lemma_B2}`
through `\label{lem:vt_bound}` compile as Lemmas 5–16, `\label{lem:descent_Gt_hat_mvr}` through
`\label{lem:descent_lyapunov_beermvr}` compile as Lemmas 17–20, and line 1587 compiles as
Remark 21.

## Main declarations

* `Papers.arxiv_2405_20114.twoCoinMeasure`, `Papers.arxiv_2405_20114.fourCoinMeasure`,
  `Papers.arxiv_2405_20114.clampUnit`: uniform two-coin and four-coin probability measures and
  unit-interval scalar clamping used in stochastic oracle counterexamples.
* `Papers.arxiv_2405_20114.erratum1_assumption5_missing_square`: refutes the un-squared
  exponent in Assumption 5 (`\label{asmp:avg-smoothness}`, line 396) and its invocation in the
  proof of Lemma 17 at line 1447.
* `Papers.arxiv_2405_20114.erratum2_lemma17_hatG_counterexample`,
  `Papers.arxiv_2405_20114.erratum3_lemma18_tildeG_counterexample`: refute the one-step
  `MoTEF-VR` momentum error bounds in Lemmas 17 and 18 (`\label{lem:descent_Gt_hat_mvr}`, lines
  1421–1464).
* `Papers.arxiv_2405_20114.erratum4_lemma19_mom_bound_counterexample`: refutes the `MoTEF-VR`
  momentum increment bound in Lemma 19 (`\label{lem:mom_bound_mvr}`, lines 1468–1491).
* `Papers.arxiv_2405_20114.motefPrintedMatrixA`,
  `Papers.arxiv_2405_20114.motefPLPrintedWeightVec`,
  `Papers.arxiv_2405_20114.motefPrintedRhsQ`,
  `Papers.arxiv_2405_20114.erratum5_pl_linear_system_row6_counterexample`: refutes row 6 of
  the printed Polyak–Łojasiewicz linear system `((1 - μ η) I - Aᵀ) b ≥ q` (lines 1283–1306) for
  the matrix `A` of `\eqref{eq:njnowoefnwe}` (lines 1005–1064, compiled Eq. `(30)`).
* `Papers.arxiv_2405_20114.erratum6_initial_heterogeneity_counterexample`: refutes `Ω_4^0 = 0`,
  `Φ^0 ≤ 3 F^0`, `Ψ^0 ≤ 3 F^0`, and `F^0`-proportional complexity bounds under heterogeneous
  local objectives initialized at `x^⋆` (lines 352–360, 374–382, 434–440, 1190, 1197, 2055, 2062;
  cf. Remarks 2–4 at lines 363, 384, 443).
* `Papers.arxiv_2405_20114.erratum7_batch_init_counterexamples`: refutes `Φ^0 ≤ 3 F^0` under
  the inverted batch condition `B_init ≥ ⌈L F^0 / σ^2⌉` (lines 352, 374, 1197) and refutes
  `Ψ^0 ≤ 3 F^0` under the `τ`-omitted batch condition `B_init ≥ ⌈σ^2 / (L F^0 α ρ^3)⌉`
  (lines 434, 2060–2062).

## Source correspondence

* Section 3.2–3.3, Theorems 1–3, Remarks 2–4 (lines 363, 384, 443), and Assumption 5:
  `erratum1_assumption5_missing_square`, `erratum6_initial_heterogeneity_counterexample`,
  `erratum7_batch_init_counterexamples`.
* Appendix B (`\label{sec:missing_proofs_motef}`, `\eqref{eq:njnowoefnwe}` lines 1005–1064
  Eq. `(30)`, lines 1190–1198, 1283–1306):
  `erratum5_pl_linear_system_row6_counterexample`,
  `erratum6_initial_heterogeneity_counterexample`, `erratum7_batch_init_counterexamples`.
* Appendix C (`\label{sec:missing_proofs_motef_vr}`, Lemmas 17–19 at lines 1421–1491, Lemma 20
  at line 1576, Remark 21 at line 1587, and lines 2053–2063):
  `erratum2_lemma17_hatG_counterexample`, `erratum3_lemma18_tildeG_counterexample`,
  `erratum4_lemma19_mom_bound_counterexample`, `erratum6_initial_heterogeneity_counterexample`,
  `erratum7_batch_init_counterexamples`.

## Formalization Notes

Provides machine-checked genuine-carrier counterexamples on `n = 2` clients for all seven
compiled discrepancies documented in `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2405_20114

/-! ### Shared 1D Euclidean, Two-Client Mixing, Compressor, and Discrete Measure Helpers -/

section SharedHelpers

private lemma norm_sq_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one]
  simp [sq]

private lemma norm_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by rw [norm_sq_fin1, sq_abs]
  nlinarith [norm_nonneg x, abs_nonneg (x 0)]

private lemma inner_fin1 (x y : EuclideanSpace ℝ (Fin 1)) : ⟪x, y⟫_ℝ = x 0 * y 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]
  simp [mul_comm]

private lemma frobenius_norm_sq_fin1_fin2 (X : Matrix (Fin 1) (Fin 2) ℝ) :
    ‖X‖ ^ 2 = (X 0 0) ^ 2 + (X 0 1) ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_colVec, Fin.sum_univ_two, norm_sq_fin1, norm_sq_fin1,
    colVec_apply, colVec_apply]

private lemma hasLipschitzGrad_quad1 {L a b : ℝ} (ha : 0 ≤ a) (haL : 2 * a ≤ L) :
    TauCeti.HasLipschitzGrad L
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ a * (z 0 + b) ^ 2)
      (fun z ↦ WithLp.toLp 2 (fun _ ↦ (2 * a) * (z 0 + b))) := by
  have hL : 0 ≤ L := by linarith
  refine ⟨hL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
    have hp1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ proj0 z + b) proj0 x :=
      (proj0.hasFDerivAt (x := x)).add_const b
    have hp2 : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ a * ((proj0 z + b) * (proj0 z + b)))
        (a • ((proj0 x + b) • proj0 + (proj0 x + b) • proj0)) x :=
      (hp1.mul hp1).const_mul a
    have hfun : (fun z : EuclideanSpace ℝ (Fin 1) ↦ a * ((proj0 z + b) * (proj0 z + b))) =
        fun z ↦ a * (z 0 + b) ^ 2 := by
      ext z; simp [proj0, sq]
    rw [hfun] at hp2
    refine hp2.congr_fderiv ?_
    ext v
    simp [proj0, inner_fin1]
    ring
  · rw [norm_fin1, norm_fin1]
    have hdiff : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 * a) * (x 0 + b)) -
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 * a) * (y 0 + b))) 0 =
        (2 * a) * (x 0 - y 0) := by
      change (2 * a) * (x 0 + b) - (2 * a) * (y 0 + b) = (2 * a) * (x 0 - y 0)
      ring
    rw [hdiff, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * a)]
    exact mul_le_mul_of_nonneg_right haL (abs_nonneg _)

private lemma isLocalSmooth_half_norm_sq_fin2 :
    IsLocalSmooth 1
      (fun _ : Fin 2 ↦ fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
      (fun _ x ↦ x) := by
  refine isLocalSmooth_iff.2 ⟨zero_lt_one, fun _ ↦ ?_⟩
  have hq := hasLipschitzGrad_quad1 (L := 1) (a := 1 / 2) (b := 0) (by norm_num) (by norm_num)
  have hf : (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (z 0 + 0) ^ 2) =
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
    ext x; rw [norm_sq_fin1, add_zero]
  have hg : (fun z : EuclideanSpace ℝ (Fin 1) ↦
      WithLp.toLp 2 (fun _ ↦ (2 * (1 / 2 : ℝ)) * (z 0 + 0))) = id := by
    ext x j; fin_cases j; change (2 * (1 / 2 : ℝ)) * (x 0 + 0) = x 0; ring
  rwa [hf, hg] at hq

private lemma isPolyakLojasiewicz_half_norm_sq_fin2 :
    TauCeti.IsPolyakLojasiewicz 1 0
      (globalObj (fun _ : Fin 2 ↦ fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2))
      (globalGrad (fun _ : Fin 2 ↦ fun x : EuclideanSpace ℝ (Fin 1) ↦ x)) := by
  refine ⟨zero_lt_one, fun x ↦ ?_⟩
  simp only [globalObj_def, globalGrad_def, Fin.sum_univ_two, Nat.cast_ofNat]
  have hg : ‖(2 : ℝ)⁻¹ • (x + x)‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_fin1, norm_sq_fin1]
    change ((2 : ℝ)⁻¹ * (x 0 + x 0)) ^ 2 = (x 0) ^ 2
    ring
  rw [hg]
  exact ⟨by positivity, by linarith⟩

private lemma globalObj_half_norm_sq_fin2_nonneg (x : EuclideanSpace ℝ (Fin 1)) :
    (0 : ℝ) ≤ globalObj
      (fun _ : Fin 2 ↦ fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x :=
  (isPolyakLojasiewicz_half_norm_sq_fin2.2 x).1

private lemma isMixingMatrix_unif_fin2 :
    IsMixingMatrix (Matrix.of (fun _ _ : Fin 2 ↦ (1 / 2 : ℝ))) 1 := by
  let W := Matrix.of (fun _ _ : Fin 2 ↦ (1 / 2 : ℝ))
  refine isMixingMatrix_iff.2 ⟨?_, ?_, zero_lt_one, le_rfl, fun v hv ↦ ?_⟩
  · ext i j; rfl
  · rw [mem_doublyStochastic]
    refine ⟨fun _ _ ↦ by norm_num [W], ?_, ?_⟩
    · ext i; simp [Matrix.mulVec, dotProduct]
    · ext j; simp [Matrix.vecMul, dotProduct]
  · rw [Fin.sum_univ_two] at hv
    have hmul : WithLp.toLp 2 (W *ᵥ v.ofLp) = 0 := by
      ext i
      change (W *ᵥ v.ofLp) i = 0
      simp only [W, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
      linarith
    rw [hmul, norm_zero, sub_self, zero_mul]

private lemma memLp_of_finite {Ω E : Type*} [TopologicalSpace Ω] [DiscreteTopology Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] [Finite Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} [IsFiniteMeasure μ] (h : Ω → E) :
    MemLp h 2 μ := by
  cases nonempty_fintype Ω
  exact MemLp.of_bound continuous_of_discreteTopology.aestronglyMeasurable (∑ ω : Ω, ‖h ω‖)
    (Filter.Eventually.of_forall fun ω ↦
      Finset.single_le_sum (fun b _ ↦ norm_nonneg (h b)) (Finset.mem_univ ω))

private lemma integrable_of_finite {Ω E : Type*} [TopologicalSpace Ω] [DiscreteTopology Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] [Finite Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} [IsFiniteMeasure μ] (h : Ω → E) :
    Integrable h μ :=
  (memLp_of_finite (μ := μ) h).integrable one_le_two

private lemma stateMemLp_of_finite {d n : ℕ} {Ω : Type*} [TopologicalSpace Ω] [DiscreteTopology Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] [Finite Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (s : Ω → MotefState d n) : StateMemLp s μ :=
  stateMemLp_iff.2 ⟨matrixMemLp_iff.2 fun _ ↦ memLp_of_finite _,
    matrixMemLp_iff.2 fun _ ↦ memLp_of_finite _,
    matrixMemLp_iff.2 fun _ ↦ memLp_of_finite _,
    matrixMemLp_iff.2 fun _ ↦ memLp_of_finite _,
    matrixMemLp_iff.2 fun _ ↦ memLp_of_finite _⟩

private lemma isContractiveCompressor_id {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) :
    IsContractiveCompressor (d := d) (n := n) (fun _ _ _ x ↦ x) μ 1 :=
  isContractiveCompressor_iff.2 ⟨zero_lt_one, le_rfl, fun _ _ Y hY ↦ ⟨hY, by simp⟩⟩

private lemma F_err_add_hatG_add_Omega4_le_motefStdLyapunov {d n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {L fStar ρ τ : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    F_err f fStar μ S t +
        (1 / 500 / ((n : ℝ) ^ 2 * L)) * hatG_err gradF μ S t +
        (1 / 200000 * τ / (ρ * (n : ℝ) * L)) * Omega4_err μ S t ≤
      motefStdLyapunov f gradF L fStar ρ τ μ S t := by
  rw [motefStdLyapunov_def, motefLyapunov_def, motefConstC1_def, motefConstC2_def,
    motefConstC3_def, motefConstC4_def, motefConstC5_def, motefConstC6_def]
  have := tildeG_err_nonneg gradF μ S t
  have := Omega1_err_nonneg μ S t
  have := Omega2_err_nonneg μ S t
  have := Omega3_err_nonneg μ S t
  linarith [show 0 ≤ (13 / 200000 * τ / ((n : ℝ) * L)) * tildeG_err gradF μ S t by positivity,
    show 0 ≤ (1 / 20 * L / (ρ ^ 3 * (n : ℝ) * τ)) * Omega1_err μ S t by positivity,
    show 0 ≤ (1 / 400000 * τ / (ρ * (n : ℝ) * L)) * Omega2_err μ S t by positivity,
    show 0 ≤ (9 / 100 * L / (ρ ^ 3 * (n : ℝ) * τ)) * Omega3_err μ S t by positivity]

private lemma F_err_add_hatG_add_Omega4_le_motefVRStdLyapunov {d n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {fStar ℓ α ρ τ : ℝ} (hℓ : 0 ≤ ℓ) (_hα : 0 ≤ α) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    F_err f fStar μ S t +
        (1 / 500 / (α * ρ ^ 3 * (n : ℝ) * τ * ℓ)) * hatG_err gradF μ S t +
        (1 / 200000 / (ρ * (n : ℝ) * ℓ)) * Omega4_err μ S t ≤
      motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ S t := by
  rw [motefVRStdLyapunov_def, motefVRLyapunov_def, motefVRConstD1_def, motefVRConstD2_def,
    motefVRConstD3_def, motefVRConstD4_def, motefVRConstD5_def, motefVRConstD6_def]
  have := tildeG_err_nonneg gradF μ S t
  have := Omega1_err_nonneg μ S t
  have := Omega2_err_nonneg μ S t
  have := Omega3_err_nonneg μ S t
  linarith [show 0 ≤ (13 / 200000 / ((n : ℝ) * ℓ)) * tildeG_err gradF μ S t by positivity,
    show 0 ≤ (1 / 200 * ℓ / (ρ ^ 3 * (n : ℝ) * τ)) * Omega1_err μ S t by positivity,
    show 0 ≤ (1 / 400000 / (ρ * (n : ℝ) * ℓ)) * Omega2_err μ S t by positivity,
    show 0 ≤ (1 / 100 * ℓ / (ρ ^ 3 * (n : ℝ) * τ)) * Omega3_err μ S t by positivity]

private lemma integral_norm_sum_sq_eq_of_ortho_finite {d : ℕ} {ι Ω : Type*} [Fintype ι]
    [TopologicalSpace Ω] [DiscreteTopology Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [SecondCountableTopology Ω] [Finite Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (V : ι → Ω → EuclideanSpace ℝ (Fin d))
    (hortho : ∀ i j : ι, i ≠ j → (∫ ω, ⟪V i ω, V j ω⟫_ℝ ∂μ) = 0) :
    (∫ ω, ‖∑ i : ι, V i ω‖ ^ 2 ∂μ) = ∑ i : ι, ∫ ω, ‖V i ω‖ ^ 2 ∂μ := by
  have hpoint (ω : Ω) : ‖∑ i : ι, V i ω‖ ^ 2 = ∑ i : ι, ∑ j : ι, ⟪V i ω, V j ω⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  simp_rw [hpoint]
  rw [integral_finsetSum Finset.univ fun _ _ ↦ integrable_of_finite _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun _ _ ↦ integrable_of_finite _,
    Finset.sum_eq_single i]
  · simp_rw [real_inner_self_eq_norm_sq]
  · intro j _ hji; exact hortho i j hji.symm
  · intro h; exact False.elim (h (Finset.mem_univ i))

private lemma hatG_err_batchInitState_eq_of_finite {d n B_init : ℕ} [NeZero B_init]
    {Ω : Type*} [TopologicalSpace Ω] [DiscreteTopology Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] [Finite Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ} (hInit : IsInitBatchGradOracle B_init gradF g_init μ σ)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hvar : ∀ (b : Fin B_init) (i : Fin n),
      (∫ ω, ‖g_init b i ω x₀ - gradF i x₀‖ ^ 2 ∂μ) = σ ^ 2)
    {S : ℕ → Ω → MotefState d n}
    (h0 : ∀ ω, S 0 ω = batchInitState B_init g_init x₀ ω) :
    hatG_err gradF μ S 0 = (n : ℝ) * σ ^ 2 / (B_init : ℝ) := by
  have hB_pos : (0 : ℝ) < B_init := Nat.cast_pos.2 (NeZero.pos B_init)
  have hInit' := isInitBatchGradOracle_iff.1 hInit
  let V : Fin B_init × Fin n → Ω → EuclideanSpace ℝ (Fin d) :=
    fun p ω ↦ g_init p.1 p.2 ω x₀ - gradF p.2 x₀
  have hdiff (ω : Ω) :
      sumCols (gradMatrix gradF (S 0 ω).X) - sumCols (S 0 ω).M =
        -(B_init : ℝ)⁻¹ • ∑ p : Fin B_init × Fin n, V p ω := by
    simp only [h0, batchInitState_X, batchInitState_M, sumCols_def, colVec_gradMatrix,
      colVec_batchAvgGradMatrix, colVec_replicateCol, ← Finset.smul_sum]
    rw [Fintype.sum_prod_type_right (fun p ↦ V p ω)]
    simp_rw [V, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    have hsmul : (B_init : ℝ)⁻¹ • ∑ i : Fin n, (B_init : ℝ) • gradF i x₀ =
        ∑ i : Fin n, gradF i x₀ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, inv_mul_cancel₀ hB_pos.ne', one_smul]
    rw [neg_smul, smul_sub, hsmul, neg_sub]
  have hnorm (ω : Ω) :
      ‖sumCols (gradMatrix gradF (S 0 ω).X) - sumCols (S 0 ω).M‖ ^ 2 =
        (B_init : ℝ)⁻¹ ^ 2 * ‖∑ p : Fin B_init × Fin n, V p ω‖ ^ 2 := by
    rw [hdiff ω, norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.2 hB_pos.le), mul_pow]
  rw [hatG_err_def]
  simp_rw [hnorm]
  rw [integral_const_mul, integral_norm_sum_sq_eq_of_ortho_finite V
    (fun p₁ p₂ hne ↦ hInit'.2.2 p₁.1 p₂.1 p₁.2 p₂.2 hne x₀)]
  have hsum : ∑ p : Fin B_init × Fin n, ∫ ω, ‖V p ω‖ ^ 2 ∂μ =
      (B_init : ℝ) * (n : ℝ) * σ ^ 2 := by
    simp_rw [V, hvar]
    simp [Fintype.card_prod, mul_assoc]
  rw [hsum]
  field_simp [hB_pos.ne']

/-- Uniform probability measure `(1 / 4) • Measure.count` on `Bool × Bool`. -/
def twoCoinMeasure : Measure (Bool × Bool) :=
  (4 : ℝ≥0∞)⁻¹ • Measure.count

/-- Defining formula for `twoCoinMeasure`. -/
theorem twoCoinMeasure_def :
    twoCoinMeasure = (4 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Bool × Bool)) := by rfl

/-- `twoCoinMeasure` is a probability measure on `Bool × Bool`. -/
instance instIsProbabilityMeasureTwoCoinMeasure : IsProbabilityMeasure twoCoinMeasure := by
  constructor
  rw [twoCoinMeasure_def, smul_apply, Measure.count_univ]
  have hcard : ENat.card (Bool × Bool) = 4 := by simp
  rw [hcard]
  change (4 : ℝ≥0∞)⁻¹ * 4 = 1
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma integral_twoCoinMeasure (h : Bool × Bool → ℝ) :
    (∫ ω, h ω ∂twoCoinMeasure) =
      (1 / 4 : ℝ) * (h (true, true) + h (true, false) + h (false, true) + h (false, false)) := by
  rw [twoCoinMeasure_def, integral_smul_measure, integral_fintype (integrable_of_finite h)]
  have hreal (ω : Bool × Bool) : (Measure.count : Measure (Bool × Bool)).real {ω} = 1 := by
    rw [Measure.real, Measure.count_singleton' MeasurableSet.of_discrete, ENNReal.toReal_one]
  simp only [hreal, Fintype.sum_prod_type, Fintype.sum_bool, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

private lemma rademacherSign_not (b : Bool) : rademacherSign (!b) = -rademacherSign b := by
  cases b <;> norm_num [rademacherSign]

private lemma rademacherSign_sq (b : Bool) : rademacherSign b ^ 2 = 1 := by
  cases b <;> norm_num [rademacherSign]

private def twoCoinBit (i : Fin 2) (ω : Bool × Bool) : Bool :=
  if i = 0 then ω.1 else ω.2

private lemma integral_twoCoinMeasure_rademacher (i : Fin 2) :
    (∫ ω, rademacherSign (twoCoinBit i ω) ∂twoCoinMeasure) = 0 := by
  rw [integral_twoCoinMeasure]
  fin_cases i <;> norm_num [twoCoinBit, rademacherSign]

private lemma integral_twoCoinMeasure_rademacher_mul {i j : Fin 2} (hij : i ≠ j) :
    (∫ ω, rademacherSign (twoCoinBit i ω) * rademacherSign (twoCoinBit j ω) ∂twoCoinMeasure) =
      0 := by
  rw [integral_twoCoinMeasure]
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | norm_num [twoCoinBit, rademacherSign]

/-- Uniform probability measure `(1 / 16) • Measure.count` on `(Fin 2 × Fin 2) → Bool`. -/
def fourCoinMeasure : Measure ((Fin 2 × Fin 2) → Bool) :=
  (16 : ℝ≥0∞)⁻¹ • Measure.count

/-- Defining formula for `fourCoinMeasure`. -/
theorem fourCoinMeasure_def :
    fourCoinMeasure =
      (16 : ℝ≥0∞)⁻¹ • (Measure.count : Measure ((Fin 2 × Fin 2) → Bool)) := by rfl

/-- `fourCoinMeasure` is a probability measure on `(Fin 2 × Fin 2) → Bool`. -/
instance instIsProbabilityMeasureFourCoinMeasure : IsProbabilityMeasure fourCoinMeasure := by
  constructor
  rw [fourCoinMeasure_def, smul_apply, Measure.count_univ]
  have hcard : ENat.card ((Fin 2 × Fin 2) → Bool) = 16 := by simp
  rw [hcard]
  change (16 : ℝ≥0∞)⁻¹ * 16 = 1
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma integral_fourCoinMeasure (h : ((Fin 2 × Fin 2) → Bool) → ℝ) :
    (∫ ω, h ω ∂fourCoinMeasure) = (16 : ℝ)⁻¹ * ∑ ω : (Fin 2 × Fin 2) → Bool, h ω := by
  rw [fourCoinMeasure_def, integral_smul_measure, integral_fintype (integrable_of_finite h)]
  have hreal (ω : (Fin 2 × Fin 2) → Bool) :
      (Measure.count : Measure ((Fin 2 × Fin 2) → Bool)).real {ω} = 1 := by
    rw [Measure.real, Measure.count_singleton' MeasurableSet.of_discrete, ENNReal.toReal_one]
  simp [hreal, ENNReal.toReal_inv]

private def flipFourCoin (p : Fin 2 × Fin 2) :
    ((Fin 2 × Fin 2) → Bool) ≃ ((Fin 2 × Fin 2) → Bool) where
  toFun ω q := if q = p then !ω q else ω q
  invFun ω q := if q = p then !ω q else ω q
  left_inv ω := by ext q; by_cases h : q = p <;> simp [h]
  right_inv ω := by ext q; by_cases h : q = p <;> simp [h]

private lemma integral_fourCoinMeasure_rademacher (p : Fin 2 × Fin 2) :
    (∫ ω, rademacherSign (ω p) ∂fourCoinMeasure) = 0 := by
  rw [integral_fourCoinMeasure]
  have hsum := Equiv.sum_comp (flipFourCoin p) (fun ω ↦ rademacherSign (ω p))
  have hneg (ω : (Fin 2 × Fin 2) → Bool) :
      rademacherSign (flipFourCoin p ω p) = -rademacherSign (ω p) := by
    simp [flipFourCoin, rademacherSign_not]
  simp_rw [hneg, Finset.sum_neg_distrib] at hsum
  have hzero : ∑ ω : (Fin 2 × Fin 2) → Bool, rademacherSign (ω p) = 0 := by linarith
  rw [hzero, mul_zero]

private lemma integral_fourCoinMeasure_rademacher_mul {p₁ p₂ : Fin 2 × Fin 2} (hne : p₁ ≠ p₂) :
    (∫ ω, rademacherSign (ω p₁) * rademacherSign (ω p₂) ∂fourCoinMeasure) = 0 := by
  rw [integral_fourCoinMeasure]
  have hsum := Equiv.sum_comp (flipFourCoin p₁)
    (fun ω ↦ rademacherSign (ω p₁) * rademacherSign (ω p₂))
  have hneg (ω : (Fin 2 × Fin 2) → Bool) :
      rademacherSign (flipFourCoin p₁ ω p₁) * rademacherSign (flipFourCoin p₁ ω p₂) =
        -(rademacherSign (ω p₁) * rademacherSign (ω p₂)) := by
    simp [flipFourCoin, hne.symm, rademacherSign_not, neg_mul]
  simp_rw [hneg, Finset.sum_neg_distrib] at hsum
  have hzero :
      ∑ ω : (Fin 2 × Fin 2) → Bool, rademacherSign (ω p₁) * rademacherSign (ω p₂) = 0 := by
    linarith
  rw [hzero, mul_zero]

/-- Projection of a real scalar onto the unit interval `[-1, 1]`. -/
def clampUnit (u : ℝ) : ℝ := max (-1) (min 1 u)

/-- Defining formula for `clampUnit`. -/
theorem clampUnit_def (u : ℝ) : clampUnit u = max (-1) (min 1 u) := by rfl

private lemma clampUnit_bounds (u : ℝ) : -1 ≤ clampUnit u ∧ clampUnit u ≤ 1 := by
  rw [clampUnit_def]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clampUnit_cases (u : ℝ) :
    (u ≤ -1 ∧ clampUnit u = -1) ∨
      (-1 ≤ u ∧ u ≤ 1 ∧ clampUnit u = u) ∨
      (1 ≤ u ∧ clampUnit u = 1) := by
  rcases le_total u (-1) with h1 | h1
  · left
    refine ⟨h1, ?_⟩
    rw [clampUnit_def, min_eq_right (by linarith), max_eq_left h1]
  · rcases le_total u 1 with h2 | h2
    · right; left
      refine ⟨h1, h2, ?_⟩
      rw [clampUnit_def, min_eq_right h2, max_eq_right h1]
    · right; right
      refine ⟨h2, ?_⟩
      rw [clampUnit_def, min_eq_left h2, max_eq_right (by norm_num)]

private lemma abs_clampUnit_sub_le (u v : ℝ) : |clampUnit u - clampUnit v| ≤ |u - v| := by
  rw [abs_le]
  have hu := clampUnit_cases u
  have hv := clampUnit_cases v
  have hle1 := le_abs_self (u - v)
  have hle2 := neg_le_abs (u - v)
  rcases hu with ⟨hu1, hcu⟩ | ⟨hu1, hu2, hcu⟩ | ⟨hu2, hcu⟩ <;>
    rcases hv with ⟨hv1, hcv⟩ | ⟨hv1, hv2, hcv⟩ | ⟨hv2, hcv⟩ <;>
    rw [hcu, hcv] <;> constructor <;> linarith

end SharedHelpers

/-! ### Counterexample 1: Missing Square in Mean-Squared Smoothness -/

/-- On `d = 1, n = 2` with uniform two-client mixing matrix `W = (1 / 2) 1 1ᵀ`, deterministic
quadratic objectives `f_i(x) = (1 / 2) ‖x‖^2`, and noiseless gradient oracles `g_i(x) = x`,
spectral-gap mixing (`ρ = 1`), local `1`-smoothness, zero-variance unbiasedness, and
`1`-mean-squared smoothness hold simultaneously, yet for every `ℓ > 0` there exist `x, y` with
`∫ ‖g_0(x) - g_0(y)‖^2 > ℓ^2 ‖x - y‖`, and at `‖x - y‖ = 1 / 2` one has
`1^2 ‖x - y‖ > 1^2 ‖x - y‖^2`. -/
theorem erratum1_assumption5_missing_square :
    let μ : Measure Unit := Measure.dirac ()
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun _ _ ↦ (1 / 2 : ℝ))
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let gradF : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ x ↦ x
    let g₀ : Fin 2 → Unit → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ x ↦ x
    let xHalf : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    IsProbabilityMeasure μ ∧
      IsMixingMatrix W 1 ∧
      IsLocalSmooth 1 f gradF ∧
      (∀ x, (0 : ℝ) ≤ globalObj f x) ∧
      IsStochasticGradOracle gradF g₀ μ 0 ∧
      IsMeanSquaredSmooth g₀ μ 1 ∧
      (∀ ℓ > 0, ∃ x y : EuclideanSpace ℝ (Fin 1),
        (∫ ω, ‖g₀ 0 ω x - g₀ 0 ω y‖ ^ 2 ∂μ) > ℓ ^ 2 * ‖x - y‖) ∧
      (1 : ℝ) ^ 2 * ‖xHalf - 0‖ > (1 : ℝ) ^ 2 * ‖xHalf - 0‖ ^ 2 := by
  intro μ W f gradF g₀ xHalf
  refine ⟨inferInstance, isMixingMatrix_unif_fin2, isLocalSmooth_half_norm_sq_fin2,
    globalObj_half_norm_sq_fin2_nonneg, ?_, ?_, ?_, ?_⟩
  · refine isStochasticGradOracle_iff.2 ⟨le_rfl, fun _ x ↦ ⟨memLp_const x, fun _ ↦ ?_, ?_⟩⟩
    · simp [g₀, gradF]
    · simp [g₀, gradF]
  · refine isMeanSquaredSmooth_iff.2 ⟨zero_lt_one, fun _ x y ↦ ⟨integrable_of_finite _, ?_⟩⟩
    simp [μ, g₀]
  · intro ℓ _
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ ℓ ^ 2 + 1)
    refine ⟨x, 0, ?_⟩
    have hx0 : x 0 = ℓ ^ 2 + 1 := rfl
    have hpos : 0 < ℓ ^ 2 + 1 := by positivity
    rw [integral_dirac]
    simp only [g₀, sub_zero, norm_fin1, hx0, abs_of_pos hpos]
    nlinarith
  · have hx0 : xHalf 0 = 1 / 2 := rfl
    simp only [sub_zero, norm_fin1, hx0]
    norm_num

/-! ### Counterexamples 2 & 3: Lemmas 17 & 18 (`Ĝ^{t+1}` and `G̃^{t+1}` Bounds in `MoTEF-VR`) -/

section Errata2And3

private def vrCounterexampleOracle :
    ℕ → Fin 2 → Bool × Bool → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun t i ω x ↦ match t with
    | 0 => WithLp.toLp 2 (fun _ ↦
        (if (if i = 0 then ω.1 else ω.2) then (1 : ℝ) else -1) * (9 - clampUnit (x 0)))
    | _ + 1 => 0

private def vrCounterexampleInitState : Bool × Bool → MotefState 1 2 :=
  let m₀ : Matrix (Fin 1) (Fin 2) ℝ := replicateCol (WithLp.toLp 2 (fun _ ↦ (1 / 10 : ℝ)))
  fun _ ↦ ⟨0, 0, m₀, m₀, m₀⟩

private abbrev vrCounterexampleW : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun _ _ ↦ (1 / 2 : ℝ))

private abbrev vrCounterexampleF : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0

private abbrev vrCounterexampleGradF :
    Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0

private abbrev vrCounterexampleC :
    ℕ → Fin 2 → Bool × Bool → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun _ _ _ x ↦ x

private def VRCounterexampleStanding
    (W : Matrix (Fin 2) (Fin 2) ℝ)
    (f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
    (gradF : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (C : ℕ → Fin 2 → Bool × Bool → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (g : ℕ → Fin 2 → Bool × Bool → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (s₀ : Bool × Bool → MotefState 1 2) : Prop :=
  IsMixingMatrix W 1 ∧
    IsLocalSmooth 1 f gradF ∧
    (∀ x, (0 : ℝ) ≤ globalObj f x) ∧
    IsAdaptedContractiveCompressor C twoCoinMeasure (DependsOnHistory s₀ C C g) 1 ∧
    IsAdaptedContractiveCompressor C twoCoinMeasure (DependsOnPostGradHistory s₀ C C g) 1 ∧
    IsAdaptedStochasticGradOracle gradF s₀ C C g twoCoinMeasure 10 ∧
    IsAdaptedMeanSquaredSmooth s₀ C C g twoCoinMeasure 1 ∧
    StateMemLp s₀ twoCoinMeasure ∧
    (∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M)

private lemma vrCounterexample_oracles_and_step :
    let W := vrCounterexampleW
    let f := vrCounterexampleF
    let gradF := vrCounterexampleGradF
    let C := vrCounterexampleC
    let g := vrCounterexampleOracle
    let s₀ := vrCounterexampleInitState
    let S := motefVRIter (1 / 2) 10 (1 / 10) W C C g s₀
    VRCounterexampleStanding W f gradF C g s₀ ∧
      (∫ ω, ‖(S 1 ω).X - (S 0 ω).X‖ ^ 2 ∂twoCoinMeasure) = 2 ∧
      hatG_err gradF twoCoinMeasure S 0 = 1 / 25 ∧
      tildeG_err gradF twoCoinMeasure S 0 = 1 / 50 ∧
      hatG_err gradF twoCoinMeasure S 1 = 18131 / 2500 ∧
      tildeG_err gradF twoCoinMeasure S 1 = 36181 / 5000 := by
  intro W f gradF C g s₀ S
  have hL : IsLocalSmooth 1 f gradF := by
    refine isLocalSmooth_iff.2 ⟨zero_lt_one, fun _ ↦ ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩⟩
    · simpa [f, gradF] using (hasFDerivAt_const (0 : ℝ) x)
    · simp [gradF]
  have hsame0 (ω₁ ω₂ : Bool × Bool) : SameHistory s₀ C C g 0 ω₁ ω₂ :=
    sameHistory_iff.2 ⟨rfl, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  have hg0 (i : Fin 2) (ω : Bool × Bool) (x : EuclideanSpace ℝ (Fin 1)) :
      (g 0 i ω x) 0 = rademacherSign (twoCoinBit i ω) * (9 - clampUnit (x 0)) := rfl
  have hG : IsAdaptedStochasticGradOracle gradF s₀ C C g twoCoinMeasure 10 := by
    refine isAdaptedStochasticGradOracle_iff.2 ⟨by norm_num, fun t i Y U _ _ hdY hdU ↦ ?_,
      fun t i j hij Y₁ Y₂ _ _ hdY₁ hdY₂ ↦ ?_⟩
    · refine ⟨memLp_of_finite _, memLp_of_finite _, ?_, ?_⟩
      · cases t with
        | zero =>
          rw [dependsOnHistory_def] at hdY hdU
          have hpoint (ω : Bool × Bool) :
              ⟪U ω, g 0 i ω (Y ω) - gradF i (Y ω)⟫_ℝ =
                (U (true, true) 0 * (9 - clampUnit (Y (true, true) 0))) *
                  rademacherSign (twoCoinBit i ω) := by
            rw [hdY (hsame0 ω (true, true)), hdU (hsame0 ω (true, true))]
            simp only [gradF, sub_zero, inner_fin1, hg0]
            ring
          simp_rw [hpoint]
          rw [integral_const_mul, integral_twoCoinMeasure_rademacher i, mul_zero]
        | succ _ => simp [g, vrCounterexampleOracle, gradF]
      · cases t with
        | zero =>
          have hle (ω : Bool × Bool) :
              ‖g 0 i ω (Y ω) - gradF i (Y ω)‖ ^ 2 ≤ (10 : ℝ) ^ 2 := by
            have hb := clampUnit_bounds (Y ω 0)
            simp only [gradF, sub_zero, norm_sq_fin1, hg0]
            rw [mul_pow, rademacherSign_sq, one_mul]
            nlinarith
          exact (integral_mono (integrable_of_finite _) (integrable_const _) hle).trans_eq
            (by simp [integral_const])
        | succ _ => simp [g, vrCounterexampleOracle, gradF]
    · cases t with
      | zero =>
        rw [dependsOnHistory_def] at hdY₁ hdY₂
        have hpoint (ω : Bool × Bool) :
            ⟪g 0 i ω (Y₁ ω) - gradF i (Y₁ ω), g 0 j ω (Y₂ ω) - gradF j (Y₂ ω)⟫_ℝ =
              ((9 - clampUnit (Y₁ (true, true) 0)) * (9 - clampUnit (Y₂ (true, true) 0))) *
                (rademacherSign (twoCoinBit i ω) * rademacherSign (twoCoinBit j ω)) := by
          rw [hdY₁ (hsame0 ω (true, true)), hdY₂ (hsame0 ω (true, true))]
          simp only [gradF, sub_zero, inner_fin1, hg0]
          ring
        simp_rw [hpoint]
        rw [integral_const_mul, integral_twoCoinMeasure_rademacher_mul hij, mul_zero]
      | succ _ => simp [g, vrCounterexampleOracle, gradF]
  have hMS : IsAdaptedMeanSquaredSmooth s₀ C C g twoCoinMeasure 1 := by
    refine isAdaptedMeanSquaredSmooth_iff.2 ⟨zero_lt_one, fun t i Xv Yv _ _ _ _ ↦ ?_⟩
    cases t with
    | zero =>
      rw [one_pow, one_mul]
      refine integral_mono (integrable_of_finite _) (integrable_of_finite _) fun ω ↦ ?_
      rw [norm_sq_fin1, norm_sq_fin1]
      have hlip := abs_clampUnit_sub_le (Xv ω 0) (Yv ω 0)
      have hsq : |clampUnit (Xv ω 0) - clampUnit (Yv ω 0)| ^ 2 ≤ |Xv ω 0 - Yv ω 0| ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hlip 2
      rw [sq_abs, sq_abs] at hsq
      have hval : ((g 0 i ω (Xv ω) - g 0 i ω (Yv ω)) 0) ^ 2 =
          (clampUnit (Xv ω 0) - clampUnit (Yv ω 0)) ^ 2 := by
        simp only [PiLp.sub_apply, hg0]
        have hrad := rademacherSign_sq (twoCoinBit i ω)
        linear_combination (clampUnit (Yv ω 0) - clampUnit (Xv ω 0)) ^ 2 * hrad
      exact hval.trans_le hsq
    | succ _ =>
      simp only [g, vrCounterexampleOracle, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, integral_zero]
      exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hX0 (ω : Bool × Bool) (i : Fin 2) : (S 0 ω).X 0 i = 0 := by
    simp only [S, motefVRIter_zero, s₀, vrCounterexampleInitState, Matrix.zero_apply]
  have hM0 (ω : Bool × Bool) (i : Fin 2) : (S 0 ω).M 0 i = 1 / 10 := by
    simp only [S, motefVRIter_zero, s₀, vrCounterexampleInitState, replicateCol_apply]
  have hX1 (ω : Bool × Bool) (i : Fin 2) : (S 1 ω).X 0 i = -1 := by
    simp only [S, motefVRIter_succ, motefVRIter_zero, motefVRStep_def, trackingStep_X,
      nextX_def, s₀, vrCounterexampleInitState, Matrix.zero_mul, smul_zero, add_zero, zero_sub,
      Matrix.neg_apply, Matrix.smul_apply, replicateCol_apply, smul_eq_mul]
    norm_num
  have hM1 (ω : Bool × Bool) (i : Fin 2) :
      (S 1 ω).M 0 i = if twoCoinBit i ω then 199 / 100 else -181 / 100 := by
    have hstep : colVec (S 1 ω).M i =
        g 0 i ω (colVec (S 1 ω).X i) +
          (1 - (1 / 10 : ℝ)) • (colVec (S 0 ω).M i - g 0 i ω (colVec (S 0 ω).X i)) := by
      simp only [S, motefVRIter_succ, motefVRStep_def, trackingStep_M, trackingStep_X,
        colVec_add, colVec_smul, colVec_sub, colVec_stochGradMatrix]
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hstep
    simp only [colVec_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      hg0, hX1 ω i, hX0 ω i, hM0 ω i] at hcoord
    rw [hcoord]
    cases twoCoinBit i ω <;> norm_num [rademacherSign, clampUnit_def]
  have hgrad0 (M : Matrix (Fin 1) (Fin 2) ℝ) (i : Fin 2) : (gradMatrix gradF M) 0 i = 0 := by
    simp [gradMatrix_def, gradF]
  refine ⟨⟨isMixingMatrix_unif_fin2, hL, fun _ ↦ by simp [globalObj_def, f],
    (isContractiveCompressor_id twoCoinMeasure).isAdaptedContractiveCompressor _,
    (isContractiveCompressor_id twoCoinMeasure).isAdaptedContractiveCompressor _,
    hG, hMS, stateMemLp_of_finite s₀, fun _ ↦ rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [integral_twoCoinMeasure]
    simp only [frobenius_norm_sq_fin1_fin2, Matrix.sub_apply, hX1, hX0]
    norm_num
  · rw [hatG_err_def, integral_twoCoinMeasure]
    simp only [norm_sq_fin1, PiLp.sub_apply, sumCols_apply, Fin.sum_univ_two, hgrad0, hM0]
    norm_num
  · rw [tildeG_err_def, integral_twoCoinMeasure]
    simp only [frobenius_norm_sq_fin1_fin2, Matrix.sub_apply, hgrad0, hM0]
    norm_num
  · rw [hatG_err_def, integral_twoCoinMeasure]
    simp only [norm_sq_fin1, PiLp.sub_apply, sumCols_apply, Fin.sum_univ_two, hgrad0, hM1,
      twoCoinBit, ↓reduceIte, Fin.one_eq_zero_iff]
    norm_num
  · rw [tildeG_err_def, integral_twoCoinMeasure]
    simp only [frobenius_norm_sq_fin1_fin2, Matrix.sub_apply, hgrad0, hM1,
      twoCoinBit, ↓reduceIte, Fin.one_eq_zero_iff]
    norm_num

/-- Genuine-carrier counterexample on `d = 1, n = 2, Ω = Bool × Bool` satisfying all standing and
local hypotheses of `MoTEF-VR` (`σ = 10, ℓ = 1, α = 1, ρ = 1`) for which `Ĝ^1 = 18131 / 2500`
strictly exceeds `(1 - λ) Ĝ^0 + 2 λ^2 n σ^2 + ℓ^2 𝔼[‖X^1 - X^0‖_F^2] = 1509 / 250` (and a fortiori
the `3 / 2` variant `1259 / 250`). -/
theorem erratum2_lemma17_hatG_counterexample :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun _ _ ↦ (1 / 2 : ℝ))
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
    let gradF : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let C : ℕ → Fin 2 → Bool × Bool → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ _ x ↦ x
    let g : ℕ → Fin 2 → Bool × Bool → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun t i ω x ↦ match t with
        | 0 => WithLp.toLp 2 (fun _ ↦
            (if (if i = 0 then ω.1 else ω.2) then (1 : ℝ) else -1) * (9 - clampUnit (x 0)))
        | _ + 1 => 0
    let m₀ : Matrix (Fin 1) (Fin 2) ℝ := replicateCol (WithLp.toLp 2 (fun _ ↦ (1 / 10 : ℝ)))
    let s₀ : Bool × Bool → MotefState 1 2 := fun _ ↦ ⟨0, 0, m₀, m₀, m₀⟩
    let γ : ℝ := 1 / 2
    let η : ℝ := 10
    let lmb : ℝ := 1 / 10
    let S := motefVRIter γ η lmb W C C g s₀
    IsProbabilityMeasure twoCoinMeasure ∧
      IsMixingMatrix W 1 ∧
      IsLocalSmooth 1 f gradF ∧
      (∀ x, (0 : ℝ) ≤ globalObj f x) ∧
      IsAdaptedContractiveCompressor C twoCoinMeasure (DependsOnHistory s₀ C C g) 1 ∧
      IsAdaptedContractiveCompressor C twoCoinMeasure (DependsOnPostGradHistory s₀ C C g) 1 ∧
      IsAdaptedStochasticGradOracle gradF s₀ C C g twoCoinMeasure 10 ∧
      IsAdaptedMeanSquaredSmooth s₀ C C g twoCoinMeasure 1 ∧
      StateMemLp s₀ twoCoinMeasure ∧
      (∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M) ∧
      0 < γ ∧ γ ≤ 1 ∧ 0 < lmb ∧ lmb < 1 ∧ 0 ≤ η ∧
      hatG_err gradF twoCoinMeasure S 1 >
        (1 - lmb) * hatG_err gradF twoCoinMeasure S 0 + 2 * lmb ^ 2 * (2 : ℝ) * (10 : ℝ) ^ 2 +
          (1 : ℝ) ^ 2 * (∫ ω, ‖(S 1 ω).X - (S 0 ω).X‖ ^ 2 ∂twoCoinMeasure) ∧
      hatG_err gradF twoCoinMeasure S 1 >
        (1 - lmb) * hatG_err gradF twoCoinMeasure S 0 +
          (3 / 2) * lmb ^ 2 * (2 : ℝ) * (10 : ℝ) ^ 2 +
          (1 : ℝ) ^ 2 * (∫ ω, ‖(S 1 ω).X - (S 0 ω).X‖ ^ 2 ∂twoCoinMeasure) := by
  intro W f gradF C g m₀ s₀ γ η lmb S
  obtain ⟨⟨hW, hL, hf0, hCh, hCg, hG, hMS, hMem, hVM⟩, hX, hhat0, _, hhat1, _⟩ :=
    vrCounterexample_oracles_and_step
  have hS : S = motefVRIter (1 / 2) 10 (1 / 10) vrCounterexampleW vrCounterexampleC
      vrCounterexampleC vrCounterexampleOracle vrCounterexampleInitState := rfl
  refine ⟨inferInstance, hW, hL, hf0, hCh, hCg, hG, hMS, hMem, hVM,
    by norm_num [γ], by norm_num [γ], by norm_num [lmb], by norm_num [lmb], by norm_num [η],
    ?_, ?_⟩ <;>
  · change hatG_err vrCounterexampleGradF twoCoinMeasure S 1 >
      (1 - lmb) * hatG_err vrCounterexampleGradF twoCoinMeasure S 0 + _ +
        _ * (∫ ω, ‖(S 1 ω).X - (S 0 ω).X‖ ^ 2 ∂twoCoinMeasure)
    rw [hS, hhat1, hhat0, hX]
    norm_num [lmb]

/-- Genuine-carrier counterexample on `d = 1, n = 2, Ω = Bool × Bool` satisfying all standing and
local hypotheses of `MoTEF-VR` (`σ = 10, ℓ = 1, α = 1, ρ = 1`) for which `G̃^1 = 36181 / 5000`
strictly exceeds `(1 - λ) G̃^0 + 2 λ^2 n σ^2 + ℓ^2 𝔼[‖X^1 - X^0‖_F^2] = 3009 / 500` (and a fortiori
the `3 / 2` variant `2509 / 500`). -/
theorem erratum3_lemma18_tildeG_counterexample :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun _ _ ↦ (1 / 2 : ℝ))
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
    let gradF : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let C : ℕ → Fin 2 → Bool × Bool → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ _ x ↦ x
    let g : ℕ → Fin 2 → Bool × Bool → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun t i ω x ↦ match t with
        | 0 => WithLp.toLp 2 (fun _ ↦
            (if (if i = 0 then ω.1 else ω.2) then (1 : ℝ) else -1) * (9 - clampUnit (x 0)))
        | _ + 1 => 0
    let m₀ : Matrix (Fin 1) (Fin 2) ℝ := replicateCol (WithLp.toLp 2 (fun _ ↦ (1 / 10 : ℝ)))
    let s₀ : Bool × Bool → MotefState 1 2 := fun _ ↦ ⟨0, 0, m₀, m₀, m₀⟩
    let γ : ℝ := 1 / 2
    let η : ℝ := 10
    let lmb : ℝ := 1 / 10
    let S := motefVRIter γ η lmb W C C g s₀
    IsProbabilityMeasure twoCoinMeasure ∧
      IsMixingMatrix W 1 ∧
      IsLocalSmooth 1 f gradF ∧
      (∀ x, (0 : ℝ) ≤ globalObj f x) ∧
      IsAdaptedContractiveCompressor C twoCoinMeasure (DependsOnHistory s₀ C C g) 1 ∧
      IsAdaptedContractiveCompressor C twoCoinMeasure (DependsOnPostGradHistory s₀ C C g) 1 ∧
      IsAdaptedStochasticGradOracle gradF s₀ C C g twoCoinMeasure 10 ∧
      IsAdaptedMeanSquaredSmooth s₀ C C g twoCoinMeasure 1 ∧
      StateMemLp s₀ twoCoinMeasure ∧
      (∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M) ∧
      0 < γ ∧ γ ≤ 1 ∧ 0 < lmb ∧ lmb < 1 ∧ 0 ≤ η ∧
      tildeG_err gradF twoCoinMeasure S 1 >
        (1 - lmb) * tildeG_err gradF twoCoinMeasure S 0 + 2 * lmb ^ 2 * (2 : ℝ) * (10 : ℝ) ^ 2 +
          (1 : ℝ) ^ 2 * (∫ ω, ‖(S 1 ω).X - (S 0 ω).X‖ ^ 2 ∂twoCoinMeasure) ∧
      tildeG_err gradF twoCoinMeasure S 1 >
        (1 - lmb) * tildeG_err gradF twoCoinMeasure S 0 +
          (3 / 2) * lmb ^ 2 * (2 : ℝ) * (10 : ℝ) ^ 2 +
          (1 : ℝ) ^ 2 * (∫ ω, ‖(S 1 ω).X - (S 0 ω).X‖ ^ 2 ∂twoCoinMeasure) := by
  intro W f gradF C g m₀ s₀ γ η lmb S
  obtain ⟨⟨hW, hL, hf0, hCh, hCg, hG, hMS, hMem, hVM⟩, hX, _, htil0, _, htil1⟩ :=
    vrCounterexample_oracles_and_step
  have hS : S = motefVRIter (1 / 2) 10 (1 / 10) vrCounterexampleW vrCounterexampleC
      vrCounterexampleC vrCounterexampleOracle vrCounterexampleInitState := rfl
  refine ⟨inferInstance, hW, hL, hf0, hCh, hCg, hG, hMS, hMem, hVM,
    by norm_num [γ], by norm_num [γ], by norm_num [lmb], by norm_num [lmb], by norm_num [η],
    ?_, ?_⟩ <;>
  · change tildeG_err vrCounterexampleGradF twoCoinMeasure S 1 >
      (1 - lmb) * tildeG_err vrCounterexampleGradF twoCoinMeasure S 0 + _ +
        _ * (∫ ω, ‖(S 1 ω).X - (S 0 ω).X‖ ^ 2 ∂twoCoinMeasure)
    rw [hS, htil1, htil0, hX]
    norm_num [lmb]

end Errata2And3

/-! ### Counterexample 4: Lemma 19 (`𝔼[‖M^{t+1} - M^t‖_F^2]` Momentum Increment Bound) -/

/-- Deterministic counterexample on `d = 1, n = 2, Ω = Unit` with uniform mixing matrix
`W = (1 / 2) 1 1ᵀ` (`ρ = 1`), quadratic objectives `f_i(x) = (1 / 2) ‖x‖^2` (`σ = 0, ℓ = 1`),
and `γ = 1 / 2, η = 1 / 10, λ = 1 / 2`, where
`𝔼[‖M^1 - M^0‖_F^2] = 72 > 54 = λ^2 G̃^0 + 2 λ^2 n σ^2 + 2 ℓ^2 𝔼[‖X^1 - X^0‖_F^2]`. -/
theorem erratum4_lemma19_mom_bound_counterexample :
    let μ : Measure Unit := Measure.dirac ()
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun _ _ ↦ (1 / 2 : ℝ))
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let gradF : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ x ↦ x
    let C : ℕ → Fin 2 → Unit → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ _ x ↦ x
    let g : ℕ → Fin 2 → Unit → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ _ x ↦ x
    let m₀ : Matrix (Fin 1) (Fin 2) ℝ := replicateCol (WithLp.toLp 2 (fun _ ↦ (-10 : ℝ)))
    let s₀ : Unit → MotefState 1 2 := fun _ ↦ ⟨0, 0, m₀, m₀, m₀⟩
    let γ : ℝ := 1 / 2
    let η : ℝ := 1 / 10
    let lmb : ℝ := 1 / 2
    let S := motefVRIter γ η lmb W C C g s₀
    IsProbabilityMeasure μ ∧
      IsMixingMatrix W 1 ∧
      IsLocalSmooth 1 f gradF ∧
      (∀ x, (0 : ℝ) ≤ globalObj f x) ∧
      IsAdaptedContractiveCompressor C μ (DependsOnHistory s₀ C C g) 1 ∧
      IsAdaptedContractiveCompressor C μ (DependsOnPostGradHistory s₀ C C g) 1 ∧
      IsAdaptedStochasticGradOracle gradF s₀ C C g μ 0 ∧
      IsAdaptedMeanSquaredSmooth s₀ C C g μ 1 ∧
      StateMemLp s₀ μ ∧
      (∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M) ∧
      0 < γ ∧ γ ≤ 1 ∧ 0 < lmb ∧ lmb < 1 ∧ 0 ≤ η ∧
      (∫ ω, ‖(S 1 ω).M - (S 0 ω).M‖ ^ 2 ∂μ) = 72 ∧
      lmb ^ 2 * tildeG_err gradF μ S 0 + 2 * lmb ^ 2 * (2 : ℝ) * (0 : ℝ) ^ 2 +
        2 * (1 : ℝ) ^ 2 * (∫ ω, ‖(S 1 ω).X - (S 0 ω).X‖ ^ 2 ∂μ) = 54 ∧
      (∫ ω, ‖(S 1 ω).M - (S 0 ω).M‖ ^ 2 ∂μ) >
        lmb ^ 2 * tildeG_err gradF μ S 0 + 2 * lmb ^ 2 * (2 : ℝ) * (0 : ℝ) ^ 2 +
          2 * (1 : ℝ) ^ 2 * (∫ ω, ‖(S 1 ω).X - (S 0 ω).X‖ ^ 2 ∂μ) := by
  intro μ W f gradF C g m₀ s₀ γ η lmb S
  have hG : IsAdaptedStochasticGradOracle gradF s₀ C C g μ 0 :=
    isAdaptedStochasticGradOracle_iff.2 ⟨le_rfl,
      fun _ _ _ _ _ _ _ _ ↦ ⟨memLp_of_finite _, memLp_of_finite _,
        by simp [g, gradF], by simp [g, gradF]⟩,
      fun _ _ _ _ _ _ _ _ _ _ ↦ by simp [g, gradF]⟩
  have hMS : IsAdaptedMeanSquaredSmooth s₀ C C g μ 1 :=
    isAdaptedMeanSquaredSmooth_iff.2 ⟨zero_lt_one, fun _ _ _ _ _ _ _ _ ↦ by simp [g]⟩
  have hMdiff : (∫ ω, ‖(S 1 ω).M - (S 0 ω).M‖ ^ 2 ∂μ) = 72 := by
    rw [integral_dirac, frobenius_norm_sq_fin1_fin2]
    simp only [S, motefVRIter_succ, motefVRIter_zero, motefVRStep_def, trackingStep_M,
      stochGradMatrix_def, g, s₀, m₀, nextX_def, γ, η, lmb, Matrix.zero_mul, smul_zero,
      add_zero, zero_sub, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.neg_apply, ofCols_apply, colVec_apply, replicateCol_apply, Matrix.zero_apply,
      smul_eq_mul]
    norm_num
  have hrhs : lmb ^ 2 * tildeG_err gradF μ S 0 + 2 * lmb ^ 2 * (2 : ℝ) * (0 : ℝ) ^ 2 +
      2 * (1 : ℝ) ^ 2 * (∫ ω, ‖(S 1 ω).X - (S 0 ω).X‖ ^ 2 ∂μ) = 54 := by
    rw [tildeG_err_def, integral_dirac, integral_dirac, frobenius_norm_sq_fin1_fin2,
      frobenius_norm_sq_fin1_fin2]
    simp only [S, motefVRIter_succ, motefVRIter_zero, motefVRStep_def, trackingStep_X,
      gradMatrix_def, gradF, s₀, m₀, nextX_def, γ, η, lmb, Matrix.zero_mul, smul_zero,
      add_zero, zero_sub, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      ofCols_apply, colVec_apply, replicateCol_apply, Matrix.zero_apply, smul_eq_mul]
    norm_num
  refine ⟨inferInstance, isMixingMatrix_unif_fin2, isLocalSmooth_half_norm_sq_fin2,
    globalObj_half_norm_sq_fin2_nonneg,
    (isContractiveCompressor_id μ).isAdaptedContractiveCompressor _,
    (isContractiveCompressor_id μ).isAdaptedContractiveCompressor _,
    hG, hMS, stateMemLp_of_finite s₀, fun _ ↦ rfl,
    by norm_num [γ], by norm_num [γ], by norm_num [lmb], by norm_num [lmb], by norm_num [η],
    hMdiff, hrhs, by linarith⟩

/-! ### Counterexample 5: Row 6 of the Printed Polyak–Łojasiewicz Linear System (Eq. `(30)`) -/

/-- The `6 × 6` Lyapunov transition matrix `A` on `[Ĝ^t, G̃^t, Ω_1^t, Ω_2^t, Ω_3^t, Ω_4^t]ᵀ`
parameterized by `C_W = σ_max^2(W - I) ≥ 0`. -/
def motefPrintedMatrixA (L α ρ γ η lmb n C_W : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 - lmb
    | 0, 2 => 3 * L ^ 2 * n * γ ^ 2 * C_W / lmb
    | 0, 4 => 3 * L ^ 2 * n * γ ^ 2 * C_W / lmb
    | 0, 5 => 3 * L ^ 2 * n * η ^ 2 / lmb
    | 1, 1 => 1 - lmb
    | 1, 2 => 3 * L ^ 2 * γ ^ 2 * C_W / lmb
    | 1, 4 => 3 * L ^ 2 * γ ^ 2 * C_W / lmb
    | 1, 5 => 3 * L ^ 2 * η ^ 2 / lmb
    | 2, 2 => 1 - α / 2 + 6 * γ ^ 2 * C_W / α
    | 2, 4 => 6 * γ ^ 2 * C_W / α
    | 2, 5 => 6 * η ^ 2 / α
    | 3, 1 => 6 * lmb ^ 2 / α
    | 3, 2 => 36 * lmb ^ 2 * γ ^ 2 * L ^ 2 * C_W / α
    | 3, 3 => 1 - α / 2 + 6 * γ ^ 2 * C_W / α
    | 3, 4 => 36 * lmb ^ 2 * γ ^ 2 * L ^ 2 * C_W / α
    | 3, 5 => 6 * γ ^ 2 * C_W / α + 36 * lmb ^ 2 * η ^ 2 * L ^ 2 / α
    | 4, 2 => 6 * γ * C_W / ρ
    | 4, 4 => 1 - γ * ρ / 2
    | 4, 5 => 6 * η ^ 2 / (γ * ρ)
    | 5, 1 => 12 * lmb ^ 2 / (γ * ρ)
    | 5, 2 => 36 * γ * lmb ^ 2 * L ^ 2 * C_W / ρ
    | 5, 3 => 6 * γ * C_W / ρ
    | 5, 4 => 36 * γ * lmb ^ 2 * L ^ 2 * C_W / ρ
    | 5, 5 => 1 - γ * ρ / 2 + 36 * η ^ 2 * lmb ^ 2 * L ^ 2 / (γ * ρ)
    | _, _ => 0

/-- Defining formula for `motefPrintedMatrixA`. -/
theorem motefPrintedMatrixA_def (L α ρ γ η lmb n C_W : ℝ) (i j : Fin 6) :
    motefPrintedMatrixA L α ρ γ η lmb n C_W i j =
      match i.val, j.val with
      | 0, 0 => 1 - lmb
      | 0, 2 => 3 * L ^ 2 * n * γ ^ 2 * C_W / lmb
      | 0, 4 => 3 * L ^ 2 * n * γ ^ 2 * C_W / lmb
      | 0, 5 => 3 * L ^ 2 * n * η ^ 2 / lmb
      | 1, 1 => 1 - lmb
      | 1, 2 => 3 * L ^ 2 * γ ^ 2 * C_W / lmb
      | 1, 4 => 3 * L ^ 2 * γ ^ 2 * C_W / lmb
      | 1, 5 => 3 * L ^ 2 * η ^ 2 / lmb
      | 2, 2 => 1 - α / 2 + 6 * γ ^ 2 * C_W / α
      | 2, 4 => 6 * γ ^ 2 * C_W / α
      | 2, 5 => 6 * η ^ 2 / α
      | 3, 1 => 6 * lmb ^ 2 / α
      | 3, 2 => 36 * lmb ^ 2 * γ ^ 2 * L ^ 2 * C_W / α
      | 3, 3 => 1 - α / 2 + 6 * γ ^ 2 * C_W / α
      | 3, 4 => 36 * lmb ^ 2 * γ ^ 2 * L ^ 2 * C_W / α
      | 3, 5 => 6 * γ ^ 2 * C_W / α + 36 * lmb ^ 2 * η ^ 2 * L ^ 2 / α
      | 4, 2 => 6 * γ * C_W / ρ
      | 4, 4 => 1 - γ * ρ / 2
      | 4, 5 => 6 * η ^ 2 / (γ * ρ)
      | 5, 1 => 12 * lmb ^ 2 / (γ * ρ)
      | 5, 2 => 36 * γ * lmb ^ 2 * L ^ 2 * C_W / ρ
      | 5, 3 => 6 * γ * C_W / ρ
      | 5, 4 => 36 * γ * lmb ^ 2 * L ^ 2 * C_W / ρ
      | 5, 5 => 1 - γ * ρ / 2 + 36 * η ^ 2 * lmb ^ 2 * L ^ 2 / (γ * ρ)
      | _, _ => 0 := by rfl

/-- Printed Polyak–Łojasiewicz Lyapunov weight vector `b` with `(b_1, …, b_6) =
(1 / 250, 13 / 200000, 1 / 20, 1 / 400000, 2, 1 / 200000)`. -/
def motefPLPrintedWeightVec (L ρ τ n : ℝ) (i : Fin 6) : ℝ :=
  match i.val with
  | 0 => (1 / 250) / (n ^ 2 * L)
  | 1 => (13 / 200000) * τ / (n * L)
  | 2 => (1 / 20) * L / (ρ ^ 3 * n * τ)
  | 3 => (1 / 400000) * τ / (ρ * n * L)
  | 4 => 2 * L / (ρ ^ 3 * n * τ)
  | _ => (1 / 200000) * τ / (ρ * n * L)

/-- Defining formula for `motefPLPrintedWeightVec`. -/
theorem motefPLPrintedWeightVec_def (L ρ τ n : ℝ) (i : Fin 6) :
    motefPLPrintedWeightVec L ρ τ n i =
      match i.val with
      | 0 => (1 / 250) / (n ^ 2 * L)
      | 1 => (13 / 200000) * τ / (n * L)
      | 2 => (1 / 20) * L / (ρ ^ 3 * n * τ)
      | 3 => (1 / 400000) * τ / (ρ * n * L)
      | 4 => 2 * L / (ρ ^ 3 * n * τ)
      | _ => (1 / 200000) * τ / (ρ * n * L) := by rfl

/-- Right-hand side vector `q = (η / n^2, 0, 0, 0, η L^2 / n, 0)ᵀ` of the `MoTEF` linear system. -/
def motefPrintedRhsQ (L η n : ℝ) (i : Fin 6) : ℝ :=
  match i.val with
  | 0 => η / n ^ 2
  | 4 => η * L ^ 2 / n
  | _ => 0

/-- Defining formula for `motefPrintedRhsQ`. -/
theorem motefPrintedRhsQ_def (L η n : ℝ) (i : Fin 6) :
    motefPrintedRhsQ L η n i =
      match i.val with
      | 0 => η / n ^ 2
      | 4 => η * L ^ 2 / n
      | _ => 0 := by rfl

/-- Under valid `MoTEF` Polyak–Łojasiewicz problem parameters (`d = 1, n = 2, α = 1, ρ = 1,
τ = 1, μ = 1, L = 1`) and the printed constants `c_λ = 1 / 200000, c_γ = 1 / 200000,
c_η = 1 / 100000000` and `(b_1, …, b_6) = (1 / 250, 13 / 200000, 1 / 20, 1 / 400000, 2,
1 / 200000)`, for every `C_W ≥ 0` (including `C_W = 1`, `C_W = 2`, and `C_W = 4`), row 6
(index `5 : Fin 6`) of `((1 - μ η) • b - Aᵀ *ᵥ b)` is strictly negative (`< 0 = q_6`), refuting
`((1 - μ η) I - Aᵀ) b ≥ q`. -/
theorem erratum5_pl_linear_system_row6_counterexample :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun _ _ ↦ (1 / 2 : ℝ))
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let gradF : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ x ↦ x
    let C : ℕ → Fin 2 → Unit → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ _ x ↦ x
    let α : ℝ := 1
    let ρ : ℝ := 1
    let τ : ℝ := 1
    let μ_pl : ℝ := 1
    let L : ℝ := 1
    let lmb : ℝ := (1 / 200000) * α * ρ ^ 3 * τ
    let γ : ℝ := (1 / 200000) * α * ρ
    let η : ℝ := (1 / 100000000) * α * ρ ^ 3 * τ / L
    let b := motefPLPrintedWeightVec L ρ τ 2
    let q := motefPrintedRhsQ L η 2
    IsMixingMatrix W ρ ∧
      IsLocalSmooth L f gradF ∧
      TauCeti.IsPolyakLojasiewicz μ_pl 0 (globalObj f) (globalGrad gradF) ∧
      IsContractiveCompressor C (Measure.dirac ()) α ∧
      0 < τ ∧ τ ≤ 1 ∧ 0 < γ ∧ γ < 1 ∧ 0 < lmb ∧ lmb < 1 ∧ 0 < η ∧
      q 5 = 0 ∧
      ∀ C_W : ℝ, 0 ≤ C_W →
        ((((1 - μ_pl * η) • (1 : Matrix (Fin 6) (Fin 6) ℝ) -
          (motefPrintedMatrixA L α ρ γ η lmb 2 C_W)ᵀ) *ᵥ b) 5 < q 5) ∧
        (((1 - μ_pl * η) • b - (motefPrintedMatrixA L α ρ γ η lmb 2 C_W)ᵀ *ᵥ b) 5 < 0) := by
  intro W f gradF C α ρ τ μ_pl L lmb γ η b q
  refine ⟨isMixingMatrix_unif_fin2, isLocalSmooth_half_norm_sq_fin2,
    isPolyakLojasiewicz_half_norm_sq_fin2, isContractiveCompressor_id _,
    by norm_num [τ], by norm_num [τ], by norm_num [γ, α, ρ], by norm_num [γ, α, ρ],
    by norm_num [lmb, α, ρ, τ], by norm_num [lmb, α, ρ, τ], by norm_num [η, α, ρ, τ, L],
    rfl, fun C_W hCW ↦ ?_⟩
  have hrow : (((1 - μ_pl * η) • b - (motefPrintedMatrixA L α ρ γ η lmb 2 C_W)ᵀ *ᵥ b) 5) < 0 := by
    have hv3 : (3 : Fin 6).val = 3 := rfl
    have hv4 : (4 : Fin 6).val = 4 := rfl
    have hv5 : (5 : Fin 6).val = 5 := rfl
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six, Matrix.transpose_apply, motefPrintedMatrixA_def,
      motefPLPrintedWeightVec_def, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      hv3, hv4, hv5, α, ρ, τ, μ_pl, L, lmb, γ, η, b]
    linarith
  have heq : ((((1 - μ_pl * η) • (1 : Matrix (Fin 6) (Fin 6) ℝ) -
      (motefPrintedMatrixA L α ρ γ η lmb 2 C_W)ᵀ) *ᵥ b) 5) =
      (((1 - μ_pl * η) • b - (motefPrintedMatrixA L α ρ γ η lmb 2 C_W)ᵀ *ᵥ b) 5) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hq5 : q 5 = 0 := rfl
  exact ⟨by linarith, hrow⟩

/-! ### Counterexample 6: Initial Heterogeneity (`Ω_4^0 > 0`, `Φ^0, Ψ^0 > 3 F^0`, `F^2 > 0`) -/

/-- Noiseless (`σ = 0`) heterogeneous `2`-client smooth strongly-convex quadratic instance
(`f_0(x) = (1 / 4) (x_0 + 2)^2`, `f_1(x) = (1 / 2) (x_0 - 1)^2`, `f^⋆ = 3 / 4`, unique global
minimizer `x_0 = 0`) initialized via `batchInitState` at `x_0 = 0`: for every `B_init ≥ 1`,
`F^0 = 0` while `Ω_4^0 = 2 > 0`, both `Φ^0 > 3 F^0` and `Ψ^0 > 3 F^0` for all `τ > 0`, and for
all positive stepsizes `γ, η, λ > 0` both `MoTEF` and `MoTEF-VR` leave `x^⋆` with `F^2 > 0` and
strictly positive three-step average squared global gradient norm. -/
theorem erratum6_initial_heterogeneity_counterexample (B_init : ℕ) [NeZero B_init] :
    let μ : Measure Unit := Measure.dirac ()
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun _ _ ↦ (1 / 2 : ℝ))
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i x ↦
      if i = 0 then (1 / 4 : ℝ) * (x 0 + 2) ^ 2 else (1 / 2 : ℝ) * (x 0 - 1) ^ 2
    let gradF : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun i x ↦
      if i = 0 then WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ) * (x 0 + 2))
      else WithLp.toLp 2 (fun _ ↦ x 0 - 1)
    let g_init : Fin B_init → Fin 2 → Unit → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ i _ x ↦ gradF i x
    let C : ℕ → Fin 2 → Unit → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ _ x ↦ x
    let g : ℕ → Fin 2 → Unit → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ i _ x ↦ gradF i x
    let s₀ : Unit → MotefState 1 2 := batchInitState B_init g_init 0
    IsProbabilityMeasure μ ∧
      IsMixingMatrix W 1 ∧
      IsLocalSmooth 1 f gradF ∧
      TauCeti.IsPolyakLojasiewicz (3 / 4) (3 / 4) (globalObj f) (globalGrad gradF) ∧
      (∀ x, (3 / 4 : ℝ) ≤ globalObj f x) ∧
      IsInitBatchGradOracle B_init gradF g_init μ 0 ∧
      IsAdaptedContractiveCompressor C μ (DependsOnHistory s₀ C C g) 1 ∧
      IsAdaptedContractiveCompressor C μ (DependsOnPostGradHistory s₀ C C g) 1 ∧
      IsAdaptedStochasticGradOracle gradF s₀ C C g μ 0 ∧
      IsAdaptedMeanSquaredSmooth s₀ C C g μ 1 ∧
      StateMemLp s₀ μ ∧
      (∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M) ∧
      F_err f (3 / 4) μ (fun _ ↦ s₀) 0 = 0 ∧
      Omega4_err μ (fun _ ↦ s₀) 0 = 2 ∧
      (∀ τ > 0,
        motefStdLyapunov f gradF 1 (3 / 4) 1 τ μ (fun _ ↦ s₀) 0 >
          3 * F_err f (3 / 4) μ (fun _ ↦ s₀) 0 ∧
        motefVRStdLyapunov f gradF (3 / 4) 1 1 1 τ μ (fun _ ↦ s₀) 0 >
          3 * F_err f (3 / 4) μ (fun _ ↦ s₀) 0) ∧
      (∀ γ > 0, ∀ η > 0, ∀ lmb > 0,
        let S_motef := motefIter γ η lmb W C C g s₀
        let S_vr := motefVRIter γ η lmb W C C g s₀
        F_err f (3 / 4) μ S_motef 2 > 0 ∧
          F_err f (3 / 4) μ S_vr 2 > 0 ∧
          (3 : ℝ)⁻¹ * (∑ t ∈ Finset.range 3, expectedGradSq gradF μ S_motef t) > 0 ∧
          (3 : ℝ)⁻¹ * (∑ t ∈ Finset.range 3, expectedGradSq gradF μ S_vr t) > 0) := by
  intro μ W f gradF g_init C g s₀
  have h2_ne : NeZero (2 : ℕ) := ⟨by decide⟩
  have hB_ne : (B_init : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne B_init)
  have hL : IsLocalSmooth 1 f gradF := by
    refine isLocalSmooth_iff.2 ⟨zero_lt_one, fun i ↦ ?_⟩
    fin_cases i
    · have h0 := hasLipschitzGrad_quad1 (L := 1) (a := 1 / 4) (b := 2) (by norm_num) (by norm_num)
      have hf0 : (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 4 : ℝ) * (z 0 + 2) ^ 2) = f 0 := by
        ext z; simp [f]
      have hg0 : (fun z : EuclideanSpace ℝ (Fin 1) ↦
          WithLp.toLp 2 (fun _ ↦ (2 * (1 / 4 : ℝ)) * (z 0 + 2))) = gradF 0 := by
        ext z j; fin_cases j
        change (2 * (1 / 4 : ℝ)) * (z 0 + 2) = (1 / 2 : ℝ) * (z 0 + 2)
        ring
      rwa [hf0, hg0] at h0
    · have h1 := hasLipschitzGrad_quad1 (L := 1) (a := 1 / 2) (b := -1) (by norm_num) (by norm_num)
      have hf1 : (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (z 0 + -1) ^ 2) = f 1 := by
        ext z; simp [f, sub_eq_add_neg]
      have hg1 : (fun z : EuclideanSpace ℝ (Fin 1) ↦
          WithLp.toLp 2 (fun _ ↦ (2 * (1 / 2 : ℝ)) * (z 0 + -1))) = gradF 1 := by
        ext z j; fin_cases j; simp [gradF]; ring
      rwa [hf1, hg1] at h1
  have hobj_eq (x : EuclideanSpace ℝ (Fin 1)) :
      globalObj f x = (3 / 8 : ℝ) * (x 0) ^ 2 + 3 / 4 := by
    simp only [globalObj_def, Fin.sum_univ_two, f, ↓reduceIte, Fin.one_eq_zero_iff]
    norm_num
    ring
  have hgrad_eq (x : EuclideanSpace ℝ (Fin 1)) :
      (globalGrad gradF x) 0 = (3 / 4 : ℝ) * x 0 := by
    simp only [globalGrad_def, Fin.sum_univ_two, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    change (2 : ℝ)⁻¹ * ((gradF 0 x) 0 + (gradF 1 x) 0) = (3 / 4 : ℝ) * x 0
    have hg0 : (gradF 0 x) 0 = (1 / 2 : ℝ) * (x 0 + 2) := rfl
    have hg1 : (gradF 1 x) 0 = x 0 - 1 := rfl
    rw [hg0, hg1]; ring
  have hPL : TauCeti.IsPolyakLojasiewicz (3 / 4) (3 / 4) (globalObj f) (globalGrad gradF) := by
    refine ⟨by norm_num, fun x ↦ ?_⟩
    rw [hobj_eq x, norm_sq_fin1, hgrad_eq x]
    exact ⟨by nlinarith [sq_nonneg (x 0)], by nlinarith [sq_nonneg (x 0)]⟩
  have hInit : IsInitBatchGradOracle B_init gradF g_init μ 0 := by
    refine isInitBatchGradOracle_iff.2 ⟨le_rfl, fun _ ↦ ?_, fun _ _ _ _ _ _ ↦ by simp [g_init]⟩
    exact isStochasticGradOracle_iff.2 ⟨le_rfl, fun _ x ↦ ⟨memLp_const _,
      fun _ ↦ by simp [g_init], by simp [g_init]⟩⟩
  have hG : IsAdaptedStochasticGradOracle gradF s₀ C C g μ 0 :=
    isAdaptedStochasticGradOracle_iff.2 ⟨le_rfl,
      fun _ _ _ _ _ _ _ _ ↦ ⟨memLp_of_finite _, memLp_of_finite _, by simp [g], by simp [g]⟩,
      fun _ _ _ _ _ _ _ _ _ _ ↦ by simp [g]⟩
  have hMS : IsAdaptedMeanSquaredSmooth s₀ C C g μ 1 := by
    refine isAdaptedMeanSquaredSmooth_iff.2 ⟨zero_lt_one, fun _ i Xv Yv _ _ _ _ ↦ ?_⟩
    simp only [μ, integral_dirac, g, one_pow, one_mul]
    have hlip := hL.lipschitz i (Xv ()) (Yv ())
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
    linarith [show (1 * ‖Xv () - Yv ()‖) ^ 2 = ‖Xv () - Yv ()‖ ^ 2 by ring]
  have hVM0 : (s₀ ()).V = (s₀ ()).M := by simp [s₀]
  have hM0_col (i : Fin 2) : colVec (s₀ ()).M i = gradF i 0 := by
    simp only [s₀, batchInitState_M, colVec_batchAvgGradMatrix,
      colVec_replicateCol, g_init, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hB_ne, one_smul]
  have hV0_col (i : Fin 2) : colVec (s₀ ()).V i = gradF i 0 := by rw [hVM0, hM0_col i]
  have havgM0 : avgCol (s₀ ()).M 0 = 0 := by
    simp only [avgCol_def, sumCols_def, Fin.sum_univ_two, hM0_col, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul]
    change (2 : ℝ)⁻¹ * ((gradF 0 0) 0 + (gradF 1 0) 0) = 0
    have hg0 : (gradF 0 0) 0 = (1 / 2 : ℝ) * (0 + 2) := rfl
    have hg1 : (gradF 1 0) 0 = 0 - 1 := rfl
    rw [hg0, hg1]; norm_num
  have havgV0 : avgCol (s₀ ()).V = 0 := by
    rw [hVM0]; ext j; fin_cases j; exact havgM0
  have hF0 : F_err f (3 / 4) μ (fun _ ↦ s₀) 0 = 0 := by
    rw [F_err_def, integral_dirac]
    simp only [s₀, batchInitState_X, avgCol_replicateCol, hobj_eq]
    norm_num
  have hO4_0 : Omega4_err μ (fun _ ↦ s₀) 0 = 2 := by
    rw [Omega4_err_def, integral_dirac, havgV0, replicateCol_zero, sub_zero,
      frobenius_norm_sq_eq_sum_colVec, Fin.sum_univ_two, hV0_col 0, hV0_col 1,
      norm_sq_fin1, norm_sq_fin1]
    have hg0 : (gradF 0 0) 0 = (1 / 2 : ℝ) * (0 + 2) := rfl
    have hg1 : (gradF 1 0) 0 = 0 - 1 := rfl
    rw [hg0, hg1]; norm_num
  refine ⟨inferInstance, isMixingMatrix_unif_fin2, hL, hPL, fun x ↦ (hPL.2 x).1,
    hInit, (isContractiveCompressor_id μ).isAdaptedContractiveCompressor _,
    (isContractiveCompressor_id μ).isAdaptedContractiveCompressor _,
    hG, hMS, stateMemLp_batchInitState hInit 0, avgCol_batchInitState_V_eq_M B_init g_init 0,
    hF0, hO4_0, ?_, ?_⟩
  · intro τ hτ
    have hhat_nn := hatG_err_nonneg gradF μ (fun _ ↦ s₀) 0
    have hm := F_err_add_hatG_add_Omega4_le_motefStdLyapunov f gradF (fStar := 3 / 4)
      zero_le_one zero_le_one hτ.le μ (fun _ ↦ s₀) 0
    have hv := F_err_add_hatG_add_Omega4_le_motefVRStdLyapunov f gradF (fStar := 3 / 4)
      zero_le_one zero_le_one zero_le_one hτ.le μ (fun _ ↦ s₀) 0
    rw [hF0] at hm hv ⊢
    rw [hO4_0] at hm hv
    exact ⟨by linarith [show 0 ≤ (1 / 500 / ((2 : ℝ) ^ 2 * 1)) *
        hatG_err gradF μ (fun _ ↦ s₀) 0 by positivity,
        show 0 < (1 / 200000 * τ / (1 * (2 : ℝ) * 1)) * 2 by positivity],
      by linarith [show 0 ≤ (1 / 500 / (1 * 1 ^ 3 * (2 : ℝ) * τ * 1)) *
        hatG_err gradF μ (fun _ ↦ s₀) 0 by positivity]⟩
  · intro γ _ η hη lmb hlmb S_motef S_vr
    have hW : IsMixingMatrix W 1 := isMixingMatrix_unif_fin2
    have hinit : ∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M :=
      avgCol_batchInitState_V_eq_M B_init g_init 0
    have hX1_eq : nextX γ η W (s₀ ()) = -(η • (s₀ ()).V) := by
      rw [nextX_def]
      simp [s₀, replicateCol_zero]
    have hcolX1_0 : (colVec (nextX γ η W (s₀ ())) 0) 0 = -η := by
      rw [hX1_eq, colVec_neg, colVec_smul, hV0_col 0]
      change -(η * (gradF 0 0) 0) = -η
      have hg0 : (gradF 0 0) 0 = (1 / 2 : ℝ) * (0 + 2) := rfl
      rw [hg0]; ring
    have hcolX1_1 : (colVec (nextX γ η W (s₀ ())) 1) 0 = η := by
      rw [hX1_eq, colVec_neg, colVec_smul, hV0_col 1]
      change -(η * (gradF 1 0) 0) = η
      have hg1 : (gradF 1 0) 0 = 0 - 1 := rfl
      rw [hg1]; ring
    have hstoch_eq (X : Matrix (Fin 1) (Fin 2) ℝ) (t : ℕ) :
        stochGradMatrix (g t) () X = gradMatrix gradF X := by
      rw [← ofCols_colVec (stochGradMatrix (g t) () X), ← ofCols_colVec (gradMatrix gradF X)]
      congr 1; ext i; simp [g]
    have havgGradX1 : avgCol (gradMatrix gradF (nextX γ η W (s₀ ()))) 0 = η / 4 := by
      simp only [avgCol_def, sumCols_def, Fin.sum_univ_two, colVec_gradMatrix,
        PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      change (2 : ℝ)⁻¹ * ((gradF 0 (colVec (nextX γ η W (s₀ ())) 0)) 0 +
        (gradF 1 (colVec (nextX γ η W (s₀ ())) 1)) 0) = η / 4
      have h0 : (gradF 0 (colVec (nextX γ η W (s₀ ())) 0)) 0 =
          (1 / 2 : ℝ) * ((colVec (nextX γ η W (s₀ ())) 0) 0 + 2) := rfl
      have h1 : (gradF 1 (colVec (nextX γ η W (s₀ ())) 1)) 0 =
          (colVec (nextX γ η W (s₀ ())) 1) 0 - 1 := rfl
      rw [h0, h1, hcolX1_0, hcolX1_1]; ring
    have havgX0 : avgCol (s₀ ()).X 0 = 0 := by simp [s₀]
    have hX2_motef : avgCol (S_motef 2 ()).X 0 = -(lmb * η ^ 2 / 4) := by
      have hstep0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
        (avgCol_motefIter_X_succ hW γ η lmb C C g hinit 0 ())
      have hstep1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
        (avgCol_motefIter_X_succ hW γ η lmb C C g hinit 1 ())
      have hM1 : avgCol (S_motef 1 ()).M 0 = lmb * (η / 4) := by
        simp only [S_motef, motefIter_succ, motefIter_zero, motefStep_def, trackingStep_M,
          hstoch_eq, avgCol_add, avgCol_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          havgM0, havgGradX1]
        ring
      simp only [Nat.reduceAdd, motefIter_zero, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul] at hstep0
      simp only [Nat.reduceAdd, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hstep1
      dsimp only [S_motef] at hM1 ⊢
      rw [hstep1, hstep0, havgX0, havgM0, hM1]; ring
    have hX2_vr : avgCol (S_vr 2 ()).X 0 = -(η ^ 2 / 4) := by
      have hstep0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
        (avgCol_motefVRIter_X_succ hW γ η lmb C C g hinit 0 ())
      have hstep1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
        (avgCol_motefVRIter_X_succ hW γ η lmb C C g hinit 1 ())
      have hM0_eq_grad0 : (s₀ ()).M = gradMatrix gradF (s₀ ()).X := by
        rw [← ofCols_colVec (s₀ ()).M, ← ofCols_colVec (gradMatrix gradF (s₀ ()).X)]
        congr 1; ext i; rw [hM0_col i, colVec_gradMatrix]; simp [s₀]
      have hM1 : avgCol (S_vr 1 ()).M 0 = η / 4 := by
        simp only [S_vr, motefVRIter_succ, motefVRIter_zero, motefVRStep_def, trackingStep_M,
          hstoch_eq, hM0_eq_grad0, sub_self, smul_zero, add_zero, havgGradX1]
      simp only [Nat.reduceAdd, motefVRIter_zero, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul] at hstep0
      simp only [Nat.reduceAdd, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hstep1
      dsimp only [S_vr] at hM1 ⊢
      rw [hstep1, hstep0, havgX0, havgM0, hM1]; ring
    have hpos_m : 0 < (avgCol (S_motef 2 ()).X 0) ^ 2 := by rw [hX2_motef, neg_sq]; positivity
    have hpos_v : 0 < (avgCol (S_vr 2 ()).X 0) ^ 2 := by rw [hX2_vr, neg_sq]; positivity
    have hgrad_sum (S : ℕ → Unit → MotefState 1 2)
        (hpos : 0 < (avgCol (S 2 ()).X 0) ^ 2) :
        (3 : ℝ)⁻¹ * (∑ t ∈ Finset.range 3, expectedGradSq gradF μ S t) > 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have hg0 := expectedGradSq_nonneg gradF μ S 0
      have hg1 := expectedGradSq_nonneg gradF μ S 1
      have hg2 : 0 < expectedGradSq gradF μ S 2 := by
        rw [expectedGradSq_def, integral_dirac, norm_sq_fin1, hgrad_eq]; nlinarith
      linarith
    refine ⟨?_, ?_, hgrad_sum S_motef hpos_m, hgrad_sum S_vr hpos_v⟩
    · rw [F_err_def, integral_dirac, hobj_eq]; linarith
    · rw [F_err_def, integral_dirac, hobj_eq]; linarith

/-! ### Counterexample 7: Inverted and `τ`-Omitted `B_init` Initial Batch Formulas -/

/-- Homogeneous `2`-client quadratic counterexamples (`W = (1 / 2) 1 1ᵀ`, `ρ = 1`,
`f_i(x) = (1 / 2) ‖x‖^2`, `L = ℓ = μ = 1`, `f^⋆ = 0`, `x_0 = 1`, `F^0 = 1 / 2`) refuting both
initial batch-size formulas:
(a) on `Ω = Bool × Bool` with `twoCoinMeasure` and `σ = 100`, `B_init = 1` satisfies the inverted
bound `B_init ≥ ⌈L F^0 / σ^2⌉₊` (`1 ≥ 1`), yet `Φ^0 > 10 > 3 F^0`;
(b) on `Ω = (Fin 2 × Fin 2) → Bool` with `fourCoinMeasure` and `σ = 1, α = 1, ρ = 1`, `B_init = 2`
satisfies the `τ`-omitted bound `B_init ≥ ⌈σ^2 / (L F^0 α ρ^3)⌉₊` (`2 ≥ 2`), yet at
`τ = 1 / 2000 ∈ (0, 1)`, `Ψ^0 > 3 F^0`. -/
theorem erratum7_batch_init_counterexamples :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun _ _ ↦ (1 / 2 : ℝ))
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let gradF : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ x ↦ x
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let g_init1 :
        Fin 1 → Fin 2 → Bool × Bool → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ i ω x ↦
        x + WithLp.toLp 2 (fun _ ↦ if (if i = 0 then ω.1 else ω.2) then (100 : ℝ) else -100)
    let g_init2 :
        Fin 2 → Fin 2 → ((Fin 2 × Fin 2) → Bool) → EuclideanSpace ℝ (Fin 1) →
          EuclideanSpace ℝ (Fin 1) :=
      fun b i ω x ↦
        x + WithLp.toLp 2 (fun _ ↦ if ω (b, i) then (1 : ℝ) else -1)
    let S₁ : ℕ → Bool × Bool → MotefState 1 2 := fun _ ↦ batchInitState 1 g_init1 x₀
    let S₂ : ℕ → ((Fin 2 × Fin 2) → Bool) → MotefState 1 2 :=
      fun _ ↦ batchInitState 2 g_init2 x₀
    IsMixingMatrix W 1 ∧
      IsLocalSmooth 1 f gradF ∧
      TauCeti.IsPolyakLojasiewicz 1 0 (globalObj f) (globalGrad gradF) ∧
      (∀ x, (0 : ℝ) ≤ globalObj f x) ∧
      IsProbabilityMeasure twoCoinMeasure ∧
      IsInitBatchGradOracle 1 gradF g_init1 twoCoinMeasure 100 ∧
      F_err f 0 twoCoinMeasure S₁ 0 = 1 / 2 ∧
      ⌈(1 : ℝ) * F_err f 0 twoCoinMeasure S₁ 0 / (100 : ℝ) ^ 2⌉₊ ≤ 1 ∧
      motefStdLyapunov f gradF 1 0 1 1 twoCoinMeasure S₁ 0 > 10 ∧
      motefStdLyapunov f gradF 1 0 1 1 twoCoinMeasure S₁ 0 >
        3 * F_err f 0 twoCoinMeasure S₁ 0 ∧
      IsProbabilityMeasure fourCoinMeasure ∧
      IsInitBatchGradOracle 2 gradF g_init2 fourCoinMeasure 1 ∧
      (∀ b : Fin 2, IsMeanSquaredSmooth (g_init2 b) fourCoinMeasure 1) ∧
      F_err f 0 fourCoinMeasure S₂ 0 = 1 / 2 ∧
      ⌈(1 : ℝ) ^ 2 / ((1 : ℝ) * F_err f 0 fourCoinMeasure S₂ 0 * 1 * 1 ^ 3)⌉₊ ≤ 2 ∧
      0 < (1 / 2000 : ℝ) ∧ (1 / 2000 : ℝ) < 1 ∧
      motefVRStdLyapunov f gradF 0 1 1 1 (1 / 2000) fourCoinMeasure S₂ 0 >
        3 * F_err f 0 fourCoinMeasure S₂ 0 := by
  intro W f gradF x₀ g_init1 g_init2 S₁ S₂
  have hx₀ : x₀ 0 = 1 := rfl
  have h2_ne : NeZero (2 : ℕ) := ⟨by decide⟩
  have h1_ne : NeZero (1 : ℕ) := ⟨by decide⟩
  have hobj_x₀ : globalObj f x₀ = 1 / 2 := by
    simp only [globalObj_def, Fin.sum_univ_two, f, norm_sq_fin1, hx₀]
    norm_num
  have hnoise1 (b : Fin 1) (i : Fin 2) (ω : Bool × Bool) (x : EuclideanSpace ℝ (Fin 1)) :
      (g_init1 b i ω x - gradF i x) 0 = 100 * rademacherSign (twoCoinBit i ω) := by
    simp only [g_init1, gradF, add_sub_cancel_left]
    change (if twoCoinBit i ω then (100 : ℝ) else -100) = 100 * rademacherSign (twoCoinBit i ω)
    cases twoCoinBit i ω <;> norm_num [rademacherSign]
  have hvar1 (b : Fin 1) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
      (∫ ω, ‖g_init1 b i ω x - gradF i x‖ ^ 2 ∂twoCoinMeasure) = 100 ^ 2 := by
    have hpt (ω : Bool × Bool) : ‖g_init1 b i ω x - gradF i x‖ ^ 2 = 100 ^ 2 := by
      rw [norm_sq_fin1, hnoise1 b i ω x, mul_pow, rademacherSign_sq, mul_one]
    simp_rw [hpt]
    simp [integral_const]
  have hInit1 : IsInitBatchGradOracle 1 gradF g_init1 twoCoinMeasure 100 := by
    refine isInitBatchGradOracle_iff.2 ⟨by norm_num, fun b ↦ ?_, fun b₁ b₂ i₁ i₂ hne x ↦ ?_⟩
    · refine isStochasticGradOracle_iff.2 ⟨by norm_num, fun i x ↦ ⟨memLp_of_finite _,
        fun u ↦ ?_, (hvar1 b i x).le⟩⟩
      have hpt (ω : Bool × Bool) :
          ⟪u, g_init1 b i ω x - gradF i x⟫_ℝ =
            (100 * u 0) * rademacherSign (twoCoinBit i ω) := by
        rw [inner_fin1, hnoise1 b i ω x]; ring
      simp_rw [hpt]
      rw [integral_const_mul, integral_twoCoinMeasure_rademacher i, mul_zero]
    · have hb : b₁ = b₂ := Subsingleton.elim b₁ b₂
      have hi : i₁ ≠ i₂ := fun h ↦ hne (Prod.ext hb h)
      have hpt (ω : Bool × Bool) :
          ⟪g_init1 b₁ i₁ ω x - gradF i₁ x, g_init1 b₂ i₂ ω x - gradF i₂ x⟫_ℝ =
            10000 * (rademacherSign (twoCoinBit i₁ ω) * rademacherSign (twoCoinBit i₂ ω)) := by
        rw [inner_fin1, hnoise1 b₁ i₁ ω x, hnoise1 b₂ i₂ ω x]; ring
      simp_rw [hpt]
      rw [integral_const_mul, integral_twoCoinMeasure_rademacher_mul hi, mul_zero]
  have hF1 : F_err f 0 twoCoinMeasure S₁ 0 = 1 / 2 := by
    rw [F_err_def]
    simp [S₁, batchInitState_X, avgCol_replicateCol, hobj_x₀, integral_const]
  have hhat1 : hatG_err gradF twoCoinMeasure S₁ 0 = 20000 := by
    rw [hatG_err_batchInitState_eq_of_finite hInit1 x₀ (fun b i ↦ hvar1 b i x₀) (fun _ ↦ rfl)]
    norm_num
  have hLyap1 : motefStdLyapunov f gradF 1 0 1 1 twoCoinMeasure S₁ 0 > 10 := by
    have hm := F_err_add_hatG_add_Omega4_le_motefStdLyapunov f gradF (fStar := 0)
      zero_le_one zero_le_one zero_le_one twoCoinMeasure S₁ 0
    have ho4 := Omega4_err_nonneg twoCoinMeasure S₁ 0
    rw [hF1, hhat1] at hm
    linarith
  have hnoise2 (b : Fin 2) (i : Fin 2) (ω : (Fin 2 × Fin 2) → Bool)
      (x : EuclideanSpace ℝ (Fin 1)) :
      (g_init2 b i ω x - gradF i x) 0 = rademacherSign (ω (b, i)) := by
    simp only [g_init2, gradF, add_sub_cancel_left]; rfl
  have hvar2 (b : Fin 2) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
      (∫ ω, ‖g_init2 b i ω x - gradF i x‖ ^ 2 ∂fourCoinMeasure) = 1 ^ 2 := by
    have hpt (ω : (Fin 2 × Fin 2) → Bool) : ‖g_init2 b i ω x - gradF i x‖ ^ 2 = 1 ^ 2 := by
      rw [norm_sq_fin1, hnoise2, rademacherSign_sq, one_pow]
    simp_rw [hpt]
    simp [integral_const]
  have hInit2 : IsInitBatchGradOracle 2 gradF g_init2 fourCoinMeasure 1 := by
    refine isInitBatchGradOracle_iff.2 ⟨zero_le_one, fun b ↦ ?_, fun b₁ b₂ i₁ i₂ hne x ↦ ?_⟩
    · refine isStochasticGradOracle_iff.2 ⟨zero_le_one, fun i x ↦ ⟨memLp_of_finite _,
        fun u ↦ ?_, (hvar2 b i x).le⟩⟩
      have hpt (ω : (Fin 2 × Fin 2) → Bool) :
          ⟪u, g_init2 b i ω x - gradF i x⟫_ℝ = u 0 * rademacherSign (ω (b, i)) := by
        rw [inner_fin1, hnoise2]
      simp_rw [hpt]
      rw [integral_const_mul, integral_fourCoinMeasure_rademacher (b, i), mul_zero]
    · have hpt (ω : (Fin 2 × Fin 2) → Bool) :
          ⟪g_init2 b₁ i₁ ω x - gradF i₁ x, g_init2 b₂ i₂ ω x - gradF i₂ x⟫_ℝ =
            rademacherSign (ω (b₁, i₁)) * rademacherSign (ω (b₂, i₂)) := by
        rw [inner_fin1, hnoise2, hnoise2]
      simp_rw [hpt]
      exact integral_fourCoinMeasure_rademacher_mul hne
  have hMS2 (b : Fin 2) : IsMeanSquaredSmooth (g_init2 b) fourCoinMeasure 1 := by
    refine isMeanSquaredSmooth_iff.2 ⟨zero_lt_one, fun i x y ↦ ⟨integrable_of_finite _, ?_⟩⟩
    have hdiff (ω : (Fin 2 × Fin 2) → Bool) : g_init2 b i ω x - g_init2 b i ω y = x - y := by
      dsimp only [g_init2]; abel
    simp_rw [hdiff]
    simp [integral_const]
  have hF2 : F_err f 0 fourCoinMeasure S₂ 0 = 1 / 2 := by
    rw [F_err_def]
    simp [S₂, batchInitState_X, avgCol_replicateCol, hobj_x₀, integral_const]
  have hhat2 : hatG_err gradF fourCoinMeasure S₂ 0 = 1 := by
    rw [hatG_err_batchInitState_eq_of_finite hInit2 x₀ (fun b i ↦ hvar2 b i x₀) (fun _ ↦ rfl)]
    norm_num
  have hLyap2 : motefVRStdLyapunov f gradF 0 1 1 1 (1 / 2000) fourCoinMeasure S₂ 0 >
      3 * F_err f 0 fourCoinMeasure S₂ 0 := by
    have hv := F_err_add_hatG_add_Omega4_le_motefVRStdLyapunov f gradF (fStar := 0)
      zero_le_one zero_le_one zero_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2000) fourCoinMeasure S₂ 0
    have ho4 := Omega4_err_nonneg fourCoinMeasure S₂ 0
    rw [hF2] at hv ⊢
    rw [hhat2] at hv
    linarith
  refine ⟨isMixingMatrix_unif_fin2, isLocalSmooth_half_norm_sq_fin2,
    isPolyakLojasiewicz_half_norm_sq_fin2, globalObj_half_norm_sq_fin2_nonneg,
    inferInstance, hInit1, hF1, ?_, hLyap1, by linarith,
    inferInstance, hInit2, hMS2, hF2, ?_, by norm_num, by norm_num, hLyap2⟩
  · rw [hF1, Nat.ceil_le]; norm_num
  · rw [hF2, Nat.ceil_le]; norm_num

end Papers.arxiv_2405_20114
