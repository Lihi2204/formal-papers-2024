module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimia Kazemian, Yahya Sattar, Sarah Dean,
   "Random Features Approximation for Control-Affine Systems", arXiv:2406.06514 (v1),
   https://arxiv.org/abs/2406.06514v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06514.PosteriorAnalysis
public import Papers.arxiv_2406_06514.SubgaussianQuadForm

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Information Gain and Frequentist RKHS Confidence Bounds

Formalization of Appendix B / B.1 (, ,
Theorem ) of `arXiv:2406.06514v1` (*Random Features Approximation for
Control-Affine Systems*, Kazemian–Sattar–Dean, L4DC 2024) in Lean with standard axioms:

1. **Log-determinant mutual information gain (`infoGain`, `maxInfoGain`)**:
   reusing `PaperLib.Statistics.Bayesian.KernelBanditPosterior`
   (`ProbabilityTheory.kernelInfoGain`, `ProbabilityTheory.maxKernelInfoGain`) via `rfl` bridges
   `infoGain_eq_kernelInfoGain` and `maxInfoGain_eq_maxKernelInfoGain`, proving nonnegativity, exact
   rank-one formula `(1 / 2) * log (1 + gpPosteriorVar k s reg sNew / reg)`, single-step
   monotonicity `infoGain k reg s ≤ infoGain k reg (Fin.snoc s sNew)`, and sample-size
   monotonicity `maxInfoGain k reg M ≤ maxInfoGain k reg N`.
2. **Dependent-noise counterexamples to Theorem `\ref{thrm:GPtheorem}`**:
   `erratum_gptheorem_dependent_noise_counterexample` (`h = 0`, `B = 0`) and
   `erratum_gptheorem_dependent_noise_nonzero_rkhs_counterexample` (nonzero RKHS target `h ≡ 1`
   with `‖h‖ = B = 1` in a canonical `[RKHS ℝ H ℝ ℝ]`) exhibit a bounded normalized PSD kernel
   (`k ≡ 1`) and zero-mean bounded dependent Rademacher noise (`ε_i ≡ R`, `|ε_i| = 1`) violating
   the claimed confidence bound on a probability-`1` set at `N = 100000`, `δ = 1 / 2`, and
   `reg = 1` when independence across samples is omitted.
3. **Repaired frequentist RKHS confidence bounds and joint witnesses**:
   `abs_gpPosteriorMean_sub_inner_le_of_subgaussianVector`,
   `abs_gpPosteriorMean_sub_inner_le_of_iIndep_bounded`,
   `abs_gpPosteriorMean_sub_inner_le_srinivas`,
   `abs_gpPosteriorMean_sub_inner_le_srinivas_anytime`, and
   `abs_gpPosteriorMean_sub_inner_le_srinivas_rkhs` prove uniform-in-`sTest` high-probability
   confidence bounds for all `N : ℕ` and `δ ∈ (0, 1]` via the RKHS bias-variance Cauchy–Schwarz
   decomposition and quadratic-form concentration of `‖CFC.sqrt (M⁻¹ * K) *ᵥ (ε / σN)‖₂²`,
   with unconditional non-degenerate witnesses `srinivas_rkhs_joint_witness` and
   `srinivas_anytime_joint_witness`.

## Main declarations

* `Papers.arxiv_2406_06514.infoGain`, `Papers.arxiv_2406_06514.infoGain_def`,
  `Papers.arxiv_2406_06514.infoGain_eq_kernelInfoGain`,
  `Papers.arxiv_2406_06514.maxInfoGain`, `Papers.arxiv_2406_06514.maxInfoGain_def`,
  `Papers.arxiv_2406_06514.maxInfoGain_eq_maxKernelInfoGain`,
  `Papers.arxiv_2406_06514.infoGain_nonneg`,
  `Papers.arxiv_2406_06514.det_one_add_inv_smul_gram_snoc`,
  `Papers.arxiv_2406_06514.infoGain_snoc_eq`, `Papers.arxiv_2406_06514.infoGain_le_snoc`,
  `Papers.arxiv_2406_06514.maxInfoGain_mono`.
* `Papers.arxiv_2406_06514.erratum_gptheorem_dependent_noise_counterexample`,
  `Papers.arxiv_2406_06514.erratum_gptheorem_dependent_noise_nonzero_rkhs_counterexample`.
* `Papers.arxiv_2406_06514.abs_gpPosteriorMean_sub_inner_le_of_subgaussianVector`,
  `Papers.arxiv_2406_06514.abs_gpPosteriorMean_sub_inner_le_of_iIndep_bounded`,
  `Papers.arxiv_2406_06514.abs_gpPosteriorMean_sub_inner_le_srinivas`,
  `Papers.arxiv_2406_06514.abs_gpPosteriorMean_sub_inner_le_srinivas_anytime`,
  `Papers.arxiv_2406_06514.abs_gpPosteriorMean_sub_inner_le_srinivas_rkhs`,
  `Papers.arxiv_2406_06514.srinivas_rkhs_joint_witness`,
  `Papers.arxiv_2406_06514.srinivas_anytime_joint_witness`.

## Source correspondence

* `root.tex` (`arXiv:2406.06514v1`), Appendix B / B.1
  (`sec:gp-appendix`, `sec:gp_background`, `thrm:GPtheorem`).

## Formalization notes

See `Papers/arxiv_2406_06514/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Finset InnerProductSpace Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder
open scoped NNReal

namespace Papers.arxiv_2406_06514

/-! ### 1. Information Gain and Maximum Information Gain Monotonicity -/

section InformationGain

/-- Gaussian mutual information gain `(1 / 2) * log det (I + reg⁻¹ K)` at sample tuple
`s : Fin N → S` and regularization `reg`, reusing `ProbabilityTheory.kernelInfoGain`. -/
noncomputable abbrev infoGain {S : Type*} {N : ℕ} (k : S → S → ℝ) (reg : ℝ) (s : Fin N → S) : ℝ :=
  ProbabilityTheory.kernelInfoGain k reg s

/-- Unfolding equation for `infoGain`. -/
lemma infoGain_def {S : Type*} {N : ℕ} (k : S → S → ℝ) (reg : ℝ) (s : Fin N → S) :
    infoGain k reg s =
      (1 / 2 : ℝ) *
        Real.log (Matrix.det ((1 : Matrix (Fin N) (Fin N) ℝ) + reg⁻¹ • kernelGramMatrix k s)) :=
  rfl

/-- Bridge between `infoGain` and `ProbabilityTheory.kernelInfoGain` in
`PaperLib.Statistics.Bayesian.KernelBanditPosterior`. -/
theorem infoGain_eq_kernelInfoGain {S : Type*} {N : ℕ} (k : S → S → ℝ) (reg : ℝ)
    (s : Fin N → S) :
    infoGain k reg s = ProbabilityTheory.kernelInfoGain k reg s :=
  rfl

/-- Maximum information gain `sup_{s : Fin N → S} infoGain k reg s` over `N`-point designs,
reusing `ProbabilityTheory.maxKernelInfoGain`. -/
noncomputable abbrev maxInfoGain {S : Type*} (k : S → S → ℝ) (reg : ℝ) (N : ℕ) : ℝ :=
  ProbabilityTheory.maxKernelInfoGain k reg Set.univ N

/-- Unfolding equation for `maxInfoGain`. -/
lemma maxInfoGain_def {S : Type*} (k : S → S → ℝ) (reg : ℝ) (N : ℕ) :
    maxInfoGain k reg N = sSup (Set.range fun s : Fin N → S ↦ infoGain k reg s) := by
  dsimp only [maxInfoGain]; rw [ProbabilityTheory.maxKernelInfoGain_def]
  congr 1; ext v; simp

/-- Bridge between `maxInfoGain` and `ProbabilityTheory.maxKernelInfoGain` in
`PaperLib.Statistics.Bayesian.KernelBanditPosterior`. -/
theorem maxInfoGain_eq_maxKernelInfoGain {S : Type*} (k : S → S → ℝ) (reg : ℝ) (N : ℕ) :
    maxInfoGain k reg N = ProbabilityTheory.maxKernelInfoGain k reg Set.univ N :=
  rfl

/-- Nonnegativity of `infoGain k reg s` for any PSD kernel `k` and `0 < reg`. -/
theorem infoGain_nonneg {S : Type*} {k : S → S → ℝ} (hk : Matrix.PosSemidef k)
    {N : ℕ} (reg : ℝ) (hreg : 0 < reg) (s : Fin N → S) :
    0 ≤ infoGain k reg s :=
  ProbabilityTheory.kernelInfoGain_nonneg hk hreg s

/-- Exact rank-one update formula for `det (I + reg⁻¹ K)` when appending observation `sNew`:
`det (I + reg⁻¹ K(snoc s sNew)) = det (I + reg⁻¹ K(s)) *`
`(1 + reg⁻¹ * gpPosteriorVar k s reg sNew)`. -/
theorem det_one_add_inv_smul_gram_snoc {S : Type*} {k : S → S → ℝ} (hk : Matrix.PosSemidef k)
    {N : ℕ} (s : Fin N → S) (sNew : S) {reg : ℝ} (hreg : 0 < reg) :
    Matrix.det ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) +
        reg⁻¹ • kernelGramMatrix k (@Fin.snoc _ (fun _ ↦ S) s sNew)) =
      Matrix.det ((1 : Matrix (Fin N) (Fin N) ℝ) + reg⁻¹ • kernelGramMatrix k s) *
        (1 + reg⁻¹ * gpPosteriorVar k s reg sNew) :=
  ProbabilityTheory.det_one_add_inv_smul_kernelSampleGram_snoc hk hreg s sNew

/-- Information gain increment when adding a new query `sNew`:
`infoGain k reg (snoc s sNew) = infoGain k reg s +`
`(1 / 2) * log (1 + reg⁻¹ * gpPosteriorVar k s reg sNew)`. -/
theorem infoGain_snoc_eq {S : Type*} {k : S → S → ℝ} (hk : Matrix.PosSemidef k)
    {N : ℕ} (s : Fin N → S) (sNew : S) {reg : ℝ} (hreg : 0 < reg) :
    infoGain k reg (@Fin.snoc _ (fun _ ↦ S) s sNew) =
      infoGain k reg s + (1 / 2 : ℝ) * Real.log (1 + reg⁻¹ * gpPosteriorVar k s reg sNew) := by
  have hA_det_pos :
      0 < Matrix.det ((1 : Matrix (Fin N) (Fin N) ℝ) + reg⁻¹ • kernelGramMatrix k s) := by
    have hB := (ProbabilityTheory.posSemidef_kernelSampleGram_of_posSemidef hk s).smul
      (inv_nonneg.mpr hreg.le)
    linarith [hB.one_le_det_one_add]
  have hvar_pos : 0 < 1 + reg⁻¹ * gpPosteriorVar k s reg sNew := by
    have hv := gpPosteriorVar_nonneg hk s hreg sNew; positivity
  rw [infoGain_def, infoGain_def, det_one_add_inv_smul_gram_snoc hk s sNew hreg,
    Real.log_mul hA_det_pos.ne' hvar_pos.ne', mul_add]

/-- Appending an observation cannot decrease `infoGain`. -/
theorem infoGain_le_snoc {S : Type*} {k : S → S → ℝ} (hk : Matrix.PosSemidef k)
    {N : ℕ} (s : Fin N → S) (sNew : S) {reg : ℝ} (hreg : 0 < reg) :
    infoGain k reg s ≤ infoGain k reg (@Fin.snoc _ (fun _ ↦ S) s sNew) := by
  rw [infoGain_snoc_eq hk s sNew hreg]
  have hv := gpPosteriorVar_nonneg hk s hreg sNew
  have h1 : 1 ≤ 1 + reg⁻¹ * gpPosteriorVar k s reg sNew := by
    linarith [mul_nonneg (inv_nonneg.mpr hreg.le) hv]
  linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (Real.log_nonneg h1)]

/-- Upper bound `infoGain k reg s ≤ (1 / 2) * ∑ i, log (1 + reg⁻¹ * k (s i) (s i))` via
`Real.log (1 + u) ≤ u` and induction on `N`:
`infoGain k reg s ≤ (1 / 2) * reg⁻¹ * ∑ i, k (s i) (s i)`. -/
theorem infoGain_le_half_sum_diag {S : Type*} {k : S → S → ℝ} (hk : Matrix.PosSemidef k)
    {N : ℕ} (reg : ℝ) (hreg : 0 < reg) (s : Fin N → S) :
    infoGain k reg s ≤ (1 / 2 : ℝ) * (reg⁻¹ * ∑ i : Fin N, k (s i) (s i)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [(Fin.snoc_init_self s).symm, infoGain_snoc_eq hk (Fin.init s) (s (Fin.last N)) hreg]
    have ih' := ih (Fin.init s)
    have hvar_pos : 0 < 1 + reg⁻¹ * gpPosteriorVar k (Fin.init s) reg (s (Fin.last N)) := by
      have hv := gpPosteriorVar_nonneg hk (Fin.init s) hreg (s (Fin.last N)); positivity
    have hlog : Real.log (1 + reg⁻¹ * gpPosteriorVar k (Fin.init s) reg (s (Fin.last N))) ≤
        reg⁻¹ * k (s (Fin.last N)) (s (Fin.last N)) :=
      (by linarith [Real.log_le_sub_one_of_pos hvar_pos] :
          _ ≤ reg⁻¹ * gpPosteriorVar k (Fin.init s) reg (s (Fin.last N))).trans
        (mul_le_mul_of_nonneg_left
          (gpPosteriorVar_le_kernel_diag hk (Fin.init s) hreg (s (Fin.last N)))
          (inv_nonneg.mpr hreg.le))
    have hsum : ∑ i : Fin (N + 1), k (@Fin.snoc _ (fun _ ↦ S) (Fin.init s) (s (Fin.last N)) i)
          (@Fin.snoc _ (fun _ ↦ S) (Fin.init s) (s (Fin.last N)) i) =
        (∑ i : Fin N, k (Fin.init s i) (Fin.init s i)) + k (s (Fin.last N)) (s (Fin.last N)) := by
      rw [Fin.sum_univ_castSucc]; simp
    have hsplit : (1 / 2 : ℝ) * (reg⁻¹ * ((∑ i : Fin N, k (Fin.init s i) (Fin.init s i)) +
        k (s (Fin.last N)) (s (Fin.last N)))) =
        (1 / 2 : ℝ) * (reg⁻¹ * ∑ i : Fin N, k (Fin.init s i) (Fin.init s i)) +
          (1 / 2 : ℝ) * (reg⁻¹ * k (s (Fin.last N)) (s (Fin.last N))) := by ring
    rw [hsum, hsplit]; linarith

/-- Whenever `∀ x, k x x ≤ κ`, the set `{infoGain k reg s | s : Fin N → S}` is bounded above. -/
theorem bddAbove_range_infoGain {S : Type*} {k : S → S → ℝ} (hk : Matrix.PosSemidef k)
    {reg κ : ℝ} (hreg : 0 < reg) (hκ : ∀ x : S, k x x ≤ κ) (N : ℕ) :
    BddAbove (Set.range fun s : Fin N → S ↦ infoGain k reg s) := by
  refine ⟨(1 / 2 : ℝ) * (reg⁻¹ * (N * κ)), ?_⟩
  rintro _ ⟨s, rfl⟩
  refine (infoGain_le_half_sum_diag hk reg hreg s).trans ?_
  have hsum : (∑ i : Fin N, k (s i) (s i)) ≤ N * κ :=
    (Finset.sum_le_sum fun i _ ↦ hκ (s i)).trans (by simp)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hreg.le))
    (by positivity)

/-- Monotonicity of maximum information gain in sample count: `M ≤ N → maxInfoGain k reg M ≤`
`maxInfoGain k reg N` when `Nonempty S`, `0 < reg`, and `k x x ≤ κ`. -/
theorem maxInfoGain_mono {S : Type*} [Nonempty S] {k : S → S → ℝ} (hk : Matrix.PosSemidef k)
    {reg κ : ℝ} (hreg : 0 < reg) (hκ : ∀ x : S, k x x ≤ κ) {M N : ℕ} (hMN : M ≤ N) :
    maxInfoGain k reg M ≤ maxInfoGain k reg N := by
  obtain ⟨s₀⟩ := (inferInstance : Nonempty S)
  rw [maxInfoGain_def, maxInfoGain_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨s, rfl⟩
  have hstep : ∀ d : ℕ, ∀ t : Fin M → S,
      ∃ t' : Fin (M + d) → S, infoGain k reg t ≤ infoGain k reg t' := fun d ↦ by
    induction d with
    | zero => intro t; exact ⟨t, le_rfl⟩
    | succ d ih =>
      intro t; obtain ⟨t', ht'⟩ := ih t
      exact ⟨@Fin.snoc _ (fun _ ↦ S) t' s₀, ht'.trans (infoGain_le_snoc hk t' s₀ hreg)⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMN
  obtain ⟨s', hs'⟩ := hstep d s
  exact hs'.trans (le_csSup (bddAbove_range_infoGain hk hreg hκ (M + d)) ⟨s', rfl⟩)

end InformationGain

/-! ### 2. Dependent-Noise Counterexample to Theorem `thrm:GPtheorem` (Appendix B.1) -/

section GPTheoremCounterexample

private lemma rademacherMeasure_symm_const_bound :
    ∀ᵐ ω ∂TauCeti.Probability.rademacherMeasure, ω ∈ Set.Icc (-1 : ℝ) 1 := by
  have hae := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (Measure.map_id (μ := TauCeti.Probability.rademacherMeasure))
  filter_upwards [hae] with ω hω
  rcases hω with rfl | rfl <;> constructor <;> norm_num

private lemma constOne_inv_mulVec_ones (N : ℕ) (s : Fin N → ℝ) :
    (kernelGramMatrix (fun _ _ : ℝ ↦ (1 : ℝ)) s + (1 : ℝ) • 1)⁻¹ *ᵥ (fun _ : Fin N ↦ (1 : ℝ)) =
      (((N : ℝ) + 1)⁻¹) • (fun _ : Fin N ↦ (1 : ℝ)) := by
  let k : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let M : Matrix (Fin N) (Fin N) ℝ := kernelGramMatrix k s + (1 : ℝ) • 1
  let ones : Fin N → ℝ := fun _ ↦ 1
  have hM_pd : M.PosDef :=
    posDef_gram_add_smul_one
      (ProbabilityTheory.posSemidef_kernelSampleGram_of_posSemidef TauCeti.posSemidef_const_one s)
      zero_lt_one
  have hM_ones : M *ᵥ ones = ((N : ℝ) + 1) • ones := by
    ext i
    simp [M, ones, Matrix.mulVec, dotProduct, k, Matrix.one_apply, Finset.sum_add_distrib]
  have hInv := hM_pd.isUnit.invertible
  calc M⁻¹ *ᵥ ones
      = ((N : ℝ) + 1)⁻¹ • (M⁻¹ *ᵥ (((N : ℝ) + 1) • ones)) := by
        rw [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    _ = ((N : ℝ) + 1)⁻¹ • (M⁻¹ *ᵥ (M *ᵥ ones)) := by rw [← hM_ones]
    _ = ((N : ℝ) + 1)⁻¹ • ones := by
        rw [Matrix.mulVec_mulVec, ← Matrix.invOf_eq_nonsing_inv, invOf_mul_self, Matrix.one_mulVec]

private lemma constOne_gpPosteriorVar (N : ℕ) (s : Fin N → ℝ) (x : ℝ) :
    gpPosteriorVar (fun _ _ : ℝ ↦ (1 : ℝ)) s 1 x = ((N : ℝ) + 1)⁻¹ := by
  let ones : Fin N → ℝ := fun _ ↦ 1
  rw [gpPosteriorVar_def]
  change (1 : ℝ) - dotProduct ones
    ((kernelGramMatrix (fun _ _ : ℝ ↦ (1 : ℝ)) s + (1 : ℝ) • 1)⁻¹ *ᵥ ones) = ((N : ℝ) + 1)⁻¹
  rw [constOne_inv_mulVec_ones N s, dotProduct_smul, smul_eq_mul,
    show dotProduct ones ones = (N : ℝ) by simp [ones, dotProduct]]
  field_simp [(by positivity : (N : ℝ) + 1 ≠ 0)]; ring

private lemma constOne_maxInfoGain (N : ℕ) :
    maxInfoGain (fun _ _ : ℝ ↦ (1 : ℝ)) 1 (N + 1) = (1 / 2 : ℝ) * Real.log ((N : ℝ) + 2) := by
  let k : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  have hinfo_const : ∀ m : ℕ, ∀ t : Fin m → ℝ,
      infoGain k 1 t = (1 / 2 : ℝ) * Real.log ((m : ℝ) + 1) := by
    intro m t; induction m with
    | zero => simp
    | succ m ih =>
      rw [(Fin.snoc_init_self t).symm, infoGain_snoc_eq TauCeti.posSemidef_const_one (Fin.init t)
          (t (Fin.last m)) zero_lt_one, ih (Fin.init t),
        constOne_gpPosteriorVar m (Fin.init t) (t (Fin.last m)), inv_one, one_mul,
        show 1 + ((m : ℝ) + 1)⁻¹ = ((m : ℝ) + 2) / ((m : ℝ) + 1) by
          field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; ring,
        Real.log_div (by positivity) (by positivity)]
      push_cast; rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]; ring
  rw [maxInfoGain_def]
  have hcast : ((N + 1 : ℕ) : ℝ) + 1 = (N : ℝ) + 2 := by push_cast; ring
  have hset : (Set.range fun t : Fin (N + 1) → ℝ ↦ infoGain k 1 t) =
      {(1 / 2 : ℝ) * Real.log ((N : ℝ) + 2)} := by
    ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨t, ht⟩ ↦ by rw [← ht, hinfo_const (N + 1) t, hcast],
      fun hr ↦ ⟨fun _ ↦ 0, by rw [hr, hinfo_const (N + 1) _, hcast]⟩⟩
  rw [hset, csSup_singleton]

private lemma constOne_srinivas_bound_lt_half {B : ℝ} (hB : 0 ≤ B) (hB1 : B ≤ 1) :
    let k : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let N : ℕ := 100000
    let s : Fin N → ℝ := fun _ ↦ 0
    Real.sqrt (2 * B ^ 2 + 300 * maxInfoGain k 1 (N + 1) +
        (Real.log (((N : ℝ) + 1) / (1 / 2 : ℝ))) ^ 3) * gpPosteriorStd k s 1 0 < 1 / 2 := by
  intro k N s
  have hstd : gpPosteriorStd k s 1 0 = Real.sqrt (((N : ℝ) + 1)⁻¹) := by
    rw [gpPosteriorStd_def, constOne_gpPosteriorVar N s 0]
  have hgamma : maxInfoGain k 1 (N + 1) = (1 / 2 : ℝ) * Real.log ((N : ℝ) + 2) :=
    constOne_maxInfoGain N
  have hexp2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlog_pow (m : ℝ) (hm0 : 0 < m) (p : ℕ) (hp : p ≠ 0) (hmp : m < (2 : ℝ) ^ p) :
      Real.log m < p := by
    have hpow : (2 : ℝ) ^ p < Real.exp p := by
      simpa only [← Real.exp_nat_mul, mul_one] using pow_lt_pow_left₀ hexp2 (by norm_num) hp
    exact (Real.log_lt_iff_lt_exp hm0).mpr (hmp.trans hpow)
  have hN_val : (N : ℝ) = 100000 := by norm_num [N]
  have hlog_N2 : Real.log ((N : ℝ) + 2) < 17 :=
    hlog_pow _ (by rw [hN_val]; norm_num) 17 (by norm_num) (by rw [hN_val]; norm_num)
  have hlog_div : Real.log (((N : ℝ) + 1) / (1 / 2 : ℝ)) < 18 :=
    hlog_pow _ (by rw [hN_val]; norm_num) 18 (by norm_num) (by rw [hN_val]; norm_num)
  have hlog_div_pos : 0 ≤ Real.log (((N : ℝ) + 1) / (1 / 2 : ℝ)) := by
    rw [hN_val]; exact Real.log_nonneg (by norm_num)
  rw [hgamma, hstd]
  have hinner_lt :
      2 * B ^ 2 + 300 * ((1 / 2 : ℝ) * Real.log ((N : ℝ) + 2)) +
          (Real.log (((N : ℝ) + 1) / (1 / 2 : ℝ))) ^ 3 < 9000 := by
    have hcube : (Real.log (((N : ℝ) + 1) / (1 / 2 : ℝ))) ^ 3 < 5832 := by
      have h0 := pow_lt_pow_left₀ hlog_div hlog_div_pos (by norm_num : 3 ≠ 0)
      linarith [show (18 : ℝ) ^ 3 = 5832 by norm_num]
    have hB_sq : 2 * B ^ 2 ≤ 2 := by nlinarith
    have hlin : 300 * ((1 / 2 : ℝ) * Real.log ((N : ℝ) + 2)) < 2550 :=
      (by ring : 300 * ((1 / 2 : ℝ) * Real.log ((N : ℝ) + 2)) =
        150 * Real.log ((N : ℝ) + 2)).symm ▸ by linarith
    linarith
  have hinner_nn : 0 ≤ 2 * B ^ 2 + 300 * ((1 / 2 : ℝ) * Real.log ((N : ℝ) + 2)) +
      (Real.log (((N : ℝ) + 1) / (1 / 2 : ℝ))) ^ 3 := by
    have h1 : 0 ≤ Real.log ((N : ℝ) + 2) := by rw [hN_val]; exact Real.log_nonneg (by norm_num)
    positivity
  have hprod_lt := mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt hinner_nn hinner_lt)
    (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < ((N : ℝ) + 1)⁻¹))
  have h9000_le : Real.sqrt 9000 * Real.sqrt (((N : ℝ) + 1)⁻¹) ≤ 1 / 2 := by
    rw [← Real.sqrt_mul (by norm_num), Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
    rw [hN_val]; norm_num
  linarith

private lemma rademacherMeasure_real_eq_one_of_ae {S : Set ℝ}
    (hS : ∀ᵐ ω ∂TauCeti.Probability.rademacherMeasure, ω ∈ S) :
    TauCeti.Probability.rademacherMeasure.real S = 1 := by
  have h1 : (1 : ℝ≥0∞) ≤ TauCeti.Probability.rademacherMeasure S := by
    have h0 : (1 : ℝ≥0∞) ≤ TauCeti.Probability.rademacherMeasure S +
        TauCeti.Probability.rademacherMeasure Sᶜ :=
      measure_univ.symm.le.trans ((measure_mono fun x _ ↦ em (x ∈ S)).trans (measure_union_le _ _))
    have hcompl : TauCeti.Probability.rademacherMeasure Sᶜ = 0 := ae_iff.mp hS
    rwa [hcompl, add_zero] at h0
  rw [measureReal_def, le_antisymm prob_le_one h1, ENNReal.toReal_one]

/-- Counterexample refuting the unadjusted frequentist GP confidence bound when
the noise sequence `{ε_i}` is not assumed independent (or martingale-difference): taking the
constant normalized PSD kernel `k ≡ 1` on `ℝ`, `h = 0` (`‖h‖_k = B = 0`), `reg = 1`, `N = 100000`,
`δ = 1 / 2`, and perfectly correlated Rademacher noise `ε_i(ω) = ω` under `rademacherMeasure`,
each `ε_i` has zero mean and `|ε_i| ≤ 1`, yet `|μ_N(0) - h(0)| = N / (N + 1)` strictly exceeds the
claimed confidence bound
`√(300 * maxInfoGain k 1 (N + 1) + (log ((N + 1) / δ)) ^ 3) * gpPosteriorStd k s 1 0`
almost everywhere (on probability `1 > 1 - δ = 1 / 2`). -/
theorem erratum_gptheorem_dependent_noise_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (k : ℝ → ℝ → ℝ) (N : ℕ) (s : Fin N → ℝ) (ε : Fin N → Ω → ℝ) (reg σN δ : ℝ),
      Matrix.PosSemidef k ∧ (∀ x, k x x ≤ 1) ∧ 0 < reg ∧ 0 < σN ∧ 0 < δ ∧ δ < 1 ∧
      N = 100000 ∧
      (∀ i, ∫ ω, ε i ω ∂P = 0) ∧
      (∀ i, ∀ᵐ ω ∂P, |ε i ω| ≤ σN) ∧
      1 - δ < P.real {ω : Ω |
        Real.sqrt (300 * maxInfoGain k reg (N + 1) +
            (Real.log (((N : ℝ) + 1) / δ)) ^ 3) * gpPosteriorStd k s reg 0 <
          |gpPosteriorMean k s (fun i ↦ 0 + ε i ω) reg 0 - 0|} := by
  let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let k : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let N : ℕ := 100000
  let s : Fin N → ℝ := fun _ ↦ 0
  let ε : Fin N → ℝ → ℝ := fun _ ω ↦ ω
  refine ⟨ℝ, inferInstance, P, inferInstance, k, N, s, ε, 1, 1, 1 / 2,
    TauCeti.posSemidef_const_one, fun _ ↦ by simp [k], by norm_num, by norm_num, by norm_num,
    by norm_num, rfl, fun _ ↦ TauCeti.Probability.integral_id_rademacherMeasure, fun _ ↦ ?_, ?_⟩
  · filter_upwards [rademacherMeasure_symm_const_bound] with ω hω; exact abs_le.mpr hω
  · let ones : Fin N → ℝ := fun _ ↦ 1
    have hmean : ∀ ω : ℝ,
        |gpPosteriorMean k s (fun i ↦ 0 + ε i ω) 1 0 - 0| =
          ((N : ℝ) / ((N : ℝ) + 1)) * |ω| := fun ω ↦ by
      rw [sub_zero, gpPosteriorMean_def,
        show (fun i : Fin N ↦ (0 : ℝ) + ε i ω) = ω • ones by ext; simp [ε, ones],
        show kernelEvalVec k s 0 = ones by ext; rfl, constOne_inv_mulVec_ones N s,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        show dotProduct ones ones = (N : ℝ) by simp [ones, dotProduct],
        show ω * (((N : ℝ) + 1)⁻¹ * (N : ℝ)) = ((N : ℝ) / ((N : ℝ) + 1)) * ω by ring,
        abs_mul, abs_of_nonneg (by positivity)]
    have hrhs_lt : Real.sqrt (300 * maxInfoGain k 1 (N + 1) +
          (Real.log (((N : ℝ) + 1) / (1 / 2 : ℝ))) ^ 3) * gpPosteriorStd k s 1 0 <
          (N : ℝ) / ((N : ℝ) + 1) := by
      have h0 := constOne_srinivas_bound_lt_half le_rfl zero_le_one
      dsimp only at h0; simp only [sq, mul_zero, zero_add] at h0
      exact h0.trans (by norm_num [N])
    have hae : ∀ᵐ ω ∂P, ω ∈ {ω : ℝ |
        Real.sqrt (300 * maxInfoGain k 1 (N + 1) +
            (Real.log (((N : ℝ) + 1) / (1 / 2 : ℝ))) ^ 3) * gpPosteriorStd k s 1 0 <
          |gpPosteriorMean k s (fun i ↦ 0 + ε i ω) 1 0 - 0|} := by
      filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (Measure.map_id (μ := P))] with ω hω
      rw [hmean ω, show |ω| = 1 by rcases hω with rfl | rfl <;> norm_num, mul_one]
      exact hrhs_lt
    change 1 - (1 / 2 : ℝ) < P.real _
    rw [rademacherMeasure_real_eq_one_of_ae hae]; norm_num

/-- Counterexample refuting the unadjusted frequentist GP confidence bound for a
nonzero RKHS target `h ≠ 0` with `‖h‖ = B = 1` when noise independence is omitted: on a canonical
reproducing kernel Hilbert space `[RKHS ℝ H ℝ ℝ]` realizing the constant normalized PSD kernel
`k ≡ 1`, taking `h = RKHS.kerFun H 0 1` (so `h x = 1` everywhere and `‖h‖ = 1`), `reg = 1`,
`N = 100000`, `δ = 1 / 2`, and perfectly correlated Rademacher noise `ε_i(ω) = ω` under
`rademacherMeasure`, each `ε_i` has zero mean and `|ε_i| ≤ 1`, yet
`|μ_N(0) - h(0)| ≥ (N - 1) / (N + 1)` strictly exceeds the claimed confidence bound
`√(2 * B ^ 2 + 300 * maxInfoGain k 1 (N + 1) + (log ((N + 1) / δ)) ^ 3) * gpPosteriorStd k s 1 0`
almost everywhere (on probability `1 > 1 - δ = 1 / 2`). -/
theorem erratum_gptheorem_dependent_noise_nonzero_rkhs_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H ℝ ℝ) (k : ℝ → ℝ → ℝ) (h : H) (N : ℕ) (s : Fin N → ℝ)
      (ε : Fin N → Ω → ℝ) (B reg σN δ : ℝ),
      Matrix.PosSemidef k ∧ (∀ a b, RKHS.kernel H a b 1 = k a b) ∧ (∀ x, k x x ≤ 1) ∧
      h ≠ 0 ∧ 0 < B ∧ ‖h‖ = B ∧ 0 < reg ∧ 0 < σN ∧ 0 < δ ∧ δ < 1 ∧
      N = 100000 ∧
      (∀ i, ∫ ω, ε i ω ∂P = 0) ∧
      (∀ i, ∀ᵐ ω ∂P, |ε i ω| ≤ σN) ∧
      1 - δ < P.real {ω : Ω |
        Real.sqrt (2 * B ^ 2 + 300 * maxInfoGain k reg (N + 1) +
            (Real.log (((N : ℝ) + 1) / δ)) ^ 3) * gpPosteriorStd k s reg 0 <
          |gpPosteriorMean k s (fun i ↦ h (s i) + ε i ω) reg 0 - h 0|} := by
  let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let k : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  obtain ⟨H, instN, instI, instC, instR, hk_eq⟩ :=
    ((TauCeti.posSemidef_feature_rkhs_tfae k).out 1 4).mp TauCeti.posSemidef_const_one
  have hinner : ∀ a b : ℝ, ⟪RKHS.kerFun H a 1, RKHS.kerFun H b 1⟫_ℝ = k a b :=
    (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hk_eq).2
  let h : H := RKHS.kerFun H 0 1
  have hh_eval : ∀ x : ℝ, h x = 1 := fun x ↦ by
    have h1 := RKHS.inner_kerFun x (1 : ℝ) h
    simp only [RCLike.inner_apply, conj_trivial, one_mul] at h1; linarith [hinner 0 x]
  have hh_norm : ‖h‖ = 1 := by
    have hsq : ‖h‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact hinner 0 0
    nlinarith [norm_nonneg h]
  have hh_ne : h ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hh_norm; norm_num at hh_norm
  let N : ℕ := 100000
  let s : Fin N → ℝ := fun _ ↦ 0
  let ε : Fin N → ℝ → ℝ := fun _ ω ↦ ω
  refine ⟨ℝ, inferInstance, P, inferInstance, H, instN, instI, instC, instR, k, h, N, s, ε,
    1, 1, 1, 1 / 2, TauCeti.posSemidef_const_one, hk_eq, fun _ ↦ by simp [k], hh_ne,
    by norm_num, hh_norm, by norm_num, by norm_num, by norm_num, by norm_num, rfl,
    fun _ ↦ TauCeti.Probability.integral_id_rademacherMeasure, fun _ ↦ ?_, ?_⟩
  · filter_upwards [rademacherMeasure_symm_const_bound] with ω hω; exact abs_le.mpr hω
  · let ones : Fin N → ℝ := fun _ ↦ 1
    have hmean : ∀ ω : ℝ,
        gpPosteriorMean k s (fun i ↦ h (s i) + ε i ω) 1 0 - h 0 =
          ((N : ℝ) * ω - 1) / ((N : ℝ) + 1) := fun ω ↦ by
      rw [gpPosteriorMean_def, hh_eval 0,
        show (fun i : Fin N ↦ h (s i) + ε i ω) = (1 + ω) • ones by ext; simp [hh_eval, ε, ones],
        show kernelEvalVec k s 0 = ones by ext; rfl, constOne_inv_mulVec_ones N s,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        show dotProduct ones ones = (N : ℝ) by simp [ones, dotProduct]]
      field_simp [(by positivity : (N : ℝ) + 1 ≠ 0)]; ring
    have hae : ∀ᵐ ω ∂P, ω ∈ {ω : ℝ |
        Real.sqrt (2 * (1 : ℝ) ^ 2 + 300 * maxInfoGain k 1 (N + 1) +
            (Real.log (((N : ℝ) + 1) / (1 / 2 : ℝ))) ^ 3) * gpPosteriorStd k s 1 0 <
          |gpPosteriorMean k s (fun i ↦ h (s i) + ε i ω) 1 0 - h 0|} := by
      filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (Measure.map_id (μ := P))] with ω hω
      rw [hmean ω]
      exact (constOne_srinivas_bound_lt_half zero_le_one le_rfl).trans
        (by rcases hω with rfl | rfl <;> norm_num [N])
    change 1 - (1 / 2 : ℝ) < P.real _
    rw [rademacherMeasure_real_eq_one_of_ae hae]; norm_num

end GPTheoremCounterexample

/-! ### 3. Repaired Frequentist RKHS Confidence Bounds (Theorem `thrm:GPtheorem`) -/

section FrequentistConfidenceBounds

private lemma inv_add_smul_mul_comm {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) {reg : ℝ} (hreg : 0 < reg) :
    let M := K + reg • (1 : Matrix (Fin N) (Fin N) ℝ)
    K * M⁻¹ = M⁻¹ * K := by
  intro M
  have hInvM : Invertible M := (posDef_gram_add_smul_one hK hreg).isUnit.invertible
  have hKM : K * M = M * K := by
    simp only [M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
  calc K * M⁻¹ = (M⁻¹ * M) * (K * M⁻¹) := by
        rw [← Matrix.invOf_eq_nonsing_inv, invOf_mul_self, Matrix.one_mul]
    _ = M⁻¹ * ((K * M) * M⁻¹) := by simp only [Matrix.mul_assoc, hKM]
    _ = M⁻¹ * K := by
        simp only [Matrix.mul_assoc, ← Matrix.invOf_eq_nonsing_inv, mul_invOf_self, Matrix.mul_one]

private lemma norm_rkhs_error_le_of_quadForm {S H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : S → H) (k : S → S → ℝ) (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    {N : ℕ} (s : Fin N → S) (w : H) (ε : Fin N → ℝ) {reg B : ℝ} (hreg : 0 < reg) (hB : 0 ≤ B)
    (hw : ‖w‖ ≤ B) (sTest : S) :
    let K := kernelGramMatrix k s
    let M := K + reg • (1 : Matrix (Fin N) (Fin N) ℝ)
    |gpPosteriorMean k s (fun i ↦ ⟪w, φ (s i)⟫_ℝ + ε i) reg sTest - ⟪w, φ sTest⟫_ℝ| ≤
      (B + Real.sqrt (reg⁻¹ * dotProduct ε ((M⁻¹ * K) *ᵥ ε))) * gpPosteriorStd k s reg sTest := by
  intro K M
  let αStar : Fin N → ℝ := M⁻¹ *ᵥ kernelEvalVec k s sTest
  have hK_psd : K.PosSemidef :=
    ProbabilityTheory.posSemidef_kernelSampleGram_of_posSemidef
      (TauCeti.posSemidef_of_inner_eq hk) s
  have hK_symm : K.IsSymm := Matrix.isHermitian_iff_isSymm.mp hK_psd.isHermitian
  have hInvM : Invertible M := (posDef_gram_add_smul_one hK_psd hreg).isUnit.invertible
  have hM_mul : M *ᵥ αStar = kernelEvalVec k s sTest := by
    dsimp only [αStar]
    rw [Matrix.mulVec_mulVec, ← Matrix.invOf_eq_nonsing_inv, mul_invOf_self, Matrix.one_mulVec]
  have hK_αStar : K *ᵥ αStar = kernelEvalVec k s sTest - reg • αStar :=
    eq_sub_of_add_eq (by simpa only [M, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec] using hM_mul)
  have hM_comm : K * M⁻¹ = M⁻¹ * K := inv_add_smul_mul_comm hK_psd hreg
  have hdot_K : dotProduct (K *ᵥ (M⁻¹ *ᵥ ε)) αStar =
      ⟪∑ i : Fin N, (M⁻¹ *ᵥ ε) i • φ (s i), ∑ j : Fin N, αStar j • φ (s j)⟫_ℝ := by
    let u : Fin N → ℝ := M⁻¹ *ᵥ ε
    change dotProduct (K *ᵥ u) αStar =
      ⟪∑ i : Fin N, u i • φ (s i), ∑ j : Fin N, αStar j • φ (s j)⟫_ℝ
    rw [sum_inner]; simp_rw [real_inner_smul_left, inner_sum, real_inner_smul_right, hk]
    simp only [dotProduct, Matrix.mulVec, K, kernelGramMatrix_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsym : k (s j) (s i) = k (s i) (s j) := by
      simpa only [K, kernelGramMatrix_apply, Matrix.transpose_apply] using
        congrFun (congrFun hK_symm.eq i) j
    rw [hsym]; ring
  have hdot_K_test : dotProduct (K *ᵥ (M⁻¹ *ᵥ ε)) αStar + reg * dotProduct (M⁻¹ *ᵥ ε) αStar =
      dotProduct (M⁻¹ *ᵥ ε) (kernelEvalVec k s sTest) := by
    have hK_eps : dotProduct (K *ᵥ (M⁻¹ *ᵥ ε)) αStar = dotProduct (M⁻¹ *ᵥ ε) (K *ᵥ αStar) := by
      calc dotProduct (K *ᵥ (M⁻¹ *ᵥ ε)) αStar
          = dotProduct αStar (K *ᵥ (M⁻¹ *ᵥ ε)) := dotProduct_comm _ _
        _ = dotProduct (Kᵀ *ᵥ αStar) (M⁻¹ *ᵥ ε) := by
            rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        _ = dotProduct (M⁻¹ *ᵥ ε) (K *ᵥ αStar) := by rw [hK_symm.eq, dotProduct_comm]
    rw [hK_eps, hK_αStar, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
  have hcs_rkhs : |⟪w, φ sTest - ∑ i : Fin N, αStar i • φ (s i)⟫_ℝ| ≤
      B * ‖φ sTest - ∑ i : Fin N, αStar i • φ (s i)‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  have hcross_eq :
      dotProduct (M⁻¹ *ᵥ ε) (kernelEvalVec k s sTest) =
        ⟪∑ i : Fin N, (M⁻¹ *ᵥ ε) i • φ (s i), φ sTest - ∑ j : Fin N, αStar j • φ (s j)⟫_ℝ +
          dotProduct (K *ᵥ (M⁻¹ *ᵥ ε)) αStar := by
    have hsum1 : ⟪∑ i : Fin N, (M⁻¹ *ᵥ ε) i • φ (s i), φ sTest⟫_ℝ =
        dotProduct (M⁻¹ *ᵥ ε) (kernelEvalVec k s sTest) := by
      rw [sum_inner]; simp_rw [real_inner_smul_left, hk]; simp [dotProduct]
    rw [inner_sub_right, hsum1, hdot_K]; ring
  have hnoise_part :
      ⟪∑ i : Fin N, (M⁻¹ *ᵥ ε) i • φ (s i), φ sTest - ∑ j : Fin N, αStar j • φ (s j)⟫_ℝ =
        reg * dotProduct (M⁻¹ *ᵥ ε) αStar := by linarith [hdot_K_test.trans hcross_eq]
  let vH : H := ∑ i : Fin N, (M⁻¹ *ᵥ ε) i • φ (s i)
  let rH : H := φ sTest - ∑ i : Fin N, αStar i • φ (s i)
  have hvH_norm_sq : ‖vH‖ ^ 2 = dotProduct (M⁻¹ *ᵥ ε) (K *ᵥ (M⁻¹ *ᵥ ε)) := by
    let u : Fin N → ℝ := M⁻¹ *ᵥ ε
    change ‖∑ i : Fin N, u i • φ (s i)‖ ^ 2 = dotProduct u (K *ᵥ u)
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [real_inner_smul_left, inner_sum, real_inner_smul_right, hk]
    simp only [dotProduct, Matrix.mulVec, K, kernelGramMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  let bN : Fin N → ℝ := (Real.sqrt reg)⁻¹ • (K *ᵥ (M⁻¹ *ᵥ ε))
  let aN : Fin N → ℝ := Real.sqrt reg • αStar
  have hCS_noise : |dotProduct ε αStar| ≤
      Real.sqrt (reg⁻¹ * dotProduct ε ((M⁻¹ * K) *ᵥ ε)) * gpPosteriorStd k s reg sTest := by
    have hM_id : M *ᵥ (M⁻¹ *ᵥ ε) = ε := by
      rw [Matrix.mulVec_mulVec, ← Matrix.invOf_eq_nonsing_inv, mul_invOf_self, Matrix.one_mulVec]
    have hKα : dotProduct (K *ᵥ (M⁻¹ *ᵥ ε)) αStar + reg * dotProduct (M⁻¹ *ᵥ ε) αStar =
        dotProduct ε αStar := by
      have h1 : K *ᵥ (M⁻¹ *ᵥ ε) + reg • (M⁻¹ *ᵥ ε) = ε := by
        simpa only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hM_id
      simpa only [add_dotProduct, smul_dotProduct, smul_eq_mul] using
        congrArg (fun v : Fin N → ℝ ↦ dotProduct v αStar) h1
    have hbNaN : dotProduct bN aN = dotProduct (K *ᵥ (M⁻¹ *ᵥ ε)) αStar := by
      simp only [bN, aN, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hreg).ne', one_mul]
    have hpair : dotProduct ε αStar = ⟪vH, rH⟫_ℝ + dotProduct bN aN := by
      rw [← hKα, hnoise_part, hbNaN, add_comm]
    have hnorm_b : ‖vH‖ ^ 2 + dotProduct bN bN = reg⁻¹ * dotProduct ε ((M⁻¹ * K) *ᵥ ε) := by
      have hbN_sq : dotProduct bN bN = reg⁻¹ * dotProduct (K *ᵥ (M⁻¹ *ᵥ ε)) (K *ᵥ (M⁻¹ *ᵥ ε)) := by
        simp only [bN, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hreg.le]
      have hKM_fac : dotProduct (M⁻¹ *ᵥ ε) (K *ᵥ (M⁻¹ *ᵥ ε)) +
          reg⁻¹ * dotProduct (K *ᵥ (M⁻¹ *ᵥ ε)) (K *ᵥ (M⁻¹ *ᵥ ε)) =
          reg⁻¹ * dotProduct (K *ᵥ (M⁻¹ *ᵥ ε)) (M *ᵥ (M⁻¹ *ᵥ ε)) := by
        have hM_mul2 : M *ᵥ (M⁻¹ *ᵥ ε) = K *ᵥ (M⁻¹ *ᵥ ε) + reg • (M⁻¹ *ᵥ ε) := by
          simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        rw [hM_mul2, dotProduct_add, dotProduct_smul, smul_eq_mul, mul_add,
          dotProduct_comm (K *ᵥ (M⁻¹ *ᵥ ε)) (M⁻¹ *ᵥ ε), ← mul_assoc, inv_mul_cancel₀ hreg.ne',
          one_mul, add_comm]
      have hKE_eq : dotProduct (K *ᵥ (M⁻¹ *ᵥ ε)) ε = dotProduct ε ((M⁻¹ * K) *ᵥ ε) := by
        rw [dotProduct_comm, Matrix.mulVec_mulVec, hM_comm]
      rw [hvH_norm_sq, hbN_sq, hKM_fac, hM_id, hKE_eq]
    have hnorm_a : ‖rH‖ ^ 2 + dotProduct aN aN = gpPosteriorVar k s reg sTest := by
      have haN_sq : dotProduct aN aN = reg * dotProduct αStar αStar := by
        simp only [aN, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [← mul_assoc, Real.mul_self_sqrt hreg.le]
      rw [haN_sq]; exact (gpPosteriorVar_eq_norm_sq_add φ k hk s hreg sTest).symm
    have hcs1 : |⟪vH, rH⟫_ℝ| ≤ ‖vH‖ * ‖rH‖ := abs_real_inner_le_norm vH rH
    have hcs2 : |dotProduct bN aN| ≤
        Real.sqrt (dotProduct bN bN) * Real.sqrt (dotProduct aN aN) := by
      let bE : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 bN
      let aE : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 aN
      have hnorm : ∀ v : Fin N → ℝ, ‖WithLp.toLp 2 v‖ = Real.sqrt (dotProduct v v) := fun v ↦ by
        rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [show dotProduct bN aN = ⟪bE, aE⟫_ℝ by simp [bE, aE, PiLp.inner_apply, dotProduct,
        mul_comm], ← hnorm bN, ← hnorm aN]
      exact abs_real_inner_le_norm bE aE
    have hcs_2d : ‖vH‖ * ‖rH‖ + Real.sqrt (dotProduct bN bN) * Real.sqrt (dotProduct aN aN) ≤
        Real.sqrt (‖vH‖ ^ 2 + dotProduct bN bN) * Real.sqrt (‖rH‖ ^ 2 + dotProduct aN aN) := by
      have hb_nn : 0 ≤ dotProduct bN bN := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      have ha_nn : 0 ≤ dotProduct aN aN := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      refine (Real.le_sqrt_of_sq_le ?_).trans (Real.sqrt_mul (by positivity) _ |> le_of_eq)
      rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt hb_nn, Real.sq_sqrt ha_nn]
      nlinarith [sq_nonneg (‖vH‖ * Real.sqrt (dotProduct aN aN) -
        Real.sqrt (dotProduct bN bN) * ‖rH‖), Real.sq_sqrt hb_nn, Real.sq_sqrt ha_nn]
    calc |dotProduct ε αStar|
        = |⟪vH, rH⟫_ℝ + dotProduct bN aN| := by rw [hpair]
      _ ≤ |⟪vH, rH⟫_ℝ| + |dotProduct bN aN| := abs_add_le _ _
      _ ≤ ‖vH‖ * ‖rH‖ + Real.sqrt (dotProduct bN bN) * Real.sqrt (dotProduct aN aN) :=
          add_le_add hcs1 hcs2
      _ ≤ Real.sqrt (‖vH‖ ^ 2 + dotProduct bN bN) * Real.sqrt (‖rH‖ ^ 2 + dotProduct aN aN) :=
        hcs_2d
      _ = Real.sqrt (reg⁻¹ * dotProduct ε ((M⁻¹ * K) *ᵥ ε)) * gpPosteriorStd k s reg sTest := by
          rw [hnorm_b, hnorm_a, gpPosteriorStd_def]
  have hvar_rH : ‖rH‖ ≤ gpPosteriorStd k s reg sTest := by
    have hnn : 0 ≤ reg * dotProduct αStar αStar :=
      mul_nonneg hreg.le (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    have hle : ‖rH‖ ^ 2 ≤ gpPosteriorVar k s reg sTest := by
      have hvar_eq := gpPosteriorVar_eq_norm_sq_add φ k hk s hreg sTest
      change gpPosteriorVar k s reg sTest = ‖rH‖ ^ 2 + reg * dotProduct αStar αStar at hvar_eq
      linarith
    rw [gpPosteriorStd_def, ← Real.sqrt_sq (norm_nonneg rH)]; exact Real.sqrt_le_sqrt hle
  rw [gpPosteriorMean_sub_inner_eq φ k s w ε reg sTest]
  change |dotProduct ε αStar - ⟪w, rH⟫_ℝ| ≤ _
  calc |dotProduct ε αStar - ⟪w, rH⟫_ℝ|
      ≤ |dotProduct ε αStar| + |⟪w, rH⟫_ℝ| := abs_sub _ _
    _ ≤ Real.sqrt (reg⁻¹ * dotProduct ε ((M⁻¹ * K) *ᵥ ε)) * gpPosteriorStd k s reg sTest +
          B * gpPosteriorStd k s reg sTest :=
        add_le_add hCS_noise (hcs_rkhs.trans (mul_le_mul_of_nonneg_left hvar_rH hB))
    _ = (B + Real.sqrt (reg⁻¹ * dotProduct ε ((M⁻¹ * K) *ᵥ ε))) * gpPosteriorStd k s reg sTest := by
        ring

private lemma posSemidef_inv_gram_add_smul_mul_gram {N : ℕ}
    {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosSemidef) {reg : ℝ} (hreg : 0 < reg) :
    let M := K + reg • (1 : Matrix (Fin N) (Fin N) ℝ)
    (M⁻¹ * K).PosSemidef := by
  intro M
  have hM_pd : M.PosDef := posDef_gram_add_smul_one hK hreg
  have hInvM : Invertible M := hM_pd.isUnit.invertible
  have hK_symm : K.IsSymm := Matrix.isHermitian_iff_isSymm.mp hK.isHermitian
  have hM_symm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM_pd.isHermitian
  have hMinv_symm : M⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hM_symm.eq]
  have hSymm : (M⁻¹ * K).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, hK_symm.eq, hMinv_symm.eq,
      inv_add_smul_mul_comm hK hreg]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hSymm) fun x ↦ ?_
  rw [star_trivial]
  let y : Fin N → ℝ := M⁻¹ *ᵥ x
  have hx_eq : x = M *ᵥ y := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, ← Matrix.invOf_eq_nonsing_inv, mul_invOf_self, Matrix.one_mulVec]
  have hstep1 : dotProduct x ((M⁻¹ * K) *ᵥ x) = dotProduct y ((K * K + reg • K) *ᵥ y) := by
    calc dotProduct x ((M⁻¹ * K) *ᵥ x)
        = dotProduct (M *ᵥ y) ((M⁻¹ * K) *ᵥ (M *ᵥ y)) := by rw [← hx_eq]
      _ = dotProduct (M *ᵥ y) (M⁻¹ *ᵥ (K *ᵥ (M *ᵥ y))) := by
          rw [← Matrix.mulVec_mulVec (M *ᵥ y) M⁻¹ K]
      _ = dotProduct (Mᵀ *ᵥ (M⁻¹ *ᵥ (K *ᵥ (M *ᵥ y)))) y := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = dotProduct y (K *ᵥ (M *ᵥ y)) := by
          rw [hM_symm.eq, dotProduct_comm, Matrix.mulVec_mulVec, ← Matrix.invOf_eq_nonsing_inv,
            mul_invOf_self, Matrix.one_mulVec]
      _ = dotProduct y ((K * K + reg • K) *ᵥ y) := by
          rw [Matrix.mulVec_mulVec y K M]
          simp only [M, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
  rw [hstep1, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h1 : 0 ≤ dotProduct y ((K * K) *ᵥ y) := by
    have hK_y : dotProduct y ((K * K) *ᵥ y) = dotProduct (K *ᵥ y) (K *ᵥ y) := by
      rw [← Matrix.mulVec_mulVec y K K, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hK_symm.eq]
    rw [hK_y]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  exact add_nonneg h1 (mul_nonneg hreg.le
    (by simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg y))

private lemma trace_inv_gram_add_smul_mul_gram_le_logDet {N : ℕ}
    {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosSemidef) {reg : ℝ} (hreg : 0 < reg) :
    let M := K + reg • (1 : Matrix (Fin N) (Fin N) ℝ)
    (M⁻¹ * K).trace ≤ Real.log (Matrix.det ((1 : Matrix (Fin N) (Fin N) ℝ) + reg⁻¹ • K)) := by
  intro M
  let P := M⁻¹ * K
  have hP_psd : P.PosSemidef := posSemidef_inv_gram_add_smul_mul_gram hK hreg
  have hM_pd : M.PosDef := posDef_gram_add_smul_one hK hreg
  have hInvM : Invertible M := hM_pd.isUnit.invertible
  let B : Matrix (Fin N) (Fin N) ℝ := (1 : Matrix (Fin N) (Fin N) ℝ) + reg⁻¹ • K
  have hB_eq : B = reg⁻¹ • M := by
    simp only [B, M, smul_add, smul_smul, inv_mul_cancel₀ hreg.ne', one_smul]; rw [add_comm]
  have h1P : (1 : Matrix (Fin N) (Fin N) ℝ) - P = reg • M⁻¹ := by
    calc (1 : Matrix (Fin N) (Fin N) ℝ) - P
        = M⁻¹ * M - M⁻¹ * K := by dsimp only [P]; rw [← Matrix.invOf_eq_nonsing_inv, invOf_mul_self]
      _ = M⁻¹ * (reg • (1 : Matrix (Fin N) (Fin N) ℝ)) := by rw [← Matrix.mul_sub]; simp [M]
      _ = reg • M⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hPB : (1 - P) * B = 1 := by
    rw [h1P, hB_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ hreg.ne', one_smul, ← Matrix.invOf_eq_nonsing_inv, invOf_mul_self]
  have h1P_det : (1 - P).det * B.det = 1 := by rw [← Matrix.det_mul, hPB, Matrix.det_one]
  let μ := hP_psd.isHermitian.eigenvalues
  have h1P_pd : (1 - P).PosDef := by rw [h1P]; exact hM_pd.inv.smul hreg
  have h1P_spec : 1 - P = Unitary.conjStarAlgAut ℝ (Matrix (Fin N) (Fin N) ℝ)
      hP_psd.isHermitian.eigenvectorUnitary (Matrix.diagonal fun i ↦ 1 - μ i) := by
    conv_lhs => rw [hP_psd.isHermitian.spectral_theorem]
    have hd : RCLike.ofReal (K := ℝ) ∘ μ = μ := rfl
    rw [hd, ← map_one (Unitary.conjStarAlgAut ℝ (Matrix (Fin N) (Fin N) ℝ)
        hP_psd.isHermitian.eigenvectorUnitary),
      ← map_sub (Unitary.conjStarAlgAut ℝ (Matrix (Fin N) (Fin N) ℝ)
        hP_psd.isHermitian.eigenvectorUnitary)]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  have h1P_det_prod : (1 - P).det = ∏ i : Fin N, (1 - μ i) := by
    rw [h1P_spec, Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_diagonal]
    have hU : ((star hP_psd.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
        (hP_psd.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)) = 1 :=
      hP_psd.isHermitian.eigenvectorUnitary.2.1
    calc _ = (∏ i : Fin N, (1 - μ i)) *
            ((star hP_psd.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ).det *
              (hP_psd.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ).det) := by ring
      _ = ∏ i : Fin N, (1 - μ i) := by rw [← Matrix.det_mul, hU, Matrix.det_one, mul_one]
  have h1μ_pos : ∀ i : Fin N, 0 < 1 - μ i := fun i ↦ by
    let v : EuclideanSpace ℝ (Fin N) := hP_psd.isHermitian.eigenvectorBasis i
    have hv_ne : v.ofLp ≠ 0 := fun h0 ↦
      hP_psd.isHermitian.eigenvectorBasis.orthonormal.ne_zero i (PiLp.ext (congr_fun h0))
    have hquad_pos := h1P_pd.dotProduct_mulVec_pos hv_ne
    have hv_eig : P *ᵥ v.ofLp = μ i • v.ofLp := hP_psd.isHermitian.mulVec_eigenvectorBasis i
    have hv_norm : dotProduct v.ofLp v.ofLp = 1 := by
      have hn : ‖v‖ ^ 2 = 1 := by
        rw [hP_psd.isHermitian.eigenvectorBasis.orthonormal.1 i, one_pow]
      rwa [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial] at hn
    rwa [Matrix.sub_mulVec, Matrix.one_mulVec, hv_eig, star_trivial, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hv_norm, mul_one] at hquad_pos
  have hB_det_eq : B.det = ∏ i : Fin N, (1 - μ i)⁻¹ := by
    have hmul : (∏ i : Fin N, (1 - μ i)) * (∏ i : Fin N, (1 - μ i)⁻¹) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ ↦ mul_inv_cancel₀ (h1μ_pos i).ne'
    rw [h1P_det_prod] at h1P_det
    exact (eq_inv_of_mul_eq_one_right h1P_det).trans (eq_inv_of_mul_eq_one_right hmul).symm
  have hP_tr : P.trace = ∑ i : Fin N, μ i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hP_psd.isHermitian.trace_eq_sum_eigenvalues
  rw [hB_det_eq, Real.log_prod fun i _ ↦ inv_ne_zero (h1μ_pos i).ne', hP_tr]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 := Real.one_sub_inv_le_log_of_pos (inv_pos.mpr (h1μ_pos i))
  rw [inv_inv] at h1; linarith

private lemma trace_sq_le_trace_pow_two_psd {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.PosSemidef) (hP1 : (1 - P).PosSemidef) :
    (P ^ 2).trace ≤ P.trace ∧ ‖P‖ ≤ 1 := by
  classical
  let μ := hP.isHermitian.eigenvalues
  have hμ0 : ∀ i : Fin N, 0 ≤ μ i := fun i ↦ hP.eigenvalues_nonneg i
  have hμ1 : ∀ i : Fin N, μ i ≤ 1 := fun i ↦ by
    let v : EuclideanSpace ℝ (Fin N) := hP.isHermitian.eigenvectorBasis i
    have hnn := hP1.dotProduct_mulVec_nonneg v.ofLp
    have hv_eig : P *ᵥ v.ofLp = μ i • v.ofLp := hP.isHermitian.mulVec_eigenvectorBasis i
    have hv_norm : dotProduct v.ofLp v.ofLp = 1 := by
      have hn : ‖v‖ ^ 2 = 1 := by rw [hP.isHermitian.eigenvectorBasis.orthonormal.1 i, one_pow]
      rwa [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial] at hn
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv_eig, star_trivial, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hv_norm, mul_one] at hnn
    linarith
  have htr_sq : (P ^ 2).trace = ∑ i : Fin N, μ i ^ 2 :=
    (hermitian_sum_sq_eigenvalues_eq_trace_sq hP.isHermitian).symm
  have htr : P.trace = ∑ i : Fin N, μ i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hP.isHermitian.trace_eq_sum_eigenvalues
  refine ⟨?_, ?_⟩
  · rw [htr_sq, htr]; exact Finset.sum_le_sum fun i _ ↦ by nlinarith [hμ0 i, hμ1 i]
  · rw [← hermitian_norm_eigenvalues_eq_l2_opNorm hP.isHermitian]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hμ0 i], hμ1 i⟩

private lemma posSemidef_one_sub_inv_gram_mul_gram {N : ℕ}
    {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosSemidef) {reg : ℝ} (hreg : 0 < reg) :
    let M := K + reg • (1 : Matrix (Fin N) (Fin N) ℝ)
    (1 - M⁻¹ * K).PosSemidef := by
  intro M
  have hM_pd : M.PosDef := posDef_gram_add_smul_one hK hreg
  have hInvM : Invertible M := hM_pd.isUnit.invertible
  have h1P_eq : 1 - M⁻¹ * K = reg • M⁻¹ := by
    calc (1 : Matrix (Fin N) (Fin N) ℝ) - M⁻¹ * K
        = M⁻¹ * M - M⁻¹ * K := by rw [← Matrix.invOf_eq_nonsing_inv, invOf_mul_self]
      _ = M⁻¹ * (reg • (1 : Matrix (Fin N) (Fin N) ℝ)) := by rw [← Matrix.mul_sub]; simp [M]
      _ = reg • M⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]
  rw [h1P_eq]; exact hM_pd.inv.posSemidef.smul hreg.le

private lemma quadForm_inv_gram_mul_gram_eq_cfcSqrt {N : ℕ}
    {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosSemidef) {reg : ℝ} (hreg : 0 < reg)
    (v : Fin N → ℝ) :
    let M := K + reg • (1 : Matrix (Fin N) (Fin N) ℝ)
    let A := CFC.sqrt (M⁻¹ * K)
    ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 = dotProduct v ((M⁻¹ * K) *ᵥ v) := by
  intro M A
  have hP : (M⁻¹ * K).PosSemidef := posSemidef_inv_gram_add_smul_mul_gram hK hreg
  have hAT : Aᵀ = A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact ((CFC.sqrt_nonneg _).posSemidef).isHermitian.eq
  rw [norm_toLp_mulVec_sq, hAT, CFC.sqrt_mul_sqrt_self _ hP.nonneg]

private lemma tail_budget_le_srinivas {γ l L : ℝ} (hγ : 0 ≤ γ) (hl : 0 ≤ l) (hL : 1 + l ≤ L) :
    2 * (2 * γ + 2 * Real.sqrt (2 * γ * l) + 2 * l) ≤ 300 * γ + L ^ 3 := by
  have hcross : 4 * Real.sqrt (2 * γ * l) ≤ 160 * γ + l / 20 := by
    have hmul : 4 * Real.sqrt (2 * γ * l) = 2 * (Real.sqrt (160 * γ) * Real.sqrt (l / 20)) := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ 160 * γ),
        show 160 * γ * (l / 20) = 4 * (2 * γ * l) by ring,
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]]
      ring
    rw [hmul]
    nlinarith [sq_nonneg (Real.sqrt (160 * γ) - Real.sqrt (l / 20)),
      Real.sq_sqrt (by positivity : 0 ≤ 160 * γ), Real.sq_sqrt (by positivity : 0 ≤ l / 20)]
  have hl_cube : (81 / 20 : ℝ) * l ≤ (1 + l) ^ 3 := by
    nlinarith [sq_nonneg (40 * l - 7), pow_nonneg hl 3]
  have hL_cube : (1 + l) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by linarith) hL 3
  linarith

private lemma one_le_measureReal_add_compl {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Set Ω) :
    (1 : ℝ) ≤ P.real A + P.real Aᶜ := by
  have h1 : (1 : ℝ≥0∞) ≤ P A + P Aᶜ :=
    measure_univ.symm.le.trans ((measure_mono fun ω _ ↦ em (ω ∈ A)).trans (measure_union_le A Aᶜ))
  have h1r := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top P A, measure_ne_top P Aᶜ⟩) h1
  rw [ENNReal.toReal_add (measure_ne_top P A) (measure_ne_top P Aᶜ), ENNReal.toReal_one] at h1r
  simpa only [measureReal_def] using h1r

private lemma one_sub_le_measureReal_of_compl {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {A : Set Ω} {δ : ℝ} (hδ : 0 ≤ δ)
    (hA : P Aᶜ ≤ ENNReal.ofReal δ) :
    1 - δ ≤ P.real A := by
  have hbad : P.real Aᶜ ≤ δ := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal hδ] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hA
  linarith [one_le_measureReal_add_compl P A]

private lemma measure_compl_le_of_subgaussianVector {S H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : S → H) (k : S → S → ℝ) (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    {N : ℕ} (s : Fin N → S) (w : H) {B σN reg δ : ℝ}
    (hB : 0 ≤ B) (hw : ‖w‖ ≤ B) (hreg : 0 < reg) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ε : Ω → EuclideanSpace ℝ (Fin N)} (hσN : 0 ≤ σN)
    (hε : ∀ α : EuclideanSpace ℝ (Fin N),
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ ⟪α, ε ω⟫_ℝ)
        (‖α‖₊ ^ 2 * ⟨σN ^ 2, sq_nonneg σN⟩) P) :
    P {ω : Ω | ∀ sTest : S,
      |gpPosteriorMean k s (fun i ↦ ⟪w, φ (s i)⟫_ℝ + (ε ω).ofLp i) reg sTest -
          ⟪w, φ sTest⟫_ℝ| ≤
        (B + σN * Real.sqrt (reg⁻¹ * (2 * infoGain k reg s +
          2 * Real.sqrt (2 * infoGain k reg s * Real.log (1 / δ)) +
          2 * Real.log (1 / δ)))) * gpPosteriorStd k s reg sTest}ᶜ ≤ ENNReal.ofReal δ := by
  let K : Matrix (Fin N) (Fin N) ℝ := kernelGramMatrix k s
  let M : Matrix (Fin N) (Fin N) ℝ := K + reg • (1 : Matrix (Fin N) (Fin N) ℝ)
  let Q : Matrix (Fin N) (Fin N) ℝ := M⁻¹ * K
  let A : Matrix (Fin N) (Fin N) ℝ := CFC.sqrt Q
  have hK_psd : K.PosSemidef :=
    ProbabilityTheory.posSemidef_kernelSampleGram_of_posSemidef
      (TauCeti.posSemidef_of_inner_eq hk) s
  have hQ_psd : Q.PosSemidef := posSemidef_inv_gram_add_smul_mul_gram hK_psd hreg
  obtain ⟨hQ_tr_sq, hQ_norm⟩ :=
    trace_sq_le_trace_pow_two_psd hQ_psd (posSemidef_one_sub_inv_gram_mul_gram hK_psd hreg)
  have hAT : Aᵀ = A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact ((CFC.sqrt_nonneg Q).posSemidef).isHermitian.eq
  have hAA : Aᵀ * A = Q := by rw [hAT]; exact CFC.sqrt_mul_sqrt_self Q hQ_psd.nonneg
  let t : ℝ := Real.log (1 / δ)
  have ht : 0 ≤ t := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hQ_tr_le : Q.trace ≤ 2 * infoGain k reg s := by
    have htr := trace_inv_gram_add_smul_mul_gram_le_logDet hK_psd hreg
    rwa [show 2 * infoGain k reg s = Real.log (Matrix.det (1 + reg⁻¹ • K)) by
      rw [infoGain_def]; ring]
  have hS2_le : ((Aᵀ * A) ^ 2).trace ≤ 2 * infoGain k reg s :=
    hAA.symm ▸ hQ_tr_sq.trans hQ_tr_le
  have hnorm_le : ‖Aᵀ * A‖ ≤ 1 := hAA.symm ▸ hQ_norm
  have hquad_rhs :
      σN ^ 2 * ((Aᵀ * A).trace + 2 * Real.sqrt (((Aᵀ * A) ^ 2).trace * t) + 2 * ‖Aᵀ * A‖ * t) ≤
        σN ^ 2 * (2 * infoGain k reg s + 2 * Real.sqrt (2 * infoGain k reg s * t) + 2 * t) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg σN)
    have htr_A : (Aᵀ * A).trace ≤ 2 * infoGain k reg s := hAA.symm ▸ hQ_tr_le
    have hsqrt_le : Real.sqrt (((Aᵀ * A) ^ 2).trace * t) ≤
        Real.sqrt (2 * infoGain k reg s * t) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hS2_le ht)
    have h2t : 2 * ‖Aᵀ * A‖ * t ≤ 2 * t := by nlinarith
    linarith
  let good : Set Ω := {ω : Ω | ∀ sTest : S,
    |gpPosteriorMean k s (fun i ↦ ⟪w, φ (s i)⟫_ℝ + (ε ω).ofLp i) reg sTest -
        ⟪w, φ sTest⟫_ℝ| ≤
      (B + σN * Real.sqrt (reg⁻¹ * (2 * infoGain k reg s +
        2 * Real.sqrt (2 * infoGain k reg s * t) + 2 * t))) * gpPosteriorStd k s reg sTest}
  let badQuad : Set Ω := {ω : Ω |
    ‖WithLp.toLp 2 (A *ᵥ (ε ω).ofLp)‖ ^ 2 >
      σN ^ 2 * ((Aᵀ * A).trace + 2 * Real.sqrt (((Aᵀ * A) ^ 2).trace * t) + 2 * ‖Aᵀ * A‖ * t)}
  have hcompl_sub : goodᶜ ⊆ badQuad := by
    intro ω hω; by_contra hnot; apply hω
    have hdot_le : dotProduct (ε ω).ofLp (Q *ᵥ (ε ω).ofLp) ≤
        σN ^ 2 * (2 * infoGain k reg s + 2 * Real.sqrt (2 * infoGain k reg s * t) + 2 * t) := by
      rw [← quadForm_inv_gram_mul_gram_eq_cfcSqrt hK_psd hreg (ε ω).ofLp]
      exact (le_of_not_gt hnot).trans hquad_rhs
    have hsqrt_le : Real.sqrt (reg⁻¹ * dotProduct (ε ω).ofLp (Q *ᵥ (ε ω).ofLp)) ≤
        σN * Real.sqrt (reg⁻¹ *
          (2 * infoGain k reg s + 2 * Real.sqrt (2 * infoGain k reg s * t) + 2 * t)) := by
      calc _ ≤ Real.sqrt (reg⁻¹ * (σN ^ 2 *
              (2 * infoGain k reg s + 2 * Real.sqrt (2 * infoGain k reg s * t) + 2 * t))) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdot_le (inv_nonneg.mpr hreg.le))
        _ = _ := by
            rw [show reg⁻¹ * (σN ^ 2 * (2 * infoGain k reg s +
                2 * Real.sqrt (2 * infoGain k reg s * t) + 2 * t)) =
              σN ^ 2 * (reg⁻¹ * (2 * infoGain k reg s +
                2 * Real.sqrt (2 * infoGain k reg s * t) + 2 * t)) by ring,
              Real.sqrt_mul (sq_nonneg σN), Real.sqrt_sq hσN]
    intro sTest
    have hdet := norm_rkhs_error_le_of_quadForm φ k hk s w (ε ω).ofLp hreg hB hw sTest
    exact hdet.trans (mul_le_mul_of_nonneg_right (by linarith)
      (by rw [gpPosteriorStd_def]; exact Real.sqrt_nonneg _))
  have hbad_le : P.real goodᶜ ≤ δ := by
    calc P.real goodᶜ ≤ P.real badQuad := measureReal_mono hcompl_sub
      _ ≤ Real.exp (-t) := quadForm_measureReal_gt_le_of_hasSubgaussianMGF hσN hε A ht
      _ = δ := by dsimp [t]; rw [← Real.log_inv, one_div, inv_inv, Real.exp_log hδ0]
  rw [← ENNReal.ofReal_toReal (measure_ne_top P goodᶜ), ← measureReal_def]
  exact ENNReal.ofReal_le_ofReal hbad_le

/-- Exact frequentist RKHS confidence bound for general subgaussian noise vectors satisfying
`∀ α, HasSubgaussianMGF (fun ω ↦ ⟪α, ε ω⟫_ℝ) (‖α‖₊ ^ 2 * ⟨σN ^ 2, sq_nonneg σN⟩) P`: for any
`δ ∈ (0, 1]` and `0 < reg`, with probability at least `1 - δ`, simultaneously for all `sTest : S`,
`|gpPosteriorMean k s (fun i ↦ ⟪w, φ (s i)⟫_ℝ + (ε ω).ofLp i) reg sTest - ⟪w, φ sTest⟫_ℝ| ≤`
`(B + σN * √(reg⁻¹ * (2 * infoGain k reg s + 2 * √(2 * infoGain k reg s * log (1 / δ)) +`
`2 * log (1 / δ)))) * gpPosteriorStd k s reg sTest`. -/
theorem abs_gpPosteriorMean_sub_inner_le_of_subgaussianVector {S H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : S → H) (k : S → S → ℝ) (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    {N : ℕ} (s : Fin N → S) (w : H) {B σN reg δ : ℝ}
    (hB : 0 ≤ B) (hw : ‖w‖ ≤ B) (hreg : 0 < reg) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ε : Ω → EuclideanSpace ℝ (Fin N)} (hσN : 0 ≤ σN)
    (hε : ∀ α : EuclideanSpace ℝ (Fin N),
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ ⟪α, ε ω⟫_ℝ)
        (‖α‖₊ ^ 2 * ⟨σN ^ 2, sq_nonneg σN⟩) P) :
    1 - δ ≤ P.real {ω : Ω | ∀ sTest : S,
      |gpPosteriorMean k s (fun i ↦ ⟪w, φ (s i)⟫_ℝ + (ε ω).ofLp i) reg sTest -
          ⟪w, φ sTest⟫_ℝ| ≤
        (B + σN * Real.sqrt (reg⁻¹ *
            (2 * infoGain k reg s +
              2 * Real.sqrt (2 * infoGain k reg s * Real.log (1 / δ)) +
              2 * Real.log (1 / δ)))) * gpPosteriorStd k s reg sTest} :=
  one_sub_le_measureReal_of_compl P hδ0.le
    (measure_compl_le_of_subgaussianVector φ k hk s w hB hw hreg hδ0 hδ1 hσN hε)

/-- Repaired frequentist RKHS confidence bound for independent zero-mean bounded noise
(`∀ᵐ ω, ε i ω ∈ [-σN, σN]`): with probability at least `1 - δ`, simultaneously for all `sTest : S`,
`|gpPosteriorMean k s (fun i ↦ ⟪w, φ (s i)⟫_ℝ + ε i ω) reg sTest - ⟪w, φ sTest⟫_ℝ| ≤`
`(B + σN * √(reg⁻¹ * (2 * infoGain k reg s + 2 * √(2 * infoGain k reg s * log (1 / δ)) +`
`2 * log (1 / δ)))) * gpPosteriorStd k s reg sTest`. -/
theorem abs_gpPosteriorMean_sub_inner_le_of_iIndep_bounded {S H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : S → H) (k : S → S → ℝ) (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    {N : ℕ} (s : Fin N → S) (w : H) {B σN reg δ : ℝ}
    (hB : 0 ≤ B) (hw : ‖w‖ ≤ B) (hσN : 0 ≤ σN) (hreg : 0 < reg) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ε : Fin N → Ω → ℝ} (hindep : iIndepFun ε P)
    (hmeas : ∀ i, AEMeasurable (ε i) P)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, ε i ω ∈ Set.Icc (-σN) σN)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0) :
    1 - δ ≤ P.real {ω : Ω | ∀ sTest : S,
      |gpPosteriorMean k s (fun i ↦ ⟪w, φ (s i)⟫_ℝ + ε i ω) reg sTest - ⟪w, φ sTest⟫_ℝ| ≤
        (B + σN * Real.sqrt (reg⁻¹ *
            (2 * infoGain k reg s +
              2 * Real.sqrt (2 * infoGain k reg s * Real.log (1 / δ)) +
              2 * Real.log (1 / δ)))) * gpPosteriorStd k s reg sTest} := by
  have hε_sg : ∀ i, HasSubgaussianMGF (ε i) ⟨σN ^ 2, sq_nonneg σN⟩ P := fun i ↦ by
    have h0 := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (hmeas i) (hbdd i) (hmean i)
    have hnorm : ((‖σN - (-σN)‖₊ / 2) ^ 2 : ℝ≥0) = ⟨σN ^ 2, sq_nonneg σN⟩ := by
      ext; change (‖σN - (-σN)‖ / 2) ^ 2 = σN ^ 2
      rw [show σN - -σN = 2 * σN by ring, Real.norm_of_nonneg (by positivity)]; ring
    rw [hnorm] at h0
    simpa only [sub_zero] using h0
  let εVec : Ω → EuclideanSpace ℝ (Fin N) := fun ω ↦ WithLp.toLp 2 (fun i ↦ ε i ω)
  have hvec : ∀ α : EuclideanSpace ℝ (Fin N),
      HasSubgaussianMGF (fun ω ↦ ⟪α, εVec ω⟫_ℝ) (‖α‖₊ ^ 2 * ⟨σN ^ 2, sq_nonneg σN⟩) P :=
    hasSubgaussianMGF_inner_of_iIndepFun hindep hε_sg
  simpa only [εVec, WithLp.ofLp_toLp] using
    abs_gpPosteriorMean_sub_inner_le_of_subgaussianVector φ k hk s w hB hw hreg hδ0 hδ1 hσN hvec

private lemma measure_compl_le_srinivas {S H Ω : Type*} [Nonempty S]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : S → H) (k : S → S → ℝ) (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    {N : ℕ} (s : Fin N → S) (w : H) {B σN reg δ κ : ℝ}
    (hB : 0 ≤ B) (hw : ‖w‖ ≤ B) (hσN : 0 ≤ σN) (hreg : 0 < reg) (hσ_reg : σN ^ 2 ≤ reg)
    (hκ : ∀ x, k x x ≤ κ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ε : Fin N → Ω → ℝ} (hindep : iIndepFun ε P)
    (hmeas : ∀ i, AEMeasurable (ε i) P)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, ε i ω ∈ Set.Icc (-σN) σN)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0) :
    P {ω : Ω | ∀ sTest : S,
      |gpPosteriorMean k s (fun i ↦ ⟪w, φ (s i)⟫_ℝ + ε i ω) reg sTest - ⟪w, φ sTest⟫_ℝ| ≤
        Real.sqrt (2 * B ^ 2 + 300 * maxInfoGain k reg (N + 1) +
            (Real.log (((N : ℝ) + 1) / δ)) ^ 3) * gpPosteriorStd k s reg sTest}ᶜ ≤
      ENNReal.ofReal δ := by
  have hk_psd : Matrix.PosSemidef k := TauCeti.posSemidef_of_inner_eq hk
  have hinfo_le : infoGain k reg s ≤ maxInfoGain k reg (N + 1) := by
    have h1 := le_csSup (bddAbove_range_infoGain hk_psd hreg hκ N) ⟨s, rfl⟩
    rw [← maxInfoGain_def] at h1
    exact h1.trans (maxInfoGain_mono hk_psd hreg hκ (Nat.le_succ N))
  have hgamma_nn : 0 ≤ maxInfoGain k reg (N + 1) :=
    (infoGain_nonneg hk_psd reg hreg s).trans hinfo_le
  have hL_nn : 0 ≤ Real.log (((N : ℝ) + 1) / δ) := Real.log_nonneg <|
    (one_le_div hδ0).mpr (hδ1.trans (by linarith [Nat.cast_nonneg (α := ℝ) N]))
  rcases N with _ | _ | m
  · have huniv : {ω : Ω | ∀ sTest : S,
        |gpPosteriorMean k s (fun i ↦ ⟪w, φ (s i)⟫_ℝ + ε i ω) reg sTest - ⟪w, φ sTest⟫_ℝ| ≤
          Real.sqrt (2 * B ^ 2 + 300 * maxInfoGain k reg (0 + 1) +
              (Real.log ((((0 : ℕ) : ℝ) + 1) / δ)) ^ 3) *
            gpPosteriorStd k s reg sTest} = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun ω sTest ↦ ?_
      have hmean0 : gpPosteriorMean k s (fun i ↦ ⟪w, φ (s i)⟫_ℝ + ε i ω) reg sTest = 0 := by
        simp [gpPosteriorMean_def]
      have hstd0 : gpPosteriorStd k s reg sTest = Real.sqrt (k sTest sTest) := by
        simp
      have hφ_norm : ‖φ sTest‖ = Real.sqrt (k sTest sTest) := by
        rw [← Real.sqrt_sq (norm_nonneg (φ sTest)), ← real_inner_self_eq_norm_sq, hk]
      have hcs : |⟪w, φ sTest⟫_ℝ| ≤ B * gpPosteriorStd k s reg sTest := by
        rw [hstd0, ← hφ_norm]
        exact (abs_real_inner_le_norm w (φ sTest)).trans
          (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
      have hcoef : B ≤ Real.sqrt (2 * B ^ 2 + 300 * maxInfoGain k reg (0 + 1) +
          (Real.log ((((0 : ℕ) : ℝ) + 1) / δ)) ^ 3) :=
        Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg B, hgamma_nn, pow_nonneg hL_nn 3])
      have hstd_nn : 0 ≤ gpPosteriorStd k s reg sTest := by
        rw [gpPosteriorStd_def]; exact Real.sqrt_nonneg _
      rw [hmean0, zero_sub, abs_neg]
      exact hcs.trans (mul_le_mul_of_nonneg_right hcoef hstd_nn)
    rw [huniv, Set.compl_univ, measure_empty]; exact bot_le
  · let k₀ : ℝ := k (s 0) (s 0)
    have hk₀ : 0 ≤ k₀ := by
      dsimp only [k₀]; rw [← hk (s 0) (s 0), real_inner_self_eq_norm_sq]; exact sq_nonneg _
    let M : Matrix (Fin 1) (Fin 1) ℝ := kernelGramMatrix k s + reg • 1
    have hM_eq : M = Matrix.of (fun _ _ : Fin 1 ↦ k₀ + reg) := by
      ext i j; fin_cases i; fin_cases j; simp [M, k₀]
    have hM_inv : M⁻¹ = Matrix.of (fun _ _ : Fin 1 ↦ (k₀ + reg)⁻¹) := by
      rw [hM_eq]; refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, mul_inv_cancel₀ (by linarith : k₀ + reg ≠ 0)]
    have hquad : ∀ v : Fin 1 → ℝ,
        dotProduct v ((M⁻¹ * kernelGramMatrix k s) *ᵥ v) = (v 0) ^ 2 * (k₀ / (k₀ + reg)) :=
      fun v ↦ by simp [dotProduct, Matrix.mulVec, hM_inv, Matrix.mul_apply, k₀]; ring
    have hinfo1 : k₀ / (k₀ + reg) ≤ 2 * infoGain k reg s := by
      rw [infoGain_def, show (2 : ℝ) * ((1 / 2 : ℝ) *
          Real.log (Matrix.det ((1 : Matrix (Fin 1) (Fin 1) ℝ) + reg⁻¹ • kernelGramMatrix k s))) =
          Real.log (Matrix.det ((1 : Matrix (Fin 1) (Fin 1) ℝ) + reg⁻¹ • kernelGramMatrix k s)) by
        ring, Matrix.det_unique]
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        kernelGramMatrix_apply, smul_eq_mul]
      have hlog1 := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 1 + reg⁻¹ * k₀)
      have halg : 1 - (1 + reg⁻¹ * k₀)⁻¹ = k₀ / (k₀ + reg) := by
        field_simp [hreg.ne', (by linarith : k₀ + reg ≠ 0)]; ring
      change k₀ / (k₀ + reg) ≤ Real.log (1 + reg⁻¹ * k (s 0) (s 0))
      rw [← halg]; exact hlog1
    have hsub : {ω : Ω | ∀ sTest : S,
        |gpPosteriorMean k s (fun i ↦ ⟪w, φ (s i)⟫_ℝ + ε i ω) reg sTest - ⟪w, φ sTest⟫_ℝ| ≤
          Real.sqrt (2 * B ^ 2 + 300 * maxInfoGain k reg (0 + 1 + 1) +
              (Real.log ((((0 + 1 : ℕ) : ℝ) + 1) / δ)) ^ 3) *
            gpPosteriorStd k s reg sTest}ᶜ ⊆
        {ω : Ω | ¬ (ε 0 ω ∈ Set.Icc (-σN) σN)} := by
      intro ω hω_bad hω_bcc; apply hω_bad; intro sTest
      have hε_sq : (ε 0 ω) ^ 2 ≤ reg :=
        (by nlinarith [hω_bcc.1, hω_bcc.2] : (ε 0 ω) ^ 2 ≤ σN ^ 2).trans hσ_reg
      have hreg_eps : reg⁻¹ * (ε 0 ω) ^ 2 ≤ 1 := by
        rw [← div_eq_inv_mul, div_le_one hreg]; exact hε_sq
      have hquad_le :
          reg⁻¹ * dotProduct (fun i ↦ ε i ω) ((M⁻¹ * kernelGramMatrix k s) *ᵥ (fun i ↦ ε i ω)) ≤
            2 * maxInfoGain k reg (0 + 1 + 1) := by
        rw [hquad]
        calc reg⁻¹ * ((ε 0 ω) ^ 2 * (k₀ / (k₀ + reg)))
            = (reg⁻¹ * (ε 0 ω) ^ 2) * (k₀ / (k₀ + reg)) := by ring
          _ ≤ 1 * (k₀ / (k₀ + reg)) := mul_le_mul_of_nonneg_right hreg_eps (by positivity)
          _ ≤ 2 * infoGain k reg s := by linarith
          _ ≤ 2 * maxInfoGain k reg (0 + 1 + 1) := by linarith
      have hdet := norm_rkhs_error_le_of_quadForm φ k hk s w (fun i ↦ ε i ω) hreg hB hw sTest
      have hsqrt_le : Real.sqrt (reg⁻¹ * dotProduct (fun i ↦ ε i ω)
          ((M⁻¹ * kernelGramMatrix k s) *ᵥ (fun i ↦ ε i ω))) ≤
          Real.sqrt (2 * maxInfoGain k reg (0 + 1 + 1)) := Real.sqrt_le_sqrt hquad_le
      have hsq_rt : Real.sqrt (2 * maxInfoGain k reg (0 + 1 + 1)) ^ 2 =
          2 * maxInfoGain k reg (0 + 1 + 1) := Real.sq_sqrt (by positivity)
      have hcoef : B + Real.sqrt (reg⁻¹ * dotProduct (fun i ↦ ε i ω)
          ((M⁻¹ * kernelGramMatrix k s) *ᵥ (fun i ↦ ε i ω))) ≤
          Real.sqrt (2 * B ^ 2 + 300 * maxInfoGain k reg (0 + 1 + 1) +
            (Real.log ((((0 + 1 : ℕ) : ℝ) + 1) / δ)) ^ 3) := by
        refine (add_le_add le_rfl hsqrt_le).trans (Real.le_sqrt_of_sq_le ?_)
        nlinarith [sq_nonneg (B - Real.sqrt (2 * maxInfoGain k reg (0 + 1 + 1))), hgamma_nn,
          pow_nonneg hL_nn 3]
      have hstd_nn : 0 ≤ gpPosteriorStd k s reg sTest := by
        rw [gpPosteriorStd_def]; exact Real.sqrt_nonneg _
      exact hdet.trans (mul_le_mul_of_nonneg_right hcoef hstd_nn)
    rw [measure_mono_null hsub (ae_iff.mp (hbdd 0))]; exact bot_le
  · let γ := maxInfoGain k reg (m + 2 + 1)
    let l := Real.log (1 / δ)
    let L := Real.log ((((m + 2 : ℕ) : ℝ) + 1) / δ)
    have hl_nn : 0 ≤ l := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
    have hinfo_nn : 0 ≤ infoGain k reg s := infoGain_nonneg hk_psd reg hreg s
    have h1_le_logN : 1 ≤ Real.log (((m + 2 : ℕ) : ℝ) + 1) := by
      have hexp : Real.exp 1 < ((m + 2 : ℕ) : ℝ) + 1 :=
        Real.exp_one_lt_d9.trans_le (by push_cast; linarith)
      exact ((Real.lt_log_iff_exp_lt (by positivity)).mpr hexp).le
    have h1l_le_L : 1 + l ≤ L := by
      have hL_eq : L = Real.log (((m + 2 : ℕ) : ℝ) + 1) + l := by
        dsimp [L, l]
        rw [show (((m + 2 : ℕ) : ℝ) + 1) / δ = (((m + 2 : ℕ) : ℝ) + 1) * (1 / δ) by ring,
          Real.log_mul (by positivity) (one_div_pos.mpr hδ0).ne']
      linarith
    have htail_num :
        (B + σN * Real.sqrt (reg⁻¹ * (2 * infoGain k reg s +
          2 * Real.sqrt (2 * infoGain k reg s * l) + 2 * l))) ^ 2 ≤
          2 * B ^ 2 + 300 * γ + L ^ 3 := by
      let x := σN * Real.sqrt (reg⁻¹ * (2 * infoGain k reg s +
        2 * Real.sqrt (2 * infoGain k reg s * l) + 2 * l))
      have hinner_mono : 2 * infoGain k reg s + 2 * Real.sqrt (2 * infoGain k reg s * l) + 2 * l ≤
          2 * γ + 2 * Real.sqrt (2 * γ * l) + 2 * l := by
        have h2 : Real.sqrt (2 * infoGain k reg s * l) ≤ Real.sqrt (2 * γ * l) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) hl_nn)
        linarith
      have hx_sq : x ^ 2 ≤ 2 * γ + 2 * Real.sqrt (2 * γ * l) + 2 * l := by
        dsimp [x]; rw [mul_pow, Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hreg.le) (by positivity))]
        have hratio : σN ^ 2 * reg⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hreg]; exact hσ_reg
        calc σN ^ 2 * (reg⁻¹ * (2 * infoGain k reg s +
                2 * Real.sqrt (2 * infoGain k reg s * l) + 2 * l))
            = (σN ^ 2 * reg⁻¹) * (2 * infoGain k reg s +
                2 * Real.sqrt (2 * infoGain k reg s * l) + 2 * l) := by ring
          _ ≤ 1 * (2 * infoGain k reg s +
                2 * Real.sqrt (2 * infoGain k reg s * l) + 2 * l) :=
              mul_le_mul_of_nonneg_right hratio (by positivity)
          _ ≤ 2 * γ + 2 * Real.sqrt (2 * γ * l) + 2 * l := by linarith
      have hsplit : (B + x) ^ 2 ≤ 2 * B ^ 2 + 2 * x ^ 2 := by nlinarith [sq_nonneg (B - x)]
      have hbudget := tail_budget_le_srinivas hgamma_nn hl_nn h1l_le_L
      change (B + x) ^ 2 ≤ 2 * B ^ 2 + 300 * γ + L ^ 3; linarith
    have hε_sg : ∀ i, HasSubgaussianMGF (ε i) ⟨σN ^ 2, sq_nonneg σN⟩ P := fun i ↦ by
      have h0 := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
        (hmeas i) (hbdd i) (hmean i)
      have hnorm : ((‖σN - (-σN)‖₊ / 2) ^ 2 : ℝ≥0) = ⟨σN ^ 2, sq_nonneg σN⟩ := by
        ext; change (‖σN - (-σN)‖ / 2) ^ 2 = σN ^ 2
        rw [show σN - -σN = 2 * σN by ring, Real.norm_of_nonneg (by positivity)]; ring
      rw [hnorm] at h0; simpa only [sub_zero] using h0
    have hbase := measure_compl_le_of_subgaussianVector φ k hk s w hB hw hreg hδ0 hδ1 hσN
      (hasSubgaussianMGF_inner_of_iIndepFun hindep hε_sg)
    refine hbase.trans' (measure_mono (Set.compl_subset_compl.mpr fun ω hω sTest ↦ ?_))
    have hstd_nn : 0 ≤ gpPosteriorStd k s reg sTest := by
      rw [gpPosteriorStd_def]; exact Real.sqrt_nonneg _
    have hcoef := (Real.le_sqrt (by positivity) (by positivity)).mpr htail_num
    exact (hω sTest).trans (mul_le_mul_of_nonneg_right hcoef hstd_nn)

/-- Srinivas–Krause–Kakade–Seeger frequentist RKHS confidence bound (with sample-independence
and `σN ^ 2 ≤ reg`) for all `N : ℕ`, `δ ∈ (0, 1]`, `0 ≤ B`, `‖w‖ ≤ B`, `0 ≤ σN`, `0 < reg`,
and `∀ x, k x x ≤ κ`: uniformly over `sTest : S` with probability at least `1 - δ`,
`|gpPosteriorMean k s (fun i ↦ ⟪w, φ (s i)⟫_ℝ + ε i ω) reg sTest - ⟪w, φ sTest⟫_ℝ| ≤`
`√(2 * B ^ 2 + 300 * maxInfoGain k reg (N + 1) + (log ((N + 1) / δ)) ^ 3) *`
`gpPosteriorStd k s reg sTest`. -/
theorem abs_gpPosteriorMean_sub_inner_le_srinivas {S H Ω : Type*} [Nonempty S]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : S → H) (k : S → S → ℝ) (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    {N : ℕ} (s : Fin N → S) (w : H) {B σN reg δ κ : ℝ}
    (hB : 0 ≤ B) (hw : ‖w‖ ≤ B) (hσN : 0 ≤ σN) (hreg : 0 < reg) (hσ_reg : σN ^ 2 ≤ reg)
    (hκ : ∀ x, k x x ≤ κ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ε : Fin N → Ω → ℝ} (hindep : iIndepFun ε P)
    (hmeas : ∀ i, AEMeasurable (ε i) P)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, ε i ω ∈ Set.Icc (-σN) σN)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0) :
    1 - δ ≤ P.real {ω : Ω | ∀ sTest : S,
      |gpPosteriorMean k s (fun i ↦ ⟪w, φ (s i)⟫_ℝ + ε i ω) reg sTest - ⟪w, φ sTest⟫_ℝ| ≤
        Real.sqrt (2 * B ^ 2 + 300 * maxInfoGain k reg (N + 1) +
            (Real.log (((N : ℝ) + 1) / δ)) ^ 3) * gpPosteriorStd k s reg sTest} :=
  one_sub_le_measureReal_of_compl P hδ0.le (measure_compl_le_srinivas
    φ k hk s w hB hw hσN hreg hσ_reg hκ hδ0 hδ1 hindep hmeas hbdd hmean)

/-- Canonical reproducing kernel Hilbert space (`[RKHS ℝ H S ℝ]`) form of the
Srinivas–Krause–Kakade–Seeger frequentist confidence bound for all `N : ℕ`, `δ ∈ (0, 1]`,
`0 ≤ B`, `‖f‖ ≤ B`, `0 ≤ σN`, `0 < reg`, `σN ^ 2 ≤ reg`, and `∀ x, k x x ≤ κ`: uniformly over
`sTest : S` with probability at least `1 - δ`,
`|gpPosteriorMean k s (fun i ↦ f (s i) + ε i ω) reg sTest - f sTest| ≤`
`√(2 * B ^ 2 + 300 * maxInfoGain k reg (N + 1) + (log ((N + 1) / δ)) ^ 3) *`
`gpPosteriorStd k s reg sTest`. -/
theorem abs_gpPosteriorMean_sub_inner_le_srinivas_rkhs {S H Ω : Type*} [Nonempty S]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H S ℝ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (k : S → S → ℝ) (hk : ∀ a b, RKHS.kernel H a b 1 = k a b)
    {N : ℕ} (s : Fin N → S) (f : H) {B σN reg δ κ : ℝ}
    (hB : 0 ≤ B) (hf : ‖f‖ ≤ B) (hσN : 0 ≤ σN) (hreg : 0 < reg) (hσ_reg : σN ^ 2 ≤ reg)
    (hκ : ∀ x, k x x ≤ κ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ε : Fin N → Ω → ℝ} (hindep : iIndepFun ε P)
    (hmeas : ∀ i, AEMeasurable (ε i) P)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, ε i ω ∈ Set.Icc (-σN) σN)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0) :
    1 - δ ≤ P.real {ω : Ω | ∀ sTest : S,
      |gpPosteriorMean k s (fun i ↦ f (s i) + ε i ω) reg sTest - f sTest| ≤
        Real.sqrt (2 * B ^ 2 + 300 * maxInfoGain k reg (N + 1) +
            (Real.log (((N : ℝ) + 1) / δ)) ^ 3) * gpPosteriorStd k s reg sTest} := by
  have hinner : ∀ a b, ⟪RKHS.kerFun H a 1, RKHS.kerFun H b 1⟫_ℝ = k a b :=
    (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hk).2
  have heval : ∀ a : S, ⟪f, RKHS.kerFun H a 1⟫_ℝ = f a := fun a ↦ by
    simpa only [RCLike.inner_apply, conj_trivial, one_mul] using RKHS.inner_kerFun a (1 : ℝ) f
  simpa only [heval] using
    abs_gpPosteriorMean_sub_inner_le_srinivas (fun a ↦ RKHS.kerFun H a 1) k hinner s f
      hB hf hσN hreg hσ_reg hκ hδ0 hδ1 hindep hmeas hbdd hmean

private lemma hasSum_one_div_nat_add_one_mul :
    HasSum (fun m : ℕ ↦ (1 : ℝ) / (((m : ℝ) + 1) * ((m : ℝ) + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun m ↦ by positivity]
  have hpart : ∀ n : ℕ,
      (∑ m ∈ Finset.range n, (1 : ℝ) / (((m : ℝ) + 1) * ((m : ℝ) + 2))) =
        1 - 1 / ((n : ℝ) + 1) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]; push_cast
      field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), (by positivity : (n : ℝ) + 1 + 1 ≠ 0)]; ring
  simp_rw [hpart]
  simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma one_sub_le_measureReal_iInter {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (G : ℕ → Set Ω) (δt : ℕ → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hnonneg : ∀ m, 0 ≤ δt m) (hsum : HasSum δt δ)
    (hterm : ∀ m, P (G m)ᶜ ≤ ENNReal.ofReal (δt m)) :
    1 - δ ≤ P.real (⋂ m : ℕ, G m) := by
  have hbad_enn : P (⋂ m : ℕ, G m)ᶜ ≤ ENNReal.ofReal δ := by
    rw [Set.compl_iInter]
    calc P (⋃ m : ℕ, (G m)ᶜ) ≤ ∑' m : ℕ, P (G m)ᶜ := measure_iUnion_le _
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (δt m) := tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' m : ℕ, δt m) :=
          (ENNReal.ofReal_tsum_of_nonneg hnonneg hsum.summable).symm
      _ = ENNReal.ofReal δ := by rw [hsum.tsum_eq]
  exact one_sub_le_measureReal_of_compl P hδ hbad_enn

/-- Anytime (uniform over all `t : ℕ` with `1 ≤ t` and `sTest : S`)
Srinivas–Krause–Kakade–Seeger frequentist RKHS confidence bound for all `δ ∈ (0, 1]`,
`0 ≤ B`, `‖w‖ ≤ B`, `0 ≤ σN`, `0 < reg`, `σN ^ 2 ≤ reg`, and `∀ x, k x x ≤ κ`, proved via a
union bound with `δ_t = δ / (t * (t + 1))`. -/
theorem abs_gpPosteriorMean_sub_inner_le_srinivas_anytime {S H Ω : Type*} [Nonempty S]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : S → H) (k : S → S → ℝ) (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    (s : ℕ → S) (w : H) {B σN reg δ κ : ℝ}
    (hB : 0 ≤ B) (hw : ‖w‖ ≤ B) (hσN : 0 ≤ σN) (hreg : 0 < reg) (hσ_reg : σN ^ 2 ≤ reg)
    (hκ : ∀ x, k x x ≤ κ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ε : ℕ → Ω → ℝ} (hindep : iIndepFun ε P) (hmeas : ∀ i, AEMeasurable (ε i) P)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, ε i ω ∈ Set.Icc (-σN) σN) (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0) :
    1 - δ ≤ P.real {ω : Ω | ∀ t : ℕ, 1 ≤ t → ∀ sTest : S,
      |gpPosteriorMean k (fun i : Fin t ↦ s i.1)
          (fun i : Fin t ↦ ⟪w, φ (s i.1)⟫_ℝ + ε i.1 ω) reg sTest - ⟪w, φ sTest⟫_ℝ| ≤
        Real.sqrt (2 * B ^ 2 + 300 * maxInfoGain k reg (t + 1) +
            (Real.log ((t : ℝ) * ((t : ℝ) + 1) ^ 2 / δ)) ^ 3) *
          gpPosteriorStd k (fun i : Fin t ↦ s i.1) reg sTest} := by
  let δt : ℕ → ℝ := fun m ↦ δ / (((m : ℝ) + 1) * ((m : ℝ) + 2))
  let goodM : ℕ → Set Ω := fun m ↦ {ω : Ω | ∀ sTest : S,
    |gpPosteriorMean k (fun i : Fin (m + 1) ↦ s i.1)
        (fun i : Fin (m + 1) ↦ ⟪w, φ (s i.1)⟫_ℝ + ε i.1 ω) reg sTest - ⟪w, φ sTest⟫_ℝ| ≤
      Real.sqrt (2 * B ^ 2 + 300 * maxInfoGain k reg (m + 1 + 1) +
          (Real.log (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) ^ 2 / δ)) ^ 3) *
        gpPosteriorStd k (fun i : Fin (m + 1) ↦ s i.1) reg sTest}
  have hterm : ∀ m : ℕ, P (goodM m)ᶜ ≤ ENNReal.ofReal (δt m) := fun m ↦ by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hδm0 : 0 < δt m := div_pos hδ0 (by positivity)
    have hδm1 : δt m ≤ 1 := div_le_one_of_le₀ (hδ1.trans (by nlinarith)) (by positivity)
    have hbase := measure_compl_le_srinivas φ k hk (fun i : Fin (m + 1) ↦ s i.1) w
      hB hw hσN hreg hσ_reg hκ hδm0 hδm1 (hindep.precomp Fin.val_injective)
      (fun i ↦ hmeas i.1) (fun i ↦ hbdd i.1) (fun i ↦ hmean i.1)
    have heq_log : (((m + 1 : ℕ) : ℝ) + 1) / δt m =
        ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) ^ 2 / δ := by
      dsimp [δt]; push_cast; field_simp [hδ0.ne']; ring
    simpa only [heq_log] using hbase
  have hsum : HasSum δt δ := by
    simpa only [δt, mul_one_div, mul_one] using hasSum_one_div_nat_add_one_mul.mul_left δ
  refine (one_sub_le_measureReal_iInter P goodM δt δ hδ0.le
    (fun m ↦ div_nonneg hδ0.le (by positivity)) hsum hterm).trans (measureReal_mono ?_)
  intro ω hω t ht sTest
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, t = m + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  exact Set.mem_iInter.mp hω m sTest

private lemma infinitePi_rademacher_noise :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ TauCeti.Probability.rademacherMeasure
    let ε : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    iIndepFun ε P ∧ (∀ i, AEMeasurable (ε i) P) ∧
      (∀ i, ∀ᵐ ω ∂P, ε i ω ∈ Set.Icc (-1 : ℝ) 1) ∧ (∀ i, ∫ ω, ε i ω ∂P = 0) := by
  intro P ε
  refine ⟨?_, fun i ↦ (measurable_pi_apply i).aemeasurable, fun i ↦ ?_, fun i ↦ ?_⟩
  · simpa [P, ε] using ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id)
  · have hmp := measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) i
    exact hmp.quasiMeasurePreserving.ae rademacherMeasure_symm_const_bound
  · have hmp := measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) i
    have hint := integral_map (measurable_pi_apply i).aemeasurable
      (measurable_id : Measurable (id : ℝ → ℝ)).aestronglyMeasurable (μ := P)
    rw [hmp.map_eq] at hint
    exact hint.symm.trans TauCeti.Probability.integral_id_rademacherMeasure

/-- Unconditional non-degenerate joint witness for `abs_gpPosteriorMean_sub_inner_le_srinivas_rkhs`
with `N = 2`, non-constant squared-exponential kernel `ProbabilityTheory.rbfKernel 1` on `ℝ`,
non-constant nonzero RKHS target `f = RKHS.kerFun H 0 1`, `δ = 1 / 2`, and i.i.d. Rademacher
noise on `Measure.infinitePi`. -/
theorem srinivas_rkhs_joint_witness :
    ∃ (S H Ω : Type) (_ : Nonempty S) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H S ℝ) (_ : MeasurableSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (k : S → S → ℝ) (N : ℕ) (s : Fin N → S) (f : H) (B σN reg δ κ : ℝ)
      (ε : Fin N → Ω → ℝ) (a₀ a₁ : S),
      2 ≤ N ∧ (∀ a b, RKHS.kernel H a b 1 = k a b) ∧
      k a₀ a₀ ≠ k a₀ a₁ ∧ f a₀ ≠ f a₁ ∧ f ≠ 0 ∧
      0 < B ∧ ‖f‖ ≤ B ∧ 0 < σN ∧ 0 < reg ∧ σN ^ 2 ≤ reg ∧
      (∀ x, k x x ≤ κ) ∧ 0 < δ ∧ δ < 1 ∧
      iIndepFun ε P ∧ (∀ i, AEMeasurable (ε i) P) ∧
      (∀ i, ∀ᵐ ω ∂P, ε i ω ∈ Set.Icc (-σN) σN) ∧ (∀ i, ∫ ω, ε i ω ∂P = 0) ∧
      1 - δ ≤ P.real {ω : Ω | ∀ sTest : S,
        |gpPosteriorMean k s (fun i ↦ f (s i) + ε i ω) reg sTest - f sTest| ≤
          Real.sqrt (2 * B ^ 2 + 300 * maxInfoGain k reg (N + 1) +
              (Real.log (((N : ℝ) + 1) / δ)) ^ 3) * gpPosteriorStd k s reg sTest} := by
  let k : ℝ → ℝ → ℝ := ProbabilityTheory.rbfKernel 1
  have hk_psd : Matrix.PosSemidef k := ProbabilityTheory.posSemidef_rbfKernel zero_le_one
  obtain ⟨H, instN, instI, instC, instR, hk_eq⟩ :=
    ((TauCeti.posSemidef_feature_rkhs_tfae k).out 1 4).mp hk_psd
  have hinner : ∀ a b : ℝ, ⟪RKHS.kerFun H a 1, RKHS.kerFun H b 1⟫_ℝ = k a b :=
    (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hk_eq).2
  let f : H := RKHS.kerFun H 0 1
  have hf_eval : ∀ x : ℝ, f x = k 0 x := fun x ↦ by
    have h1 := RKHS.inner_kerFun x (1 : ℝ) f
    rw [RCLike.inner_apply, conj_trivial, one_mul] at h1
    rw [← h1, hinner 0 x]
  have hk00 : k 0 0 = 1 := ProbabilityTheory.rbfKernel_self 1 0
  have hk01 : k 0 1 < 1 := by
    dsimp only [k]; rw [ProbabilityTheory.rbfKernel_def, Real.exp_lt_one_iff]; norm_num
  have hk_ne : k 0 0 ≠ k 0 1 := by linarith
  have hf_ne_val : f 0 ≠ f 1 := by rw [hf_eval, hf_eval]; exact hk_ne
  have hf_sq : ‖f‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hinner 0 0, hk00]
  have hf_norm : ‖f‖ ≤ 1 := by nlinarith [norm_nonneg f]
  have hf_ne : f ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hf_sq; norm_num at hf_sq
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ TauCeti.Probability.rademacherMeasure
  let ε : Fin 2 → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i.1
  obtain ⟨hindep, hmeas, hbdd, hmean⟩ := infinitePi_rademacher_noise
  have hind2 : iIndepFun ε P := hindep.precomp Fin.val_injective
  have hprob := abs_gpPosteriorMean_sub_inner_le_srinivas_rkhs k hk_eq
    (fun i : Fin 2 ↦ (i : ℝ)) f (B := 1) (σN := 1) (reg := 1) (δ := 1 / 2) (κ := 1)
    zero_le_one hf_norm zero_le_one zero_lt_one (by norm_num)
    (fun x ↦ ProbabilityTheory.rbfKernel_le_one zero_le_one x x)
    (by norm_num) (by norm_num) hind2 (fun i ↦ hmeas i.1) (fun i ↦ hbdd i.1) (fun i ↦ hmean i.1)
  exact ⟨ℝ, H, ℕ → ℝ, inferInstance, instN, instI, instC, instR, inferInstance, P, inferInstance,
    k, 2, (fun i : Fin 2 ↦ (i : ℝ)), f, 1, 1, 1, 1 / 2, 1, ε, 0, 1, le_rfl, hk_eq, hk_ne,
    hf_ne_val, hf_ne, zero_lt_one, hf_norm, zero_lt_one, zero_lt_one, by norm_num,
    (fun x ↦ ProbabilityTheory.rbfKernel_le_one zero_le_one x x), by norm_num, by norm_num,
    hind2, (fun i ↦ hmeas i.1), (fun i ↦ hbdd i.1), (fun i ↦ hmean i.1), hprob⟩

/-- Unconditional non-degenerate joint witness for
`abs_gpPosteriorMean_sub_inner_le_srinivas_anytime` using `Measure.infinitePi` on `ℕ → ℝ` for
i.i.d. Rademacher noise, non-constant cosine kernel `k a b = Real.cos (a - b)`, non-constant
nonzero target `w = (1, 0)`, and `δ = 1 / 2`. -/
theorem srinivas_anytime_joint_witness :
    ∃ (S H Ω : Type) (_ : Nonempty S) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (φ : S → H) (k : S → S → ℝ) (s : ℕ → S) (w : H) (B σN reg δ κ : ℝ)
      (ε : ℕ → Ω → ℝ) (a₀ a₁ : S),
      (∀ a b, ⟪φ a, φ b⟫_ℝ = k a b) ∧
      k a₀ a₀ ≠ k a₀ a₁ ∧ ⟪w, φ a₀⟫_ℝ ≠ ⟪w, φ a₁⟫_ℝ ∧ w ≠ 0 ∧ s 0 ≠ s 1 ∧
      0 < B ∧ ‖w‖ ≤ B ∧ 0 < σN ∧ 0 < reg ∧ σN ^ 2 ≤ reg ∧
      (∀ x, k x x ≤ κ) ∧ 0 < δ ∧ δ < 1 ∧
      iIndepFun ε P ∧ (∀ i, AEMeasurable (ε i) P) ∧
      (∀ i, ∀ᵐ ω ∂P, ε i ω ∈ Set.Icc (-σN) σN) ∧ (∀ i, ∫ ω, ε i ω ∂P = 0) ∧
      1 - δ ≤ P.real {ω : Ω | ∀ t : ℕ, 1 ≤ t → ∀ sTest : S,
        |gpPosteriorMean k (fun i : Fin t ↦ s i.1)
            (fun i : Fin t ↦ ⟪w, φ (s i.1)⟫_ℝ + ε i.1 ω) reg sTest - ⟪w, φ sTest⟫_ℝ| ≤
          Real.sqrt (2 * B ^ 2 + 300 * maxInfoGain k reg (t + 1) +
              (Real.log ((t : ℝ) * ((t : ℝ) + 1) ^ 2 / δ)) ^ 3) *
            gpPosteriorStd k (fun i : Fin t ↦ s i.1) reg sTest} := by
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2 ![Real.cos x, Real.sin x]
  let k : ℝ → ℝ → ℝ := fun a b ↦ Real.cos (a - b)
  let s : ℕ → ℝ := fun n ↦ (n : ℝ)
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ TauCeti.Probability.rademacherMeasure
  let ε : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hk_eq : ∀ a b : ℝ, ⟪φ a, φ b⟫_ℝ = k a b := fun a b ↦ by
    dsimp only [φ, k]; rw [PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]
    simp [RCLike.inner_apply]; ring
  have hw_sq : ‖w‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [w, Fin.sum_univ_two]
  have hw_norm : ‖w‖ ≤ 1 := by nlinarith [norm_nonneg w]
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw_sq; norm_num at hw_sq
  have hinner0 : ⟪w, φ 0⟫_ℝ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [w, φ]
  have hinnerPi : ⟪w, φ Real.pi⟫_ℝ = -1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [w, φ]
  have hk_ne : k 0 0 ≠ k 0 Real.pi := by
    dsimp only [k]; simp only [sub_zero, zero_sub, Real.cos_zero, Real.cos_neg, Real.cos_pi]
    norm_num
  have hw_eval_ne : ⟪w, φ 0⟫_ℝ ≠ ⟪w, φ Real.pi⟫_ℝ := by rw [hinner0, hinnerPi]; norm_num
  obtain ⟨hindep, hmeas, hbdd, hmean⟩ := infinitePi_rademacher_noise
  have hprob := abs_gpPosteriorMean_sub_inner_le_srinivas_anytime φ k hk_eq s w
    (B := 1) (σN := 1) (reg := 1) (δ := 1 / 2) (κ := 1)
    zero_le_one hw_norm zero_le_one zero_lt_one (by norm_num) (fun x ↦ by simp [k])
    (by norm_num) (by norm_num) hindep hmeas hbdd hmean
  exact ⟨ℝ, EuclideanSpace ℝ (Fin 2), ℕ → ℝ, inferInstance, inferInstance, inferInstance,
    inferInstance, P, inferInstance, φ, k, s, w, 1, 1, 1, 1 / 2, 1, ε, 0, Real.pi, hk_eq,
    hk_ne, hw_eval_ne, hw_ne, by simp [s], zero_lt_one, hw_norm, zero_lt_one, zero_lt_one,
    by norm_num, (fun x ↦ by simp [k]), by norm_num, by norm_num,
    hindep, hmeas, hbdd, hmean, hprob⟩

end FrequentistConfidenceBounds

end Papers.arxiv_2406_06514

