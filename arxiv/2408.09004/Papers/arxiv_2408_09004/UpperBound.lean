module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Unique Subedi, Ambuj Tewari, "Controlling
   Statistical, Discretization, and Truncation Errors in Learning Fourier Linear Operators",
   arXiv:2408.09004 (v2), https://arxiv.org/abs/2408.09004v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09004.StatisticalError
public import Papers.arxiv_2408_09004.DiscretizationError
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Dirac.Def

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Analysis.Fourier.Monomial

/-!
# Theorem 1 Excess Risk Upper Bound, $\sqrt{n}$-Consistency, and Theorem 2 Prefactor Counterexample

Excess risk decomposition of Appendix D (`main.tex:835-883`), Theorem 1 (`\label{thm:rates}`,
`main.tex:399-403`), $\sqrt{n}$-risk consistency (`main.tex:405`), joint intended-domain
non-vacuity at $d = 3, s = 2$ (`main.tex:404`), and an unconditional counterexample to the unscaled
prefactor in Theorem 2 (`\label{thm:lowerbounds}`, `main.tex:423-426`) of `arXiv:2408.09004v2`.

## Main declarations

* `Papers.arxiv_2408_09004.exactModeEstimator`,
  `Papers.arxiv_2408_09004.exactLeastSquaresEstimator`,
  `Papers.arxiv_2408_09004.empRisk_exactLeastSquaresEstimator_le`: closed-form exact empirical
  risk minimizer $\widehat{T}_K \in \arg\min_{T \in \mathcal{T}_K} \widehat{r}(T)$ (`main.tex:850`).
* `Papers.arxiv_2408_09004.measurable_popRisk_exactLeastSquaresEstimator`,
  `Papers.arxiv_2408_09004.integrable_popRisk_dftLeastSquaresEstimator`,
  `Papers.arxiv_2408_09004.integrable_popRisk_exactLeastSquaresEstimator`.
* `Papers.arxiv_2408_09004.excessRisk_eq_termI_add_termII_add_termIII`,
  `Papers.arxiv_2408_09004.termII_le_statSupTrunc`,
  `Papers.arxiv_2408_09004.termI_le_stat_add_disc`,
  `Papers.arxiv_2408_09004.excessRisk_decomposition_le`: Appendix D decomposition (`852-880`).
* `Papers.arxiv_2408_09004.theorem1_excessRisk_upperBound`,
  `Papers.arxiv_2408_09004.corollary_sqrt_n_consistency`,
  `Papers.arxiv_2408_09004.nonvacuity_theorem1_d3_s2`.
* `Papers.arxiv_2408_09004.counterexample_theorem2_unscaled_d1_s1`,
  `Papers.arxiv_2408_09004.not_exists_unscaled_theorem2_d1_s1`,
  `Papers.arxiv_2408_09004.exists_valid_hyps_theorem2_d1_s1`.

## Source correspondence

* `main.tex` (`arXiv:2408.09004v2`), Section 3.3 (`main.tex:399-427`)
  and Appendix D (`main.tex:835-883`).

## Formalization Notes

1. In `arXiv:2408.09004v2`, Appendix D.2 (`main.tex:972-1007`), retaining $(2\pi)^{2s}$ from the
   Sobolev norm and applying Minkowski on `modesLe d K` (`DiscretizationError.lean`) establishes the
   discretization bound for all $d \ge 1$ (including $d = 1$, where $\pi \sqrt{3^{d - 2}} \le
   \sqrt{\pi^d}$ in `main.tex:1007` reverses since $\pi > 3$), so Theorem 1 holds as stated.
2. In `arXiv:2408.09004v2`, Theorem 2 (`\label{thm:lowerbounds}`, `main.tex:423-426`), the
   prefactor $\frac{B^2}{3(s + 1)}$ omits $(2\pi)^{2s}$ from $\|\psi_m\|_{\mathcal{H}^s}^2$. At
   $d = 1, s = 1, C = 1, K = 2, N = 10^5, n = 10^8$, `counterexample_theorem2_unscaled_d1_s1` and
   `not_exists_unscaled_theorem2_d1_s1` prove that for every probability measure $\mu$ on
   $\mathcal{H}^1(\mathbb{T}^1, \mathbb{R})^2$ and every $B > 0$ with $\|v\|_{\mathcal{H}^1},
   \|w\|_{\mathcal{H}^1} \le B$ $\mu$-a.e. (including $N^s \ge \sqrt{2}\,B$), the excess risk is
   strictly smaller than the unscaled Theorem 2 right-hand side.
-/

public section
noncomputable section
namespace Papers.arxiv_2408_09004

open Complex Filter Finset MeasureTheory Set Topology UnitAddTorus
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Real

private abbrev SobPair (d s : ℕ) : Type := SobolevTorus d s × SobolevTorus d s

/-! ### 1. Exact Empirical Risk Minimizer $\widehat{T}_K$, Measurability, and Risk Integrability -/

private theorem nonneg_of_ae_norm_le {d s : ℕ} {B : ℝ} {μ : Measure (SobPair d s)}
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) : 0 ≤ B := by
  have : (ae μ).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨p, hp, -⟩ := hμ.exists; exact (norm_nonneg p.1).trans hp

private theorem popRisk_le_of_mem_fourierOpClass {d s : ℕ} {C B : ℝ} {μ : Measure (SobPair d s)}
    [IsProbabilityMeasure μ] (hC : 0 ≤ C) (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B)
    {T : FourierOp d} (hT : T ∈ fourierOpClass d C) : popRisk μ T ≤ ((C + 1) * B) ^ 2 := by
  obtain ⟨lam, hlam, hbound, rfl⟩ := mem_fourierOpClass_iff.1 hT
  have hnorm := norm_fourierLinearOp_le lam hlam hC hbound
  rw [popRisk_def]
  refine (integral_mono_ae (integrable_norm_fourierOp_sub_sq hμ _)
    (integrable_const (((C + 1) * B) ^ 2)) ?_).trans_eq (by simp [Measure.real])
  filter_upwards [hμ] with p ⟨hp1, hp2⟩
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
  have h1 := ((fourierLinearOp lam hlam).le_opNorm p.1.toL2).trans
    (mul_le_mul hnorm (p.1.norm_toL2_le.trans hp1) (norm_nonneg _) hC)
  linarith [(realToComplexL2.norm_map p.2.toL2).trans_le (p.2.norm_toL2_le.trans hp2)]

/-- Closed-form modewise constrained least-squares multiplier $\widehat{\lambda}_m$ minimizing
exact empirical risk $\widehat{r}(T)$ over $\{|\lambda_m| \le C\}$ (`main.tex:850`). -/
def exactModeEstimator {d s n : ℕ} (C : ℝ)
    (S : Fin n → SobolevTorus d s × SobolevTorus d s) (m : Fin d → ℤ) : ℂ :=
  let denom : ℝ := ∑ i : Fin n, ‖realFourierCoeff (S i).1.toL2 m‖ ^ 2
  let numer : ℂ :=
    ∑ i : Fin n, conj (realFourierCoeff (S i).1.toL2 m) * realFourierCoeff (S i).2.toL2 m
  if denom = 0 then 0 else projDisk C (numer / (denom : ℂ))

/-- Definitional expansion of `exactModeEstimator`. -/
theorem exactModeEstimator_def {d s n : ℕ} (C : ℝ)
    (S : Fin n → SobolevTorus d s × SobolevTorus d s) (m : Fin d → ℤ) :
    exactModeEstimator C S m =
      if (∑ i : Fin n, ‖realFourierCoeff (S i).1.toL2 m‖ ^ 2) = 0 then 0
      else projDisk C
        ((∑ i : Fin n,
            conj (realFourierCoeff (S i).1.toL2 m) * realFourierCoeff (S i).2.toL2 m) /
          ((∑ i : Fin n, ‖realFourierCoeff (S i).1.toL2 m‖ ^ 2 : ℝ) : ℂ)) := by rfl

/-- Norm bound `‖exactModeEstimator C S m‖ ≤ C` when `0 ≤ C`. -/
theorem norm_exactModeEstimator_le {d s n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (S : Fin n → SobolevTorus d s × SobolevTorus d s) (m : Fin d → ℤ) :
    ‖exactModeEstimator C S m‖ ≤ C := by
  unfold exactModeEstimator; dsimp only; split_ifs
  · simpa using hC
  · exact norm_projDisk_le hC _

/-- Exact empirical risk minimizer $\widehat{T}_K \in \arg\min_{T \in \mathcal{T}_K} \widehat{r}(T)$
(`main.tex:850`). -/
def exactLeastSquaresEstimator {d s n : ℕ} (K : ℕ) (C : ℝ)
    (S : Fin n → SobolevTorus d s × SobolevTorus d s) : FourierOp d :=
  truncatedFourierOp K (exactModeEstimator C S)

/-- Definitional expansion of `exactLeastSquaresEstimator`. -/
theorem exactLeastSquaresEstimator_def {d s n : ℕ} (K : ℕ) (C : ℝ)
    (S : Fin n → SobolevTorus d s × SobolevTorus d s) :
    exactLeastSquaresEstimator K C S = truncatedFourierOp K (exactModeEstimator C S) := by rfl

/-- Feasibility $\widehat{T}_K(S) \in \mathcal{T}_K$ when `0 ≤ C`. -/
theorem exactLeastSquaresEstimator_mem_truncatedFourierOpClass {d s n : ℕ} (K : ℕ) {C : ℝ}
    (hC : 0 ≤ C) (S : Fin n → SobolevTorus d s × SobolevTorus d s) :
    exactLeastSquaresEstimator K C S ∈ truncatedFourierOpClass d K C :=
  mem_truncatedFourierOpClass_iff.2 ⟨_, fun m _ ↦ norm_exactModeEstimator_le hC S m, rfl⟩

private theorem exact_mode_lsq_complete_sq {n : ℕ} (a b : Fin n → ℂ) (lam : ℂ)
    (hpos : 0 < ∑ i : Fin n, ‖a i‖ ^ 2) :
    (∑ i : Fin n, ‖lam * a i - b i‖ ^ 2) = (∑ i : Fin n, ‖a i‖ ^ 2) *
        ‖lam - (∑ i : Fin n, conj (a i) * b i) / ((∑ i : Fin n, ‖a i‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 +
      ((∑ i : Fin n, ‖b i‖ ^ 2) - (∑ i : Fin n, ‖a i‖ ^ 2) *
        ‖(∑ i : Fin n, conj (a i) * b i) / ((∑ i : Fin n, ‖a i‖ ^ 2 : ℝ) : ℂ)‖ ^ 2) := by
  set A : ℝ := ∑ i : Fin n, ‖a i‖ ^ 2; set M : ℂ := ∑ i : Fin n, conj (a i) * b i
  set z : ℂ := M / (A : ℂ)
  have hAz : (A : ℂ) * z = M :=
    (mul_comm _ _).trans (div_mul_cancel₀ M (Complex.ofReal_ne_zero.2 hpos.ne'))
  have hterm (i : Fin n) : ‖lam * a i - b i‖ ^ 2 =
      ‖lam‖ ^ 2 * ‖a i‖ ^ 2 - 2 * (lam * conj (conj (a i) * b i)).re + ‖b i‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  simp_rw [hterm]; rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  have hsum_re : (∑ i : Fin n, (lam * conj (conj (a i) * b i)).re) = (lam * conj M).re := by
    simp only [M, map_sum, mul_sum]; exact (map_sum Complex.reCLM _ _).symm
  have hnorm_sub : ‖lam - z‖ ^ 2 = ‖lam‖ ^ 2 - 2 * (lam * conj z).re + ‖z‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hre_Mz : (lam * conj M).re = A * (lam * conj z).re := by
    rw [← hAz, map_mul, conj_ofReal,
      show lam * ((A : ℂ) * conj z) = (A : ℂ) * (lam * conj z) by ring, Complex.re_ofReal_mul]
  rw [hsum_re, hre_Mz, hnorm_sub]; ring

/-- Global empirical risk optimality $\widehat{r}(\widehat{T}_K(S)) \le \widehat{r}(T)$ for every
$T \in \mathcal{T}_K$ (`main.tex:850`). -/
theorem empRisk_exactLeastSquaresEstimator_le {d s n : ℕ} (K : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (S : Fin n → SobolevTorus d s × SobolevTorus d s) {T : FourierOp d}
    (hT : T ∈ truncatedFourierOpClass d K C) :
    empRisk S (exactLeastSquaresEstimator K C S) ≤ empRisk S T := by
  obtain ⟨lam, hlam, rfl⟩ := mem_truncatedFourierOpClass_iff.1 hT
  rw [exactLeastSquaresEstimator_def, empRisk_truncatedFourierOp_eq, empRisk_truncatedFourierOp_eq]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg n))) le_rfl
  rw [sum_comm, sum_comm (s := Finset.univ)]; refine sum_le_sum fun m hm ↦ ?_
  set a : Fin n → ℂ := fun i ↦ realFourierCoeff (S i).1.toL2 m
  set b : Fin n → ℂ := fun i ↦ realFourierCoeff (S i).2.toL2 m
  set A : ℝ := ∑ i : Fin n, ‖a i‖ ^ 2
  rcases (sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖a i‖).eq_or_lt with hA0 | hA_pos
  · have ha0 : ∀ i : Fin n, realFourierCoeff (S i).1.toL2 m = 0 := fun i ↦ by
      have hle : ‖a i‖ ^ 2 ≤ 0 :=
        hA0 ▸ single_le_sum (f := fun j : Fin n ↦ ‖a j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)
      exact norm_eq_zero.1 (by nlinarith [norm_nonneg (a i)])
    have hhat0 : exactModeEstimator C S m = 0 := by
      rw [exactModeEstimator_def]; simp [show (∑ i : Fin n, ‖a i‖ ^ 2) = 0 from hA0.symm, a]
    simp [ha0, hhat0]
  · have hhat : exactModeEstimator C S m =
        projDisk C ((∑ i : Fin n, conj (a i) * b i) / (A : ℂ)) := by
      rw [exactModeEstimator_def]; simp [hA_pos.ne', a, b, A]
    change (∑ i : Fin n, ‖exactModeEstimator C S m * a i - b i‖ ^ 2) ≤
      ∑ i : Fin n, ‖lam m * a i - b i‖ ^ 2
    rw [hhat, exact_mode_lsq_complete_sq a b _ hA_pos,
      exact_mode_lsq_complete_sq a b (lam m) hA_pos]
    have hpyth := norm_sub_projDisk_sq_add_le hC
      ((∑ i : Fin n, conj (a i) * b i) / (A : ℂ)) (hlam m hm)
    nlinarith [sq_nonneg ‖lam m - projDisk C ((∑ i : Fin n, conj (a i) * b i) / (A : ℂ))‖]

/-- Borel measurability of `S ↦ exactModeEstimator C S m` on sample space. -/
theorem measurable_exactModeEstimator {d s n : ℕ} (C : ℝ) (m : Fin d → ℤ) :
    Measurable (fun S : Fin n → SobolevTorus d s × SobolevTorus d s ↦
      exactModeEstimator C S m) := by
  let Ω := Fin n → SobPair d s
  have hmv (i : Fin n) : Measurable (fun S : Ω ↦ realFourierCoeff (S i).1.toL2 m) :=
    (show (fun S : Ω ↦ realFourierCoeff (S i).1.toL2 m) =
        ⇑((realFourierCoeffCLM m).comp SobolevTorus.toL2CLM) ∘ Prod.fst ∘ Function.eval i from
      funext fun _ ↦ by simp) ▸ (((realFourierCoeffCLM m).comp SobolevTorus.toL2CLM).continuous.comp
        (continuous_fst.comp (continuous_apply i))).measurable
  have hmw (i : Fin n) : Measurable (fun S : Ω ↦ realFourierCoeff (S i).2.toL2 m) :=
    (show (fun S : Ω ↦ realFourierCoeff (S i).2.toL2 m) =
        ⇑((realFourierCoeffCLM m).comp SobolevTorus.toL2CLM) ∘ Prod.snd ∘ Function.eval i from
      funext fun _ ↦ by simp) ▸ (((realFourierCoeffCLM m).comp SobolevTorus.toL2CLM).continuous.comp
        (continuous_snd.comp (continuous_apply i))).measurable
  have hdenom : Measurable (fun S : Ω ↦ ∑ i : Fin n, ‖realFourierCoeff (S i).1.toL2 m‖ ^ 2) :=
    Finset.measurable_sum _ fun i _ ↦ (continuous_norm.pow 2).measurable.comp (hmv i)
  have hnumer : Measurable (fun S : Ω ↦
      ∑ i : Fin n, conj (realFourierCoeff (S i).1.toL2 m) * realFourierCoeff (S i).2.toL2 m) :=
    Finset.measurable_sum _ fun i _ ↦
      ((conjCLE : ℂ ≃L[ℝ] ℂ).continuous.measurable.comp (hmv i)).mul (hmw i)
  unfold exactModeEstimator; dsimp only
  exact Measurable.ite (hdenom (measurableSet_singleton 0)) measurable_const
    ((measurable_projDisk C).comp (hnumer.div (Complex.continuous_ofReal.measurable.comp hdenom)))

/-- Borel measurability of `S ↦ popRisk μ (exactLeastSquaresEstimator K C S)` for `[SFinite μ]`. -/
theorem measurable_popRisk_exactLeastSquaresEstimator {d s n K : ℕ} (C : ℝ)
    (μ : Measure (SobolevTorus d s × SobolevTorus d s)) [SFinite μ] :
    Measurable (fun S : Fin n → SobolevTorus d s × SobolevTorus d s ↦
      popRisk μ (exactLeastSquaresEstimator K C S)) := by
  let Ω := (Fin n → SobPair d s) × SobPair d s
  have hsum_sm : StronglyMeasurable (fun q : Ω ↦ ∑ m ∈ modesLe d K,
      (exactModeEstimator C q.1 m * realFourierCoeff q.2.1.toL2 m) • fourierModeL2 m) := by
    rw [show (fun q : Ω ↦ ∑ m ∈ modesLe d K,
          (exactModeEstimator C q.1 m * realFourierCoeff q.2.1.toL2 m) • fourierModeL2 m) =
        ∑ m ∈ modesLe d K, fun q : Ω ↦
          (exactModeEstimator C q.1 m * realFourierCoeff q.2.1.toL2 m) • fourierModeL2 m by
      ext q; simp]
    refine Finset.stronglyMeasurable_sum (modesLe d K) (f := fun m (q : Ω) ↦
      (exactModeEstimator C q.1 m * realFourierCoeff q.2.1.toL2 m) • fourierModeL2 m) fun m _ ↦ ?_
    have hm1 : StronglyMeasurable (fun q : Ω ↦ exactModeEstimator C q.1 m) :=
      ((measurable_exactModeEstimator (d := d) (s := s) (n := n) C m).comp
        measurable_fst).stronglyMeasurable
    have hm2 : StronglyMeasurable (fun q : Ω ↦ realFourierCoeff q.2.1.toL2 m) :=
      ((show (fun q : Ω ↦ realFourierCoeff q.2.1.toL2 m) =
          ⇑((realFourierCoeffCLM m).comp (SobolevTorus.toL2CLM (d := d) (s := s))) ∘
            Prod.fst ∘ Prod.snd from funext fun _ ↦ by simp) ▸
        ((realFourierCoeffCLM m).comp SobolevTorus.toL2CLM).continuous.comp
          (continuous_fst.comp continuous_snd)).stronglyMeasurable
    exact (continuous_id.smul (continuous_const : Continuous fun _ : ℂ ↦
      fourierModeL2 m)).comp_stronglyMeasurable (hm1.mul hm2)
  have hw_sm : StronglyMeasurable (fun q : Ω ↦ realToComplexL2 q.2.2.toL2) :=
    ((show (fun q : Ω ↦ realToComplexL2 q.2.2.toL2) =
        ⇑(realToComplexCLM.comp (SobolevTorus.toL2CLM (d := d) (s := s))) ∘ Prod.snd ∘ Prod.snd from
      funext fun _ ↦ by simp) ▸ (realToComplexCLM.comp SobolevTorus.toL2CLM).continuous.comp
        (continuous_snd.comp continuous_snd)).stronglyMeasurable
  have hjoint : StronglyMeasurable (Function.uncurry fun (S : Fin n → SobPair d s)
      (p : SobPair d s) ↦ ‖exactLeastSquaresEstimator K C S p.1.toL2 -
        realToComplexL2 p.2.toL2‖ ^ 2) := by
    rw [show (Function.uncurry fun (S : Fin n → SobPair d s) (p : SobPair d s) ↦
          ‖exactLeastSquaresEstimator K C S p.1.toL2 - realToComplexL2 p.2.toL2‖ ^ 2) =
        (fun x : L2ComplexTorus d ↦ ‖x‖ ^ 2) ∘ fun q : Ω ↦ (∑ m ∈ modesLe d K,
          (exactModeEstimator C q.1 m * realFourierCoeff q.2.1.toL2 m) • fourierModeL2 m) -
          realToComplexL2 q.2.2.toL2 by
      ext ⟨S, p⟩; dsimp only [Function.uncurry, Function.comp_apply]
      rw [exactLeastSquaresEstimator_def, truncatedFourierOp_apply]]
    exact (continuous_norm.pow 2).comp_stronglyMeasurable (hsum_sm.sub hw_sm)
  rw [funext fun S ↦ popRisk_def μ _]; exact (hjoint.integral_prod_right (ν := μ)).measurable

/-- $\mu^n$-integrability of `S ↦ popRisk μ (dftLeastSquaresEstimator K N C S)`. -/
theorem integrable_popRisk_dftLeastSquaresEstimator {d s n K N : ℕ} {C B : ℝ}
    {μ : Measure (SobolevTorus d s × SobolevTorus d s)} [IsProbabilityMeasure μ]
    (hs : (d : ℝ) / 2 < (s : ℝ)) (hC : 0 ≤ C) (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) :
    Integrable (fun S : Fin n → SobolevTorus d s × SobolevTorus d s ↦
      popRisk μ (dftLeastSquaresEstimator K N C S)) (Measure.pi fun _ : Fin n ↦ μ) :=
  Integrable.of_bound (measurable_popRisk_dftLeastSquaresEstimator hs C μ).aestronglyMeasurable
    (((C + 1) * B) ^ 2) <| ae_of_all _ fun S ↦
      (Real.norm_of_nonneg (popRisk_nonneg μ _)).trans_le <|
        popRisk_le_of_mem_fourierOpClass hC hμ <| truncatedFourierOpClass_subset_fourierOpClass hC
          (dftLeastSquaresEstimator_mem_truncatedFourierOpClass K N hC S)

/-- $\mu^n$-integrability of `S ↦ popRisk μ (exactLeastSquaresEstimator K C S)`. -/
theorem integrable_popRisk_exactLeastSquaresEstimator {d s n K : ℕ} {C B : ℝ}
    {μ : Measure (SobolevTorus d s × SobolevTorus d s)} [IsProbabilityMeasure μ]
    (hC : 0 ≤ C) (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) :
    Integrable (fun S : Fin n → SobolevTorus d s × SobolevTorus d s ↦
      popRisk μ (exactLeastSquaresEstimator K C S)) (Measure.pi fun _ : Fin n ↦ μ) :=
  Integrable.of_bound (measurable_popRisk_exactLeastSquaresEstimator C μ).aestronglyMeasurable
    (((C + 1) * B) ^ 2) <| ae_of_all _ fun S ↦
      (Real.norm_of_nonneg (popRisk_nonneg μ _)).trans_le <|
        popRisk_le_of_mem_fourierOpClass hC hμ <| truncatedFourierOpClass_subset_fourierOpClass hC
          (exactLeastSquaresEstimator_mem_truncatedFourierOpClass K hC S)

/-! ### 2. Appendix D Excess Risk Decomposition (`main.tex:845-881`) -/

private theorem integrable_and_integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (t : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ t, Integrable (f i) ν) :
    Integrable (fun x ↦ ∑ i ∈ t, f i x) ν ∧
      (∫ x, (∑ i ∈ t, f i x) ∂ν) = ∑ i ∈ t, ∫ x, f i x ∂ν := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    obtain ⟨hint_t, heq_t⟩ := ih fun i hi ↦ hf i (mem_insert_of_mem hi)
    have ha_int := hf a (mem_insert_self a t); simp_rw [sum_insert ha]
    exact ⟨ha_int.add hint_t, (integral_add ha_int hint_t).trans (by rw [heq_t])⟩

private theorem integrable_and_integral_empRisk {d s n : ℕ} {B : ℝ} {μ : Measure (SobPair d s)}
    [IsProbabilityMeasure μ] (hn : 0 < n) (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B)
    (T : FourierOp d) :
    Integrable (fun S : Fin n → SobPair d s ↦ empRisk S T) (Measure.pi fun _ : Fin n ↦ μ) ∧
      (∫ S, empRisk S T ∂Measure.pi (fun _ : Fin n ↦ μ)) = popRisk μ T := by
  let g : SobPair d s → ℝ := fun p ↦ ‖T p.1.toL2 - realToComplexL2 p.2.toL2‖ ^ 2
  have hg_int : Integrable g μ := integrable_norm_fourierOp_sub_sq hμ T
  have hi (i : Fin n) :
      Integrable (fun S : Fin n → SobPair d s ↦ g (S i)) (Measure.pi fun _ : Fin n ↦ μ) :=
    ((measurePreserving_eval (fun _ : Fin n ↦ μ) i).integrable_comp
      hg_int.aestronglyMeasurable).2 hg_int
  have hi_eq (i : Fin n) : (∫ S, g (S i) ∂Measure.pi (fun _ : Fin n ↦ μ)) = popRisk μ T := by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) i
    have hmap_aesm : AEStronglyMeasurable g
        (Measure.map (Function.eval i) (Measure.pi fun _ : Fin n ↦ μ)) :=
      hmp.map_eq.symm ▸ hg_int.aestronglyMeasurable
    rw [← integral_map hmp.measurable.aemeasurable hmap_aesm, hmp.map_eq, popRisk_def]
  obtain ⟨hsum_int, hsum_eq⟩ := integrable_and_integral_finset_sum
    (Measure.pi fun _ : Fin n ↦ μ) Finset.univ (fun i S ↦ g (S i)) (fun i _ ↦ hi i)
  rw [funext fun S ↦ empRisk_def S T]; refine ⟨hsum_int.const_mul (n : ℝ)⁻¹, ?_⟩
  rw [integral_const_mul, hsum_eq, sum_congr rfl fun i _ ↦ hi_eq i, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hn.ne')]

/-- Exact Appendix D three-term excess risk identity (`main.tex:852`). -/
theorem excessRisk_eq_termI_add_termII_add_termIII {d s n K N : ℕ} {C B : ℝ}
    {μ : Measure (SobolevTorus d s × SobolevTorus d s)} [IsProbabilityMeasure μ]
    (hs : (d : ℝ) / 2 < (s : ℝ)) (hC : 0 ≤ C) (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) :
    excessRisk n K N C μ =
      (∫ S, (popRisk μ (dftLeastSquaresEstimator K N C S) -
          popRisk μ (exactLeastSquaresEstimator K C S)) ∂Measure.pi (fun _ : Fin n ↦ μ)) +
        (∫ S, (popRisk μ (exactLeastSquaresEstimator K C S) -
            sInf (popRisk μ '' truncatedFourierOpClass d K C)) ∂Measure.pi (fun _ : Fin n ↦ μ)) +
        (sInf (popRisk μ '' truncatedFourierOpClass d K C) -
          sInf (popRisk μ '' fourierOpClass d C)) := by
  have hint_dft := integrable_popRisk_dftLeastSquaresEstimator (n := n) (K := K) (N := N) hs hC hμ
  have hint_ex := integrable_popRisk_exactLeastSquaresEstimator (n := n) (K := K) hC hμ
  set cK : ℝ := sInf (popRisk μ '' truncatedFourierOpClass d K C)
  set cFull : ℝ := sInf (popRisk μ '' fourierOpClass d C)
  have h1 : Integrable (fun S ↦ popRisk μ (dftLeastSquaresEstimator K N C S) -
      popRisk μ (exactLeastSquaresEstimator K C S)) (Measure.pi fun _ : Fin n ↦ μ) :=
    hint_dft.sub hint_ex
  have h2 : Integrable (fun S ↦ popRisk μ (exactLeastSquaresEstimator K C S) - cK)
      (Measure.pi fun _ : Fin n ↦ μ) := hint_ex.sub (integrable_const cK)
  have h12 : Integrable (fun S ↦ (popRisk μ (dftLeastSquaresEstimator K N C S) -
      popRisk μ (exactLeastSquaresEstimator K C S)) +
      (popRisk μ (exactLeastSquaresEstimator K C S) - cK)) (Measure.pi fun _ : Fin n ↦ μ) :=
    h1.add h2
  rw [excessRisk_def, show (fun S ↦ popRisk μ (dftLeastSquaresEstimator K N C S) - cFull) =
      fun S ↦ ((popRisk μ (dftLeastSquaresEstimator K N C S) -
          popRisk μ (exactLeastSquaresEstimator K C S)) +
        (popRisk μ (exactLeastSquaresEstimator K C S) - cK)) + (cK - cFull) by ext S; ring,
    integral_add h12 (integrable_const (cK - cFull)), integral_add h1 h2, integral_const]
  simp [Measure.real]

/-- Appendix D bound on Term (II) (`main.tex:858-865`). -/
theorem termII_le_statSupTrunc {d s n K : ℕ} {C B : ℝ}
    {μ : Measure (SobolevTorus d s × SobolevTorus d s)} [IsProbabilityMeasure μ]
    (hn : 0 < n) (hC : 0 ≤ C) (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) :
    ∫ S, (popRisk μ (exactLeastSquaresEstimator K C S) -
        sInf (popRisk μ '' truncatedFourierOpClass d K C)) ∂Measure.pi (fun _ : Fin n ↦ μ) ≤
      ∫ S, statSupTrunc d s n K C μ S ∂Measure.pi (fun _ : Fin n ↦ μ) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set cK : ℝ := sInf (popRisk μ '' truncatedFourierOpClass d K C)
  obtain ⟨_, ⟨TK, hTK, rfl⟩, hTK_lt⟩ := (csInf_lt_iff (bddBelow_image_popRisk μ _)
    ⟨_, ⟨0, zero_mem_truncatedFourierOpClass hC, rfl⟩⟩).1 (lt_add_of_pos_right cK hε)
  obtain ⟨hemp_int, hemp_eq⟩ := integrable_and_integral_empRisk hn hμ TK
  have hint_lhs : Integrable (fun S ↦ popRisk μ (exactLeastSquaresEstimator K C S) - cK)
      (Measure.pi fun _ : Fin n ↦ μ) :=
    (integrable_popRisk_exactLeastSquaresEstimator (n := n) (K := K) hC hμ).sub
      (integrable_const cK)
  have hstat_int := integrable_statSupTrunc K hn hC hμ
  have hdiff_int : Integrable (fun S ↦ empRisk S TK - popRisk μ TK)
      (Measure.pi fun _ : Fin n ↦ μ) := hemp_int.sub (integrable_const (popRisk μ TK))
  have h12 : Integrable (fun S ↦ statSupTrunc d s n K C μ S + (empRisk S TK - popRisk μ TK))
      (Measure.pi fun _ : Fin n ↦ μ) := hstat_int.add hdiff_int
  have h123 : Integrable (fun S ↦ (statSupTrunc d s n K C μ S + (empRisk S TK - popRisk μ TK)) + ε)
      (Measure.pi fun _ : Fin n ↦ μ) := h12.add (integrable_const ε)
  have hpt (S : Fin n → SobPair d s) : popRisk μ (exactLeastSquaresEstimator K C S) - cK ≤
      (statSupTrunc d s n K C μ S + (empRisk S TK - popRisk μ TK)) + ε := by
    have hmem := exactLeastSquaresEstimator_mem_truncatedFourierOpClass K hC S
    linarith [(le_abs_self _).trans (abs_popRisk_sub_empRisk_le_statSupTrunc hC hμ S hmem),
      empRisk_exactLeastSquaresEstimator_le K hC S hTK]
  refine (integral_mono hint_lhs h123 hpt).trans ?_
  rw [integral_add h12 (integrable_const ε), integral_add hstat_int hdiff_int,
    integral_sub hemp_int (integrable_const _), hemp_eq]
  simp [Measure.real]

/-- Appendix D bound on Term (I) (`main.tex:873-878`). -/
theorem termI_le_stat_add_disc {d s n K N : ℕ} {C B : ℝ}
    {μ : Measure (SobolevTorus d s × SobolevTorus d s)} [IsProbabilityMeasure μ]
    (hs : (d : ℝ) / 2 < (s : ℝ)) (hn : 0 < n) (hN : max 5 (2 * K) < N)
    (hC : 0 ≤ C) (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) :
    ∫ S, (popRisk μ (dftLeastSquaresEstimator K N C S) -
        popRisk μ (exactLeastSquaresEstimator K C S)) ∂Measure.pi (fun _ : Fin n ↦ μ) ≤
      2 * (∫ S, statSupTrunc d s n K C μ S ∂Measure.pi (fun _ : Fin n ↦ μ)) +
        2 * (∫ S, discSup d s n K N C S ∂Measure.pi (fun _ : Fin n ↦ μ)) := by
  have hB := nonneg_of_ae_norm_le hμ
  have hint_lhs : Integrable (fun S ↦ popRisk μ (dftLeastSquaresEstimator K N C S) -
      popRisk μ (exactLeastSquaresEstimator K C S)) (Measure.pi fun _ : Fin n ↦ μ) :=
    (integrable_popRisk_dftLeastSquaresEstimator hs hC hμ).sub
      (integrable_popRisk_exactLeastSquaresEstimator hC hμ)
  have hstat_int := integrable_statSupTrunc K hn hC hμ
  have hdisc_int := integrable_discSup hs hn hN hC hB hμ
  have hrhs_int : Integrable (fun S ↦ 2 * statSupTrunc d s n K C μ S + 2 * discSup d s n K N C S)
      (Measure.pi fun _ : Fin n ↦ μ) := (hstat_int.const_mul 2).add (hdisc_int.const_mul 2)
  have hpt (S : Fin n → SobPair d s) :
      popRisk μ (dftLeastSquaresEstimator K N C S) - popRisk μ (exactLeastSquaresEstimator K C S) ≤
        2 * statSupTrunc d s n K C μ S + 2 * discSup d s n K N C S := by
    have hm1 := dftLeastSquaresEstimator_mem_truncatedFourierOpClass K N hC S
    have hm2 := exactLeastSquaresEstimator_mem_truncatedFourierOpClass K hC S
    have hbd {T : FourierOp d} (hT : T ∈ truncatedFourierOpClass d K C) :
        |popRisk μ T - discEmpRisk K N S T| ≤
          statSupTrunc d s n K C μ S + discSup d s n K N C S := by
      rw [show popRisk μ T - discEmpRisk K N S T =
        (popRisk μ T - empRisk S T) + (empRisk S T - discEmpRisk K N S T) by ring]
      exact (abs_add_le _ _).trans (add_le_add (abs_popRisk_sub_empRisk_le_statSupTrunc hC hμ S hT)
        (le_discSup_of_mem S hT))
    linarith [discEmpRisk_dftLeastSquaresEstimator_le K N hC S hm2,
      (le_abs_self _).trans (hbd hm1), (neg_le_abs _).trans (hbd hm2)]
  exact (integral_mono hint_lhs hrhs_int hpt).trans_eq <| by
    rw [integral_add (hstat_int.const_mul 2) (hdisc_int.const_mul 2),
      integral_const_mul, integral_const_mul]

/-- Three-term upper bound on the expected excess risk (`main.tex:880`), decomposing
$\mathcal{E}_n(\widehat{T}_K^N, \mathcal{T}, \mu)$ into three times the truncated empirical process
supremum, twice the grid discretization supremum, and the class truncation gap. -/
theorem excessRisk_decomposition_le {d s n K N : ℕ} {C B : ℝ}
    {μ : Measure (SobolevTorus d s × SobolevTorus d s)} [IsProbabilityMeasure μ]
    (hs : (d : ℝ) / 2 < (s : ℝ)) (hn : 0 < n) (hN : max 5 (2 * K) < N)
    (hC : 0 ≤ C) (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) :
    excessRisk n K N C μ ≤
      3 * (∫ S, statSupTrunc d s n K C μ S ∂Measure.pi (fun _ : Fin n ↦ μ)) +
        2 * (∫ S, discSup d s n K N C S ∂Measure.pi (fun _ : Fin n ↦ μ)) +
        truncGap d s K C μ := by
  rw [excessRisk_eq_termI_add_termII_add_termIII hs hC hμ]
  linarith [termI_le_stat_add_disc hs hn hN hC hμ, termII_le_statSupTrunc (K := K) hn hC hμ,
    sInf_popRisk_truncated_sub_le_truncGap (K := K) hC (nonneg_of_ae_norm_le hμ) hμ]

/-! ### 3. Excess Risk Upper Bound and $\sqrt{n}$-Risk Consistency (`main.tex:399-406`) -/

/-- Expected excess risk upper bound (`\label{thm:rates}`, `main.tex:399-403`): for $s > d / 2$,
$N > \max\{5, 2K\}$, $C \ge 0$, and $\|v\|_{\mathcal{H}^s}, \|w\|_{\mathcal{H}^s} \le B$
almost surely, the constrained empirical DFT least-squares estimator satisfies
$\mathcal{E}_n(\widehat{T}_K^N, \mathcal{T}, \mu) \le 8 B^2 (C + 1)^2 (n^{-1/2} +
2^s \sqrt{\pi^d} N^{-s} + K^{-2s})$. -/
theorem theorem1_excessRisk_upperBound {d s n K N : ℕ} {C B : ℝ}
    {μ : Measure (SobolevTorus d s × SobolevTorus d s)} [IsProbabilityMeasure μ]
    (hs : (d : ℝ) / 2 < (s : ℝ)) (hn : 0 < n) (hK : 0 < K) (hN : max 5 (2 * K) < N)
    (hC : 0 ≤ C) (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) :
    excessRisk n K N C μ ≤
      8 * B ^ 2 * (C + 1) ^ 2 *
        (1 / Real.sqrt (n : ℝ) +
          (2 : ℝ) ^ s * Real.sqrt (Real.pi ^ d) / (N : ℝ) ^ s +
          1 / (K : ℝ) ^ (2 * s)) := by
  have hB := nonneg_of_ae_norm_le hμ
  have htrunc : truncGap d s K C μ ≤ 8 * B ^ 2 * (C + 1) ^ 2 / (K : ℝ) ^ (2 * s) :=
    (truncation_error_le hK hC hB hμ).2.trans <| div_le_div_of_nonneg_right
      (by nlinarith [mul_nonneg (sq_nonneg B) (sq_nonneg (C + 1))]) (by positivity)
  linarith [excessRisk_decomposition_le hs hn hN hC hμ, statistical_error_sup_le K hs hn hC hμ,
    discretization_error_le hs hn hN hC hB hμ, show 8 * B ^ 2 * (C + 1) ^ 2 / Real.sqrt (n : ℝ) +
      8 * B ^ 2 * (C + 1) ^ 2 * ((2 : ℝ) ^ s * Real.sqrt (Real.pi ^ d) / (N : ℝ) ^ s) +
      8 * B ^ 2 * (C + 1) ^ 2 / (K : ℝ) ^ (2 * s) = 8 * B ^ 2 * (C + 1) ^ 2 *
        (1 / Real.sqrt (n : ℝ) + (2 : ℝ) ^ s * Real.sqrt (Real.pi ^ d) / (N : ℝ) ^ s +
          1 / (K : ℝ) ^ (2 * s)) by ring]

/-- **$\sqrt{n}$-Risk Consistency Corollary (`main.tex:405`)**: under $N \ge n^{1 / (2s)}$ and
$K \ge n^{1 / (4s)}$, $\widehat{T}_K^N$ achieves $O(n^{-1/2})$ excess risk. -/
theorem corollary_sqrt_n_consistency {d s n K N : ℕ} {C B : ℝ}
    {μ : Measure (SobolevTorus d s × SobolevTorus d s)} [IsProbabilityMeasure μ]
    (hs : (d : ℝ) / 2 < (s : ℝ)) (hn : 0 < n) (hN : max 5 (2 * K) < N)
    (hC : 0 ≤ C) (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B)
    (hN_rate : (n : ℝ) ^ (1 / (2 * (s : ℝ))) ≤ (N : ℝ))
    (hK_rate : (n : ℝ) ^ (1 / (4 * (s : ℝ))) ≤ (K : ℝ)) :
    excessRisk n K N C μ ≤
      8 * B ^ 2 * (C + 1) ^ 2 * (2 + (2 : ℝ) ^ s * Real.sqrt (Real.pi ^ d)) /
        Real.sqrt (n : ℝ) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
  have hK : 0 < K := (Nat.cast_pos (α := ℝ)).1
    (lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos (1 / (4 * (s : ℝ)))) hK_rate)
  have hN_pow : Real.sqrt (n : ℝ) ≤ (N : ℝ) ^ s := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (N : ℝ) s,
      show (1 / 2 : ℝ) = 1 / (2 * (s : ℝ)) * (s : ℝ) by field_simp [hs_pos.ne'],
      Real.rpow_mul hn_pos.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hN_rate hs_pos.le
  have hK_pow : Real.sqrt (n : ℝ) ≤ (K : ℝ) ^ (2 * s) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (K : ℝ) (2 * s),
      show ((2 * s : ℕ) : ℝ) = 2 * (s : ℝ) by push_cast; rfl,
      show (1 / 2 : ℝ) = 1 / (4 * (s : ℝ)) * (2 * (s : ℝ)) by field_simp [hs_pos.ne']; ring,
      Real.rpow_mul hn_pos.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hK_rate (by positivity)
  have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ (2 : ℝ) ^ s * Real.sqrt (Real.pi ^ d))
    hsqrt_pos hN_pow
  have h2 := div_le_div_of_nonneg_left zero_le_one hsqrt_pos hK_pow
  refine (theorem1_excessRisk_upperBound hs hn hK hN hC hμ).trans ?_
  have hsum : 1 / Real.sqrt (n : ℝ) + (2 : ℝ) ^ s * Real.sqrt (Real.pi ^ d) / (N : ℝ) ^ s +
      1 / (K : ℝ) ^ (2 * s) ≤ (2 + (2 : ℝ) ^ s * Real.sqrt (Real.pi ^ d)) / Real.sqrt (n : ℝ) := by
    linarith [show 1 / Real.sqrt (n : ℝ) +
        (2 : ℝ) ^ s * Real.sqrt (Real.pi ^ d) / Real.sqrt (n : ℝ) + 1 / Real.sqrt (n : ℝ) =
      (2 + (2 : ℝ) ^ s * Real.sqrt (Real.pi ^ d)) / Real.sqrt (n : ℝ) by ring]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_div_assoc _ _ _).symm

/-! ### 4. Joint Intended-Domain Non-Vacuity (`d = 3, s = 2`) and Theorem 2 Counterexample -/

private def unitSymmMode (d s : ℕ) (m : Fin d → ℤ) : SobolevTorus d s :=
  (‖symmFourierSobolev s m‖⁻¹ : ℝ) • symmFourierSobolev s m

private theorem norm_symmFourierSobolev_pos (d s : ℕ) (m : Fin d → ℤ) :
    0 < ‖symmFourierSobolev (d := d) s m‖ := by
  have h1 : (1 : ℝ) = ‖(symmFourierSobolev (d := d) s m).toL2‖ := by
    rw [symmFourierSobolev_toL2, norm_symmFourierL2]
  exact lt_of_lt_of_le zero_lt_one (h1.trans_le (symmFourierSobolev s m).norm_toL2_le)

private theorem norm_unitSymmMode (d s : ℕ) (m : Fin d → ℤ) : ‖unitSymmMode d s m‖ = 1 := by
  have hpos := norm_symmFourierSobolev_pos d s m
  rw [unitSymmMode, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
    inv_mul_cancel₀ hpos.ne']

private theorem unitSymmMode_eval_nonconst {d s : ℕ} (hs : (d : ℝ) / 2 < (s : ℝ)) (j : Fin d) :
    ∃ x y : UnitAddTorus (Fin d),
      (unitSymmMode d s (Pi.single j 1)).eval x ≠ (unitSymmMode d s (Pi.single j 1)).eval y := by
  set m : Fin d → ℤ := Pi.single j 1
  have hm_ne : m ≠ 0 := fun h ↦ by simpa [m] using congrFun h j
  have hpos := norm_symmFourierSobolev_pos d s m
  have heval (x : UnitAddTorus (Fin d)) :
      (unitSymmMode d s m).eval x = ‖symmFourierSobolev s m‖⁻¹ * symmFourierFun m x := by
    rw [unitSymmMode, ← SobolevTorus.evalCLM_apply hs x, (SobolevTorus.evalCLM hs x).map_smul,
      SobolevTorus.evalCLM_apply, eval_symmFourierSobolev, smul_eq_mul]
  let xR : Fin d → ℝ := fun _ ↦ 0; let yR : Fin d → ℝ := fun i ↦ if i = j then 2⁻¹ else 0
  let x₀ : UnitAddTorus (Fin d) := fun i ↦ (xR i : UnitAddCircle)
  let y₀ : UnitAddTorus (Fin d) := fun i ↦ (yR i : UnitAddCircle)
  refine ⟨x₀, y₀, ?_⟩; rw [heval x₀, heval y₀]
  have hx : symmFourierFun m x₀ = Real.sqrt 2 := by
    rw [symmFourierFun_def]; simp only [hm_ne, ↓reduceIte]
    rw [show x₀ = fun i ↦ (xR i : UnitAddCircle) from rfl,
      TauCeti.UnitAddTorus.mFourier_coe_apply m xR]; simp [xR]
  have hy : symmFourierFun m y₀ = -Real.sqrt 2 := by
    rw [symmFourierFun_def]; simp only [hm_ne, ↓reduceIte]
    rw [show y₀ = fun i ↦ (yR i : UnitAddCircle) from rfl,
      TauCeti.UnitAddTorus.mFourier_coe_apply m yR]
    have hsum : (∑ i : Fin d, (m i : ℂ) * (yR i : ℂ)) = 2⁻¹ := by
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [yR, hij])
        (fun h ↦ (h (mem_univ j)).elim)]; simp [m, yR]
    rw [hsum, show (2 : ℂ) * Real.pi * I * 2⁻¹ = Real.pi * I by ring, Complex.exp_pi_mul_I]; simp
  rw [hx, hy]; intro heq
  have hrt : Real.sqrt 2 = -Real.sqrt 2 := mul_left_cancel₀ (inv_ne_zero hpos.ne') heq
  linarith [Real.sqrt_pos.2 (zero_lt_two : (0 : ℝ) < 2)]

private theorem twoPointMixture_props {d s : ℕ} {B : ℝ} {p₁ p₂ : SobPair d s} (hp_ne : p₁ ≠ p₂)
    (hp₁ : ‖p₁.1‖ ≤ B ∧ ‖p₁.2‖ ≤ B) (hp₂ : ‖p₂.1‖ ≤ B ∧ ‖p₂.2‖ ≤ B) :
    let μ := (2⁻¹ : ℝ≥0∞) • Measure.dirac p₁ + (2⁻¹ : ℝ≥0∞) • Measure.dirac p₂
    IsProbabilityMeasure μ ∧ (∀ q : SobPair d s, μ ≠ Measure.dirac q) ∧
      (∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) := by
  set μ : Measure (SobPair d s) := (2⁻¹ : ℝ≥0∞) • Measure.dirac p₁ + (2⁻¹ : ℝ≥0∞) • Measure.dirac p₂
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hnot_dirac (q : SobPair d s) : μ ≠ Measure.dirac q := by
    intro hq; have hval := congrArg (fun ν : Measure _ ↦ ν ({p₁} : Set _)) hq
    have hp2_not : p₂ ∉ ({p₁} : Set _) := fun h ↦ hp_ne (Set.mem_singleton_iff.1 h).symm
    have hms : MeasurableSet ({p₁} : Set _) := measurableSet_singleton p₁
    have hlhs : μ ({p₁} : Set _) = 2⁻¹ := by
      simp [μ, Measure.dirac_apply' _ hms, Set.indicator_of_notMem hp2_not]
    rw [hlhs, Measure.dirac_apply' q hms] at hval
    by_cases hqp : q = p₁
    · subst hqp; rw [Set.indicator_of_mem (Set.mem_singleton q), Pi.one_apply] at hval
      have hmul := congrArg ((2 : ℝ≥0∞) * ·) hval
      rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one] at hmul
      norm_num at hmul
    · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hqp)] at hval
      exact (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top) hval
  exact ⟨hprob, hnot_dirac, mem_ae_iff.2 (by simp [μ, hp₁, hp₂])⟩

/-- **Joint Intended-Domain Non-Vacuity (`main.tex:399-404`)**: concrete non-Dirac probability
measure $\mu = \frac{1}{2}\delta_{p_1} + \frac{1}{2}\delta_{p_2}$ on
$\mathcal{H}^2(\mathbb{T}^3, \mathbb{R})^2$ supported on distinct non-constant smooth unit-norm
pairs satisfying all hypotheses and conclusion of `theorem1_excessRisk_upperBound`. -/
theorem nonvacuity_theorem1_d3_s2 :
    ∃ (p₁ p₂ : SobolevTorus 3 2 × SobolevTorus 3 2)
      (μ : Measure (SobolevTorus 3 2 × SobolevTorus 3 2)),
      μ = (2⁻¹ : ℝ≥0∞) • Measure.dirac p₁ + (2⁻¹ : ℝ≥0∞) • Measure.dirac p₂ ∧
      p₁ ≠ p₂ ∧
      (∃ x y : UnitAddTorus (Fin 3), p₁.1.eval x ≠ p₁.1.eval y) ∧
      (∃ x y : UnitAddTorus (Fin 3), p₂.1.eval x ≠ p₂.1.eval y) ∧
      (∀ q : SobolevTorus 3 2 × SobolevTorus 3 2, μ ≠ Measure.dirac q) ∧
      IsProbabilityMeasure μ ∧ (∀ᵐ p ∂μ, ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1) ∧
      excessRisk 100 2 6 1 μ ≤ 8 * (1 : ℝ) ^ 2 * ((1 : ℝ) + 1) ^ 2 *
        (1 / Real.sqrt (100 : ℝ) + (2 : ℝ) ^ 2 * Real.sqrt (Real.pi ^ 3) / (6 : ℝ) ^ 2 +
          1 / (2 : ℝ) ^ (2 * 2)) := by
  have hs : ((3 : ℕ) : ℝ) / 2 < ((2 : ℕ) : ℝ) := by norm_num
  let m₁ : Fin 3 → ℤ := Pi.single 0 1; let m₂ : Fin 3 → ℤ := Pi.single 1 1
  let u₁ : SobolevTorus 3 2 := unitSymmMode 3 2 m₁; let u₂ : SobolevTorus 3 2 := unitSymmMode 3 2 m₂
  let p₁ : SobPair 3 2 := (u₁, u₁); let p₂ : SobPair 3 2 := (u₂, u₂)
  have hp_ne : p₁ ≠ p₂ := by
    intro hp; have hu : u₁.toL2 = u₂.toL2 := congrArg SobolevTorus.toL2 (Prod.ext_iff.1 hp).1
    have hc := congrArg (fun v ↦ realFourierCoeff v m₁) hu
    have hm1_ne : m₁ ≠ 0 := fun h ↦ by simpa [m₁] using congrFun h 0
    have hm2_ne : m₂ ≠ 0 := fun h ↦ by simpa [m₂] using congrFun h 1
    have hm1_neg : m₁ ≠ -m₁ := fun h ↦ by have h0 := congrFun h 0; simp [m₁] at h0
    have hm12 : m₁ ≠ m₂ := fun h ↦ by have h0 := congrFun h 0; simp [m₁, m₂] at h0
    have hm12_neg : m₁ ≠ -m₂ := fun h ↦ by have h0 := congrFun h 0; simp [m₁, m₂] at h0
    have hpos := norm_symmFourierSobolev_pos 3 2 m₁
    dsimp only [u₁, u₂, unitSymmMode] at hc
    simp only [SobolevTorus.toL2_smul, realFourierCoeff_smul, symmFourierSobolev_toL2,
      realFourierCoeff_symmFourierL2, hm1_ne, hm2_ne, hm1_neg, hm12, hm12_neg, ↓reduceIte,
      add_zero, zero_div, mul_zero] at hc
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero hpos.ne'))
      (one_div_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 zero_lt_two))) hc
  obtain ⟨hprob, hnot_dirac, hae⟩ := twoPointMixture_props (B := 1) hp_ne
    ⟨(norm_unitSymmMode 3 2 m₁).le, (norm_unitSymmMode 3 2 m₁).le⟩
    ⟨(norm_unitSymmMode 3 2 m₂).le, (norm_unitSymmMode 3 2 m₂).le⟩
  refine ⟨p₁, p₂, _, rfl, hp_ne, unitSymmMode_eval_nonconst hs 0,
    unitSymmMode_eval_nonconst hs 1, hnot_dirac, hprob, hae, ?_⟩
  exact @theorem1_excessRisk_upperBound 3 2 100 2 6 1 1 _ hprob hs (by norm_num) (by norm_num)
    (by decide) (by norm_num) hae

/-- **Counterexample to Unscaled Lower Bound (`main.tex:423-426`)**: at $d = 1, s = 1, C = 1,$
$K = 2, N = 10^5, n = 10^8$, for **every** Borel probability measure $\mu$ on
$\mathcal{H}^1(\mathbb{T}^1, \mathbb{R})^2$ and **every** $B > 0$ with $\|v\|_{\mathcal{H}^1},
\|w\|_{\mathcal{H}^1} \le B$ $\mu$-a.e., the excess risk is strictly smaller than the bound
omitting $(2\pi)^{-2s}$. -/
theorem counterexample_theorem2_unscaled_d1_s1
    {μ : Measure (SobolevTorus 1 1 × SobolevTorus 1 1)} [IsProbabilityMeasure μ]
    {B : ℝ} (hB : 0 < B) (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) :
    excessRisk (10 ^ 8) 2 (10 ^ 5) 1 μ <
      B ^ 2 / (3 * ((1 : ℝ) + 1)) *
        (1 / (8 * (10 ^ 8 : ℝ)) + 1 / (10 ^ 5 : ℝ) ^ (2 * 1) +
          2 / ((2 : ℝ) + 2) ^ (2 * 1)) := by
  have hs : ((1 : ℕ) : ℝ) / 2 < ((1 : ℕ) : ℝ) := by norm_num
  have hn : 0 < 10 ^ 8 := by norm_num
  have hN : max 5 (2 * 2) < 10 ^ 5 := by decide
  have hC : (0 : ℝ) ≤ 1 := by norm_num
  have hstat_num : 3 * (∫ S, statSupTrunc 1 1 (10 ^ 8) 2 1 μ S ∂
      Measure.pi (fun _ : Fin (10 ^ 8) ↦ μ)) ≤ (32 / 10000) * B ^ 2 := by
    have hstat := statistical_error_sup_le (d := 1) (s := 1) (n := 10 ^ 8) 2 (C := 1) hs hn hC hμ
    have hsqrt_n : Real.sqrt ((10 ^ 8 : ℕ) : ℝ) = 10 ^ 4 := by
      rw [show ((10 ^ 8 : ℕ) : ℝ) = (10 ^ 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt_n] at hstat; exact hstat.trans_eq (by ring)
  have hdisc_num : 2 * (∫ S, discSup 1 1 (10 ^ 8) 2 (10 ^ 5) 1 S ∂
      Measure.pi (fun _ : Fin (10 ^ 8) ↦ μ)) ≤ (20 / 100000) * B ^ 2 := by
    have hdisc := discretization_error_sharp_le (d := 1) (s := 1) (n := 10 ^ 8) (K := 2)
      (N := 10 ^ 5) (C := 1) hs hn hN hC hB.le hμ
    have hsqrt_pi : Real.sqrt (Real.pi ^ 1) ≤ 2 :=
      Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
    have hmul : (5 / 2) * Real.sqrt (Real.pi ^ 1) * B ^ 2 * ((1 : ℝ) + 1) ^ 2 /
          ((10 ^ 5 : ℕ) : ℝ) ^ 1 ≤
        (5 / 2) * 2 * B ^ 2 * ((1 : ℝ) + 1) ^ 2 / ((10 ^ 5 : ℕ) : ℝ) ^ 1 := by
      have h1 : Real.sqrt (Real.pi ^ 1) * B ^ 2 ≤ 2 * B ^ 2 :=
        mul_le_mul_of_nonneg_right hsqrt_pi (sq_nonneg B)
      linarith
    exact hdisc.trans (hmul.trans_eq (by norm_num; ring))
  have htrunc_num : truncGap 1 1 2 1 μ ≤ (1 / 108) * B ^ 2 := by
    have htrunc := truncation_error_sharp_le (d := 1) (s := 1) (K := 2) (C := 1) hC hB.le hμ
    have hpow : (18 : ℝ) ^ 2 ≤ (2 * Real.pi * (((2 : ℕ) : ℝ) + 1)) ^ (2 * 1) :=
      pow_le_pow_left₀ (by norm_num) (by push_cast; linarith [Real.pi_gt_three]) 2
    exact htrunc.trans ((div_le_div_of_nonneg_left (by positivity) (by norm_num) hpow).trans_eq
      (by ring))
  calc excessRisk (10 ^ 8) 2 (10 ^ 5) 1 μ
      ≤ (32 / 10000) * B ^ 2 + (20 / 100000) * B ^ 2 + (1 / 108) * B ^ 2 :=
        (excessRisk_decomposition_le (K := 2) hs hn hN hC hμ).trans
          (add_le_add (add_le_add hstat_num hdisc_num) htrunc_num)
    _ = (32 / 10000 + 20 / 100000 + 1 / 108) * B ^ 2 := by ring
    _ < (1 / 48) * B ^ 2 := mul_lt_mul_of_pos_right (by norm_num) (sq_pos_of_pos hB)
    _ ≤ B ^ 2 / (3 * ((1 : ℝ) + 1)) *
          (1 / (8 * (10 ^ 8 : ℝ)) + 1 / (10 ^ 5 : ℝ) ^ (2 * 1) +
            2 / ((2 : ℝ) + 2) ^ (2 * 1)) := by
        have hc : (1 / 48 : ℝ) ≤ (1 / (3 * ((1 : ℝ) + 1))) *
            (1 / (8 * (10 ^ 8 : ℝ)) + 1 / (10 ^ 5 : ℝ) ^ (2 * 1) +
              2 / ((2 : ℝ) + 2) ^ (2 * 1)) := by norm_num
        exact (mul_le_mul_of_nonneg_right hc (sq_nonneg B)).trans_eq (by ring)

/-- Non-existence of any Borel probability distribution $\mu$ on $\mathcal{H}^1(\mathbb{T}^1,
\mathbb{R})^2$ satisfying the unscaled excess risk lower bound (`main.tex:423-426`) at
$d = 1, s = 1, C = 1, K = 2, N = 10^5, n = 10^8$. -/
theorem not_exists_unscaled_theorem2_d1_s1 :
    ¬ ∃ μ : Measure (SobolevTorus 1 1 × SobolevTorus 1 1), IsProbabilityMeasure μ ∧
      ∃ B : ℝ, 0 < B ∧ (∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) ∧
        (Real.sqrt 2 * B ≤ (10 ^ 5 : ℝ) ^ 1) ∧
        B ^ 2 / (3 * ((1 : ℝ) + 1)) *
          (1 / (8 * (10 ^ 8 : ℝ)) + 1 / (10 ^ 5 : ℝ) ^ (2 * 1) +
            2 / ((2 : ℝ) + 2) ^ (2 * 1)) ≤
          excessRisk (10 ^ 8) 2 (10 ^ 5) 1 μ := by
  rintro ⟨μ, hprob, B, hB, hμ, _, hge⟩
  linarith [@counterexample_theorem2_unscaled_d1_s1 μ hprob B hB hμ]

/-- Witness that the domain and side-condition hypotheses of the unscaled lower bound at
$d = 1, s = 1, C = 1, K = 2, N = 10^5, n = 10^8$ are genuinely inhabited by a non-Dirac smooth
distribution on $\mathcal{H}^1(\mathbb{T}^1, \mathbb{R})^2$. -/
theorem exists_valid_hyps_theorem2_d1_s1 :
    ∃ μ : Measure (SobolevTorus 1 1 × SobolevTorus 1 1),
      IsProbabilityMeasure μ ∧ (∀ q : SobolevTorus 1 1 × SobolevTorus 1 1, μ ≠ Measure.dirac q) ∧
      ∃ B : ℝ, 0 < B ∧ (∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) ∧
        Real.sqrt 2 * B ≤ (10 ^ 5 : ℝ) ^ 1 := by
  let p₁ : SobPair 1 1 := (0, 0)
  let p₂ : SobPair 1 1 := (unitSymmMode 1 1 (Pi.single 0 1), unitSymmMode 1 1 (Pi.single 0 1))
  have hp_ne : p₁ ≠ p₂ := fun h ↦ by
    have h1 := congrArg (fun p ↦ ‖p.1‖) h; simp [p₁, p₂, norm_unitSymmMode] at h1
  obtain ⟨hprob, hnot_dirac, hae⟩ := twoPointMixture_props (B := 1) hp_ne
    (by simp [p₁]) ⟨(norm_unitSymmMode 1 1 _).le, (norm_unitSymmMode 1 1 _).le⟩
  have hrt2 : Real.sqrt 2 * (1 : ℝ) ≤ (10 ^ 5 : ℝ) ^ 1 := by
    rw [mul_one, pow_one]; exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  exact ⟨_, hprob, hnot_dirac, 1, zero_lt_one, hae, hrt2⟩

end Papers.arxiv_2408_09004
