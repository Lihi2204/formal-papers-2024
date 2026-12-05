module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lazag, "The 2D Toda lattice
   hierarchy for multiplicative statistics of Schur measures", arXiv:2403.18141 (v3),
   https://arxiv.org/abs/2403.18141. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2403_18141.SchurSpecialization

/-!
# Analytic Cauchy Identity, Schur Measures, and Finite-Temperature Schur Measures

This module proves analytic summability of specialized Schur and skew Schur functions on
`YoungDiagram` — including square-summability, exponential decay, the analytic Cauchy identity
$\sum_\lambda s_\lambda(t) s_\lambda(t') = Z_{t,t'}$, and normalizability of finite-temperature
weights for $u \in [0, 1)$ — and constructs the Schur and finite-temperature Schur probability
measures $\mathbb{P}_{t,t'}$ and $\mathbb{P}_{u,t,t'}$ from Pierre Lazag (`arXiv:2403.18141v3`,
Sections 2.1--2.2).

## Main declarations

* `Papers.«arxiv-2403.18141».summable_norm_schurSpec_sq`,
  `Papers.«arxiv-2403.18141».summable_norm_schurSpec_mul_pow`,
  `Papers.«arxiv-2403.18141».hasSum_schurSpec_mul`: square-summability, exponential decay, and
  analytic Cauchy identity $\sum_\lambda s_\lambda(t) s_\lambda(t') = Z_{t,t'}$.
* `Papers.«arxiv-2403.18141».schurWeight`, `Papers.«arxiv-2403.18141».IsNonnegSchurParams`,
  `Papers.«arxiv-2403.18141».schurPMF`, `Papers.«arxiv-2403.18141».schurMeasure`: Schur weights,
  admissibility (including conjugate pairs $(t, \overline{t})$), and Schur probability measure.
* `Papers.«arxiv-2403.18141».finiteTempUnnormWeight`, `Papers.«arxiv-2403.18141».finiteTempZ`,
  `Papers.«arxiv-2403.18141».finiteTempWeight`,
  `Papers.«arxiv-2403.18141».IsNonnegFiniteTempParams`, `Papers.«arxiv-2403.18141».finiteTempPMF`,
  `Papers.«arxiv-2403.18141».finiteTempMeasure`, `Papers.«arxiv-2403.18141».finiteTempMeasure_zero`:
  finite-temperature Schur weights, summability, probability measure, and $u = 0$ recovery.

## Source correspondence

* Section 2.1, Definition 2.1 (`2D_Toda_mult._schur._main_1_.tex:243--247`): `schurWeight`,
  `schurPMF`, `schurMeasure`.
* Section 2.2, Definition 2.2 (`2D_Toda_mult._schur._main_1_.tex:253--262`):
  `finiteTempUnnormWeight`, `finiteTempZ`, `finiteTempWeight`, `finiteTempPMF`,
  `finiteTempMeasure`, `finiteTempMeasure_zero`.

## Source notes

* Section 2.2, Definition 2.2 (`arXiv:2403.18141v3`, `2D_Toda_mult._schur._main_1_.tex:259`)
  prints the normalizing constant typo
  $Z_{t,t',u} = \prod_{k \ge 1} \frac{1}{1-u^k} Z_{u^k/(1-u^k)t, t'}$; here `finiteTempZ u t t'`
  is defined directly as the total partition sum
  $\sum_{\lambda \in \mathbb{Y}} \sum_{\mu \subseteq \lambda} u^{|\mu|}
  s_{\lambda \setminus \mu}(t) s_{\lambda \setminus \mu}(t')$ matching $Z_{u,t,t'}$.
-/

public section

namespace Papers.arxiv_2403_18141

open Complex Filter Finset MeasureTheory Topology
open scoped ENNReal NNReal

/-- Discrete measurable space on `YoungDiagram`, scoped to `Papers.«arxiv-2403.18141»`. -/
scoped instance instMeasurableSpaceYoungDiagram : MeasurableSpace YoungDiagram := ⊤

/-- Discrete measurable singletons on `YoungDiagram`, scoped to `Papers.«arxiv-2403.18141»`. -/
scoped instance instDiscreteMeasurableSpaceYoungDiagram :
    DiscreteMeasurableSpace YoungDiagram := ⟨fun _ ↦ trivial⟩

/-! ### 1. Analytic Cauchy identity and decay bounds -/

private lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  simp [RCLike.star_def, RCLike.mul_conj]

private lemma card_ne_zero_of_ne_bot {μ : YoungDiagram} (h : μ ≠ ⊥) : μ.card ≠ 0 :=
  fun hc ↦ h (YoungDiagram.ext (by simpa using Finset.card_eq_zero.mp hc))

private lemma sum_range_pow_le_inv_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    (∑ c ∈ Finset.range n, x ^ c) ≤ (1 - x)⁻¹ := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hmul : (1 - x) * ∑ c ∈ Finset.range n, x ^ c = 1 - x ^ n := by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hle1 : (1 - x) * ∑ c ∈ Finset.range n, x ^ c ≤ 1 := by rw [hmul]; linarith [pow_nonneg hx0 n]
  exact ((inv_mul_cancel_left₀ h1x.ne' _).symm.trans_le
    (mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr h1x.le))).trans_eq (mul_one _)

private def sigmaPartitionEquiv : (Σ d : ℕ, d.Partition) ≃ YoungDiagram :=
  (Equiv.sigmaCongrRight fun _ ↦ YoungDiagram.equivPartition.symm).trans
    (Equiv.sigmaFiberEquiv YoungDiagram.card)

private lemma sigmaPartitionEquiv_apply (d : ℕ) (lam : d.Partition) :
    sigmaPartitionEquiv ⟨d, lam⟩ = YoungDiagram.ofPartition lam := rfl

private lemma summable_youngDiagram_of_sum_range_le {f : YoungDiagram → ℝ} (hf : ∀ μ, 0 ≤ f μ)
    {C : ℝ} (hC : ∀ K : ℕ,
      (∑ d ∈ Finset.range (K + 1), ∑ lam : d.Partition, f (YoungDiagram.ofPartition lam)) ≤ C) :
    Summable f := by
  refine sigmaPartitionEquiv.summable_iff.mp
    (summable_of_sum_le (fun x ↦ hf (sigmaPartitionEquiv x)) (c := C) fun F ↦ ?_)
  let K : ℕ := F.sup Sigma.fst
  have hsub : F ⊆ (Finset.range (K + 1)).sigma fun _ ↦ Finset.univ := fun x hx ↦
    Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := Sigma.fst) hx)), Finset.mem_univ _⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ hf (sigmaPartitionEquiv x)).trans
    (by rw [Finset.sum_sigma]; exact hC K)

private lemma hasAnalyticRadius_prod {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) :
    HasAnalyticRadius (fun k ↦ (k : ℂ) * t k * t' k) ((1 + min R₁ R₂) / 2) := by
  have hmin : 1 < min R₁ R₂ := lt_min ht.1 ht'.1
  set ρ : ℝ := (1 + min R₁ R₂) / 2
  have hρ_lt : ρ < R₁ := lt_of_lt_of_le (by dsimp [ρ]; linarith) (min_le_left R₁ R₂)
  obtain ⟨C₂, hC₂0, hbd₂⟩ := norm_le_of_hasAnalyticRadius ht'
  have hmaj := (summable_nat_mul_norm_pow_of_hasAnalyticRadius ht (by dsimp [ρ]; linarith)
    hρ_lt).mul_left C₂
  rw [hasAnalyticRadius_def]
  refine ⟨by dsimp [ρ]; linarith, hmaj.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_⟩
  have hzpow_le : R₂ ^ (-(n : ℤ)) ≤ 1 := by
    simpa using zpow_le_zpow_right₀ ht'.1.le (by omega : -(n : ℤ) ≤ 0)
  have ht'_le : ‖t' n‖ ≤ C₂ := (hbd₂ n).trans (mul_le_of_le_one_right hC₂0 hzpow_le)
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  calc (n : ℝ) * ‖t n‖ * ‖t' n‖ * ρ ^ (n : ℕ) ≤ (n : ℝ) * ‖t n‖ * C₂ * ρ ^ (n : ℕ) := by gcongr
    _ = C₂ * ((n : ℝ) * ‖t n‖ * ρ ^ (n : ℕ)) := by ring

private lemma eq_ofReal_re {z : ℂ} (h : z.im = 0) : z = (z.re : ℂ) :=
  Complex.ext (Complex.ofReal_re _).symm (h.trans (Complex.ofReal_im _).symm)

private lemma gammaCoeff_nonneg_im_zero {p : ParamSeq}
    (hp : ∀ k : ℕ+, 0 ≤ (p k).re ∧ (p k).im = 0) (m : ℕ) :
    0 ≤ (gammaCoeff m p).re ∧ (gammaCoeff m p).im = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · simp
    · rw [gammaCoeff_succ]
      have hinv : (((m : ℂ) + 1)⁻¹) = ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      have hsum : (∑ j ∈ Finset.range (m + 1),
          ((j : ℂ) + 1) * p ⟨j + 1, Nat.succ_pos j⟩ * gammaCoeff (m - j) p).im = 0 ∧
          0 ≤ (∑ j ∈ Finset.range (m + 1),
            ((j : ℂ) + 1) * p ⟨j + 1, Nat.succ_pos j⟩ * gammaCoeff (m - j) p).re := by
        rw [Complex.im_sum, Complex.re_sum]
        refine ⟨Finset.sum_eq_zero fun j _ ↦ ?_, Finset.sum_nonneg fun j _ ↦ ?_⟩
        · have hpj := hp ⟨j + 1, Nat.succ_pos j⟩
          have hgj := ih (m - j) (by omega)
          simp [Complex.mul_im, hpj.2, hgj.2]
        · have hpj := hp ⟨j + 1, Nat.succ_pos j⟩
          have hgj := ih (m - j) (by omega)
          simp only [Complex.mul_re, Complex.add_re, Complex.natCast_re, Complex.one_re,
            Complex.add_im, Complex.natCast_im, Complex.one_im, hpj.2, hgj.2, add_zero,
            mul_zero, sub_zero]
          exact mul_nonneg (mul_nonneg (by positivity) hpj.1) hgj.1
      rw [hinv, eq_ofReal_re hsum.1, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨mul_nonneg (by positivity) hsum.2, rfl⟩

/-- Complex conjugation preserves `HasAnalyticRadius`. -/
theorem hasAnalyticRadius_star {t : ParamSeq} {R : ℝ} (ht : HasAnalyticRadius t R) :
    HasAnalyticRadius (fun k ↦ star (t k)) R := by
  rw [hasAnalyticRadius_def] at ht ⊢; exact ⟨ht.1, ht.2.congr fun _ ↦ by simp⟩

private lemma hasSum_gammaCoeff_star_re {s : ParamSeq} {R : ℝ} (hs : HasAnalyticRadius s R) :
    (∀ r : ℕ, 0 ≤ (gammaCoeff r fun k ↦ (k : ℂ) * s k * star (s k)).re) ∧
      HasSum (fun r : ℕ ↦ (gammaCoeff r fun k ↦ (k : ℂ) * s k * star (s k)).re)
        (Real.exp (∑' n : ℕ+, (n : ℝ) * ‖s n‖ ^ 2)) := by
  let p : ParamSeq := fun k ↦ (k : ℂ) * s k * star (s k)
  have hp_rad := hasAnalyticRadius_prod hs (hasAnalyticRadius_star hs)
  have hp_real : ∀ k : ℕ+, 0 ≤ (p k).re ∧ (p k).im = 0 := fun k ↦ by
    have hk : p k = (((k : ℝ) * ‖s k‖ ^ 2 : ℝ) : ℂ) := by
      change (k : ℂ) * s k * star (s k) = _
      rw [mul_assoc, mul_star_self_eq_norm_sq]; push_cast; rfl
    rw [hk, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨by positivity, rfl⟩
  have hp_gamma : (gammaFn 1 p).re = Real.exp (∑' n : ℕ+, (n : ℝ) * ‖s n‖ ^ 2) := by
    have hg : gammaFn 1 p = ((Real.exp (∑' n : ℕ+, (n : ℝ) * ‖s n‖ ^ 2) : ℝ) : ℂ) := by
      rw [gammaFn_def, Complex.ofReal_exp]; congr 1
      rw [show (fun n : ℕ+ ↦ p n * (1 : ℂ) ^ (n : ℕ)) =
          fun n : ℕ+ ↦ (((n : ℝ) * ‖s n‖ ^ 2 : ℝ) : ℂ) by
        ext n; change (n : ℂ) * s n * star (s n) * 1 ^ (n : ℕ) = _
        rw [one_pow, mul_one, mul_assoc, mul_star_self_eq_norm_sq]; push_cast; rfl,
        Complex.ofReal_tsum]
    rw [hg, Complex.ofReal_re]
  have h1 : ‖(1 : ℂ)‖ < (1 + min R R) / 2 := by rw [norm_one]; linarith [hp_rad.1]
  have hre : HasSum (fun r : ℕ ↦ (gammaCoeff r p).re) (gammaFn 1 p).re := by
    simpa only [Complex.reCLM_apply, one_pow, mul_one] using
      Complex.reCLM.hasSum (hasSum_gammaCoeff hp_rad h1)
  exact ⟨fun r ↦ (gammaCoeff_nonneg_im_zero hp_real r).1, hp_gamma ▸ hre⟩

/-- Square-summability $\sum_{\mu \in \mathbb{Y}} \|s_\mu(t)\|^2 < \infty$ for any parameter
sequence `t` with analyticity radius $R_1 > 1$. -/
theorem summable_norm_schurSpec_sq {t : ParamSeq} {R₁ : ℝ} (ht : HasAnalyticRadius t R₁) :
    Summable (fun μ : YoungDiagram ↦ ‖schurSpec μ t‖ ^ 2) := by
  obtain ⟨hnn, hsum⟩ := hasSum_gammaCoeff_star_re ht
  refine summable_youngDiagram_of_sum_range_le (fun _ ↦ sq_nonneg _)
    (C := Real.exp (∑' n : ℕ+, (n : ℝ) * ‖t n‖ ^ 2)) fun K ↦ ?_
  have hdeg : ∀ d : ℕ, (∑ lam : d.Partition, ‖schurSpec (YoungDiagram.ofPartition lam) t‖ ^ 2) =
      (gammaCoeff d fun k ↦ (k : ℂ) * t k * star (t k)).re := fun d ↦ by
    rw [← congrArg Complex.re (sum_schurSpec_mul_eq_gammaCoeff d t fun k ↦ star (t k)),
      Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [schurSpec_star, mul_star_self_eq_norm_sq, Complex.ofReal_re]
  simp_rw [hdeg]; exact (hsum.summable.sum_le_tsum _ fun r _ ↦ hnn r).trans_eq hsum.tsum_eq

/-- Exponential decay summability $\sum_{\mu \in \mathbb{Y}} \|s_\mu(t)\| \rho^{|\mu|} < \infty$
for every $1 \le \rho < R_1$ when `HasAnalyticRadius t R₁`. -/
theorem summable_norm_schurSpec_mul_pow {t : ParamSeq} {R₁ ρ : ℝ}
    (ht : HasAnalyticRadius t R₁) (hρ1 : 1 ≤ ρ) (hρR₁ : ρ < R₁) :
    Summable (fun μ : YoungDiagram ↦ ‖schurSpec μ t‖ * ρ ^ μ.card) := by
  obtain ⟨r, hρr, hrR₁⟩ := exists_between hρR₁
  have hr_pos : 0 < r := by linarith
  have hrad_scaled : HasAnalyticRadius (scaleParam (r : ℂ) t) (R₁ / r) := by
    rw [hasAnalyticRadius_def] at ht ⊢
    refine ⟨(one_lt_div hr_pos).mpr hrR₁, ht.2.congr fun n ↦ ?_⟩
    rw [scaleParam_apply, norm_mul, norm_pow, Complex.norm_of_nonneg hr_pos.le,
      mul_right_comm (r ^ (n : ℕ)), ← mul_pow, mul_div_cancel₀ _ hr_pos.ne', mul_comm]
  let q : ℝ := (ρ / r) ^ 2
  have hq1 : q < 1 := by
    have hlt : ρ / r < 1 := (div_lt_one hr_pos).mpr hρr
    have hge0 : 0 ≤ ρ / r := div_nonneg (by linarith) hr_pos.le
    dsimp [q]; nlinarith
  refine (((summable_norm_schurSpec_sq hrad_scaled).add
    (summable_pow_card_youngDiagram (sq_nonneg _) hq1)).mul_left (1 / 2 : ℝ)).of_nonneg_of_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith) _)) fun μ ↦ ?_
  have hprod : ‖schurSpec μ t‖ * ρ ^ μ.card =
      ‖schurSpec μ (scaleParam (r : ℂ) t)‖ * (ρ / r) ^ μ.card := by
    rw [schurSpec_scaleParam, norm_mul, norm_pow, Complex.norm_of_nonneg hr_pos.le, div_pow,
      mul_comm (r ^ μ.card), mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hr_pos.ne')]
  have hamgm := two_mul_le_add_sq ‖schurSpec μ (scaleParam (r : ℂ) t)‖ ((ρ / r) ^ μ.card)
  rw [show ((ρ / r) ^ μ.card) ^ 2 = q ^ μ.card by dsimp [q]; rw [← pow_mul, ← pow_mul, mul_comm]]
    at hamgm
  rw [hprod]; linarith

/-- Absolute summability $\sum_{\mu \in \mathbb{Y}} \|s_\mu(t)\| \|s_\mu(t')\| < \infty$ for
analytic parameter sequences `t` and `t'`. -/
theorem summable_norm_schurSpec_mul {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) :
    Summable (fun μ : YoungDiagram ↦ ‖schurSpec μ t‖ * ‖schurSpec μ t'‖) :=
  (((summable_norm_schurSpec_sq ht).add (summable_norm_schurSpec_sq ht')).mul_left
    (1 / 2 : ℝ)).of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun μ ↦ by
    linarith [two_mul_le_add_sq ‖schurSpec μ t‖ ‖schurSpec μ t'‖]

/-- Analytic Cauchy identity: for parameter sequences `t` and `t'` with analyticity radii
$R_1, R_2 > 1$, $\sum_{\mu \in \mathbb{Y}} s_\mu(t) s_\mu(t') = Z_{t,t'}$. -/
theorem hasSum_schurSpec_mul {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) :
    HasSum (fun μ : YoungDiagram ↦ schurSpec μ t * schurSpec μ t') (zPartFn t t') := by
  have hsumm : Summable (fun μ : YoungDiagram ↦ schurSpec μ t * schurSpec μ t') :=
    .of_norm ((summable_norm_schurSpec_mul ht ht').congr fun _ ↦ (norm_mul _ _).symm)
  have hsigma := (sigmaPartitionEquiv.hasSum_iff.mpr hsumm.hasSum).sigma fun _ ↦ hasSum_fintype _
  let p : ParamSeq := fun k ↦ (k : ℂ) * t k * t' k
  have hp_rad := hasAnalyticRadius_prod ht ht'
  have h1 : ‖(1 : ℂ)‖ < (1 + min R₁ R₂) / 2 := by rw [norm_one]; linarith [hp_rad.1]
  have hgamma : HasSum (fun d : ℕ ↦ gammaCoeff d p) (zPartFn t t') := by
    have hg : HasSum (fun d : ℕ ↦ gammaCoeff d p) (gammaFn 1 p) := by
      simpa using hasSum_gammaCoeff hp_rad h1
    rwa [show gammaFn 1 p = zPartFn t t' by
      rw [gammaFn_def, zPartFn_def]; exact congrArg _ (tsum_congr fun _ ↦ by simp [p])] at hg
  rw [show (fun d : ℕ ↦ ∑ lam : d.Partition,
      ((fun μ ↦ schurSpec μ t * schurSpec μ t') ∘ sigmaPartitionEquiv) ⟨d, lam⟩) =
      fun d : ℕ ↦ gammaCoeff d p by ext d; exact sum_schurSpec_mul_eq_gammaCoeff d t t'] at hsigma
  exact hsigma.unique hgamma ▸ hsumm.hasSum

/-! ### 2. Schur measures $\mathbb{P}_{t,t'}$ -/

/-- Complex Schur weight $Z_{t,t'}^{-1} s_\mu(t) s_\mu(t')$ at Young diagram `μ`. -/
noncomputable def schurWeight (t t' : ParamSeq) (μ : YoungDiagram) : ℂ :=
  (zPartFn t t')⁻¹ * schurSpec μ t * schurSpec μ t'

/-- Definitional expansion of `schurWeight`. -/
lemma schurWeight_def (t t' : ParamSeq) (μ : YoungDiagram) :
    schurWeight t t' μ = (zPartFn t t')⁻¹ * schurSpec μ t * schurSpec μ t' := by rfl

/-- Normalization of complex Schur weights: $\sum_{\mu \in \mathbb{Y}} w_{t,t'}(\mu) = 1$ for
analytic parameter sequences `t` and `t'`. -/
theorem hasSum_schurWeight {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) :
    HasSum (schurWeight t t') 1 := by
  have hc := (hasSum_schurSpec_mul ht ht').mul_left (zPartFn t t')⁻¹
  rw [inv_mul_cancel₀ (zPartFn_ne_zero t t')] at hc
  exact hc.congr_fun fun _ ↦ by simp [schurWeight_def, mul_assoc]

/-- Admissibility predicate for non-negative Schur probability measures: `t` and `t'` have
analyticity radii $> 1$ and all weights $Z_{t,t'}^{-1} s_\mu(t) s_\mu(t')$ are real and $\ge 0$. -/
def IsNonnegSchurParams (t t' : ParamSeq) : Prop :=
  (∃ R₁ R₂, HasAnalyticRadius t R₁ ∧ HasAnalyticRadius t' R₂) ∧
    ∀ μ : YoungDiagram, 0 ≤ (schurWeight t t' μ).re ∧ (schurWeight t t' μ).im = 0

/-- Definitional expansion of `IsNonnegSchurParams`. -/
lemma isNonnegSchurParams_def (t t' : ParamSeq) :
    IsNonnegSchurParams t t' ↔ (∃ R₁ R₂, HasAnalyticRadius t R₁ ∧ HasAnalyticRadius t' R₂) ∧
      ∀ μ : YoungDiagram, 0 ≤ (schurWeight t t' μ).re ∧ (schurWeight t t' μ).im = 0 := by rfl

/-- Conjugate parameter pairs $(t, \overline{t})$ with `HasAnalyticRadius t R₁` satisfy
`IsNonnegSchurParams`. -/
theorem isNonnegSchurParams_star_self {t : ParamSeq} {R₁ : ℝ} (ht : HasAnalyticRadius t R₁) :
    IsNonnegSchurParams t (fun k ↦ star (t k)) := by
  let t' : ParamSeq := fun k ↦ star (t k)
  refine ⟨⟨R₁, R₁, ht, hasAnalyticRadius_star ht⟩, fun μ ↦ ?_⟩
  have hz : zPartFn t t' = ((Real.exp (∑' n : ℕ+, (n : ℝ) * ‖t n‖ ^ 2) : ℝ) : ℂ) := by
    rw [zPartFn_def, Complex.ofReal_exp]; congr 1
    rw [show (fun n : ℕ+ ↦ (n : ℂ) * t n * t' n) = fun n : ℕ+ ↦ (((n : ℝ) * ‖t n‖ ^ 2 : ℝ) : ℂ) by
      ext n; change (n : ℂ) * t n * star (t n) = _
      rw [mul_assoc, mul_star_self_eq_norm_sq]; push_cast; rfl, Complex.ofReal_tsum]
  have hw : schurWeight t t' μ =
      (((Real.exp (∑' n : ℕ+, (n : ℝ) * ‖t n‖ ^ 2))⁻¹ * ‖schurSpec μ t‖ ^ 2 : ℝ) : ℂ) := by
    change (zPartFn t t')⁻¹ * schurSpec μ t * schurSpec μ (fun k ↦ star (t k)) = _
    rw [mul_assoc, schurSpec_star, mul_star_self_eq_norm_sq, hz, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul]
  rw [hw, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨by positivity, rfl⟩

private lemma hasSum_ofReal_re_one {w : YoungDiagram → ℂ} (hw : HasSum w 1)
    (hre : ∀ μ, 0 ≤ (w μ).re) : HasSum (fun μ ↦ ENNReal.ofReal (w μ).re) 1 := by
  have h1 : HasSum (fun μ ↦ (Real.toNNReal (w μ).re : ℝ)) (1 : ℝ≥0) := by
    simpa only [Complex.reCLM_apply, Complex.one_re, NNReal.coe_one, Real.coe_toNNReal _ (hre _)]
      using Complex.reCLM.hasSum hw
  exact ENNReal.hasSum_coe.mpr (NNReal.hasSum_coe.mp h1)

/-- Probability mass function of the Schur measure $\mathbb{P}_{t,t'}$ on `YoungDiagram`. -/
noncomputable def schurPMF {t t' : ParamSeq} (h : IsNonnegSchurParams t t') : PMF YoungDiagram :=
  ⟨fun μ ↦ ENNReal.ofReal (schurWeight t t' μ).re, by
    obtain ⟨⟨R₁, R₂, ht, ht'⟩, hnn⟩ := h
    exact hasSum_ofReal_re_one (hasSum_schurWeight ht ht') fun μ ↦ (hnn μ).1⟩

/-- Pointwise evaluation of `schurPMF`. -/
@[simp, grind =]
theorem schurPMF_apply {t t' : ParamSeq} (h : IsNonnegSchurParams t t') (μ : YoungDiagram) :
    schurPMF h μ = ENNReal.ofReal (schurWeight t t' μ).re := by rfl

/-- Schur probability measure $\mathbb{P}_{t,t'}$ on `YoungDiagram`. -/
noncomputable def schurMeasure {t t' : ParamSeq} (h : IsNonnegSchurParams t t') :
    MeasureTheory.Measure YoungDiagram := (schurPMF h).toMeasure

/-- Definitional expansion of `schurMeasure`. -/
lemma schurMeasure_def {t t' : ParamSeq} (h : IsNonnegSchurParams t t') :
    schurMeasure h = (schurPMF h).toMeasure := by rfl

/-- `schurMeasure h` is a probability measure on `YoungDiagram`. -/
instance instIsProbabilityMeasureSchurMeasure {t t' : ParamSeq} (h : IsNonnegSchurParams t t') :
    IsProbabilityMeasure (schurMeasure h) := by rw [schurMeasure_def]; infer_instance

/-- Singleton probability under `schurMeasure`. -/
@[simp, grind =]
theorem schurMeasure_singleton {t t' : ParamSeq} (h : IsNonnegSchurParams t t')
    (μ : YoungDiagram) : schurMeasure h {μ} = ENNReal.ofReal (schurWeight t t' μ).re := by
  rw [schurMeasure_def, PMF.toMeasure_apply_singleton _ μ (MeasurableSet.singleton μ),
    schurPMF_apply]

/-! ### 3. Finite-temperature Schur measures $\mathbb{P}_{u,t,t'}$ -/

/-- Unnormalized finite-temperature Schur weight $\sum_{\mu \subseteq \lambda} u^{|\mu|}
s_{\lambda \setminus \mu}(t) s_{\lambda \setminus \mu}(t')$ at outer diagram `lam`. -/
noncomputable def finiteTempUnnormWeight (u : ℝ) (t t' : ParamSeq) (lam : YoungDiagram) : ℂ :=
  ∑ μ ∈ lam.subdiagrams, (u : ℂ) ^ μ.card * skewSchurSpec μ lam t * skewSchurSpec μ lam t'

/-- Definitional expansion of `finiteTempUnnormWeight`. -/
lemma finiteTempUnnormWeight_def (u : ℝ) (t t' : ParamSeq) (lam : YoungDiagram) :
    finiteTempUnnormWeight u t t' lam = ∑ μ ∈ lam.subdiagrams,
      (u : ℂ) ^ μ.card * skewSchurSpec μ lam t * skewSchurSpec μ lam t' := by rfl

private lemma card_le_of_mem_subdiagrams {κ μ : YoungDiagram} (h : κ ∈ μ.subdiagrams) :
    κ.card ≤ μ.card :=
  Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr (YoungDiagram.mem_subdiagrams.mp h))

/-- Diagonal skew-Schur norm sum $\sum_{\mu \subseteq \lambda} u^{|\mu|}
\|s_{\lambda \setminus \mu}(s)\|^2$. -/
noncomputable def diagSkewSum (u : ℝ) (s : ParamSeq) (lam : YoungDiagram) : ℝ :=
  ∑ μ ∈ lam.subdiagrams, u ^ μ.card * ‖skewSchurSpec μ lam s‖ ^ 2

lemma diagSkewSum_def (u : ℝ) (s : ParamSeq) (lam : YoungDiagram) :
    diagSkewSum u s lam = ∑ μ ∈ lam.subdiagrams, u ^ μ.card * ‖skewSchurSpec μ lam s‖ ^ 2 := by
  rfl

private noncomputable def diagSkewTrunc (u : ℝ) (K : ℕ) (s : ParamSeq) : ℝ :=
  ∑ d ∈ Finset.range (K + 1), ∑ lam : d.Partition, diagSkewSum u s (YoungDiagram.ofPartition lam)

private lemma diagSkewSum_eq_sum_range {K d : ℕ} (hdK : d ≤ K) (u : ℝ) (s : ParamSeq)
    (lam : d.Partition) : diagSkewSum u s (YoungDiagram.ofPartition lam) =
      ∑ m ∈ Finset.range (K + 1), ∑ ν : m.Partition,
        u ^ m * ‖skewSchurSpec (YoungDiagram.ofPartition ν) (YoungDiagram.ofPartition lam) s‖ ^ 2 :=
  by
  let S : Finset (Σ m : ℕ, m.Partition) := (Finset.range (K + 1)).sigma fun _ ↦ Finset.univ
  let emb : (Σ m : ℕ, m.Partition) ↪ YoungDiagram :=
    ⟨sigmaPartitionEquiv, sigmaPartitionEquiv.injective⟩
  have hsub : (YoungDiagram.ofPartition lam).subdiagrams ⊆ S.map emb := fun μ hμ ↦ by
    have hc : μ.card ≤ K := (card_le_of_mem_subdiagrams hμ).trans (by simpa using hdK)
    exact Finset.mem_map.mpr ⟨⟨μ.card, TauCeti.shapePartition μ⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hc), Finset.mem_univ _⟩,
      TauCeti.ofPartition_shapePartition μ⟩
  rw [diagSkewSum_def, Finset.sum_subset hsub (fun μ _ hnot ↦ by
    rw [skewSchurSpec_eq_zero_of_not_le (fun hle ↦ hnot (YoungDiagram.mem_subdiagrams.mpr hle)),
      norm_zero, sq, mul_zero, mul_zero]), Finset.sum_map, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun m' _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  change u ^ (sigmaPartitionEquiv ⟨m', ν⟩).card *
    ‖skewSchurSpec (sigmaPartitionEquiv ⟨m', ν⟩) (YoungDiagram.ofPartition lam) s‖ ^ 2 = _
  rw [sigmaPartitionEquiv_apply, YoungDiagram.card_ofPartition]

private lemma diagSkewTrunc_step_le {u R : ℝ} (hu0 : 0 ≤ u) {s : ParamSeq}
    (hs : HasAnalyticRadius s R) (K : ℕ) :
    diagSkewTrunc u K s ≤ Real.exp (∑' n : ℕ+, (n : ℝ) * ‖s n‖ ^ 2) *
      diagSkewTrunc u K (scaleParam (Real.sqrt u : ℂ) s) := by
  set v : ℝ := Real.sqrt u
  have hv0 : 0 ≤ v := Real.sqrt_nonneg u
  have hv2 : v ^ 2 = u := Real.sq_sqrt hu0
  let s' : ParamSeq := fun k ↦ star (s k)
  let p : ParamSeq := fun k ↦ (k : ℂ) * s k * s' k
  obtain ⟨hp_nn, hgamma_sum⟩ := hasSum_gammaCoeff_star_re hs
  have hexpand : diagSkewTrunc u K s = ∑ m ∈ Finset.range (K + 1), ∑ ν : m.Partition,
      ∑ d ∈ Finset.range (K + 1), ∑ lam : d.Partition,
        u ^ m * ‖skewSchurSpec (YoungDiagram.ofPartition ν)
          (YoungDiagram.ofPartition lam) s‖ ^ 2 := by
    rw [diagSkewTrunc, show (∑ d ∈ Finset.range (K + 1), ∑ lam : d.Partition,
        diagSkewSum u s (YoungDiagram.ofPartition lam)) =
        ∑ d ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1), ∑ ν : m.Partition,
          ∑ lam : d.Partition, u ^ m *
            ‖skewSchurSpec (YoungDiagram.ofPartition ν) (YoungDiagram.ofPartition lam) s‖ ^ 2 by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      simp_rw [diagSkewSum_eq_sum_range (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)) u s]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hexpand, diagSkewTrunc, Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ν _ ↦ ?_
  set μ : YoungDiagram := YoungDiagram.ofPartition ν
  have hμc : μ.card = m := YoungDiagram.card_ofPartition ν
  have hd_eq : ∀ d : ℕ,
      (∑ lam : d.Partition, u ^ m * ‖skewSchurSpec μ (YoungDiagram.ofPartition lam) s‖ ^ 2) =
        ∑ κ ∈ μ.subdiagrams,
          (if 2 * m - κ.card ≤ d then (gammaCoeff (d + κ.card - 2 * m) p).re else 0) *
            (u ^ κ.card * ‖skewSchurSpec κ μ (scaleParam (v : ℂ) s)‖ ^ 2) := fun d ↦ by
    rw [← Finset.mul_sum, show (∑ lam : d.Partition,
        ‖skewSchurSpec μ (YoungDiagram.ofPartition lam) s‖ ^ 2) =
        (∑ lam : d.Partition, skewSchurSpec μ (YoungDiagram.ofPartition lam) s *
          skewSchurSpec μ (YoungDiagram.ofPartition lam) s').re by
      rw [Complex.re_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      change ‖skewSchurSpec _ _ s‖ ^ 2 =
        (skewSchurSpec _ _ s * skewSchurSpec _ _ (fun k ↦ star (s k))).re
      rw [skewSchurSpec_star, mul_star_self_eq_norm_sq, Complex.ofReal_re],
      congrArg Complex.re (sum_skewSchurSpec_mul_eq d μ s s'), hμc]
    by_cases hmd : m ≤ d
    · rw [ite_eq_left hmd, Complex.re_sum]
      have hterm_re : ∀ r ∈ Finset.range (d - m + 1),
          ((gammaCoeff r fun k ↦ (k : ℂ) * s k * s' k) *
            ∑ κ ∈ μ.subdiagrams with m - κ.card = d - m - r,
              skewSchurSpec κ μ s * skewSchurSpec κ μ s').re =
            ∑ κ ∈ μ.subdiagrams, if m - κ.card = d - m - r then
              (gammaCoeff r p).re * ‖skewSchurSpec κ μ s‖ ^ 2 else 0 := fun r _ ↦ by
        change (gammaCoeff r p * _).re = _
        rw [show (∑ κ ∈ μ.subdiagrams with m - κ.card = d - m - r,
            skewSchurSpec κ μ s * skewSchurSpec κ μ s') = (((∑ κ ∈ μ.subdiagrams,
              if m - κ.card = d - m - r then ‖skewSchurSpec κ μ s‖ ^ 2 else 0 : ℝ)) : ℂ) by
          rw [Finset.sum_filter, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun κ _ ↦ ?_
          split_ifs
          · change skewSchurSpec κ μ s * skewSchurSpec κ μ (fun k ↦ star (s k)) = _
            rw [skewSchurSpec_star]; exact mul_star_self_eq_norm_sq _
          · simp]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm_re, Finset.mul_sum]; simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun κ hκ ↦ ?_
      have hκm : κ.card ≤ m := hμc ▸ card_le_of_mem_subdiagrams hκ
      have hscale_κ : u ^ m * ‖skewSchurSpec κ μ s‖ ^ 2 =
          u ^ κ.card * ‖skewSchurSpec κ μ (scaleParam (v : ℂ) s)‖ ^ 2 := by
        rw [skewSchurSpec_scaleParam, hμc, norm_mul, norm_pow, Complex.norm_of_nonneg hv0, mul_pow,
          ← pow_mul, mul_comm (m - κ.card) 2, pow_mul, hv2, ← mul_assoc, ← pow_add,
          Nat.add_sub_of_le hκm]
      by_cases h2m : 2 * m - κ.card ≤ d
      · rw [ite_eq_left h2m, Finset.sum_eq_single (d + κ.card - 2 * m)]
        · rw [ite_eq_left (by omega), mul_left_comm, hscale_κ]
        · intro r hr hne; have := Finset.mem_range.mp hr; rw [ite_eq_right (by omega), mul_zero]
        · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [ite_eq_right h2m, zero_mul]; refine Finset.sum_eq_zero fun r hr ↦ ?_
        have := Finset.mem_range.mp hr; rw [ite_eq_right (by omega), mul_zero]
    · rw [ite_eq_right hmd, Complex.zero_re, mul_zero]; symm
      refine Finset.sum_eq_zero fun κ hκ ↦ ?_
      have := hμc ▸ card_le_of_mem_subdiagrams hκ; rw [ite_eq_right (by omega), zero_mul]
  simp_rw [hd_eq]; rw [Finset.sum_comm, diagSkewSum_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun κ hκ ↦ ?_
  have hκm : κ.card ≤ m := hμc ▸ card_le_of_mem_subdiagrams hκ
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg hu0 _) (sq_nonneg _))
  let D : Finset ℕ := (Finset.range (K + 1)).filter (2 * m - κ.card ≤ ·)
  have hinj : Set.InjOn (fun d : ℕ ↦ d + κ.card - 2 * m) D := fun a ha b hb hab ↦ by
    dsimp only at hab; have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
    omega
  rw [← Finset.sum_filter, ← Finset.sum_image (f := fun r ↦ (gammaCoeff r p).re) hinj]
  exact (hgamma_sum.summable.sum_le_tsum _ fun r _ ↦ hp_nn r).trans_eq hgamma_sum.tsum_eq

private lemma diagSkewTrunc_scaleParam_le {u r : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (K : ℕ) (s : ParamSeq) :
    diagSkewTrunc u K (scaleParam (r : ℂ) s) ≤
      (∑' μ : YoungDiagram, u ^ μ.card) + r ^ 2 * diagSkewTrunc u K s := by
  have hterm : ∀ (d : ℕ) (lam : d.Partition),
      diagSkewSum u (scaleParam (r : ℂ) s) (YoungDiagram.ofPartition lam) ≤
        u ^ (YoungDiagram.ofPartition lam).card +
          r ^ 2 * diagSkewSum u s (YoungDiagram.ofPartition lam) := fun _ lam ↦ by
    set L := YoungDiagram.ofPartition lam
    rw [diagSkewSum_def, ← Finset.add_sum_erase _ _ (YoungDiagram.self_mem_subdiagrams L),
      skewSchurSpec_self, norm_one, one_pow, mul_one]; gcongr
    have hstep1 : (∑ μ ∈ L.subdiagrams.erase L,
        u ^ μ.card * ‖skewSchurSpec μ L (scaleParam (r : ℂ) s)‖ ^ 2) ≤
        ∑ μ ∈ L.subdiagrams.erase L, r ^ 2 * (u ^ μ.card * ‖skewSchurSpec μ L s‖ ^ 2) := by
      refine Finset.sum_le_sum fun μ hμ ↦ ?_
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hμ
      have hlt : μ.card < L.card := Finset.card_lt_card
        (lt_of_le_of_ne (YoungDiagram.cells_subset_iff.mpr (YoungDiagram.mem_subdiagrams.mp hmem))
          fun hc ↦ hne (YoungDiagram.ext hc))
      rw [skewSchurSpec_scaleParam, norm_mul, norm_pow, Complex.norm_of_nonneg hr0, mul_pow,
        ← pow_mul, mul_comm _ 2, pow_mul]
      have hpow : (r ^ 2) ^ (L.card - μ.card) ≤ r ^ 2 :=
        pow_le_of_le_one (sq_nonneg r) (by nlinarith) (by omega)
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (sq_nonneg _))
        (pow_nonneg hu0 _)).trans_eq (by ring)
    refine hstep1.trans ?_
    rw [← Finset.mul_sum, diagSkewSum_def]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset _ _) fun _ _ _ ↦ mul_nonneg (pow_nonneg hu0 _) (sq_nonneg _))
      (sq_nonneg r)
  have hsum1 : diagSkewTrunc u K (scaleParam (r : ℂ) s) ≤
      (∑ d ∈ Finset.range (K + 1), ∑ lam : d.Partition,
        u ^ (YoungDiagram.ofPartition lam).card) + r ^ 2 * diagSkewTrunc u K s := by
    rw [diagSkewTrunc, diagSkewTrunc, Finset.mul_sum]
    refine (Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun lam _ ↦ hterm d lam).trans_eq ?_
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  let S : Finset (Σ d : ℕ, d.Partition) := (Finset.range (K + 1)).sigma fun _ ↦ Finset.univ
  let emb : (Σ d : ℕ, d.Partition) ↪ YoungDiagram :=
    ⟨sigmaPartitionEquiv, sigmaPartitionEquiv.injective⟩
  have hmap : (∑ d ∈ Finset.range (K + 1), ∑ lam : d.Partition,
      u ^ (YoungDiagram.ofPartition lam).card) ≤ ∑' μ : YoungDiagram, u ^ μ.card := by
    rw [show (∑ d ∈ Finset.range (K + 1), ∑ lam : d.Partition,
        u ^ (YoungDiagram.ofPartition lam).card) = ∑ μ ∈ S.map emb, u ^ μ.card by
      rw [Finset.sum_map, Finset.sum_sigma]; rfl]
    exact (summable_pow_card_youngDiagram hu0 hu1).sum_le_tsum _ fun _ _ ↦ pow_nonneg hu0 _
  linarith

/-- Summability of `diagSkewSum u s` over `YoungDiagram` for $u \in [0, 1)$ and analytic `s`. -/
theorem summable_diagSkewSum {u R : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {s : ParamSeq}
    (hs : HasAnalyticRadius s R) : Summable (diagSkewSum u s) := by
  set v : ℝ := Real.sqrt u
  have hv0 : 0 ≤ v := Real.sqrt_nonneg u
  have hv1 : v ≤ 1 := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hu1.le
  have hv2 : v ^ 2 = u := Real.sq_sqrt hu0
  have hrad_pow : ∀ j : ℕ, HasAnalyticRadius (scaleParam ((v ^ j : ℝ) : ℂ) s) R := fun j ↦ by
    rw [hasAnalyticRadius_def] at hs ⊢
    have hR0 : 0 ≤ R := by linarith [hs.1]
    refine ⟨hs.1, hs.2.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR0 _)) fun n ↦ ?_⟩
    rw [scaleParam_apply, norm_mul, norm_pow, Complex.norm_of_nonneg (pow_nonneg hv0 j)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (pow_nonneg hv0 j) (pow_le_one₀ hv0 hv1))) (pow_nonneg hR0 _)
  have hiter : ∀ (K L : ℕ), diagSkewTrunc u K s ≤
      (∏ j ∈ Finset.range L, Real.exp (∑' n : ℕ+,
        (n : ℝ) * ‖scaleParam ((v ^ j : ℝ) : ℂ) s n‖ ^ 2)) *
        diagSkewTrunc u K (scaleParam ((v ^ L : ℝ) : ℂ) s) := fun K L ↦ by
    induction L with
    | zero => simp [show scaleParam 1 s = s by ext; simp]
    | succ L ih =>
      have hstep := diagSkewTrunc_step_le hu0 (hrad_pow L) K
      rw [show scaleParam (v : ℂ) (scaleParam ((v ^ L : ℝ) : ℂ) s) =
        scaleParam ((v ^ (L + 1) : ℝ) : ℂ) s by ext; simp [pow_succ', mul_pow, mul_assoc]] at hstep
      rw [Finset.prod_range_succ, mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left hstep
        (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
  have hA_sum : Summable (fun n : ℕ+ ↦ (n : ℝ) * ‖s n‖ ^ 2) :=
    (summable_mul_norm_of_hasAnalyticRadius hs hs).congr fun _ ↦ by ring
  set A : ℝ := ∑' n : ℕ+, (n : ℝ) * ‖s n‖ ^ 2
  have hA0 : 0 ≤ A := tsum_nonneg fun _ ↦ by positivity
  set C₁ : ℝ := Real.exp ((1 - u)⁻¹ * A)
  have hC₁_pos : 0 < C₁ := Real.exp_pos _
  have hprod_le : ∀ L : ℕ, (∏ j ∈ Finset.range L, Real.exp (∑' n : ℕ+,
      (n : ℝ) * ‖scaleParam ((v ^ j : ℝ) : ℂ) s n‖ ^ 2)) ≤ C₁ := fun L ↦ by
    rw [← Real.exp_sum]; refine Real.exp_le_exp.mpr ?_
    have hj_le : ∀ j : ℕ, (∑' n : ℕ+, (n : ℝ) * ‖scaleParam ((v ^ j : ℝ) : ℂ) s n‖ ^ 2) ≤
        u ^ j * A := fun j ↦ by
      have hsum_j : Summable (fun n : ℕ+ ↦ (n : ℝ) * ‖scaleParam ((v ^ j : ℝ) : ℂ) s n‖ ^ 2) :=
        (summable_mul_norm_of_hasAnalyticRadius (hrad_pow j) (hrad_pow j)).congr fun _ ↦ by ring
      rw [← hA_sum.tsum_mul_left]; refine hsum_j.tsum_le_tsum (fun n ↦ ?_) (hA_sum.mul_left (u ^ j))
      rw [scaleParam_apply, norm_mul, norm_pow, Complex.norm_of_nonneg (pow_nonneg hv0 j), mul_pow,
        ← pow_mul, ← pow_mul, show j * ((n : ℕ) * 2) = 2 * (n : ℕ) * j by ring, pow_mul, pow_mul,
        hv2]
      have huj : (u ^ (n : ℕ)) ^ j ≤ u ^ j :=
        pow_le_pow_left₀ (pow_nonneg hu0 _) (pow_le_of_le_one hu0 hu1.le n.ne_zero) j
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right huj (sq_nonneg _))
        (Nat.cast_nonneg _)).trans_eq (by ring)
    exact (Finset.sum_le_sum fun j _ ↦ hj_le j).trans ((Finset.sum_mul _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_right (sum_range_pow_le_inv_sub hu0 hu1 L) hA0))
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (mul_pos two_pos hC₁_pos)) hu1
  refine summable_youngDiagram_of_sum_range_le
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hu0 _) (sq_nonneg _))
    (C := 2 * C₁ * ∑' μ : YoungDiagram, u ^ μ.card) fun K ↦ ?_
  have hnn_trunc : ∀ q : ParamSeq, 0 ≤ diagSkewTrunc u K q := fun _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hu0 _)
      (sq_nonneg _)
  have h1 := (hiter K L).trans (mul_le_mul_of_nonneg_right (hprod_le L) (hnn_trunc _))
  have h2 := diagSkewTrunc_scaleParam_le hu0 hu1 (pow_nonneg hv0 L) (pow_le_one₀ hv0 hv1) K s
  rw [show (v ^ L) ^ 2 = u ^ L by rw [← pow_mul, mul_comm, pow_mul, hv2]] at h2
  have h3 : C₁ * u ^ L ≤ 1 / 2 := by
    have := mul_lt_mul_of_pos_left hL hC₁_pos
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hC₁_pos.ne', one_mul] at this; linarith
  have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 hC₁_pos.le)
  have h5 := mul_le_mul_of_nonneg_right h3 (hnn_trunc s)
  change diagSkewTrunc u K s ≤ 2 * C₁ * ∑' μ : YoungDiagram, u ^ μ.card
  linarith

/-- Absolute summability of unnormalized finite-temperature Schur weights over `YoungDiagram` for
$u \in [0, 1)$ and analytic parameter sequences `t` and `t'`. -/
theorem summable_norm_finiteTempUnnormWeight {u R₁ R₂ : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    {t t' : ParamSeq} (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) :
    Summable (fun lam : YoungDiagram ↦ ‖finiteTempUnnormWeight u t t' lam‖) := by
  refine (((summable_diagSkewSum hu.1 hu.2 ht).add
    (summable_diagSkewSum hu.1 hu.2 ht')).mul_left (1 / 2 : ℝ)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun lam ↦ ?_
  calc ‖finiteTempUnnormWeight u t t' lam‖
      ≤ ∑ μ ∈ lam.subdiagrams,
          ‖(u : ℂ) ^ μ.card * skewSchurSpec μ lam t * skewSchurSpec μ lam t'‖ := norm_sum_le _ _
    _ ≤ ∑ μ ∈ lam.subdiagrams, (1 / 2 : ℝ) * (u ^ μ.card * ‖skewSchurSpec μ lam t‖ ^ 2 +
          u ^ μ.card * ‖skewSchurSpec μ lam t'‖ ^ 2) := Finset.sum_le_sum fun μ _ ↦ by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hu.1]
        linarith [mul_le_mul_of_nonneg_left
          (two_mul_le_add_sq ‖skewSchurSpec μ lam t‖ ‖skewSchurSpec μ lam t'‖)
          (pow_nonneg hu.1 μ.card)]
    _ = (1 / 2 : ℝ) * (diagSkewSum u t lam + diagSkewSum u t' lam) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, diagSkewSum_def, diagSkewSum_def]

/-- Summability of `finiteTempUnnormWeight u t t'` for $u \in [0, 1)$ and analytic parameters. -/
theorem summable_finiteTempUnnormWeight {u R₁ R₂ : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    {t t' : ParamSeq} (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) :
    Summable (finiteTempUnnormWeight u t t') :=
  .of_norm (summable_norm_finiteTempUnnormWeight hu ht ht')

/-- Normalizing partition function $Z_{u,t,t'} := \sum_{\lambda \in \mathbb{Y}}
\sum_{\mu \subseteq \lambda} u^{|\mu|} s_{\lambda \setminus \mu}(t) s_{\lambda \setminus \mu}(t')$
of the finite-temperature Schur measure. -/
noncomputable def finiteTempZ (u : ℝ) (t t' : ParamSeq) : ℂ :=
  ∑' lam : YoungDiagram, finiteTempUnnormWeight u t t' lam

/-- Definitional expansion of `finiteTempZ`. -/
lemma finiteTempZ_def (u : ℝ) (t t' : ParamSeq) :
    finiteTempZ u t t' = ∑' lam : YoungDiagram, finiteTempUnnormWeight u t t' lam := by rfl

/-- Normalized complex finite-temperature Schur weight at `lam`. -/
noncomputable def finiteTempWeight (u : ℝ) (t t' : ParamSeq) (lam : YoungDiagram) : ℂ :=
  (finiteTempZ u t t')⁻¹ * finiteTempUnnormWeight u t t' lam

/-- Definitional expansion of `finiteTempWeight`. -/
lemma finiteTempWeight_def (u : ℝ) (t t' : ParamSeq) (lam : YoungDiagram) :
    finiteTempWeight u t t' lam =
      (finiteTempZ u t t')⁻¹ * finiteTempUnnormWeight u t t' lam := by rfl

private lemma finiteTempUnnormWeight_zero (t t' : ParamSeq) (lam : YoungDiagram) :
    finiteTempUnnormWeight 0 t t' lam = schurSpec lam t * schurSpec lam t' := by
  rw [finiteTempUnnormWeight_def, Finset.sum_eq_single ⊥]
  · rw [show (⊥ : YoungDiagram).card = 0 from rfl, pow_zero, one_mul, skewSchurSpec_bot,
      skewSchurSpec_bot]
  · exact fun μ _ hne ↦ by simp [zero_pow (card_ne_zero_of_ne_bot hne)]
  · exact fun hnot ↦ absurd (YoungDiagram.bot_mem_subdiagrams lam) hnot

/-- At $u = 0$, `finiteTempZ 0 t t'` agrees with `zPartFn t t'` for analytic parameter sequences. -/
theorem finiteTempZ_zero {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) :
    finiteTempZ 0 t t' = zPartFn t t' := by
  rw [finiteTempZ_def]
  simpa only [finiteTempUnnormWeight_zero] using (hasSum_schurSpec_mul ht ht').tsum_eq

/-- At $u = 0$, the finite-temperature Schur weight recovers `schurWeight`. -/
theorem finiteTempWeight_zero {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) (lam : YoungDiagram) :
    finiteTempWeight 0 t t' lam = schurWeight t t' lam := by
  rw [finiteTempWeight_def, finiteTempZ_zero ht ht', finiteTempUnnormWeight_zero, schurWeight_def,
    mul_assoc]

/-- Normalization of `finiteTempWeight`: when $u \in [0, 1)$, `t` and `t'` have analyticity radii
$> 1$, and $Z_{u,t,t'} \ne 0$, the weights sum to `1`. -/
theorem hasSum_finiteTempWeight {u R₁ R₂ : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) {t t' : ParamSeq}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (hZ : finiteTempZ u t t' ≠ 0) : HasSum (finiteTempWeight u t t') 1 := by
  have hs := ((summable_finiteTempUnnormWeight hu ht ht').hasSum).mul_left (finiteTempZ u t t')⁻¹
  rwa [← finiteTempZ_def, inv_mul_cancel₀ hZ] at hs

/-- Admissibility predicate for non-negative finite-temperature Schur probability measures:
$u \in [0, 1)$, `t` and `t'` have analyticity radii $> 1$, $Z_{u,t,t'} \ne 0$, and all normalized
weights are real and $\ge 0$. -/
def IsNonnegFiniteTempParams (u : ℝ) (t t' : ParamSeq) : Prop :=
  u ∈ Set.Ico (0 : ℝ) 1 ∧ (∃ R₁ R₂, HasAnalyticRadius t R₁ ∧ HasAnalyticRadius t' R₂) ∧
    finiteTempZ u t t' ≠ 0 ∧ ∀ lam : YoungDiagram,
      0 ≤ (finiteTempWeight u t t' lam).re ∧ (finiteTempWeight u t t' lam).im = 0

/-- Definitional expansion of `IsNonnegFiniteTempParams`. -/
lemma isNonnegFiniteTempParams_def (u : ℝ) (t t' : ParamSeq) :
    IsNonnegFiniteTempParams u t t' ↔ u ∈ Set.Ico (0 : ℝ) 1 ∧
      (∃ R₁ R₂, HasAnalyticRadius t R₁ ∧ HasAnalyticRadius t' R₂) ∧ finiteTempZ u t t' ≠ 0 ∧
      ∀ lam : YoungDiagram,
        0 ≤ (finiteTempWeight u t t' lam).re ∧ (finiteTempWeight u t t' lam).im = 0 := by rfl

private lemma finiteTempUnnormWeight_star_self (u : ℝ) (t : ParamSeq) (lam : YoungDiagram) :
    finiteTempUnnormWeight u t (fun k ↦ star (t k)) lam = ((diagSkewSum u t lam : ℝ) : ℂ) := by
  rw [finiteTempUnnormWeight_def, diagSkewSum_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [mul_assoc, skewSchurSpec_star, mul_star_self_eq_norm_sq, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul]

/-- For $u \in [0, 1)$ and conjugate parameters $(t, \overline{t})$ with `HasAnalyticRadius t R₁`,
the normalizing constant $Z_{u, t, \overline{t}}$ is real and strictly positive ($\ge 1$). -/
theorem finiteTempZ_star_re_pos {u R₁ : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) {t : ParamSeq}
    (ht : HasAnalyticRadius t R₁) :
    0 < (finiteTempZ u t (fun k ↦ star (t k))).re ∧
      (finiteTempZ u t (fun k ↦ star (t k))).im = 0 := by
  have hZ : finiteTempZ u t (fun k ↦ star (t k)) =
      ((∑' lam : YoungDiagram, diagSkewSum u t lam : ℝ) : ℂ) := by
    rw [finiteTempZ_def, tsum_congr (finiteTempUnnormWeight_star_self u t), Complex.ofReal_tsum]
  have hbot : 1 ≤ diagSkewSum u t ⊥ := by
    rw [diagSkewSum_def, YoungDiagram.subdiagrams_bot, Finset.sum_singleton]
    simp [show (⊥ : YoungDiagram).card = 0 from rfl]
  have hle : diagSkewSum u t ⊥ ≤ ∑' lam : YoungDiagram, diagSkewSum u t lam :=
    (summable_diagSkewSum hu.1 hu.2 ht).le_tsum ⊥ fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hu.1 _) (sq_nonneg _)
  rw [hZ, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨by linarith, rfl⟩

/-- Conjugate parameter pairs $(t, \overline{t})$ with $u \in [0, 1)$ and `HasAnalyticRadius t R₁`
satisfy `IsNonnegFiniteTempParams`. -/
theorem isNonnegFiniteTempParams_star_self {u R₁ : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) {t : ParamSeq}
    (ht : HasAnalyticRadius t R₁) : IsNonnegFiniteTempParams u t (fun k ↦ star (t k)) := by
  obtain ⟨hZpos, hZim⟩ := finiteTempZ_star_re_pos hu ht
  refine ⟨hu, ⟨R₁, R₁, ht, hasAnalyticRadius_star ht⟩,
    fun h0 ↦ lt_irrefl (0 : ℝ) (by rwa [h0, Complex.zero_re] at hZpos), fun lam ↦ ?_⟩
  have hw : finiteTempWeight u t (fun k ↦ star (t k)) lam =
      ((((finiteTempZ u t (fun k ↦ star (t k))).re)⁻¹ * diagSkewSum u t lam : ℝ) : ℂ) := by
    conv_lhs => rw [finiteTempWeight_def, eq_ofReal_re hZim, finiteTempUnnormWeight_star_self,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  rw [hw, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_nonneg (inv_nonneg.mpr hZpos.le)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hu.1 _) (sq_nonneg _)), rfl⟩

/-- At $u = 0$, `IsNonnegSchurParams t t'` implies `IsNonnegFiniteTempParams 0 t t'`. -/
theorem isNonnegFiniteTempParams_zero {t t' : ParamSeq} (h : IsNonnegSchurParams t t') :
    IsNonnegFiniteTempParams 0 t t' := by
  obtain ⟨⟨R₁, R₂, ht, ht'⟩, hnn⟩ := h
  refine ⟨⟨le_rfl, zero_lt_one⟩, ⟨R₁, R₂, ht, ht'⟩, ?_, fun lam ↦ ?_⟩
  · rw [finiteTempZ_zero ht ht']; exact zPartFn_ne_zero t t'
  · rw [finiteTempWeight_zero ht ht']; exact hnn lam

/-- Probability mass function of the finite-temperature Schur measure $\mathbb{P}_{u,t,t'}$. -/
noncomputable def finiteTempPMF {u : ℝ} {t t' : ParamSeq} (h : IsNonnegFiniteTempParams u t t') :
    PMF YoungDiagram :=
  ⟨fun lam ↦ ENNReal.ofReal (finiteTempWeight u t t' lam).re, by
    obtain ⟨hu, ⟨R₁, R₂, ht, ht'⟩, hZ, hnn⟩ := h
    exact hasSum_ofReal_re_one (hasSum_finiteTempWeight hu ht ht' hZ) fun lam ↦ (hnn lam).1⟩

/-- Pointwise evaluation of `finiteTempPMF`. -/
@[simp, grind =]
theorem finiteTempPMF_apply {u : ℝ} {t t' : ParamSeq} (h : IsNonnegFiniteTempParams u t t')
    (lam : YoungDiagram) :
    finiteTempPMF h lam = ENNReal.ofReal (finiteTempWeight u t t' lam).re := by rfl

/-- Finite-temperature Schur probability measure $\mathbb{P}_{u,t,t'}$ on `YoungDiagram`. -/
noncomputable def finiteTempMeasure {u : ℝ} {t t' : ParamSeq}
    (h : IsNonnegFiniteTempParams u t t') : MeasureTheory.Measure YoungDiagram :=
  (finiteTempPMF h).toMeasure

/-- Definitional expansion of `finiteTempMeasure`. -/
lemma finiteTempMeasure_def {u : ℝ} {t t' : ParamSeq} (h : IsNonnegFiniteTempParams u t t') :
    finiteTempMeasure h = (finiteTempPMF h).toMeasure := by rfl

/-- `finiteTempMeasure h` is a probability measure on `YoungDiagram`. -/
instance instIsProbabilityMeasureFiniteTempMeasure {u : ℝ} {t t' : ParamSeq}
    (h : IsNonnegFiniteTempParams u t t') :
    IsProbabilityMeasure (finiteTempMeasure h) := by rw [finiteTempMeasure_def]; infer_instance

/-- Singleton probability under `finiteTempMeasure`. -/
@[simp, grind =]
theorem finiteTempMeasure_singleton {u : ℝ} {t t' : ParamSeq}
    (h : IsNonnegFiniteTempParams u t t') (lam : YoungDiagram) :
    finiteTempMeasure h {lam} = ENNReal.ofReal (finiteTempWeight u t t' lam).re := by
  rw [finiteTempMeasure_def, PMF.toMeasure_apply_singleton _ lam (MeasurableSet.singleton lam),
    finiteTempPMF_apply]

/-- At $u = 0$, `finiteTempMeasure` recovers `schurMeasure`. -/
theorem finiteTempMeasure_zero {t t' : ParamSeq} (h : IsNonnegSchurParams t t') :
    finiteTempMeasure (isNonnegFiniteTempParams_zero h) = schurMeasure h := by
  rw [finiteTempMeasure_def, schurMeasure_def]; rcases h.1 with ⟨R₁, R₂, ht, ht'⟩
  congr 1; ext lam; simp [finiteTempWeight_zero ht ht']

end Papers.arxiv_2403_18141
