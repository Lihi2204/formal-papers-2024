module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rose, "Gaussian upper heat kernel
   bounds and Faber-Krahn inequalities on graphs", arXiv:2410.11715,
   https://arxiv.org/abs/2410.11715v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2410_11715.FaberKrahnVariableDimension
public import Papers.arxiv_2410_11715.GaussianUpperBounds
public import Papers.arxiv_2410_11715.RegularityDoubling

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Global Equivalence Theorems for Normalizing, Counting, and General Measures

This module formalizes the global characterization theorems of Section 1.2 and their concluding
proofs in Section 7 of Christian Rose, *Gaussian upper heat kernel bounds and Faber-Krahn
inequalities on graphs* (`arXiv:2410.11715v1`), under standard Lean axioms. Large-scale
asymptotics, polynomial degree growth bounds, the $K_2$ finite-diameter counterexample, and the
joint $\mathbb{Z}$ realization live in `AsymptoticsAndInstances`.

## Main declarations

- **Normalizing-measure global equivalence**:
  `Papers.arxiv_2410_11715.normalizedFwdConst`,
  `Papers.arxiv_2410_11715.one_le_normalizedFwdConst`,
  `Papers.arxiv_2410_11715.faberKrahnFrom_implies_gaussian_and_doubling_normalizing`,
  `Papers.arxiv_2410_11715.gaussian_and_doubling_implies_faberKrahnFrom_normalizing`,
  `Papers.arxiv_2410_11715.faberKrahnFrom_iff_gaussian_and_doubling_normalizing`.
- **General and counting global forward and repaired converse theorems**:
  `Papers.arxiv_2410_11715.generalFwdThreshold`,
  `Papers.arxiv_2410_11715.tendsto_generalFwdThreshold_zero`,
  `Papers.arxiv_2410_11715.countingFwdThreshold`,
  `Papers.arxiv_2410_11715.countingFwdThreshold_pos`,
  `Papers.arxiv_2410_11715.tendsto_countingFwdThreshold_one`,
  `Papers.arxiv_2410_11715.generalFwdConst`,
  `Papers.arxiv_2410_11715.one_le_generalFwdConst`,
  `Papers.arxiv_2410_11715.generalFwdConst_eq_zero_of_le`,
  `Papers.arxiv_2410_11715.tendsto_generalFwdConst_zero`,
  `Papers.arxiv_2410_11715.countingFwdConst`,
  `Papers.arxiv_2410_11715.one_le_countingFwdConst`,
  `Papers.arxiv_2410_11715.tendsto_countingFwdConst_zero`,
  `Papers.arxiv_2410_11715.faberKrahnFrom_implies_gaussian_regularity_doubling_general_pos`,
  `Papers.arxiv_2410_11715.faberKrahnFrom_implies_gaussian_regularity_doubling_general`,
  `Papers.arxiv_2410_11715.faberKrahnFrom_implies_gaussian_regularity_doubling_counting`,
  `Papers.arxiv_2410_11715.convVarDim`,
  `Papers.arxiv_2410_11715.convVarConst`,
  `Papers.arxiv_2410_11715.oneHopScaleCond`,
  `Papers.arxiv_2410_11715.oneHopGrowthCond`,
  `Papers.arxiv_2410_11715.generalConvScaleA`,
  `Papers.arxiv_2410_11715.countingConvScaleA`,
  `Papers.arxiv_2410_11715.div_le_subsetMeasure_intrinsicBall_counting`,
  `Papers.arxiv_2410_11715.convVarDim_counting_of_ge`,
  `Papers.arxiv_2410_11715.convVarConst_counting_of_ge`,
  `Papers.arxiv_2410_11715.gaussian_regularity_doubling_implies_faberKrahnFrom_general`,
  `Papers.arxiv_2410_11715.gaussian_regularity_doubling_implies_faberKrahnFrom_counting`.

## Source correspondence & errata (`arXiv:2410.11715v1`, `main.tex:313–548`, `2865–2880`)

- Theorems 1.1, 1.2, and 1.3, Remark (`main.tex:331–332`), and the concluding global proofs
  (`main.tex:2865–2880`). Note that `main.tex:339–381` is wrapped in `\eat{...}` with
  `\newcommand{\eat}[1]{}` at `main.tex:113` and does not appear in the compiled text.
- **Errata**: (1) `main.tex:445–452, 539–547` omit $\mathrm{diam}_\rho(X) = \infty$ in part
  `(ii)`, refuted on $K_2$ (`Fin 2`) in `AsymptoticsAndInstances`. (2) `main.tex:432–443, 527–537`
  inherit the Section 7 crossover threshold, self-referential $A(r)$, and cylinder-domain
  discrepancies documented in `FaberKrahnVariableDimension` and `FaberKrahnCounterexamples`,
  repaired via `varScaleThreshold`, `varDimExpP`, `innerTimeCyl`, exact `C_Q ^ 13` prefactor in
  `convVarConst`, unconditional `countingConvScaleA` (proved for all infinite-diameter counting
  graphs including exponential degree growth via `div_le_subsetMeasure_intrinsicBall_counting`),
  and one-hop `(hscale)` + local time-boundedness in the general-measure converse.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2410_11715

open WeightedGraph

/-! ### Normalizing Measure Global Equivalence (`thm:normalizedmain`) -/

section NormalizingMain

variable {X : Type*}

private lemma nontrivial_of_intrinsicDiam_eq_top {ρ : X → X → ℝ}
    (hself : ∀ x : X, ρ x x = 0) (hdiam : intrinsicDiam ρ = ⊤) : Nontrivial X := by
  have hlt : ENNReal.ofReal 0 < intrinsicDiam ρ := by simp [hdiam]
  obtain ⟨u, v, huv⟩ := exists_gt_of_lt_intrinsicDiam hlt
  exact ⟨⟨u, v, fun h ↦ by rw [h, hself v] at huv; exact lt_irrefl 0 huv⟩⟩

private lemma intrinsicBall_combinatorialDist_half {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) (x : X) :
    intrinsicBall (combinatorialDist b hb) x (1 / 2) = {x} := by
  let G := supportGraph b hb
  ext y; rw [mem_intrinsicBall, Set.mem_singleton_iff]
  refine ⟨fun hle ↦ ?_, fun hy ↦ ?_⟩
  · by_contra hne
    have hge1 : 1 ≤ combinatorialDist b hb x y := by
      obtain ⟨p⟩ := hconn x y
      rw [combinatorialDist_def, SimpleGraph.weightedDist_def]
      refine le_csInf ⟨p.weight (fun _ _ ↦ 1), p, rfl⟩ fun _ ⟨q, hq⟩ ↦ hq ▸ ?_
      cases q with
      | nil => exact False.elim (hne rfl)
      | cons _ r =>
        rw [SimpleGraph.Walk.weight_cons]
        linarith [SimpleGraph.Walk.weight_nonneg (w := fun _ _ ↦ (1 : ℝ))
          (fun _ _ _ ↦ zero_le_one) r]
    linarith
  · subst hy
    rw [combinatorialDist_def, G.weightedDist_self (fun _ _ _ ↦ zero_le_one)]
    norm_num

private lemma faberKrahnFrom_mono_a {b : X → X → ℝ} {m : X → ℝ} (hm : ∀ z, 0 ≤ m z)
    {ρ : X → X → ℝ} {R₁ : ℝ} {a₀ a : X → ℝ → ℝ} {n : X → ℝ → ℝ} {B : Set X}
    (ha : ∀ x ∈ B, ∀ r, R₁ ≤ r → a₀ x r ≤ a x r)
    (hFK : FaberKrahnFrom b m ρ R₁ a n B) : FaberKrahnFrom b m ρ R₁ a₀ n B := by
  intro x hx r hr U hU hUsub
  have h1 := hFK x hx r hr U hU hUsub
  have hpow : 0 ≤ (subsetMeasure m (intrinsicBall ρ x r) / subsetMeasure m U) ^ (2 / n x r) :=
    Real.rpow_nonneg
      (div_nonneg (subsetMeasure_nonneg hm _) (subsetMeasure_nonneg hm _)) _
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (ha x hx r hr) (sq_nonneg r))
    hpow).trans h1

/-- Explicit forward constant $C_{a, n, R} \ge 1$ in the uniform normalizing-measure theorem. -/
noncomputable def normalizedFwdConst (a n R : ℝ) : ℝ :=
  let a₀ := min 1 a
  max (gaussianCleanConst 1 a₀ a₀ n n) ((2 / a₀) ^ (n ^ 2 + 7 * n + 4) * max 1 (R ^ n))

lemma normalizedFwdConst_def (a n R : ℝ) :
    normalizedFwdConst a n R =
      max (gaussianCleanConst 1 (min 1 a) (min 1 a) n n)
        ((2 / min 1 a) ^ (n ^ 2 + 7 * n + 4) * max 1 (R ^ n)) := by
  unfold normalizedFwdConst; rfl

/-- Lower bound $1 \le \mathrm{normalizedFwdConst}\, a\, n\, R$. -/
theorem one_le_normalizedFwdConst (a n R : ℝ) : 1 ≤ normalizedFwdConst a n R :=
  (one_le_gaussianCleanConst _ _ _ _ _).trans (le_max_left _ _)

/-- **Normalizing measure, forward implication**: if $m = \deg_b$, $\mathrm{diam}(X) = \infty$,
$n > 0$, $R \ge 300$, and $FK(R, a, n)$ holds in $X$ for some constant $a > 0$, then there exists a
constant $C \ge 1$ such that $G(R, C, n)$ and $V(C, n)$ hold in $X$. -/
theorem faberKrahnFrom_implies_gaussian_and_doubling_normalizing {b : X → X → ℝ}
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) (hdiam : intrinsicDiam (combinatorialDist b hb) = ⊤)
    {a n R : ℝ} (ha : 0 < a) (hn : 0 < n) (hR : 300 ≤ R)
    (hFK : FaberKrahnFrom b (weightedDegree b) (combinatorialDist b hb) R (fun _ _ ↦ a)
      (fun _ _ ↦ n) Set.univ) :
    ∃ C : ℝ, 1 ≤ C ∧
      GaussianUpperBoundFrom b (weightedDegree b) (combinatorialDist b hb) R
        (fun _ _ _ ↦ C) (fun _ _ ↦ n) Set.univ ∧
      VolumeDoublingGlobal (weightedDegree b) (combinatorialDist b hb)
        (fun _ _ _ ↦ C) (fun _ _ ↦ n) Set.univ := by
  have hnt : Nontrivial X := nontrivial_of_intrinsicDiam_eq_top
    (fun v ↦ by rw [combinatorialDist_def,
      (supportGraph b hb).weightedDist_self (fun _ _ _ ↦ zero_le_one)]) hdiam
  let a₀ : ℝ := min 1 a
  have ha₀_mem : a₀ ∈ Set.Ioc 0 1 := ⟨lt_min zero_lt_one ha, min_le_left 1 a⟩
  have hFK₀ : FaberKrahnFrom b (weightedDegree b) (combinatorialDist b hb) R (fun _ _ ↦ a₀)
      (fun _ _ ↦ n) Set.univ :=
    faberKrahnFrom_mono_a (weightedDegree_nonneg hb) (fun _ _ _ _ ↦ min_le_right 1 a) hFK
  let C := normalizedFwdConst a n R
  have hG_bd : ∀ R₂ : ℝ, 2 * R ≤ R₂ →
      GaussianUpperBound b (weightedDegree b) (combinatorialDist b hb) R R₂
        (fun _ _ _ ↦ C) (fun _ _ ↦ n) Set.univ := by
    intro R₂ hR₂
    have hgb := gaussianUpperBound_normalizing_of_faberKrahn hb hfin hconn ha₀_mem hn hR hR₂
      ((faberKrahnFrom_iff_forall_ge _ _ _ _ _ _ _).mp hFK₀ R₂ (by linarith))
    intro x hx y hy t ht hRt
    refine (hgb x hx y hy t ht hRt).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (Real.exp_nonneg _)
    exact le_max_left _ _
  have hVD_bd : ∀ R₂ : ℝ, R ≤ R₂ →
      VolumeDoublingUpTo (weightedDegree b) (combinatorialDist b hb) R₂
        (fun _ _ _ ↦ C) (fun _ _ ↦ n) Set.univ := by
    intro R₂ hR₂ x _ r s hr hrs hsR₂
    have hfk_x : FaberKrahn b (weightedDegree b) (combinatorialDist b hb) R R₂ (fun _ _ ↦ a₀)
        (fun _ _ ↦ n) {x} := by
      intro z _ u hu U hU hUsub; exact hFK₀ z trivial u hu.1 U hU hUsub
    have hvd := volumeDoublingUpTo_normalizing_of_faberKrahn hb hfin hconn x hn ha₀_mem
      (by linarith) hR₂ hfk_x x (Set.mem_singleton x) r s hr hrs hsR₂
    refine hvd.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (div_pos (hr.trans_le hrs)
      hr).le _))
    exact le_max_right _ _
  exact ⟨C, one_le_normalizedFwdConst a n R,
    gaussianUpperBoundFrom_of_forall_ge hG_bd,
    volumeDoublingGlobal_of_forall_ge hVD_bd⟩

/-- **Normalizing measure, converse implication**: if $m = \deg_b$, $\mathrm{diam}(X) = \infty$,
$n > 0$, $R \ge 300$, and $G(R, C, n)$ and $V(C, n)$ hold in $X$ for some constant $C > 0$, then
there exists a constant $a' > 0$ such that $FK(R, a', n)$ holds in $X$. -/
theorem gaussian_and_doubling_implies_faberKrahnFrom_normalizing {b : X → X → ℝ}
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) (hdiam : intrinsicDiam (combinatorialDist b hb) = ⊤)
    {C n R : ℝ} (hC : 0 < C) (hn : 0 < n) (hR : 300 ≤ R)
    (hG : GaussianUpperBoundFrom b (weightedDegree b) (combinatorialDist b hb) R
      (fun _ _ _ ↦ C) (fun _ _ ↦ n) Set.univ)
    (hVD : VolumeDoublingGlobal (weightedDegree b) (combinatorialDist b hb)
      (fun _ _ _ ↦ C) (fun _ _ ↦ n) Set.univ) :
    ∃ a' > 0, FaberKrahnFrom b (weightedDegree b) (combinatorialDist b hb) R
      (fun _ _ ↦ a') (fun _ _ ↦ n) Set.univ := by
  have hnt : Nontrivial X := nontrivial_of_intrinsicDiam_eq_top
    (fun v ↦ by rw [combinatorialDist_def,
      (supportGraph b hb).weightedDist_self (fun _ _ _ ↦ zero_le_one)]) hdiam
  have hIp := isIntrinsicPathMetric_normalizing hb hfin hconn
  let R₁ := R / 8
  have hR₁_pos : 0 < R₁ := by dsimp only [R₁]; linarith
  have h2R_ge_1 : 1 ≤ 2 * R := by linarith
  have h2Rn_ge_1 : 1 ≤ (2 * R) ^ n := Real.one_le_rpow h2R_ge_1 hn.le
  let α : ℝ := max 1 (C * (2 * R) ^ n)
  have hα_ge : 1 ≤ α := le_max_left 1 _
  have hC_le_α : C ≤ α :=
    (le_mul_of_one_le_right hC.le h2Rn_ge_1).trans (le_max_right 1 _)
  let γ := normalizingGamma n α R₁
  let A := choiceScaleA n γ α 1 1
  let a' := (1 / (γ * α ^ 11 * Real.log A)) ^ (2 / n) * (1 / A ^ 2)
  have hγ_ge : 1 ≤ γ := by
    dsimp only [γ]; rw [normalizingGamma_def]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two (by linarith))
        (one_le_pow₀ hα_ge)) (le_max_left 1 _)
  have ha'_pos : 0 < a' := by
    obtain ⟨h8A, _, _, _, _⟩ :=
      choiceScaleA_estimates hn hγ_ge hα_ge le_rfl le_rfl le_rfl
    have hlogA : 0 < Real.log A := Real.log_pos (by linarith)
    dsimp only [a']; positivity
  refine ⟨a', ha'_pos, fun o _ r hr U hU hUsub ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  have hR_le_r : R ≤ r := hr
  have hr_pos : 0 < r := hR_pos.trans_le hR_le_r
  have hOD : OnDiagonalBound b (weightedDegree b) (combinatorialDist b hb) R₁ (2 * A * r)
      (fun _ _ ↦ α) (intrinsicBall (combinatorialDist b hb) o (A * r)) := by
    intro x _ t ht htIcc
    by_cases hRt : R ^ 2 ≤ t
    · have hspec := hG x trivial x trivial t ht hRt
      dsimp only at hspec
      rw [hIp.isPseudometric.self x, zero_mul, zero_div, Real.arsinh_zero, zero_pow two_ne_zero,
        mul_zero, max_eq_left zero_le_one, Real.one_rpow, zeta_zero_dist _ ht.le, neg_zero,
        Real.exp_zero, mul_one, Real.sqrt_mul_self (subsetMeasure_nonneg hIp.hm.nonneg _),
        mul_one_div] at hspec
      exact hspec.trans (div_le_div_of_nonneg_right hC_le_α (subsetMeasure_nonneg hIp.hm.nonneg _))
    · push Not at hRt
      have hst_le_R : Real.sqrt t ≤ R :=
        (Real.sqrt_le_sqrt hRt.le).trans_eq (Real.sqrt_sq hR_pos.le)
      have hp_le := minimalHeatKernel_diag_le_inv hb hIp.hm ht.le x
      have hm_ball_R : subsetMeasure (weightedDegree b)
          (intrinsicBall (combinatorialDist b hb) x (Real.sqrt t)) ≤
          α * weightedDegree b x := by
        have hm_sub : subsetMeasure (weightedDegree b)
            (intrinsicBall (combinatorialDist b hb) x (Real.sqrt t)) ≤
            subsetMeasure (weightedDegree b) (intrinsicBall (combinatorialDist b hb) x R) :=
          subsetMeasure_mono_of_finite hIp.hm.nonneg (hIp.hballs x R)
            (intrinsicBall_mono hst_le_R)
        have hvd := hVD x trivial (1 / 2) R (by norm_num) (by linarith)
        rw [intrinsicBall_combinatorialDist_half hb hconn x, subsetMeasure_singleton,
          show R / (1 / 2) = 2 * R by ring,
          div_le_iff₀ (hIp.hm x)] at hvd
        exact hm_sub.trans (hvd.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _)
          (hIp.hm x).le))
      have hmB_pos := subsetMeasure_intrinsicBall_pos hIp x (Real.sqrt_nonneg t)
      calc minimalHeatKernel b (weightedDegree b) t x x
          ≤ (weightedDegree b x)⁻¹ := hp_le
        _ ≤ α / subsetMeasure (weightedDegree b)
              (intrinsicBall (combinatorialDist b hb) x (Real.sqrt t)) := by
            rw [inv_eq_one_div, div_le_div_iff₀ (hIp.hm x) hmB_pos, one_mul]
            exact hm_ball_R
  have hVD_loc : VolumeDoublingUpTo (weightedDegree b) (combinatorialDist b hb) (2 * A * r)
      (fun _ _ _ ↦ α) (fun _ _ ↦ n) (intrinsicBall (combinatorialDist b hb) o (A * r)) :=
    fun x _ s R' hs hR' _ ↦ (hVD x trivial s R' hs hR').trans
      (mul_le_mul_of_nonneg_right hC_le_α
        (Real.rpow_nonneg (div_pos (hs.trans_le hR') hs).le _))
  have hfk := faberKrahn_normalizing_of_onDiagonal_volumeDoubling hb hfin hconn o
    (by dsimp only [R₁]; linarith) (by dsimp only [R₁]; linarith) hn hα_ge
    (by simp [hdiam]) hOD hVD_loc
  exact hfk o (Set.mem_singleton o) r ⟨le_rfl, le_rfl⟩ U hU hUsub

/-- **Uniform global characterization for the normalizing measure** (`thm:normalizedmain`):
when $m = \deg_b$, $\mathrm{diam}(X) = \infty$, $n > 0$, and $R \ge 300$, the relative
Faber-Krahn inequality $FK(R, a, n)$ holds for some $a > 0$ if and only if Gaussian upper heat
kernel bounds $G(R, C, n)$ and global volume doubling $V(C, n)$ hold for some $C \ge 1$. -/
theorem faberKrahnFrom_iff_gaussian_and_doubling_normalizing {b : X → X → ℝ}
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) (hdiam : intrinsicDiam (combinatorialDist b hb) = ⊤)
    {n R : ℝ} (hn : 0 < n) (hR : 300 ≤ R) :
    (∃ a > 0, FaberKrahnFrom b (weightedDegree b) (combinatorialDist b hb) R (fun _ _ ↦ a)
        (fun _ _ ↦ n) Set.univ) ↔
      (∃ C ≥ 1,
        GaussianUpperBoundFrom b (weightedDegree b) (combinatorialDist b hb) R
          (fun _ _ _ ↦ C) (fun _ _ ↦ n) Set.univ ∧
        VolumeDoublingGlobal (weightedDegree b) (combinatorialDist b hb)
          (fun _ _ _ ↦ C) (fun _ _ ↦ n) Set.univ) :=
  ⟨fun ⟨_, ha, hFK⟩ ↦
      faberKrahnFrom_implies_gaussian_and_doubling_normalizing hb hfin hconn hdiam ha hn hR hFK,
    fun ⟨_, hC, hG, hVD⟩ ↦
      gaussian_and_doubling_implies_faberKrahnFrom_normalizing hb hfin hconn hdiam
        (zero_lt_one.trans_le hC) hn hR hG hVD⟩

end NormalizingMain

/-! ### General and Counting Global Theorems (`thm:generalmainglobal`, `thm:countingmainglobal`) -/

section GeneralAndCountingMain

variable {X : Type*}

/-- Radius threshold $R_0(S) = 288 S$ for the general-measure global forward implication
($R_0(S) \to 0$ as $S \to 0$). -/
def generalFwdThreshold (S : ℝ) : ℝ := 288 * S

lemma generalFwdThreshold_def (S : ℝ) : generalFwdThreshold S = 288 * S := by
  unfold generalFwdThreshold; rfl

/-- Stabilization $R_0(S) \to 0$ as $S \to 0$. -/
theorem tendsto_generalFwdThreshold_zero :
    Filter.Tendsto generalFwdThreshold (nhds 0) (nhds 0) := by
  rw [funext generalFwdThreshold_def]
  simpa [mul_zero] using (Filter.tendsto_id.const_mul (288 : ℝ) :
    Filter.Tendsto (fun S : ℝ ↦ 288 * S) (nhds 0) (nhds (288 * 0)))

/-- Radius threshold $R_0(S) = 288 S + 1$ for the counting-measure global theorem
($R_0(S) \to 1 > 0$ as $S \to 0$). -/
def countingFwdThreshold (S : ℝ) : ℝ := 288 * S + 1

lemma countingFwdThreshold_def (S : ℝ) : countingFwdThreshold S = 288 * S + 1 := by
  unfold countingFwdThreshold; rfl

/-- Positivity $0 < \mathrm{countingFwdThreshold}\, S$ for all $S \ge 0$. -/
theorem countingFwdThreshold_pos {S : ℝ} (hS : 0 ≤ S) : 0 < countingFwdThreshold S := by
  rw [countingFwdThreshold_def]; linarith

/-- Stabilization $R_0(S) \to 1 > 0$ as $S \to 0$. -/
theorem tendsto_countingFwdThreshold_one :
    Filter.Tendsto countingFwdThreshold (nhds 0) (nhds 1) := by
  rw [funext countingFwdThreshold_def]
  simpa [mul_zero, zero_add] using ((Filter.tendsto_id.const_mul (288 : ℝ)).add_const 1 :
    Filter.Tendsto (fun S : ℝ ↦ 288 * S + 1) (nhds 0) (nhds (288 * 0 + 1)))

/-- Explicit scale-and-vertex function $C_{a, n, S}(x, s) \ge 1$ in the general-measure forward
implication (`thm:generalmainglobal`(i), `main.tex:542`). -/
noncomputable def generalFwdConst {X : Type*} (S R : ℝ) (a n : X → ℝ → ℝ)
    (x : X) (s : ℝ) : ℝ :=
  let a₀ := fun t ↦ min 1 (a x t)
  max (gaussianCleanConst S (a₀ s) (a₀ s) (n x s) (n x s))
    (max (localRegConst (a₀ s) (n x s))
      (fullDoublingConst R (fun t ↦ asympDoublingConst S (a₀ t) (n x t))
        (fun t ↦ localRegConst (a₀ t) (n x t)) s))

lemma generalFwdConst_def (S R : ℝ) (a n : X → ℝ → ℝ) (x : X) (s : ℝ) :
    generalFwdConst S R a n x s =
      max (gaussianCleanConst S (min 1 (a x s)) (min 1 (a x s)) (n x s) (n x s))
        (max (localRegConst (min 1 (a x s)) (n x s))
          (fullDoublingConst R (fun t ↦ asympDoublingConst S (min 1 (a x t)) (n x t))
            (fun t ↦ localRegConst (min 1 (a x t)) (n x t)) s)) := by
  unfold generalFwdConst; rfl

/-- Lower bound $1 \le \mathrm{generalFwdConst}\, S\, R\, a\, n\, x\, s$. -/
theorem one_le_generalFwdConst (S R : ℝ) (a n : X → ℝ → ℝ) (x : X) (s : ℝ) :
    1 ≤ generalFwdConst S R a n x s :=
  (one_le_gaussianCleanConst _ _ _ _ _).trans (le_max_left _ _)

/-- Exact small-jump stabilization of `generalFwdConst` to its $S = 0$ value on $[0, 1 / 288]$. -/
theorem generalFwdConst_eq_zero_of_le (R : ℝ) (a n : X → ℝ → ℝ) {x : X} {s : ℝ}
    (hn : 0 ≤ n x s) {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1 / 288) :
    generalFwdConst S R a n x s = generalFwdConst 0 R a n x s := by
  have hasymp : ∀ t, asympDoublingConst S (min 1 (a x t)) (n x t) =
      asympDoublingConst 0 (min 1 (a x t)) (n x t) := fun t ↦ by
    rw [asympDoublingConst_def, asympDoublingConst_def,
      max_eq_left (hS1.trans (by norm_num)), max_eq_left zero_le_one]
  simp_rw [generalFwdConst_def, gaussianCleanConst_eq_zero_of_le hS0 hS1 _ _ hn hn,
    fullDoublingConst_def, hasymp]

/-- Right-sided convergence $\lim_{S \to 0^+} \mathrm{generalFwdConst}\, S\, R\, a\, n\, x\, s =
\mathrm{generalFwdConst}\, 0\, R\, a\, n\, x\, s$. -/
theorem tendsto_generalFwdConst_zero (R : ℝ) (a n : X → ℝ → ℝ) {x : X} {s : ℝ}
    (hn : 0 ≤ n x s) :
    Filter.Tendsto (fun S ↦ generalFwdConst S R a n x s) (nhdsWithin 0 (Set.Ici 0))
      (nhds (generalFwdConst 0 R a n x s)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 288)),
    self_mem_nhdsWithin] with S hS1 hS0
  exact (generalFwdConst_eq_zero_of_le R a n hn hS0 hS1.le).symm

/-- Explicit constant $C_{a, n, S} \ge 1$ in the counting-measure forward implication. -/
noncomputable def countingFwdConst (S a n : ℝ) : ℝ :=
  let a₀ := min 1 a
  max (gaussianCleanConst S a₀ a₀ n n)
    (max (asympDoublingConst S a₀ n)
      (max (localRegConst a₀ n) (asympDoublingConst S a₀ n * localRegConst a₀ n)))

lemma countingFwdConst_def (S a n : ℝ) :
    countingFwdConst S a n =
      max (gaussianCleanConst S (min 1 a) (min 1 a) n n)
        (max (asympDoublingConst S (min 1 a) n)
          (max (localRegConst (min 1 a) n)
            (asympDoublingConst S (min 1 a) n * localRegConst (min 1 a) n))) := by
  unfold countingFwdConst; rfl

/-- Lower bound $1 \le \mathrm{countingFwdConst}\, S\, a\, n$. -/
theorem one_le_countingFwdConst (S a n : ℝ) : 1 ≤ countingFwdConst S a n :=
  (one_le_gaussianCleanConst _ _ _ _ _).trans (le_max_left _ _)

/-- Right-sided convergence $\lim_{S \to 0^+} \mathrm{countingFwdConst}\, S\, a\, n =
\mathrm{countingFwdConst}\, 0\, a\, n$. -/
theorem tendsto_countingFwdConst_zero (a : ℝ) {n : ℝ} (hn : 0 ≤ n) :
    Filter.Tendsto (fun S ↦ countingFwdConst S a n) (nhdsWithin 0 (Set.Ici 0))
      (nhds (countingFwdConst 0 a n)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 288)),
    self_mem_nhdsWithin] with S hS1 hS0
  have hasymp : asympDoublingConst S (min 1 a) n = asympDoublingConst 0 (min 1 a) n := by
    rw [asympDoublingConst_def, asympDoublingConst_def,
      max_eq_left (hS1.le.trans (by norm_num)), max_eq_left zero_le_one]
  rw [countingFwdConst_def, countingFwdConst_def,
    gaussianCleanConst_eq_zero_of_le hS0 hS1.le _ _ hn hn, hasymp]

private lemma gaussianCleanConst_le_max_diag {S ax ay : ℝ} (nx ny : ℝ) (hax : 0 < ax)
    (hay : 0 < ay) :
    gaussianCleanConst S ax ay nx ny ≤
      max (gaussianCleanConst S ax ax nx nx) (gaussianCleanConst S ay ay ny ny) := by
  let gx : ℝ := (2 : ℝ) ^ (nx / 2 + 1) * upperBoundGammaConst nx S / ax ^ (nx / 4)
  let gy : ℝ := (2 : ℝ) ^ (ny / 2 + 1) * upperBoundGammaConst ny S / ay ^ (ny / 4)
  have hgx_nn : 0 ≤ gx := div_nonneg (mul_nonneg (Real.rpow_pos_of_pos two_pos _).le
    (upperBoundGammaConst_pos nx S).le) (Real.rpow_pos_of_pos hax _).le
  have hgy_nn : 0 ≤ gy := div_nonneg (mul_nonneg (Real.rpow_pos_of_pos two_pos _).le
    (upperBoundGammaConst_pos ny S).le) (Real.rpow_pos_of_pos hay _).le
  have hax4 : ax ^ (nx / 4) ≠ 0 := (Real.rpow_pos_of_pos hax _).ne'
  have hay4 : ay ^ (ny / 4) ≠ 0 := (Real.rpow_pos_of_pos hay _).ne'
  have heq_xy : gaussianCleanConst S ax ay nx ny = max 1 (gx * gy) := by
    rw [gaussianCleanConst_def]; congr 1; dsimp only [gx, gy]; field_simp [hax4, hay4]
  have heq_xx : gaussianCleanConst S ax ax nx nx = max 1 (gx * gx) := by
    rw [gaussianCleanConst_def]; congr 1; dsimp only [gx]; field_simp [hax4]
  have heq_yy : gaussianCleanConst S ay ay ny ny = max 1 (gy * gy) := by
    rw [gaussianCleanConst_def]; congr 1; dsimp only [gy]; field_simp [hay4]
  rw [heq_xy, heq_xx, heq_yy]
  rcases le_total gx gy with h | h
  · exact (max_le_max_left 1 (mul_le_mul_of_nonneg_right h hgy_nn)).trans (le_max_right _ _)
  · exact (max_le_max_left 1 (mul_le_mul_of_nonneg_left h hgx_nn)).trans (le_max_left _ _)

/-- General forward implication `(FK) ⇒ (G) & (L) & (V)` for vertex-and-scale functions
$a, n : X \times (0, \infty) \to (0, \infty)$: valid for all $R \ge 288 S$ with $R > 0$. -/
theorem faberKrahnFrom_implies_gaussian_regularity_doubling_general_pos {b : X → X → ℝ}
    {m : X → ℝ} {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) {R : ℝ} (hRpos : 0 < R)
    (hRS : generalFwdThreshold (jumpSize b ρ) ≤ R) {a n : X → ℝ → ℝ}
    (ha : ∀ x s, 0 < s → 0 < a x s) (hn : ∀ x s, 0 < s → 0 < n x s)
    (hFK : FaberKrahnFrom b m ρ R a n Set.univ) :
    let S := jumpSize b ρ
    let C := generalFwdConst S R a n
    (∀ x s, 1 ≤ C x s) ∧
      GaussianUpperBoundFrom b m ρ R
        (fun x y s ↦ max (C x s) (C y s) * psiTerm b m ρ S n x y s) n Set.univ ∧
      LocalRegularityFrom m ρ R
        (fun x s ↦ C x s * nuTerm b m x (n x s)) n Set.univ ∧
      VolumeDoublingGlobal m ρ
        (fun x r R' ↦ C x R' * phiFull b m S R n x r R') n Set.univ := by
  intro S C
  let a₀ : X → ℝ → ℝ := fun x s ↦ min 1 (a x s)
  have ha₀_mem : ∀ x s, 0 < s → a₀ x s ∈ Set.Ioc 0 1 := fun x s hs ↦
    ⟨lt_min zero_lt_one (ha x s hs), min_le_left 1 (a x s)⟩
  have hFK₀ : FaberKrahnFrom b m ρ R a₀ n Set.univ :=
    faberKrahnFrom_mono_a hG.hm.nonneg (fun x _ s _ ↦ min_le_right 1 _) hFK
  refine ⟨one_le_generalFwdConst S R a n,
    gaussianUpperBoundFrom_of_forall_ge (R₀ := 2 * R) fun R₂ hR₂ ↦ ?_, ?_,
    volumeDoublingGlobal_of_forall_ge (R₀ := R) fun R₂ hR₂ x _ r R' hr hrR' hR'R₂ ↦ ?_⟩
  · have hgb := gaussianUpperBound_of_faberKrahn_pos hG hRpos hRS hR₂
      (fun z _ s hs ↦ ha₀_mem z s (hRpos.trans_le hs.1))
      (fun z _ s hs ↦ hn z s (hRpos.trans_le hs.1))
      ((faberKrahnFrom_iff_forall_ge _ _ _ _ _ _ _).mp hFK₀ R₂ (by linarith))
    intro x hx y hy t ht hRt
    have hspec := hgb x hx y hy t ht hRt
    let s := min (Real.sqrt t) R₂
    have hs_pos : 0 < s :=
      lt_min (Real.sqrt_pos.mpr ht) (hRpos.trans_le (by linarith only [hRpos, hR₂]))
    have hdiag := gaussianCleanConst_le_max_diag (S := S) (n x s) (n y s)
      (ha₀_mem x s hs_pos).1 (ha₀_mem y s hs_pos).1
    have hle : gaussianCleanConst S (a₀ x s) (a₀ y s) (n x s) (n y s) ≤
        max (C x s) (C y s) := hdiag.trans (max_le_max (le_max_left _ _) (le_max_left _ _))
    exact hspec.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle (psiTerm_pos _ _ _ _ _ _ _ _).le)
      (by positivity)) (Real.exp_nonneg _))
  · intro x _ s hs
    have hfk_x : FaberKrahn b m ρ R s a₀ n {x} := fun z _ u hu U ↦ hFK₀ z trivial u hu.1 U
    have hlr := localRegularity_of_faberKrahn_pos hG x hRpos (fun u hu ↦ (ha₀_mem x u
      (hRpos.trans_le hu.1)).1) (fun u hu ↦ hn x u (hRpos.trans_le hu.1)) hfk_x
      x (Set.mem_singleton x) s ⟨hs, le_rfl⟩
    refine hlr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (nuTerm_pos _ _ _ _).le)
      (Real.rpow_pos_of_pos (hRpos.trans_le hs) _).le)
  · have hfk_x : FaberKrahn b m ρ R R₂ a₀ n {x} := fun z _ u hu U ↦ hFK₀ z trivial u hu.1 U
    have hvd := volumeDoublingUpTo_of_faberKrahn_pos hG x hRpos hR₂
      (fun u hu ↦ ha₀_mem x u (hRpos.trans_le hu.1)) (fun u hu ↦ hn x u hu.1) hfk_x
      x (Set.mem_singleton x) r R' hr hrR' hR'R₂
    refine hvd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) ?_)
      (Real.rpow_nonneg (div_pos (hr.trans_le hrR') hr).le _))
    rw [phiFull_def]; split_ifs
    · exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos (nuTerm_pos _ _ _ _) _).le
        (Real.rpow_nonneg hRpos.le _)) (nuTerm_pos _ _ _ _).le
    · exact (phiLarge_pos _ _ _ _ _ _ _).le

/-- **General-measure forward implication** (`thm:generalmainglobal`(i), `main.tex:542`): on a
nontrivial graph with `IsIntrinsicPathMetric`, for $R \ge R_0(S) = 288 S > 0$, $FK(R, a, n)$ for
general functions $a, n : X \times (0, \infty) \to (0, \infty)$ yields a single function
$C \ge 1$ (stabilizing at $S = 0$) satisfying $G(R, (C_x \vee C_y) \Psi, n)$, $L(R, C \nu, n)$,
and $V(C \Phi, n)$. -/
theorem faberKrahnFrom_implies_gaussian_regularity_doubling_general [Nontrivial X]
    {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) {R : ℝ}
    (hRS : generalFwdThreshold (jumpSize b ρ) ≤ R) {a n : X → ℝ → ℝ}
    (ha : ∀ x s, 0 < s → 0 < a x s) (hn : ∀ x s, 0 < s → 0 < n x s)
    (hFK : FaberKrahnFrom b m ρ R a n Set.univ) :
    let S := jumpSize b ρ
    let C := generalFwdConst S R a n
    0 < generalFwdThreshold S ∧
      (∀ x s, 1 ≤ C x s) ∧
      GaussianUpperBoundFrom b m ρ R
        (fun x y s ↦ max (C x s) (C y s) * psiTerm b m ρ S n x y s) n Set.univ ∧
      LocalRegularityFrom m ρ R
        (fun x s ↦ C x s * nuTerm b m x (n x s)) n Set.univ ∧
      VolumeDoublingGlobal m ρ
        (fun x r R' ↦ C x R' * phiFull b m S R n x r R') n Set.univ := by
  have hth_pos : 0 < generalFwdThreshold (jumpSize b ρ) :=
    mul_pos (by norm_num) (jumpSize_pos_of_nontrivial hG)
  exact ⟨hth_pos, faberKrahnFrom_implies_gaussian_regularity_doubling_general_pos hG
    (hth_pos.trans_le hRS) hRS ha hn hFK⟩

/-- **Counting-measure forward implication** (`thm:countingmainglobal`(i)): when $m = 1$ and
$R \ge R_0(S) = 288 S + 1 > 0$, $FK(R, a, n)$ for constants $a, n > 0$ yields a constant
$C = C_{a, n, S} \ge 1$ satisfying $G(R, C \Psi, n)$, $L(R, C \nu, n)$, and $V(C \Phi, n)$. -/
theorem faberKrahnFrom_implies_gaussian_regularity_doubling_counting {b : X → X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b (fun _ ↦ 1) ρ) {R a n : ℝ}
    (hRS : countingFwdThreshold (jumpSize b ρ) ≤ R) (ha : 0 < a) (hn : 0 < n)
    (hFK : FaberKrahnFrom b (fun _ ↦ 1) ρ R (fun _ _ ↦ a) (fun _ _ ↦ n) Set.univ) :
    let S := jumpSize b ρ
    let C := countingFwdConst S a n
    1 ≤ C ∧
      GaussianUpperBoundFrom b (fun _ ↦ 1) ρ R
        (fun x y s ↦ C * psiTerm b (fun _ ↦ 1) ρ S (fun _ _ ↦ n) x y s) (fun _ _ ↦ n) Set.univ ∧
      LocalRegularityFrom (fun _ ↦ 1) ρ R
        (fun x _ ↦ C * nuTerm b (fun _ ↦ 1) x n) (fun _ _ ↦ n) Set.univ ∧
      VolumeDoublingGlobal (fun _ ↦ 1) ρ
        (fun x r R' ↦ C * phiFull b (fun _ ↦ 1) S R (fun _ _ ↦ n) x r R') (fun _ _ ↦ n)
        Set.univ := by
  have hS_nn : 0 ≤ jumpSize b ρ := jumpSize_nonneg b ρ
  have hRpos : 0 < R := (countingFwdThreshold_pos hS_nn).trans_le hRS
  obtain ⟨_, hGB, hLR, hVD⟩ := faberKrahnFrom_implies_gaussian_regularity_doubling_general_pos hG
    hRpos (by linarith [countingFwdThreshold_def (jumpSize b ρ),
      generalFwdThreshold_def (jumpSize b ρ)]) (fun _ _ _ ↦ ha) (fun _ _ _ ↦ hn) hFK
  have hle : ∀ (z : X) (s : ℝ),
      generalFwdConst (jumpSize b ρ) R (fun _ _ ↦ a) (fun _ _ ↦ n) z s ≤
        countingFwdConst (jumpSize b ρ) a n := fun z s ↦ by
    rw [generalFwdConst_def, countingFwdConst_def]
    refine max_le (le_max_left _ _) (max_le ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))) ?_)
    rw [fullDoublingConst_def]; split_ifs
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact max_le ((le_max_left _ _).trans (le_max_right _ _))
        (max_le ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  refine ⟨one_le_countingFwdConst _ _ _, ?_, ?_, ?_⟩
  · intro x hx y hy t ht hRt
    have hmax_le : max (generalFwdConst (jumpSize b ρ) R (fun _ _ ↦ a) (fun _ _ ↦ n) x
          (Real.sqrt t))
        (generalFwdConst (jumpSize b ρ) R (fun _ _ ↦ a) (fun _ _ ↦ n) y (Real.sqrt t)) ≤
        countingFwdConst (jumpSize b ρ) a n :=
      max_le (hle x (Real.sqrt t)) (hle y (Real.sqrt t))
    exact (hGB x hx y hy t ht hRt).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmax_le (psiTerm_pos _ _ _ _ _ _ _ _).le)
      (by positivity)) (Real.exp_nonneg _))
  · intro x hx s hs
    exact (hLR x hx s hs).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hle x s)
      (nuTerm_pos _ _ _ _).le) (Real.rpow_pos_of_pos (hRpos.trans_le hs) _).le)
  · intro x hx r R' hr hrR'
    refine (hVD x hx r R' hr hrR').trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hle x R') ?_) (Real.rpow_nonneg (div_pos (hr.trans_le hrR') hr).le _))
    rw [phiFull_def]; split_ifs
    · exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos (nuTerm_pos _ _ _ _) _).le
        (Real.rpow_nonneg hRpos.le _)) (nuTerm_pos _ _ _ _).le
    · exact (phiLarge_pos _ _ _ _ _ _ _).le

/-- Variable dimension function $n'_o(r)$ of the repaired one-hop global converse theorems. -/
noncomputable def convVarDim {X : Type*} (b : X → X → ℝ) (m : X → ℝ) (ρ : X → X → ℝ)
    (R : ℝ) (A : X → ℝ → ℝ) (n : X → ℝ → ℝ) (o : X) (r : ℝ) : ℝ :=
  let p := varDimExpP ρ n o r
  let r' := innerScale R p r
  let ι := iotaScale R p r
  let Q_in := innerTimeCyl ρ o r (r' / 8) (2 * A o r * r)
  let n_Q := setSup (fun q : X × ℝ ↦ n q.1 q.2) Q_in
  let φ_r := max 1 (setSup (normWeightedDegree b m) (intrinsicBall ρ o r))
  max n_Q (Real.log ((max 1 ((2 * A o r * r) ^ 2) * φ_r) ^ (n_Q * ι)))

lemma convVarDim_def {X : Type*} (b : X → X → ℝ) (m : X → ℝ) (ρ : X → X → ℝ)
    (R : ℝ) (A : X → ℝ → ℝ) (n : X → ℝ → ℝ) (o : X) (r : ℝ) :
    convVarDim b m ρ R A n o r =
      max (setSup (fun q : X × ℝ ↦ n q.1 q.2)
            (innerTimeCyl ρ o r (innerScale R (varDimExpP ρ n o r) r / 8) (2 * A o r * r)))
        (Real.log ((max 1 ((2 * A o r * r) ^ 2) *
            max 1 (setSup (normWeightedDegree b m) (intrinsicBall ρ o r))) ^
          (setSup (fun q : X × ℝ ↦ n q.1 q.2)
              (innerTimeCyl ρ o r (innerScale R (varDimExpP ρ n o r) r / 8) (2 * A o r * r)) *
            iotaScale R (varDimExpP ρ n o r) r))) := by
  unfold convVarDim; rfl

/-- Faber-Krahn prefactor $a'_o(r)$ of the repaired one-hop global converse theorems, matching
$2^{18 n_Q} C_Q^{13}$ (`main.tex:2779, 442`). -/
noncomputable def convVarConst {X : Type*} (ρ : X → X → ℝ) (R : ℝ) (A C n : X → ℝ → ℝ)
    (o : X) (r : ℝ) : ℝ :=
  let p := varDimExpP ρ n o r
  let r' := innerScale R p r
  let Q_in := innerTimeCyl ρ o r (r' / 8) (2 * A o r * r)
  let n_Q := setSup (fun q : X × ℝ ↦ n q.1 q.2) Q_in
  let C_Q := max 1 (setSup (fun q : X × ℝ ↦ C q.1 q.2) Q_in)
  (1 / ((2 : ℝ) ^ (18 * n_Q) * C_Q ^ 13 * Real.log (A o r))) ^ (2 / n_Q) * (1 / (A o r) ^ 2)

lemma convVarConst_def {X : Type*} (ρ : X → X → ℝ) (R : ℝ) (A C n : X → ℝ → ℝ)
    (o : X) (r : ℝ) :
    convVarConst ρ R A C n o r =
      (1 / ((2 : ℝ) ^ (18 * setSup (fun q : X × ℝ ↦ n q.1 q.2)
            (innerTimeCyl ρ o r (innerScale R (varDimExpP ρ n o r) r / 8) (2 * A o r * r))) *
          max 1 (setSup (fun q : X × ℝ ↦ C q.1 q.2)
            (innerTimeCyl ρ o r (innerScale R (varDimExpP ρ n o r) r / 8) (2 * A o r * r))) ^ 13 *
          Real.log (A o r))) ^
        (2 / setSup (fun q : X × ℝ ↦ n q.1 q.2)
          (innerTimeCyl ρ o r (innerScale R (varDimExpP ρ n o r) r / 8) (2 * A o r * r))) *
        (1 / (A o r) ^ 2) := by
  unfold convVarConst; rfl

/-- One-hop scale threshold predicate $\exp(2^{n_Q + 2} e C_Q^2 \Phi_r^2) \le A$ evaluated
spatially on the inner ball $B_o(r)$ only. -/
def oneHopScaleCond {X : Type*} (b : X → X → ℝ) (m : X → ℝ) (ρ : X → X → ℝ) (R : ℝ)
    (C n : X → ℝ → ℝ) (o : X) (r A : ℝ) : Prop :=
  let S := jumpSize b ρ
  let p := varDimExpP ρ n o r
  let r' := innerScale R p r
  let Q_in := innerTimeCyl ρ o r (r' / 8) (2 * A * r)
  let n_Q := setSup (fun q : X × ℝ ↦ n q.1 q.2) Q_in
  let C_Q := max 1 (setSup (fun q : X × ℝ ↦ C q.1 q.2) Q_in)
  let φ_r := max 1 (setSup (normWeightedDegree b m) (intrinsicBall ρ o r))
  let Φ_r := φ_r ^ ((n_Q / 2) * theta S n_Q (r' / 16))
  Real.exp ((2 : ℝ) ^ (n_Q + 2) * Real.exp 1 * C_Q ^ 2 * Φ_r ^ 2) ≤ A

lemma oneHopScaleCond_def {X : Type*} (b : X → X → ℝ) (m : X → ℝ) (ρ : X → X → ℝ) (R : ℝ)
    (C n : X → ℝ → ℝ) (o : X) (r A : ℝ) :
    oneHopScaleCond b m ρ R C n o r A ↔
      Real.exp ((2 : ℝ) ^ (setSup (fun q : X × ℝ ↦ n q.1 q.2)
          (innerTimeCyl ρ o r (innerScale R (varDimExpP ρ n o r) r / 8) (2 * A * r)) + 2) *
        Real.exp 1 *
        max 1 (setSup (fun q : X × ℝ ↦ C q.1 q.2)
          (innerTimeCyl ρ o r (innerScale R (varDimExpP ρ n o r) r / 8) (2 * A * r))) ^ 2 *
        (max 1 (setSup (normWeightedDegree b m) (intrinsicBall ρ o r)) ^
          ((setSup (fun q : X × ℝ ↦ n q.1 q.2)
              (innerTimeCyl ρ o r (innerScale R (varDimExpP ρ n o r) r / 8) (2 * A * r)) / 2) *
            theta (jumpSize b ρ)
              (setSup (fun q : X × ℝ ↦ n q.1 q.2)
                (innerTimeCyl ρ o r (innerScale R (varDimExpP ρ n o r) r / 8) (2 * A * r)))
              (innerScale R (varDimExpP ρ n o r) r / 16))) ^ 2) ≤ A := by
  unfold oneHopScaleCond; rfl

/-- One-hop volume-growth condition $m(B_o(r)) \le \frac{2}{C_Q \ln A} m(B_o(A r))$. -/
def oneHopGrowthCond {X : Type*} (m : X → ℝ) (ρ : X → X → ℝ) (R : ℝ)
    (C n : X → ℝ → ℝ) (o : X) (r A : ℝ) : Prop :=
  let p := varDimExpP ρ n o r
  let r' := innerScale R p r
  let Q_in := innerTimeCyl ρ o r (r' / 8) (2 * A * r)
  let C_Q := max 1 (setSup (fun q : X × ℝ ↦ C q.1 q.2) Q_in)
  subsetMeasure m (intrinsicBall ρ o r) ≤
    (2 / (C_Q * Real.log A)) * subsetMeasure m (intrinsicBall ρ o (A * r))

lemma oneHopGrowthCond_def {X : Type*} (m : X → ℝ) (ρ : X → X → ℝ) (R : ℝ)
    (C n : X → ℝ → ℝ) (o : X) (r A : ℝ) :
    oneHopGrowthCond m ρ R C n o r A ↔
      subsetMeasure m (intrinsicBall ρ o r) ≤
        (2 / (max 1 (setSup (fun q : X × ℝ ↦ C q.1 q.2)
          (innerTimeCyl ρ o r (innerScale R (varDimExpP ρ n o r) r / 8) (2 * A * r))) *
          Real.log A)) *
          subsetMeasure m (intrinsicBall ρ o (A * r)) := by
  unfold oneHopGrowthCond; rfl

/-- Canonical choice of scale factor $A_o(r) \ge 1$ satisfying `oneHopScaleCond` and
`oneHopGrowthCond` when such an $A$ exists. -/
noncomputable def generalConvScaleA {X : Type*} (b : X → X → ℝ) (m : X → ℝ) (ρ : X → X → ℝ)
    (R : ℝ) (C n : X → ℝ → ℝ) (o : X) (r : ℝ) : ℝ := by
  classical
  exact if h : ∃ A : ℝ, 1 ≤ A ∧ oneHopScaleCond b m ρ R C n o r A ∧
      oneHopGrowthCond m ρ R C n o r A
  then Classical.choose h else 1

lemma one_le_generalConvScaleA {X : Type*} (b : X → X → ℝ) (m : X → ℝ) (ρ : X → X → ℝ)
    (R : ℝ) (C n : X → ℝ → ℝ) (o : X) (r : ℝ) :
    1 ≤ generalConvScaleA b m ρ R C n o r := by
  classical
  dsimp only [generalConvScaleA]
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact le_rfl

lemma generalConvScaleA_spec {X : Type*} {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ} {R : ℝ}
    {C n : X → ℝ → ℝ} {o : X} {r : ℝ}
    (h : ∃ A : ℝ, 1 ≤ A ∧ oneHopScaleCond b m ρ R C n o r A ∧
      oneHopGrowthCond m ρ R C n o r A) :
    1 ≤ generalConvScaleA b m ρ R C n o r ∧
      oneHopScaleCond b m ρ R C n o r (generalConvScaleA b m ρ R C n o r) ∧
      oneHopGrowthCond m ρ R C n o r (generalConvScaleA b m ρ R C n o r) := by
  classical
  dsimp only [generalConvScaleA]
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

private lemma eight_mul_R_le_eight_mul_exp (R : ℝ) :
    8 * R ≤ 8 * Real.exp (max 1 (8 * R)) := by
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rcases le_or_gt R 0 with hR | hR
  · exact hR.trans (Real.exp_pos _).le
  · have hexp := Real.add_one_le_exp (max 1 (8 * R))
    have h2 := le_max_right (1 : ℝ) (8 * R)
    linarith only [hexp, h2, hR]

private lemma eight_mul_exp_le_eight_mul_varScaleThreshold (R p : ℝ) :
    8 * Real.exp (max 1 (8 * R)) ≤ 8 * varScaleThreshold R p := by
  rw [varScaleThreshold_def]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  exact (max_le_max_right (8 * R) (by norm_num : (1 : ℝ) ≤ 4)).trans (le_max_left _ _)

/-- Localized/general-threshold version of the repaired general-measure converse implication on
any subset $B \subseteq X$ and scale threshold $R_0 \ge 8 \, \exp(1 \vee 8 R)$. -/
theorem gaussian_regularity_doubling_implies_faberKrahnFrom_general_on {b : X → X → ℝ}
    {m : X → ℝ} {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (hdiam : intrinsicDiam ρ = ⊤)
    {R R₀ : ℝ} (hRpos : 0 < R) (hRS : 288 * jumpSize b ρ ≤ R)
    (hR₀ : 8 * Real.exp (max 1 (8 * R)) ≤ R₀) {B : Set X} {C n : X → ℝ → ℝ}
    (hn_pos : ∀ x s, 0 < s → 0 < n x s)
    (hn_bdd : ∀ x a c, 0 < a → a ≤ c → BddAbove ((fun s ↦ |n x s|) '' Set.Icc a c))
    (hC_pos : ∀ x s, 0 < s → 0 < C x s)
    (hC_bdd : ∀ x a c, 0 < a → a ≤ c → BddAbove ((fun s ↦ |C x s|) '' Set.Icc a c))
    (hscale : ∀ o ∈ B, ∀ r, R₀ ≤ r →
      ∃ A : ℝ, 1 ≤ A ∧ oneHopScaleCond b m ρ R C n o r A ∧
        oneHopGrowthCond m ρ R C n o r A)
    (hGB : GaussianUpperBoundFrom b m ρ R
      (fun x y s ↦ max (C x s) (C y s) * psiTerm b m ρ (jumpSize b ρ) n x y s) n Set.univ)
    (hLR : LocalRegularityFrom m ρ R
      (fun x s ↦ C x s * nuTerm b m x (n x s)) n Set.univ)
    (hVD : VolumeDoublingGlobal m ρ
      (fun x r R' ↦ C x R' * phiFull b m (jumpSize b ρ) R n x r R') n Set.univ) :
    let A := generalConvScaleA b m ρ R C n
    FaberKrahnFrom b m ρ R₀ (convVarConst ρ R A C n) (convVarDim b m ρ R A n) B := by
  intro A o ho r hr U hU hUsub
  have _hd := hdiam
  have h8R_le : 8 * R ≤ r := ((eight_mul_R_le_eight_mul_exp R).trans hR₀).trans hr
  have hr_pos : 0 < r := (by positivity : 0 < 8 * R).trans_le h8R_le
  obtain ⟨h1_le_A, hA_exp, hgrowth⟩ := generalConvScaleA_spec (hscale o ho r hr)
  let p := varDimExpP ρ n o r
  have hp : 1 ≤ p := one_le_varDimExpP ρ n o r
  obtain ⟨hr'_pos, hR₁_le_r'8, hr'_le_r, _, _, _⟩ :=
    innerScale_and_iotaScale_bounds hr_pos h8R_le hp
  have hr8_pos : 0 < innerScale R p r / 8 := by positivity
  have hr8_le_2Ar : innerScale R p r / 8 ≤ 2 * A o r * r := by
    nlinarith only [hr'_le_r, hr_pos, h1_le_A]
  have hn_bdd_cyl : BddAbove ((fun q : X × ℝ ↦ |n q.1 q.2|) ''
      innerTimeCyl ρ o r (innerScale R p r / 8) (2 * A o r * r)) :=
    bddAbove_image_innerTimeCyl_of_Icc hG o hr8_pos hr8_le_2Ar hn_bdd
  have hC_bdd_cyl : BddAbove ((fun q : X × ℝ ↦ |C q.1 q.2|) ''
      innerTimeCyl ρ o r (innerScale R p r / 8) (2 * A o r * r)) :=
    bddAbove_image_innerTimeCyl_of_Icc hG o hr8_pos hr8_le_2Ar hC_bdd
  let R₂ := max (8 * R) (2 * A o r * r)
  have hR₁₂ : 8 * R ≤ R₂ := le_max_left _ _
  have h2Ar : 2 * A o r * r ≤ R₂ := le_max_right _ _
  have hOD_loc : OnDiagonalBound b m ρ R R₂
      (fun x s ↦ C x s * psiTerm b m ρ (jumpSize b ρ) n x x s) (intrinsicBall ρ o R₂) := by
    intro x _ t ht htIcc
    have hspec := hGB x trivial x trivial t ht htIcc.1
    dsimp only at hspec
    rw [max_self, hG.isPseudometric.self x, zero_mul, zero_div, Real.arsinh_zero,
      zero_pow two_ne_zero, mul_zero, max_eq_left zero_le_one, Real.one_rpow,
      zeta_zero_dist _ ht.le, neg_zero, Real.exp_zero, mul_one,
      Real.sqrt_mul_self (subsetMeasure_nonneg hG.hm.nonneg _), mul_one_div] at hspec
    exact hspec
  have hVD_loc : VolumeDoubling m ρ R R₂
      (fun x s R' ↦ C x R' * phiLarge b m (jumpSize b ρ) n x s R') n (intrinsicBall ρ o R₂) := by
    intro x _ s R' hs hR' _
    have hv := hVD x trivial s R' (hRpos.trans_le hs) hR'
    dsimp only at hv
    rwa [phiFull_of_ge hs] at hv
  have hLR_loc : LocalRegularity m ρ R R₂
      (fun x s ↦ C x s * nuTerm b m x (n x s)) n (intrinsicBall ρ o R₂) :=
    fun x _ s hs ↦ hLR x trivial s hs.1
  have hfk := faberKrahn_of_onDiagonal_volumeDoubling_localRegularity hG o (R₁ := R) (R₂ := R₂)
    (r := r) (A := A o r) (by linarith) hR₁₂ ⟨h8R_le, (by nlinarith only [h1_le_A, hr_pos] :
      r ≤ 2 * A o r * r).trans h2Ar⟩ h1_le_A h2Ar
    (fun x _ s hs ↦ hn_pos x s (hr8_pos.trans_le hs.1)) hn_bdd_cyl
    (fun x _ s hs ↦ hC_pos x s (hr8_pos.trans_le hs.1)) hC_bdd_cyl
    ((oneHopScaleCond_def b m ρ R C n o r (A o r)).mp hA_exp)
    ((oneHopGrowthCond_def m ρ R C n o r (A o r)).mp hgrowth) hOD_loc hVD_loc hLR_loc
  rw [convVarConst_def, convVarDim_def]
  exact hfk o (Set.mem_singleton o) r ⟨le_rfl, le_rfl⟩ U hU hUsub

/-- **Repaired general-measure converse implication** (`thm:generalmainglobal`(ii),
`main.tex:544`): assuming $\mathrm{diam}_\rho(X) = \infty$, $R > 0$ with $288 S \le R$,
$G(R, (C_x \vee C_y) \Psi, n)$, $L(R, C \nu, n)$, $V(C \Phi, n)$ in $X$ with positive locally
bounded $n, C$, and existence of one-hop scale/growth factors `(hscale)` evaluated spatially on
inner balls $B_o(r)$, $FK(8 R', a', n')$ holds in $X$ with $R' = \exp(1 \vee 8 R)$. -/
theorem gaussian_regularity_doubling_implies_faberKrahnFrom_general {b : X → X → ℝ}
    {m : X → ℝ} {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (hdiam : intrinsicDiam ρ = ⊤)
    {R : ℝ} (hRpos : 0 < R) (hRS : 288 * jumpSize b ρ ≤ R) {C n : X → ℝ → ℝ}
    (hn_pos : ∀ x s, 0 < s → 0 < n x s)
    (hn_bdd : ∀ x a c, 0 < a → a ≤ c → BddAbove ((fun s ↦ |n x s|) '' Set.Icc a c))
    (hC_pos : ∀ x s, 0 < s → 0 < C x s)
    (hC_bdd : ∀ x a c, 0 < a → a ≤ c → BddAbove ((fun s ↦ |C x s|) '' Set.Icc a c))
    (hscale : ∀ o : X, ∀ r, 8 * Real.exp (max 1 (8 * R)) ≤ r →
      ∃ A : ℝ, 1 ≤ A ∧ oneHopScaleCond b m ρ R C n o r A ∧
        oneHopGrowthCond m ρ R C n o r A)
    (hGB : GaussianUpperBoundFrom b m ρ R
      (fun x y s ↦ max (C x s) (C y s) * psiTerm b m ρ (jumpSize b ρ) n x y s) n Set.univ)
    (hLR : LocalRegularityFrom m ρ R
      (fun x s ↦ C x s * nuTerm b m x (n x s)) n Set.univ)
    (hVD : VolumeDoublingGlobal m ρ
      (fun x r R' ↦ C x R' * phiFull b m (jumpSize b ρ) R n x r R') n Set.univ) :
    let A := generalConvScaleA b m ρ R C n
    FaberKrahnFrom b m ρ (8 * Real.exp (max 1 (8 * R)))
      (convVarConst ρ R A C n) (convVarDim b m ρ R A n) Set.univ :=
  gaussian_regularity_doubling_implies_faberKrahnFrom_general_on hG hdiam hRpos hRS le_rfl
    hn_pos hn_bdd hC_pos hC_bdd (fun o _ ↦ hscale o) hGB hLR hVD

/-! ### Unconditional Counting-Measure Scale `countingConvScaleA` and Converse -/

private lemma exists_mem_walk_Icc {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (o : X) {u w : X}
    (p : (supportGraph b hG.hb).Walk u w)
    (hadj : ∀ ⦃x y : X⦄, (supportGraph b hG.hb).Adj x y → ρ x y ≤ jumpSize b ρ)
    {d : ℝ} (hu : ρ o u ≤ d) (hw : d ≤ ρ o w) :
    ∃ z : X, d ≤ ρ o z ∧ ρ o z ≤ d + jumpSize b ρ := by
  induction p with
  | nil => exact ⟨_, hw, by linarith only [hu, jumpSize_nonneg b ρ]⟩
  | @cons x y v hxy q ih =>
    by_cases hy : d ≤ ρ o y
    · have htri := hG.isPseudometric.triangle o x y
      have hxy_le : ρ x y ≤ jumpSize b ρ := hadj hxy
      exact ⟨y, hy, by linarith only [htri, hu, hxy_le]⟩
    · push Not at hy
      exact ih hy.le hw

/-- Linear counting-measure lower bound along a geodesic walk: whenever
$\mathrm{diam}_\rho(X) = \infty$ and $4 S \le R_{\mathrm{big}}$, we have
$R_{\mathrm{big}} / (4 S) \le m(B_o(R_{\mathrm{big}}))$ for counting measure $m \equiv 1$. -/
theorem div_le_subsetMeasure_intrinsicBall_counting {b : X → X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b (fun _ ↦ 1) ρ) (hdiam : intrinsicDiam ρ = ⊤) (o : X)
    {R_big : ℝ} (hR : 4 * jumpSize b ρ ≤ R_big) :
    R_big / (4 * jumpSize b ρ) ≤ subsetMeasure (fun _ ↦ 1) (intrinsicBall ρ o R_big) := by
  have hnt : Nontrivial X := nontrivial_of_intrinsicDiam_eq_top hG.isPseudometric.self hdiam
  let S := jumpSize b ρ
  have hS : 0 < S := jumpSize_pos_of_nontrivial hG
  have hlt : ENNReal.ofReal (2 * R_big) < intrinsicDiam ρ :=
    hdiam ▸ ENNReal.ofReal_lt_top
  obtain ⟨u, v, huv⟩ := exists_gt_of_lt_intrinsicDiam hlt
  have hw_ex : ∃ w : X, R_big < ρ o w := by
    have htri : ρ u v ≤ ρ o u + ρ o v := by
      simpa only [hG.isPseudometric.symm u o] using hG.isPseudometric.triangle u o v
    rcases le_or_gt (ρ o u) R_big with hu | hu
    · exact ⟨v, by linarith only [huv, htri, hu]⟩
    · exact ⟨u, hu⟩
  obtain ⟨w, hw⟩ := hw_ex
  obtain ⟨p, _, _, hadj⟩ := exists_geodesic_walk hG o w
  let K : ℕ := Nat.floor (R_big / (2 * S))
  have hR_nn : 0 ≤ R_big := (by positivity : 0 ≤ 4 * S).trans hR
  have hK_le : (K : ℝ) ≤ R_big / (2 * S) := Nat.floor_le (div_nonneg hR_nn (by positivity))
  have hstep : ∀ k ∈ Finset.range K,
      ∃ z : X, (2 * (k : ℝ)) * S ≤ ρ o z ∧ ρ o z ≤ (2 * (k : ℝ) + 1) * S := fun k hk ↦ by
    have hk_lt : (k : ℝ) < (K : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hk)
    have hk1 : (k : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hd_nn : ρ o o ≤ (2 * (k : ℝ)) * S := by
      rw [hG.isPseudometric.self o]; positivity
    have hd_le : (2 * (k : ℝ)) * S ≤ ρ o w := by
      have h2KS : 2 * (K : ℝ) * S ≤ R_big := by
        have h := (le_div_iff₀ (by positivity : 0 < 2 * S)).mp hK_le
        linarith only [h]
      nlinarith only [hk_lt, h2KS, hw, hS]
    obtain ⟨z, hz1, hz2⟩ := exists_mem_walk_Icc hG o p hadj hd_nn hd_le
    exact ⟨z, hz1, hz2.trans_eq (by ring)⟩
  classical
  let f : ℕ → X := fun k ↦
    if hk : k ∈ Finset.range K then Classical.choose (hstep k hk) else o
  have hf_ball : ∀ k ∈ Finset.range K, f k ∈ (hG.hballs o R_big).toFinset := fun k hk ↦ by
    have hz := Classical.choose_spec (hstep k hk)
    have hf_eq : f k = Classical.choose (hstep k hk) := by simp only [f, hk, ↓reduceDIte]
    rw [Set.Finite.mem_toFinset, mem_intrinsicBall]
    rw [hf_eq]
    have hk1 : (2 * (k : ℝ) + 1) * S ≤ 2 * (K : ℝ) * S := by
      have hk_le : (k : ℝ) + 1 ≤ (K : ℝ) :=
        by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      nlinarith only [hk_le, hS]
    have h2KS : 2 * (K : ℝ) * S ≤ R_big := by
      have h := (le_div_iff₀ (by positivity : 0 < 2 * S)).mp hK_le
      linarith only [h]
    exact hz.2.trans (hk1.trans h2KS)
  have hf_inj : Set.InjOn f (Finset.range K : Set ℕ) := fun i hi j hj hij ↦ by
    rcases lt_trichotomy i j with hlt_ij | rfl | hgt_ij
    · exfalso
      have hi' : i ∈ Finset.range K := hi
      have hj' : j ∈ Finset.range K := hj
      have hzi := Classical.choose_spec (hstep i hi')
      have hzj := Classical.choose_spec (hstep j hj')
      have hij_eq : Classical.choose (hstep i hi') = Classical.choose (hstep j hj') := by
        simpa only [f, hi', hj', ↓reduceDIte] using hij
      rw [hij_eq] at hzi
      have hij1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt_ij
      nlinarith only [hzi.2, hzj.1, hij1, hS]
    · rfl
    · exfalso
      have hi' : i ∈ Finset.range K := hi
      have hj' : j ∈ Finset.range K := hj
      have hzi := Classical.choose_spec (hstep i hi')
      have hzj := Classical.choose_spec (hstep j hj')
      have hij_eq : Classical.choose (hstep i hi') = Classical.choose (hstep j hj') := by
        simpa only [f, hi', hj', ↓reduceDIte] using hij
      rw [hij_eq] at hzi
      have hji1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt_ij
      nlinarith only [hzi.1, hzj.2, hji1, hS]
  have hcard_le : K ≤ (hG.hballs o R_big).toFinset.card := by
    have h1 := Finset.card_image_of_injOn hf_inj
    have h2 : (Finset.range K).image f ⊆ (hG.hballs o R_big).toFinset :=
      Finset.image_subset_iff.mpr hf_ball
    have h3 := Finset.card_le_card h2
    rw [h1, Finset.card_range] at h3
    exact h3
  have hmeas_eq : subsetMeasure (fun _ ↦ (1 : ℝ)) (intrinsicBall ρ o R_big) =
      ((hG.hballs o R_big).toFinset.card : ℝ) := by
    calc subsetMeasure (fun _ ↦ (1 : ℝ)) (intrinsicBall ρ o R_big)
        = subsetMeasure (fun _ ↦ (1 : ℝ)) ((hG.hballs o R_big).toFinset : Set X) :=
          congrArg (subsetMeasure (fun _ ↦ (1 : ℝ))) (hG.hballs o R_big).coe_toFinset.symm
      _ = ((hG.hballs o R_big).toFinset.card : ℝ) := by
          rw [subsetMeasure_coe_finset, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2_le_div : 2 ≤ R_big / (2 * S) :=
    (le_div_iff₀ (by positivity : 0 < 2 * S)).mpr (by linarith)
  have hdiv_le_K : R_big / (4 * S) ≤ (K : ℝ) := by
    have hlt_K1 : R_big / (2 * S) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    have hhalf : R_big / (4 * S) = (R_big / (2 * S)) / 2 := by ring
    linarith only [hlt_K1, h2_le_div, hhalf]
  rw [hmeas_eq]
  exact hdiv_le_K.trans (Nat.cast_le.mpr hcard_le)

/-- Canonical counting-measure scale factor $A_o(r) \ge 2$ (`countingConvScaleA`) chosen via
`Nat.find` as the least integer $\ge 2$ satisfying both the one-hop exponential scale threshold
and the counting-measure volume growth condition $m(B_o(r)) \le \frac{2}{C_0 \ln A} m(B_o(A r))$.
Exists unconditionally on every infinite-diameter counting graph (including exponential degree
growth) and stays bounded by a constant under polynomial degree growth. -/
noncomputable def countingConvScaleA {X : Type*} (b : X → X → ℝ) (ρ : X → X → ℝ)
    (R C n : ℝ) (o : X) (r : ℝ) : ℝ :=
  let S := jumpSize b ρ; let C₀ := max 1 C; let r' := innerScale R (n + 3) r
  let φ_r := max 1 (setSup (weightedDegree b) (intrinsicBall ρ o r))
  let Φ_r := φ_r ^ ((n / 2) * theta S n (r' / 16))
  let K_exp := (2 : ℝ) ^ (n + 2) * Real.exp 1 * C₀ ^ 2 * Φ_r ^ 2
  let M_r := subsetMeasure (fun _ ↦ 1) (intrinsicBall ρ o r)
  by classical
  exact if h : ∃ A : ℕ, 2 ≤ A ∧ Real.exp K_exp ≤ (A : ℝ) ∧
      M_r ≤ (2 / (C₀ * Real.log (A : ℝ))) *
        subsetMeasure (fun _ ↦ 1) (intrinsicBall ρ o ((A : ℝ) * r))
  then (Nat.find h : ℝ) else 2

lemma two_le_countingConvScaleA {X : Type*} (b : X → X → ℝ) (ρ : X → X → ℝ)
    (R C n : ℝ) (o : X) (r : ℝ) :
    2 ≤ countingConvScaleA b ρ R C n o r := by
  classical
  dsimp only [countingConvScaleA]
  split_ifs with h
  · exact Nat.cast_le.mpr (Nat.find_spec h).1
  · exact le_rfl

lemma one_le_countingConvScaleA {X : Type*} (b : X → X → ℝ) (ρ : X → X → ℝ)
    (R C n : ℝ) (o : X) (r : ℝ) :
    1 ≤ countingConvScaleA b ρ R C n o r :=
  (by norm_num : (1 : ℝ) ≤ 2).trans (two_le_countingConvScaleA b ρ R C n o r)

/-- Upper comparison for `countingConvScaleA`: any integer $A_0 \ge 2$ satisfying both one-hop
conditions bounds `countingConvScaleA` from above. -/
lemma countingConvScaleA_le_of_spec {X : Type*} {b : X → X → ℝ} {ρ : X → X → ℝ}
    {R C n : ℝ} {o : X} {r : ℝ} {A₀ : ℕ} (hA₀ : 2 ≤ A₀)
    (hExp :
      let S := jumpSize b ρ; let C₀ := max 1 C; let r' := innerScale R (n + 3) r
      let φ_r := max 1 (setSup (weightedDegree b) (intrinsicBall ρ o r))
      let Φ_r := φ_r ^ ((n / 2) * theta S n (r' / 16))
      Real.exp ((2 : ℝ) ^ (n + 2) * Real.exp 1 * C₀ ^ 2 * Φ_r ^ 2) ≤ (A₀ : ℝ))
    (hGr :
      subsetMeasure (fun _ ↦ 1) (intrinsicBall ρ o r) ≤
        (2 / (max 1 C * Real.log (A₀ : ℝ))) *
          subsetMeasure (fun _ ↦ 1) (intrinsicBall ρ o ((A₀ : ℝ) * r))) :
    countingConvScaleA b ρ R C n o r ≤ (A₀ : ℝ) := by
  classical
  have hEx : ∃ A : ℕ, 2 ≤ A ∧
      Real.exp ((2 : ℝ) ^ (n + 2) * Real.exp 1 * max 1 C ^ 2 *
        (max 1 (setSup (weightedDegree b) (intrinsicBall ρ o r)) ^
          ((n / 2) * theta (jumpSize b ρ) n (innerScale R (n + 3) r / 16))) ^ 2) ≤ (A : ℝ) ∧
      subsetMeasure (fun _ ↦ 1) (intrinsicBall ρ o r) ≤
        (2 / (max 1 C * Real.log (A : ℝ))) *
          subsetMeasure (fun _ ↦ 1) (intrinsicBall ρ o ((A : ℝ) * r)) :=
    ⟨A₀, hA₀, hExp, hGr⟩
  dsimp only [countingConvScaleA]
  simp only [hEx, ↓reduceDIte]
  exact Nat.cast_le.mpr (Nat.find_min' hEx ⟨hA₀, hExp, hGr⟩)

/-- Unconditional satisfaction of `oneHopScaleCond` and `oneHopGrowthCond` by
`countingConvScaleA` on every infinite-diameter counting-measure graph. -/
theorem countingConvScaleA_spec_of_diam_eq_top {b : X → X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b (fun _ ↦ 1) ρ) (hdiam : intrinsicDiam ρ = ⊤)
    {R C n : ℝ} (hRpos : 0 < R) (hn : 0 < n) {o : X} {r : ℝ} (hr : 8 * R ≤ r)
    (hS_le : 4 * jumpSize b ρ ≤ r) :
    let A := countingConvScaleA b ρ R C n
    oneHopScaleCond b (fun _ ↦ 1) ρ R (fun _ _ ↦ max 1 C) (fun _ _ ↦ n) o r (A o r) ∧
      oneHopGrowthCond (fun _ ↦ 1) ρ R (fun _ _ ↦ max 1 C) (fun _ _ ↦ n) o r (A o r) := by
  classical
  have hnt : Nontrivial X := nontrivial_of_intrinsicDiam_eq_top hG.isPseudometric.self hdiam
  let S := jumpSize b ρ
  have hS : 0 < S := jumpSize_pos_of_nontrivial hG
  have hr_pos : 0 < r := (by positivity : 0 < 8 * R).trans_le hr
  let C₀ := max 1 C
  have hC₀ : 1 ≤ C₀ := le_max_left 1 C
  let r' := innerScale R (n + 3) r
  let φ_r := max 1 (setSup (weightedDegree b) (intrinsicBall ρ o r))
  let Φ_r := φ_r ^ ((n / 2) * theta S n (r' / 16))
  let K_exp := (2 : ℝ) ^ (n + 2) * Real.exp 1 * C₀ ^ 2 * Φ_r ^ 2
  let M_r := subsetMeasure (fun _ ↦ (1 : ℝ)) (intrinsicBall ρ o r)
  have hM_r_nn : 0 ≤ M_r := subsetMeasure_nonneg (fun _ ↦ zero_le_one) _
  let B_req := max 4 (max (Real.exp K_exp) ((4 * S * C₀ * M_r / r) ^ 2))
  let A₀ : ℕ := Nat.ceil B_req
  have hB_ge_4 : 4 ≤ B_req := le_max_left 4 _
  have hA₀_ge_B : B_req ≤ (A₀ : ℝ) := Nat.le_ceil B_req
  have hA₀_ge_4 : (4 : ℝ) ≤ (A₀ : ℝ) := hB_ge_4.trans hA₀_ge_B
  have hA₀_ge_2 : 2 ≤ A₀ := by exact_mod_cast (by norm_num : (2 : ℝ) ≤ 4).trans hA₀_ge_4
  have hA₀_exp : Real.exp K_exp ≤ (A₀ : ℝ) :=
    ((le_max_left _ _).trans (le_max_right 4 _)).trans hA₀_ge_B
  have hA₀_sq : (4 * S * C₀ * M_r / r) ^ 2 ≤ (A₀ : ℝ) :=
    ((le_max_right _ _).trans (le_max_right 4 _)).trans hA₀_ge_B
  have hsqrtA : 4 * S * C₀ * M_r / r ≤ Real.sqrt (A₀ : ℝ) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hA₀_sq)
  have hlogA_le : Real.log (A₀ : ℝ) ≤ 2 * Real.sqrt (A₀ : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (A₀ : ℝ)))
    have hsq : Real.log (A₀ : ℝ) = 2 * Real.log (Real.sqrt (A₀ : ℝ)) := by
      have hs := Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (A₀ : ℝ))
      conv_lhs => rw [← Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (A₀ : ℝ))]
      rw [Real.log_mul hs.ne' hs.ne']; ring
    linarith only [h1, hsq]
  have hlogA_pos : 0 < Real.log (A₀ : ℝ) := Real.log_pos (by linarith only [hA₀_ge_4])
  have hball_lb : (A₀ : ℝ) * r / (4 * S) ≤
      subsetMeasure (fun _ ↦ 1) (intrinsicBall ρ o ((A₀ : ℝ) * r)) :=
    div_le_subsetMeasure_intrinsicBall_counting hG hdiam o
      (by change 4 * S ≤ (A₀ : ℝ) * r; nlinarith only [hS_le, hA₀_ge_4, hS])
  have hA₀_gr : M_r ≤ (2 / (C₀ * Real.log (A₀ : ℝ))) *
      subsetMeasure (fun _ ↦ 1) (intrinsicBall ρ o ((A₀ : ℝ) * r)) := by
    have hsqrt_pos : 0 < Real.sqrt (A₀ : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀
    have hden_pos : 0 < C₀ * Real.log (A₀ : ℝ) := mul_pos hC₀_pos hlogA_pos
    have hstep1 : M_r * (C₀ * Real.log (A₀ : ℝ)) ≤ 2 * ((A₀ : ℝ) * r / (4 * S)) := by
      have hmul : M_r * C₀ * Real.log (A₀ : ℝ) ≤ M_r * C₀ * (2 * Real.sqrt (A₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogA_le (mul_nonneg hM_r_nn hC₀_pos.le)
      have hsqrt2 : (Real.sqrt (A₀ : ℝ)) * (Real.sqrt (A₀ : ℝ)) = (A₀ : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      have hlin : 2 * M_r * C₀ * Real.sqrt (A₀ : ℝ) * (4 * S) ≤
          2 * (Real.sqrt (A₀ : ℝ) * Real.sqrt (A₀ : ℝ)) * r := by
        have h' : 4 * S * C₀ * M_r ≤ r * Real.sqrt (A₀ : ℝ) :=
          ((div_le_iff₀ hr_pos).mp hsqrtA).trans_eq (mul_comm _ _)
        nlinarith only [h', hsqrt_pos, hM_r_nn, hC₀_pos, hS]
      have hdiv : M_r * C₀ * (2 * Real.sqrt (A₀ : ℝ)) ≤ 2 * ((A₀ : ℝ) * r / (4 * S)) := by
        rw [hsqrt2] at hlin
        rw [show 2 * ((A₀ : ℝ) * r / (4 * S)) = (2 * (A₀ : ℝ) * r) / (4 * S) by ring,
          le_div_iff₀ (by positivity : 0 < 4 * S)]
        linarith only [hlin]
      linarith only [hmul, hdiv]
    calc M_r ≤ (2 * ((A₀ : ℝ) * r / (4 * S))) / (C₀ * Real.log (A₀ : ℝ)) :=
          (le_div_iff₀ hden_pos).mpr hstep1
      _ = (2 / (C₀ * Real.log (A₀ : ℝ))) * ((A₀ : ℝ) * r / (4 * S)) := by ring
      _ ≤ (2 / (C₀ * Real.log (A₀ : ℝ))) *
            subsetMeasure (fun _ ↦ 1) (intrinsicBall ρ o ((A₀ : ℝ) * r)) :=
          mul_le_mul_of_nonneg_left hball_lb (by positivity)
  have hEx : ∃ A : ℕ, 2 ≤ A ∧ Real.exp K_exp ≤ (A : ℝ) ∧
      M_r ≤ (2 / (C₀ * Real.log (A : ℝ))) *
        subsetMeasure (fun _ ↦ 1) (intrinsicBall ρ o ((A : ℝ) * r)) :=
    ⟨A₀, hA₀_ge_2, hA₀_exp, hA₀_gr⟩
  have hspec := Nat.find_spec hEx
  have hA_eq : countingConvScaleA b ρ R C n o r = (Nat.find hEx : ℝ) := by
    dsimp only [countingConvScaleA]
    split_ifs with h
    · rfl
    · exact absurd hEx h
  have hA_ge_2 : 2 ≤ countingConvScaleA b ρ R C n o r :=
    two_le_countingConvScaleA b ρ R C n o r
  have hr'_le : r' ≤ r := (innerScale_and_iotaScale_bounds hr_pos hr (by linarith)).2.2.1
  have hr8_le : r' / 8 ≤ 2 * countingConvScaleA b ρ R C n o r * r := by
    nlinarith only [hr'_le, hr_pos, hA_ge_2]
  have h2Ar_nn : 0 ≤ 2 * countingConvScaleA b ρ R C n o r * r := by
    nlinarith only [hr_pos, hA_ge_2]
  have hp_const : varDimExpP ρ (fun _ _ ↦ n) o r = n + 3 :=
    varDimExpP_const hG.isPseudometric o hn.le hr_pos
  have hn_sup : setSup (fun _ : X × ℝ ↦ n)
      (innerTimeCyl ρ o r (innerScale R (n + 3) r / 8)
        (2 * countingConvScaleA b ρ R C n o r * r)) = n := by
    rw [setSup_def]
    have heq : (fun _ : X × ℝ ↦ |n|) ''
        innerTimeCyl ρ o r (innerScale R (n + 3) r / 8)
          (2 * countingConvScaleA b ρ R C n o r * r) = {n} := by
      ext z; simp only [abs_of_pos hn, Set.mem_image, Set.mem_singleton_iff, mem_innerTimeCyl]
      exact ⟨fun ⟨_, _, hz⟩ ↦ hz.symm, fun hz ↦
        ⟨(o, 2 * countingConvScaleA b ρ R C n o r * r),
          ⟨by rw [hG.isPseudometric.self o]; linarith only [hr_pos], hr8_le, le_rfl⟩, hz.symm⟩⟩
    rw [heq, csSup_singleton]
  have hC_sup : setSup (fun _ : X × ℝ ↦ C₀)
      (innerTimeCyl ρ o r (innerScale R (n + 3) r / 8)
        (2 * countingConvScaleA b ρ R C n o r * r)) = C₀ := by
    rw [setSup_def]
    have heq : (fun _ : X × ℝ ↦ |C₀|) ''
        innerTimeCyl ρ o r (innerScale R (n + 3) r / 8)
          (2 * countingConvScaleA b ρ R C n o r * r) = {C₀} := by
      ext z
      simp only [abs_of_pos (zero_lt_one.trans_le hC₀), Set.mem_image, Set.mem_singleton_iff,
        mem_innerTimeCyl]
      exact ⟨fun ⟨_, _, hz⟩ ↦ hz.symm, fun hz ↦
        ⟨(o, 2 * countingConvScaleA b ρ R C n o r * r),
          ⟨by rw [hG.isPseudometric.self o]; linarith only [hr_pos], hr8_le, le_rfl⟩, hz.symm⟩⟩
    rw [heq, csSup_singleton]
  have hC_max : max 1 C₀ = C₀ := max_eq_right hC₀
  have hnorm_eq : normWeightedDegree b (fun _ ↦ (1 : ℝ)) = weightedDegree b :=
    funext fun x ↦ by simp
  refine ⟨?_, ?_⟩
  · rw [oneHopScaleCond_def, hp_const, hn_sup, hC_sup, hC_max, hnorm_eq, hA_eq]
    exact hspec.2.1
  · rw [oneHopGrowthCond_def, hp_const, hC_sup, hC_max, hA_eq]
    exact hspec.2.2

/-- Existence of a one-hop `(hscale)` solution for counting measure $m \equiv 1$ and constants
$(C, n)$ via `countingConvScaleA`. -/
theorem exists_oneHopScale_of_counting {b : X → X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b (fun _ ↦ 1) ρ) (hdiam : intrinsicDiam ρ = ⊤)
    {R C n : ℝ} (hRpos : 0 < R) (hn : 0 < n) {o : X} {r : ℝ} (hr : 8 * R ≤ r)
    (hS_le : 4 * jumpSize b ρ ≤ r) :
    ∃ A : ℝ, 1 ≤ A ∧
      oneHopScaleCond b (fun _ ↦ 1) ρ R (fun _ _ ↦ max 1 C) (fun _ _ ↦ n) o r A ∧
      oneHopGrowthCond (fun _ ↦ 1) ρ R (fun _ _ ↦ max 1 C) (fun _ _ ↦ n) o r A :=
  ⟨countingConvScaleA b ρ R C n o r, one_le_countingConvScaleA b ρ R C n o r,
    countingConvScaleA_spec_of_diam_eq_top hG hdiam hRpos hn hr hS_le⟩

/-- Existence of a one-hop `(hscale)` solution via `choiceScaleA` and `reverse_volumeDoubling`
whenever `VolumeDoubling` holds on `B_o(2 A r)` with uniform error `Φ_A` on `[r / 4, 2 A r]`
(`A = choiceScaleA`). -/
theorem exists_oneHopScale_of_reverseDoubling {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (hdiam : intrinsicDiam ρ = ⊤) (o : X) {R C₀ n r Φ_A : ℝ}
    (hRpos : 0 < R) (hS : 32 * jumpSize b ρ ≤ 8 * R) (hr : 8 * R ≤ r) (hn : 0 < n)
    (hC₀ : 1 ≤ C₀) (hΦ_A : 1 ≤ Φ_A)
    (hΦ_r : (max 1 (setSup (normWeightedDegree b m) (intrinsicBall ρ o r))) ^
      ((n / 2) * theta (jumpSize b ρ) n (innerScale R (n + 3) r / 16)) ≤ Φ_A)
    (hVD : VolumeDoubling m ρ R (2 * choiceScaleA n C₀ C₀ Φ_A 1 * r)
      (fun x s R' ↦ C₀ * phiLarge b m (jumpSize b ρ) (fun _ _ ↦ n) x s R')
      (fun _ _ ↦ n) (intrinsicBall ρ o (2 * choiceScaleA n C₀ C₀ Φ_A 1 * r)))
    (hΦ_le : ∀ x ∈ intrinsicBall ρ o (2 * choiceScaleA n C₀ C₀ Φ_A 1 * r),
      ∀ s R' : ℝ, r / 4 ≤ s → s ≤ R' →
        R' ≤ 2 * choiceScaleA n C₀ C₀ Φ_A 1 * r →
        phiLarge b m (jumpSize b ρ) (fun _ _ ↦ n) x s R' ≤ Φ_A) :
    ∃ A : ℝ, 1 ≤ A ∧ oneHopScaleCond b m ρ R (fun _ _ ↦ C₀) (fun _ _ ↦ n) o r A ∧
      oneHopGrowthCond m ρ R (fun _ _ ↦ C₀) (fun _ _ ↦ n) o r A := by
  let A := choiceScaleA n C₀ C₀ Φ_A 1
  obtain ⟨h8A, hε_pos, _, _, hAη⟩ := choiceScaleA_estimates hn hC₀ hC₀ hΦ_A le_rfl (le_rfl : A ≤ A)
  have h1_le_A : 1 ≤ A := (by norm_num : (1 : ℝ) ≤ 8).trans h8A.le
  have hr_pos : 0 < r := (by positivity : 0 < 8 * R).trans_le hr
  have hp : 1 ≤ n + 3 := by linarith
  have hp_const : varDimExpP ρ (fun _ _ ↦ n) o r = n + 3 :=
    varDimExpP_const hG.isPseudometric o hn.le hr_pos
  have hr'_le : innerScale R (n + 3) r ≤ r :=
    (innerScale_and_iotaScale_bounds hr_pos hr hp).2.2.1
  have hr8_le : innerScale R (n + 3) r / 8 ≤ 2 * A * r := by
    nlinarith only [hr'_le, hr_pos, h1_le_A]
  have hQ_ne : ((o, 2 * A * r) : X × ℝ) ∈
      innerTimeCyl ρ o r (innerScale R (n + 3) r / 8) (2 * A * r) :=
    mem_innerTimeCyl.mpr ⟨by rw [hG.isPseudometric.self o]; exact hr_pos.le, hr8_le, le_rfl⟩
  have hn_sup : setSup (fun _ : X × ℝ ↦ n)
      (innerTimeCyl ρ o r (innerScale R (n + 3) r / 8) (2 * A * r)) = n := by
    rw [setSup_def]
    have heq : (fun _ : X × ℝ ↦ |n|) ''
        innerTimeCyl ρ o r (innerScale R (n + 3) r / 8) (2 * A * r) = {n} := by
      ext z; simp only [abs_of_pos hn, Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hz⟩ ↦ hz.symm, fun hz ↦ ⟨(o, 2 * A * r), hQ_ne, hz.symm⟩⟩
    rw [heq, csSup_singleton]
  have hC_sup : setSup (fun _ : X × ℝ ↦ C₀)
      (innerTimeCyl ρ o r (innerScale R (n + 3) r / 8) (2 * A * r)) = C₀ := by
    rw [setSup_def]
    have heq : (fun _ : X × ℝ ↦ |C₀|) ''
        innerTimeCyl ρ o r (innerScale R (n + 3) r / 8) (2 * A * r) = {C₀} := by
      ext z
      simp only [abs_of_pos (zero_lt_one.trans_le hC₀), Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hz⟩ ↦ hz.symm, fun hz ↦ ⟨(o, 2 * A * r), hQ_ne, hz.symm⟩⟩
    rw [heq, csSup_singleton]
  have hC_max : max 1 C₀ = C₀ := max_eq_right hC₀
  refine ⟨A, h1_le_A, ?_, ?_⟩
  · rw [oneHopScaleCond_def, hp_const, hn_sup, hC_sup, hC_max]
    have hlogA_le : (2 : ℝ) ^ (n + 2) * Real.exp 1 * C₀ ^ 2 *
        ((max 1 (setSup (normWeightedDegree b m) (intrinsicBall ρ o r)) ^
          ((n / 2) * theta (jumpSize b ρ) n (innerScale R (n + 3) r / 16))) ^ 2) ≤
        (2 : ℝ) ^ (42 * n + 2) * Real.exp 1 * C₀ * C₀ ^ 31 * Φ_A ^ 20 * 1 := by
      have h2_le : (2 : ℝ) ^ (n + 2) ≤ (2 : ℝ) ^ (42 * n + 2) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hn])
      have hC_le : C₀ ^ 2 ≤ C₀ * C₀ ^ 31 := by
        calc C₀ ^ 2 ≤ C₀ ^ 2 * C₀ ^ 30 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hC₀)
          _ = C₀ * C₀ ^ 31 := by ring
      have hΦ_le' : (max 1 (setSup (normWeightedDegree b m) (intrinsicBall ρ o r)) ^
          ((n / 2) * theta (jumpSize b ρ) n (innerScale R (n + 3) r / 16))) ^ 2 ≤
          Φ_A ^ 20 := by
        have h1 : (max 1 (setSup (normWeightedDegree b m) (intrinsicBall ρ o r)) ^
            ((n / 2) * theta (jumpSize b ρ) n (innerScale R (n + 3) r / 16))) ^ 2 ≤ Φ_A ^ 2 :=
          pow_le_pow_left₀ (by positivity) hΦ_r 2
        exact h1.trans (pow_le_pow_right₀ hΦ_A (by norm_num : 2 ≤ 20))
      calc (2 : ℝ) ^ (n + 2) * Real.exp 1 * C₀ ^ 2 *
            ((max 1 (setSup (normWeightedDegree b m) (intrinsicBall ρ o r)) ^
              ((n / 2) * theta (jumpSize b ρ) n (innerScale R (n + 3) r / 16))) ^ 2)
          ≤ (2 : ℝ) ^ (42 * n + 2) * Real.exp 1 * (C₀ * C₀ ^ 31) * Φ_A ^ 20 := by
            have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
            exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right h2_le he0) hC_le
              (by positivity) (by positivity)) hΦ_le' (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (42 * n + 2) * Real.exp 1 * C₀ * C₀ ^ 31 * Φ_A ^ 20 * 1 := by ring
    exact (Real.exp_le_exp.mpr hlogA_le).trans_eq (choiceScaleA_def n C₀ C₀ Φ_A 1).symm
  · rw [oneHopGrowthCond_def, hp_const, hC_sup, hC_max]
    have hVD_rd : VolumeDoubling m ρ (r / 4) (2 * A * r) (fun _ _ _ ↦ C₀ * Φ_A)
        (fun _ _ ↦ n) (intrinsicBall ρ o (2 * A * r)) := fun z hz s R' hs hR' hR2Ar ↦ by
      have hsR : R ≤ s := by linarith only [hs, hr, hRpos]
      have hR's : 1 ≤ R' / s := (one_le_div (hRpos.trans_le hsR)).mpr hR'
      have hv := hVD z hz s R' hsR hR' hR2Ar
      have hphi := hΦ_le z hz s R' hs hR' hR2Ar
      have hpow_nn : 0 ≤ (R' / s) ^ n := Real.rpow_nonneg (zero_le_one.trans hR's) n
      exact hv.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hphi (zero_le_one.trans hC₀)) hpow_nn)
    have hrd := reverse_volumeDoubling hG o (r_hat := r / 4) (r := 2 * A * r)
      (by linarith only [hS, hr, hRpos]) (by nlinarith only [hr_pos, h1_le_A])
      (by simp [hdiam]) hn hC₀ hΦ_A hVD_rd (r₁ := r) (r₂ := A * r)
      (by linarith only [hr_pos]) (le_mul_of_one_le_left hr_pos.le h1_le_A) (by linarith)
    rw [mul_div_cancel_right₀ A hr_pos.ne'] at hrd
    let ε : ℝ := 2 / (C₀ * C₀ ^ 11 * Real.log A)
    let η : ℝ := (2 : ℝ) ^ (-(21 * n)) * C₀ ^ (-10 : ℝ) * Φ_A ^ (-10 : ℝ)
    have hlogA_pos : 0 < Real.log A := Real.log_pos (by linarith only [h8A])
    have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀
    have hε_le : ε ≤ 2 / (C₀ * Real.log A) := by
      dsimp only [ε]
      refine div_le_div_of_nonneg_left (by norm_num) (mul_pos hC₀_pos hlogA_pos) ?_
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hC₀_pos.le (one_le_pow₀ hC₀)) hlogA_pos.le
    have hm_nn : 0 ≤ subsetMeasure m (intrinsicBall ρ o r) := subsetMeasure_nonneg hG.hm.nonneg _
    have h2ε_le : (2 : ℝ) / ε ≤ (1 / 2) * A ^ η := by
      dsimp only [ε, η]; linarith only [hAη]
    have hm_mul : (1 / ε) * subsetMeasure m (intrinsicBall ρ o r) ≤
        subsetMeasure m (intrinsicBall ρ o (A * r)) := by
      have h12 : (1 : ℝ) / ε ≤ 2 / ε := div_le_div_of_nonneg_right one_le_two hε_pos.le
      have h1 : (1 / ε) * subsetMeasure m (intrinsicBall ρ o r) ≤
          ((1 / 2) * A ^ η) * subsetMeasure m (intrinsicBall ρ o r) :=
        mul_le_mul_of_nonneg_right (h12.trans h2ε_le) hm_nn
      exact h1.trans hrd
    calc subsetMeasure m (intrinsicBall ρ o r)
        = ε * ((1 / ε) * subsetMeasure m (intrinsicBall ρ o r)) := by
          rw [← mul_assoc, mul_one_div_cancel hε_pos.ne', one_mul]
      _ ≤ ε * subsetMeasure m (intrinsicBall ρ o (A * r)) :=
          mul_le_mul_of_nonneg_left hm_mul hε_pos.le
      _ ≤ (2 / (C₀ * Real.log A)) * subsetMeasure m (intrinsicBall ρ o (A * r)) :=
          mul_le_mul_of_nonneg_right hε_le (subsetMeasure_nonneg hG.hm.nonneg _)

/-- Simplified formula for `convVarDim` in the counting-measure specialization above
`8 * varScaleThreshold R (n + 3)`. -/
lemma convVarDim_counting_of_ge {b : X → X → ℝ} {ρ : X → X → ℝ} (hρ : IsPseudometric ρ)
    {R n : ℝ} (hRpos : 0 < R) (hn : 0 < n) {A : X → ℝ → ℝ} {o : X} {r : ℝ}
    (hr : 8 * varScaleThreshold R (n + 3) ≤ r) (hA : 1 ≤ A o r) :
    convVarDim b (fun _ ↦ 1) ρ R A (fun _ _ ↦ n) o r =
      max n
        (Real.log ((max 1 ((2 * A o r * r) ^ 2) *
            max 1 (setSup (weightedDegree b) (intrinsicBall ρ o r))) ^
          (n * (1 / (2 * Real.log (r / (Real.log r) ^ (n + 3))))))) := by
  have hp : 1 ≤ n + 3 := by linarith
  have h8R_le : 8 * R ≤ r := by
    have h1 := eight_mul_R_le_eight_mul_exp R
    have h2 := eight_mul_exp_le_eight_mul_varScaleThreshold R (n + 3)
    linarith only [h1, h2, hr]
  have hr_pos : 0 < r := (by positivity : 0 < 8 * R).trans_le h8R_le
  have hnot_lt : ¬ r < varScaleThreshold R (n + 3) := by
    rw [varScaleThreshold_def] at hr ⊢
    have hpos_e : 0 < Real.exp (max (max 4 (8 * R)) (4 * (n + 3) ^ 2)) := Real.exp_pos _
    linarith
  have hp_const : varDimExpP ρ (fun _ _ ↦ n) o r = n + 3 :=
    varDimExpP_const hρ o hn.le hr_pos
  have hr'_le : innerScale R (n + 3) r ≤ r :=
    (innerScale_and_iotaScale_bounds hr_pos h8R_le hp).2.2.1
  have hr8_le : innerScale R (n + 3) r / 8 ≤ 2 * A o r * r := by
    nlinarith only [hr'_le, hr_pos, hA]
  have h2Ar_nn : 0 ≤ 2 * A o r * r := by nlinarith only [hr_pos, hA]
  have hnorm_eq : normWeightedDegree b (fun _ ↦ (1 : ℝ)) = weightedDegree b :=
    funext fun x ↦ by simp
  have hn_sup : setSup (fun _ : X × ℝ ↦ n)
      (innerTimeCyl ρ o r (innerScale R (n + 3) r / 8) (2 * A o r * r)) = n := by
    rw [setSup_def]
    have heq : (fun _ : X × ℝ ↦ |n|) ''
        innerTimeCyl ρ o r (innerScale R (n + 3) r / 8) (2 * A o r * r) = {n} := by
      ext z; simp only [abs_of_pos hn, Set.mem_image, Set.mem_singleton_iff, mem_innerTimeCyl]
      exact ⟨fun ⟨_, _, hz⟩ ↦ hz.symm, fun hz ↦
        ⟨(o, 2 * A o r * r), ⟨by rw [hρ.self o]; exact hr_pos.le, hr8_le, le_rfl⟩, hz.symm⟩⟩
    rw [heq, csSup_singleton]
  rw [convVarDim_def, hp_const, hn_sup, hnorm_eq, iotaScale_def]
  simp [hnot_lt]

/-- Simplified formula for `convVarConst` for constant `(C₀, n)` above
`8 * varScaleThreshold R (n + 3)` (`main.tex:442`), matching
`(2^{36} (1 ∨ C₀)^{26/n} (ln A)^{2/n} A^2)^{-1}`. -/
lemma convVarConst_counting_of_ge {ρ : X → X → ℝ} (hρ : IsPseudometric ρ) {R C₀ n : ℝ}
    (hRpos : 0 < R) (hn : 0 < n) {A : X → ℝ → ℝ} {o : X} {r : ℝ}
    (hr : 8 * varScaleThreshold R (n + 3) ≤ r) (hA : 1 ≤ A o r) :
    convVarConst ρ R A (fun _ _ ↦ C₀) (fun _ _ ↦ n) o r =
      (1 / ((2 : ℝ) ^ (18 * n) * max 1 |C₀| ^ 13 * Real.log (A o r))) ^ (2 / n) *
        (1 / (A o r) ^ 2) := by
  have hp : 1 ≤ n + 3 := by linarith
  have h8R_le : 8 * R ≤ r := by
    have h1 := eight_mul_R_le_eight_mul_exp R
    have h2 := eight_mul_exp_le_eight_mul_varScaleThreshold R (n + 3)
    linarith only [h1, h2, hr]
  have hr_pos : 0 < r := (by positivity : 0 < 8 * R).trans_le h8R_le
  have hp_const : varDimExpP ρ (fun _ _ ↦ n) o r = n + 3 :=
    varDimExpP_const hρ o hn.le hr_pos
  have hr'_le : innerScale R (n + 3) r ≤ r :=
    (innerScale_and_iotaScale_bounds hr_pos h8R_le hp).2.2.1
  have hr8_le : innerScale R (n + 3) r / 8 ≤ 2 * A o r * r := by
    nlinarith only [hr'_le, hr_pos, hA]
  have hn_sup : setSup (fun _ : X × ℝ ↦ n)
      (innerTimeCyl ρ o r (innerScale R (n + 3) r / 8) (2 * A o r * r)) = n := by
    rw [setSup_def]
    have heq : (fun _ : X × ℝ ↦ |n|) ''
        innerTimeCyl ρ o r (innerScale R (n + 3) r / 8) (2 * A o r * r) = {n} := by
      ext z; simp only [abs_of_pos hn, Set.mem_image, Set.mem_singleton_iff, mem_innerTimeCyl]
      exact ⟨fun ⟨_, _, hz⟩ ↦ hz.symm, fun hz ↦
        ⟨(o, 2 * A o r * r), ⟨by rw [hρ.self o]; exact hr_pos.le, hr8_le, le_rfl⟩, hz.symm⟩⟩
    rw [heq, csSup_singleton]
  have hC_sup : setSup (fun _ : X × ℝ ↦ C₀)
      (innerTimeCyl ρ o r (innerScale R (n + 3) r / 8) (2 * A o r * r)) = |C₀| := by
    rw [setSup_def]
    have heq : (fun _ : X × ℝ ↦ |C₀|) ''
        innerTimeCyl ρ o r (innerScale R (n + 3) r / 8) (2 * A o r * r) = {|C₀|} := by
      ext z; simp only [Set.mem_image, Set.mem_singleton_iff, mem_innerTimeCyl]
      exact ⟨fun ⟨_, _, hz⟩ ↦ hz.symm, fun hz ↦
        ⟨(o, 2 * A o r * r), ⟨by rw [hρ.self o]; exact hr_pos.le, hr8_le, le_rfl⟩, hz.symm⟩⟩
    rw [heq, csSup_singleton]
  rw [convVarConst_def, hp_const, hn_sup, hC_sup]

/-- Localized/general-threshold version of the unconditional counting-measure converse implication
on any subset $B \subseteq X$ and threshold $R_0 \ge 8 \, \mathrm{varScaleThreshold}(R, n + 3)$.
Takes zero `{A}` and zero `(hA)` hypotheses. -/
theorem gaussian_regularity_doubling_implies_faberKrahnFrom_counting_on {b : X → X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b (fun _ ↦ 1) ρ) (hdiam : intrinsicDiam ρ = ⊤)
    {R C n R₀ : ℝ} (hRS : countingFwdThreshold (jumpSize b ρ) ≤ R) (hC : 0 < C) (hn : 0 < n)
    (hR₀ : 8 * varScaleThreshold R (n + 3) ≤ R₀) (B : Set X)
    (hGB : GaussianUpperBoundFrom b (fun _ ↦ 1) ρ R
      (fun x y s ↦ C * psiTerm b (fun _ ↦ 1) ρ (jumpSize b ρ) (fun _ _ ↦ n) x y s)
      (fun _ _ ↦ n) Set.univ)
    (hLR : LocalRegularityFrom (fun _ ↦ 1) ρ R
      (fun x _ ↦ C * nuTerm b (fun _ ↦ 1) x n) (fun _ _ ↦ n) Set.univ)
    (hVD : VolumeDoublingGlobal (fun _ ↦ 1) ρ
      (fun x r R' ↦ C * phiFull b (fun _ ↦ 1) (jumpSize b ρ) R (fun _ _ ↦ n) x r R')
      (fun _ _ ↦ n) Set.univ) :
    let A := countingConvScaleA b ρ R C n
    FaberKrahnFrom b (fun _ ↦ 1) ρ R₀
      (convVarConst ρ R A (fun _ _ ↦ C) (fun _ _ ↦ n))
      (convVarDim b (fun _ ↦ 1) ρ R A (fun _ _ ↦ n)) B := by
  intro A o _ r hr U hU hUsub
  have hS_nn : 0 ≤ jumpSize b ρ := jumpSize_nonneg b ρ
  have hRpos : 0 < R := (countingFwdThreshold_pos hS_nn).trans_le hRS
  have h288S : 288 * jumpSize b ρ ≤ R := by linarith [countingFwdThreshold_def (jumpSize b ρ)]
  have h8R_le : 8 * R ≤ r := by
    have h1 := eight_mul_R_le_eight_mul_exp R
    have h2 := eight_mul_exp_le_eight_mul_varScaleThreshold R (n + 3)
    linarith only [h1, h2, hR₀, hr]
  have hS_le : 4 * jumpSize b ρ ≤ r := by linarith only [h288S, h8R_le, hS_nn]
  have h1_le_A : 1 ≤ A o r := one_le_countingConvScaleA b ρ R C n o r
  obtain ⟨hA_exp, hgrowth⟩ :=
    countingConvScaleA_spec_of_diam_eq_top hG hdiam hRpos hn h8R_le hS_le
  have hr_pos : 0 < r := (by positivity : 0 < 8 * R).trans_le h8R_le
  let R₂ := max (8 * R) (2 * A o r * r)
  have hR₁₂ : 8 * R ≤ R₂ := le_max_left _ _
  have h2Ar : 2 * A o r * r ≤ R₂ := le_max_right _ _
  have hOD_loc : OnDiagonalBound b (fun _ ↦ 1) ρ R R₂
      (fun x s ↦ C * psiTerm b (fun _ ↦ 1) ρ (jumpSize b ρ) (fun _ _ ↦ n) x x s)
      (intrinsicBall ρ o R₂) := by
    intro x _ t ht htIcc
    have hspec := hGB x trivial x trivial t ht htIcc.1
    dsimp only at hspec
    rw [hG.isPseudometric.self x, zero_mul, zero_div, Real.arsinh_zero,
      zero_pow two_ne_zero, mul_zero, max_eq_left zero_le_one, Real.one_rpow,
      zeta_zero_dist _ ht.le, neg_zero, Real.exp_zero, mul_one,
      Real.sqrt_mul_self (subsetMeasure_nonneg (fun _ ↦ zero_le_one) _), mul_one_div] at hspec
    exact hspec
  have hVD_loc : VolumeDoubling (fun _ ↦ 1) ρ R R₂
      (fun x s R' ↦ C * phiLarge b (fun _ ↦ 1) (jumpSize b ρ) (fun _ _ ↦ n) x s R')
      (fun _ _ ↦ n) (intrinsicBall ρ o R₂) := fun x _ s R' hs hR' _ ↦ by
    have hv := hVD x trivial s R' (hRpos.trans_le hs) hR'
    dsimp only at hv
    rwa [phiFull_of_ge hs] at hv
  have hLR_loc : LocalRegularity (fun _ ↦ 1) ρ R R₂
      (fun x _ ↦ C * nuTerm b (fun _ ↦ 1) x n) (fun _ _ ↦ n) (intrinsicBall ρ o R₂) :=
    fun x _ s hs ↦ hLR x trivial s hs.1
  have hQ_ne : ((o, 2 * A o r * r) : X × ℝ) ∈
      innerTimeCyl ρ o r (innerScale R (varDimExpP ρ (fun _ _ ↦ n) o r) r / 8)
        (2 * A o r * r) := by
    have hp : 1 ≤ varDimExpP ρ (fun _ _ ↦ n) o r := one_le_varDimExpP ρ (fun _ _ ↦ n) o r
    have hr'_le : innerScale R (varDimExpP ρ (fun _ _ ↦ n) o r) r ≤ r :=
      (innerScale_and_iotaScale_bounds hr_pos h8R_le hp).2.2.1
    exact mem_innerTimeCyl.mpr ⟨by rw [hG.isPseudometric.self o]; exact hr_pos.le,
      by nlinarith only [hr'_le, hr_pos, h1_le_A], le_rfl⟩
  have hC_sup : setSup (fun q : X × ℝ ↦ (fun _ _ ↦ C) q.1 q.2)
      (innerTimeCyl ρ o r (innerScale R (varDimExpP ρ (fun _ _ ↦ n) o r) r / 8)
        (2 * A o r * r)) = C := by
    rw [setSup_def]
    have heq : (fun _ : X × ℝ ↦ |C|) ''
        innerTimeCyl ρ o r (innerScale R (varDimExpP ρ (fun _ _ ↦ n) o r) r / 8)
          (2 * A o r * r) = {C} := by
      ext z; simp only [abs_of_pos hC, Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hz⟩ ↦ hz.symm, fun hz ↦ ⟨(o, 2 * A o r * r), hQ_ne, hz.symm⟩⟩
    rw [heq, csSup_singleton]
  have hC₀_sup : setSup (fun q : X × ℝ ↦ (fun _ _ ↦ max 1 C) q.1 q.2)
      (innerTimeCyl ρ o r (innerScale R (varDimExpP ρ (fun _ _ ↦ n) o r) r / 8)
        (2 * A o r * r)) = max 1 C := by
    rw [setSup_def]
    have heq : (fun _ : X × ℝ ↦ |max 1 C|) ''
        innerTimeCyl ρ o r (innerScale R (varDimExpP ρ (fun _ _ ↦ n) o r) r / 8)
          (2 * A o r * r) = {max 1 C} := by
      ext z
      simp only [abs_of_pos (zero_lt_one.trans_le (le_max_left 1 C)),
        Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hz⟩ ↦ hz.symm, fun hz ↦ ⟨(o, 2 * A o r * r), hQ_ne, hz.symm⟩⟩
    rw [heq, csSup_singleton]
  have hC_eq : max 1 (setSup (fun q : X × ℝ ↦ (fun _ _ ↦ C) q.1 q.2)
        (innerTimeCyl ρ o r (innerScale R (varDimExpP ρ (fun _ _ ↦ n) o r) r / 8)
          (2 * A o r * r))) =
      max 1 (setSup (fun q : X × ℝ ↦ (fun _ _ ↦ max 1 C) q.1 q.2)
        (innerTimeCyl ρ o r (innerScale R (varDimExpP ρ (fun _ _ ↦ n) o r) r / 8)
          (2 * A o r * r))) := by
    rw [hC_sup, hC₀_sup, max_eq_right (le_max_left 1 C)]
  have hn_bdd_cyl : BddAbove ((fun q : X × ℝ ↦ |(fun _ _ ↦ n) q.1 q.2|) ''
      innerTimeCyl ρ o r (innerScale R (varDimExpP ρ (fun _ _ ↦ n) o r) r / 8)
        (2 * A o r * r)) :=
    ⟨|n|, fun _ ⟨_, _, hz⟩ ↦ hz ▸ le_rfl⟩
  have hC_bdd_cyl : BddAbove ((fun q : X × ℝ ↦ |(fun _ _ ↦ C) q.1 q.2|) ''
      innerTimeCyl ρ o r (innerScale R (varDimExpP ρ (fun _ _ ↦ n) o r) r / 8)
        (2 * A o r * r)) :=
    ⟨|C|, fun _ ⟨_, _, hz⟩ ↦ hz ▸ le_rfl⟩
  have hA_exp' := (oneHopScaleCond_def b (fun _ ↦ 1) ρ R (fun _ _ ↦ max 1 C) (fun _ _ ↦ n) o r
    (A o r)).mp hA_exp
  have hgrowth' := (oneHopGrowthCond_def (fun _ ↦ 1) ρ R (fun _ _ ↦ max 1 C) (fun _ _ ↦ n) o r
    (A o r)).mp hgrowth
  rw [← hC_eq] at hA_exp' hgrowth'
  have hfk := faberKrahn_of_onDiagonal_volumeDoubling_localRegularity hG o (R₁ := R) (R₂ := R₂)
    (r := r) (A := A o r) (C := fun _ _ ↦ C) (n := fun _ _ ↦ n)
    (by linarith only [h288S, hS_nn]) hR₁₂
    ⟨h8R_le, (by nlinarith only [h1_le_A, hr_pos] : r ≤ 2 * A o r * r).trans h2Ar⟩
    h1_le_A h2Ar (fun _ _ _ _ ↦ hn) hn_bdd_cyl (fun _ _ _ _ ↦ hC) hC_bdd_cyl
    hA_exp' hgrowth' hOD_loc hVD_loc hLR_loc
  rw [convVarConst_def, convVarDim_def]
  exact hfk o (Set.mem_singleton o) r ⟨le_rfl, le_rfl⟩ U hU hUsub

/-- **Repaired counting-measure converse implication** (`thm:countingmainglobal`(ii),
`main.tex:449`): assuming $\mathrm{diam}_\rho(X) = \infty$, $R \ge 288 S + 1$,
and $G(R, C \Psi, n)$, $L(R, C \nu, n)$, $V(C \Phi, n)$ with $C, n > 0$, `countingConvScaleA`
yields $FK(8 R', a', n')$ in $X$ unconditionally (zero circular `{A}` or `(hA)` hypotheses). -/
theorem gaussian_regularity_doubling_implies_faberKrahnFrom_counting {b : X → X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b (fun _ ↦ 1) ρ) (hdiam : intrinsicDiam ρ = ⊤)
    {R C n : ℝ} (hRS : countingFwdThreshold (jumpSize b ρ) ≤ R) (hC : 0 < C) (hn : 0 < n)
    (hGB : GaussianUpperBoundFrom b (fun _ ↦ 1) ρ R
      (fun x y s ↦ C * psiTerm b (fun _ ↦ 1) ρ (jumpSize b ρ) (fun _ _ ↦ n) x y s)
      (fun _ _ ↦ n) Set.univ)
    (hLR : LocalRegularityFrom (fun _ ↦ 1) ρ R
      (fun x _ ↦ C * nuTerm b (fun _ ↦ 1) x n) (fun _ _ ↦ n) Set.univ)
    (hVD : VolumeDoublingGlobal (fun _ ↦ 1) ρ
      (fun x r R' ↦ C * phiFull b (fun _ ↦ 1) (jumpSize b ρ) R (fun _ _ ↦ n) x r R')
      (fun _ _ ↦ n) Set.univ) :
    let A := countingConvScaleA b ρ R C n
    FaberKrahnFrom b (fun _ ↦ 1) ρ (8 * varScaleThreshold R (n + 3))
      (convVarConst ρ R A (fun _ _ ↦ C) (fun _ _ ↦ n))
      (convVarDim b (fun _ ↦ 1) ρ R A (fun _ _ ↦ n)) Set.univ :=
  gaussian_regularity_doubling_implies_faberKrahnFrom_counting_on hG hdiam hRS hC hn le_rfl
    Set.univ hGB hLR hVD

end GeneralAndCountingMain

end Papers.arxiv_2410_11715
